//! The iterators of the library that are run as they are written.
//!
//! One that goes over a slice, a range or a text is known by what is left of it, and so is what
//! `map` or `filter` makes of it. Nothing of that is known of an iterator whose `next` the crate
//! wrote. What the library makes of such a one is a struct here, with the fields that it needs,
//! and `library.mir` has its `next`. So are those that nothing else is known of: a `peekable`
//! or a `flat_map` of whatever.

use crate::mir::exec::callee::Resolved;
use crate::mir::exec::layout::{Field, Layouts, RecordDef, Shape, ty_label};
use crate::mir::link::{Bindings, Linked};
use crate::mir::parse::path::{std_path, tail, type_args, type_head};
use crate::mir::parse::{Int, Ty, matching_paren};
use std::rc::Rc;

/// How deep one iterator is in another.
const MAX_IN: u32 = 16;

/// One of them.
pub(super) struct Walker {
    pub(super) name: &'static str,
    /// What its parameters are called in `library.mir`.
    pub(super) params: &'static [&'static str],
    /// The types of its fields.
    fields: &'static [&'static str],
    /// How many of its parameters are iterators that it goes over, from the first.
    pub(super) over: usize,
    /// Whether it is one of these whatever it goes over.
    always: bool,
    fused: Fused,
}

/// Whether one is over for good once it gave nothing, by its type.
#[derive(Clone, Copy, PartialEq)]
enum Fused {
    Never,
    /// If what it goes over is.
    AsThat,
    Always,
}

const fn walker(
    name: &'static str,
    params: &'static [&'static str],
    fields: &'static [&'static str],
) -> Walker {
    Walker { name, params, fields, over: 1, always: false, fused: Fused::AsThat }
}

const HELD: &str = "std::option::Option<std::option::Option<Item>>";
const NEAR: &str = "std::option::Option<Inner>";

const WALKERS: [Walker; 26] = [
    walker("Map", &["I", "F"], &["I", "F"]),
    walker("Filter", &["I", "F"], &["I", "F"]),
    walker("FilterMap", &["I", "F"], &["I", "F"]),
    walker("Enumerate", &["I"], &["I", "usize"]),
    walker("Rev", &["I"], &["I"]),
    walker("Copied", &["I"], &["I"]),
    walker("Cloned", &["I"], &["I"]),
    walker("Take", &["I"], &["I", "usize"]),
    walker("Skip", &["I"], &["I", "usize"]),
    walker("TakeWhile", &["I", "F"], &["I", "bool", "F"]),
    walker("SkipWhile", &["I", "F"], &["I", "bool", "F"]),
    Walker { fused: Fused::Never, ..walker("StepBy", &["I"], &["I", "usize", "bool"]) },
    Walker { over: 2, ..walker("Zip", &["I", "J"], &["I", "J"]) },
    Walker {
        over: 2,
        ..walker("Chain", &["I", "J"], &["std::option::Option<I>", "std::option::Option<J>"])
    },
    Walker {
        always: true,
        fused: Fused::Always,
        ..walker("Fuse", &["I"], &["std::option::Option<I>"])
    },
    Walker { always: true, ..walker("Inspect", &["I", "F"], &["I", "F"]) },
    Walker { always: true, fused: Fused::Never, ..walker("MapWhile", &["I", "F"], &["I", "F"]) },
    Walker {
        always: true,
        fused: Fused::Never,
        ..walker("Scan", &["I", "S", "F"], &["I", "F", "S"])
    },
    Walker { always: true, fused: Fused::Always, ..walker("Cycle", &["I"], &["I", "I"]) },
    Walker { always: true, ..walker("Peekable", &["I"], &["I", HELD]) },
    Walker {
        always: true,
        fused: Fused::Always,
        ..walker(
            "FlatMap",
            &["I", "U", "F"],
            &["std::option::Option<std::iter::Map<I, F>>", NEAR, NEAR],
        )
    },
    Walker {
        always: true,
        fused: Fused::Always,
        ..walker("Flatten", &["I"], &["std::option::Option<I>", NEAR, NEAR])
    },
    Walker { over: 0, always: true, fused: Fused::Always, ..walker("Repeat", &["Out"], &["Out"]) },
    Walker { over: 0, always: true, fused: Fused::Always, ..walker("RepeatWith", &["F"], &["F"]) },
    // The one that is no struct of these, but `a..`.
    Walker {
        over: 0,
        always: true,
        fused: Fused::Always,
        ..walker("RangeFrom", &["Out"], &["Out"])
    },
    Walker {
        over: 0,
        always: true,
        fused: Fused::Always,
        ..walker("Successors", &["Out", "F"], &["std::option::Option<Out>", "F"])
    },
];

/// The other types of the library that are iterators, by which of their arguments is what they
/// give, or a reference to it.
const GIVERS: [(&str, Gives); 24] = [
    ("slice::Iter", Gives::Behind(false)),
    ("option::Iter", Gives::Behind(false)),
    ("result::Iter", Gives::Behind(false)),
    ("slice::IterMut", Gives::Behind(true)),
    ("option::IterMut", Gives::Behind(true)),
    ("result::IterMut", Gives::Behind(true)),
    ("vec::IntoIter", Gives::Itself),
    ("array::IntoIter", Gives::Itself),
    ("option::IntoIter", Gives::Itself),
    ("result::IntoIter", Gives::Itself),
    ("vec::Drain", Gives::Itself),
    ("ops::Range", Gives::Itself),
    ("ops::RangeInclusive", Gives::Itself),
    ("iter::Once", Gives::Itself),
    ("iter::Empty", Gives::Itself),
    ("slice::Windows", Gives::Slice),
    ("slice::Chunks", Gives::Slice),
    ("slice::ChunksExact", Gives::Slice),
    ("str::Chars", Gives::This("char")),
    ("str::CharIndices", Gives::This("(usize, char)")),
    ("str::Bytes", Gives::This("u8")),
    ("str::Split", Gives::This("&str")),
    ("str::Lines", Gives::This("&str")),
    ("str::SplitWhitespace", Gives::This("&str")),
];

#[derive(Clone, Copy)]
enum Gives {
    Itself,
    Behind(bool),
    Slice,
    This(&'static str),
}

/// The parameter of a type that is no lifetime, which is all that these have.
fn first(ty: &str) -> Option<Ty> {
    type_args(ty).into_iter().next()
}

/// What a function of this type returns: `fn(u8) -> bool {is_odd}`.
fn returned(function: &str) -> Option<Ty> {
    let ty = function.strip_suffix('}').and_then(|f| Some(f.rsplit_once(" {")?.0));
    let rest = ty.unwrap_or(function);
    let rest = &rest[rest.find("fn(")? + 2..];
    let close = matching_paren(rest, 0)?;
    match rest[close + 1..].trim() {
        "" => Some(Ty::Unit),
        ret => Some(Ty::parse(ret.strip_prefix("->")?.trim())),
    }
}

/// The walker with this name, however its path is printed.
pub(super) fn walker_named(head: &str) -> Option<&'static Walker> {
    let name = match std_path(head) {
        Some("ops::RangeFrom") => "RangeFrom",
        Some(path) => path.strip_prefix("iter::")?,
        None => head,
    };
    WALKERS.iter().find(|w| w.name == name)
}

impl<'a> Layouts<'a> {
    /// With the code of the crate, which says what an iterator gives.
    pub(crate) fn of(env: &'a Linked<'a>) -> Layouts<'a> {
        let mut out = Layouts::new(&env.specs.krate);
        out.code = Some(env);
        out
    }

    /// The type of what an iterator gives. `None` where it is not known to be one.
    pub(crate) fn item_of(&self, ty: &Ty) -> Option<Ty> {
        self.item_within(ty, 0)
    }

    fn item_within(&self, ty: &Ty, depth: u32) -> Option<Ty> {
        if depth > MAX_IN {
            return None;
        }
        if let Ty::Ref { mutable, to } = ty {
            return mutable.then(|| self.item_within(to, depth + 1))?;
        }
        let name = ty_label(ty);
        if let Some(item) = self.item_of_own(&name) {
            return Some(item);
        }
        let head = type_head(&name);
        if self.declares(head) {
            return None;
        }
        let args = type_args(&name);
        let Some(walker) = walker_named(head) else {
            let known = |path: &str| match std_path(head) {
                Some(head) => head == path,
                // What is known without its path is printed without it.
                None => tail(path) == head,
            };
            let mut all = GIVERS.iter().filter(|(path, _)| known(path));
            let (Some((_, gives)), None) = (all.next(), all.next()) else { return None };
            return match gives {
                Gives::Itself => first(&name),
                Gives::Behind(mutable) => {
                    Some(Ty::Ref { mutable: *mutable, to: Box::new(first(&name)?) })
                }
                Gives::Slice => Some(Ty::parse(&format!("&[{}]", ty_label(&first(&name)?)))),
                Gives::This(ty) => Some(Ty::parse(ty)),
            };
        };
        let of = |i: usize| self.item_within(args.get(i)?, depth + 1);
        let given = |i: usize| match args.get(i)? {
            Ty::Other(f) if f.starts_with("{closure@") => {
                Some(self.code?.closure_body(f).ok()?.ret_ty.clone())
            }
            f => returned(&ty_label(f)),
        };
        let some = |ty: Ty| first(&ty_label(&ty));
        let pair = |a: Ty, b: Ty| Ty::parse(&format!("({}, {})", ty_label(&a), ty_label(&b)));
        match walker.name {
            "Copied" | "Cloned" => match of(0)? {
                Ty::Ref { to, .. } => Some(*to),
                _ => None,
            },
            "Enumerate" => Some(pair(Ty::Usize, of(0)?)),
            "Zip" => Some(pair(of(0)?, of(1)?)),
            "Map" => given(1),
            "RepeatWith" => given(0),
            "FilterMap" | "MapWhile" => some(given(1)?),
            "Scan" => some(given(2)?),
            "Flatten" => self.item_within(&self.walked_by(&of(0)?)?, depth + 1),
            "FlatMap" => self.item_within(&self.walked_by(args.get(1)?)?, depth + 1),
            "Repeat" | "Successors" => args.first().cloned(),
            // Of numbers. There is one of characters too.
            "RangeFrom" => args
                .first()
                .filter(|ty| matches!(self.shape(ty), Shape::Int(int) if int != Int::Char))
                .cloned(),
            _ => of(0),
        }
    }

    /// What one that the crate wrote gives.
    fn item_of_own(&self, name: &str) -> Option<Ty> {
        let env = self.code?;
        let next = format!("<{name} as std::iter::Iterator>::next");
        let Resolved::Body(i, bound) = env.resolve(self, &next) else { return None };
        first(&ty_label(&env.instance(i, bound).ret_ty))
    }

    /// The iterator that `into_iter` makes of a type.
    pub(crate) fn walked_by(&self, ty: &Ty) -> Option<Ty> {
        if self.item_of(ty).is_some() {
            return Some(ty.clone());
        }
        let name = ty_label(ty);
        let own = self.normal(&Ty::Other(format!("<{name} as std::iter::IntoIterator>::IntoIter")));
        if !matches!(&own, Ty::Other(n) if n.starts_with('<')) {
            return Some(own);
        }
        let over = |path: &str, of: &Ty| Some(Ty::Other(format!("std::{path}<{}>", ty_label(of))));
        match self.shape(ty) {
            Shape::Vec(of) => over("vec::IntoIter", &of),
            Shape::Array(of, len) => {
                Some(Ty::Other(format!("std::array::IntoIter<{}, {len}>", ty_label(&of))))
            }
            Shape::Enum(def) if def.name == "std::option::Option" => {
                over("option::IntoIter", &first(&name)?)
            }
            Shape::Enum(def) if def.name == "std::result::Result" => {
                over("result::IntoIter", &first(&name)?)
            }
            Shape::Pointer { to, mutable, raw: false } => {
                let last = if mutable { "IterMut" } else { "Iter" };
                match self.shape(&to) {
                    Shape::Vec(of) | Shape::Slice(of) | Shape::Array(of, _) => {
                        over(&format!("slice::{last}"), &of)
                    }
                    Shape::Enum(def) if def.name == "std::option::Option" => {
                        over(&format!("option::{last}"), &first(&ty_label(&to))?)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether the next item of an iterator is what a body gives: one of the crate, or one of
    /// `library.mir`.
    pub(crate) fn is_run(&self, ty: &Ty) -> bool {
        let ty = match ty {
            Ty::Ref { mutable: true, to } => return self.is_run(to),
            ty => ty_label(ty),
        };
        let head = type_head(&ty);
        if self.declares(head) {
            return self.item_of_own(&ty).is_some();
        }
        let is_from_fn = matches!(std_path(head).unwrap_or(head), "iter::FromFn" | "FromFn");
        is_from_fn || self.walker(&ty).is_some()
    }

    /// Which walker a type is, if it is one: what a slice says of itself says more.
    pub(super) fn walker(&self, ty: &str) -> Option<&'static Walker> {
        let head = type_head(ty);
        let walker = walker_named(head).filter(|_| !self.declares(head))?;
        let args = type_args(ty);
        let is_one = walker.always || args.iter().take(walker.over).any(|a| self.is_run(a));
        (is_one && args.len() == walker.params.len()).then_some(walker)
    }

    /// What the parameters of a walker are in `library.mir`, and what goes with them.
    pub(super) fn bound_in(&self, walker: &Walker, args: &[Ty]) -> Option<Bindings> {
        let mut all = Bindings::new();
        for (name, ty) in walker.params.iter().zip(args) {
            all.insert(name.to_string(), ty.clone());
        }
        let mut also = |name: &str, ty: Option<Ty>| {
            if !all.contains_key(name) {
                all.insert(name.to_string(), ty?);
            }
            Some(())
        };
        if walker.over > 0 {
            also("Item", self.item_of(&args[0]))?;
        }
        if walker.over > 1 {
            also("Other", self.item_of(&args[1]))?;
        }
        if walker.name.starts_with("Flat") {
            let of =
                if walker.name == "FlatMap" { args[1].clone() } else { self.item_of(&args[0])? };
            also("Inner", self.walked_by(&of))?;
            also("U", Some(of))?;
        }
        let whole = format!("std::iter::{}<{}>", walker.name, labels(args));
        also("Out", self.item_of(&Ty::Other(whole)))?;
        Some(all)
    }

    /// The struct that a walker is.
    pub(super) fn walks(&self, ty: &str) -> Option<Shape> {
        let walker = self.walker(ty)?;
        let args = type_args(ty);
        let bound = self.bound_in(walker, &args)?;
        // No contract can name these.
        let field = |(i, ty): (usize, &&str)| Field {
            name: Some(format!("<{i}>")),
            ty: Ty::parse(ty).substitute(&|n| bound.get(n).cloned()),
        };
        let fields = walker.fields.iter().enumerate().map(field).collect();
        let name = format!("std::iter::{}", walker.name);
        Some(Shape::Record(Rc::new(RecordDef { name, args, fields })))
    }

    /// Whether the crate has a method of its own, for one of the iterators that this goes over or
    /// for itself, that comes with `Iterator` or with `DoubleEndedIterator`.
    pub(super) fn overrides(&self, ty: &Ty, methods: &[&str]) -> bool {
        self.own_of(ty, methods).is_some()
    }

    /// The first of these that there is, by its type and its name.
    pub(super) fn own_of(&self, ty: &Ty, methods: &[&str]) -> Option<(String, String)> {
        let mut ty = ty;
        while let Ty::Ref { to, .. } = ty {
            ty = to;
        }
        let name = ty_label(ty);
        if let Some(w) = self.walker(&name) {
            return type_args(&name).iter().take(w.over).find_map(|a| self.own_of(a, methods));
        }
        let own = methods.iter().find(|m| {
            let Some(env) = self.code else { return true };
            let of = match **m {
                "rfold" | "rfind" | "try_rfold" => "DoubleEndedIterator",
                "len" => "ExactSizeIterator",
                _ => "Iterator",
            };
            let own = format!("<{name} as std::iter::{of}>::{m}");
            !matches!(env.resolve(self, &own), Resolved::Elsewhere)
        });
        own.map(|m| (name.clone(), m.to_string()))
    }

    /// Whether the number of items that an iterator says it has can come from something else
    /// than what is there: a number, or a method of the crate.
    pub(super) fn says_how_many(&self, ty: &Ty) -> bool {
        let name = ty_label(ty);
        if let Ty::Ref { to, .. } = ty {
            return self.says_how_many(to);
        }
        if let Some(w) = self.walker(&name) {
            let over = &type_args(&name)[..w.over];
            return w.over == 0 && w.name != "Successors"
                || over.iter().any(|a| self.says_how_many(a));
        }
        if self.declares(type_head(&name)) {
            return self.overrides(ty, &["size_hint"]);
        }
        // What an adapter of the library goes over is in its name.
        name.contains("Range") || name.contains("Repeat")
    }

    /// Whether an iterator goes in steps, or hands `nth` on to one that does, over what may give
    /// something after it gave nothing. `step_by` goes on over the end there, if it is asked for
    /// a later item at once.
    pub(super) fn may_go_on_in_steps(&self, ty: &Ty) -> bool {
        if let Ty::Ref { to, .. } = ty {
            return self.may_go_on_in_steps(to);
        }
        let name = ty_label(ty);
        let Some(w) = self.walker(&name) else { return false };
        let args = type_args(&name);
        let mut over = args.iter().take(w.over);
        match w.name {
            "StepBy" => over.any(|a| !self.is_over(a, false)),
            _ => over.any(|a| self.may_go_on_in_steps(a)),
        }
    }

    /// Whether an iterator is one of those that the library knows to give one item at most. `None`
    /// where that is not known here.
    pub(super) fn gives_one_at_most(&self, ty: &Ty) -> Option<bool> {
        if let Ty::Ref { to, .. } = ty {
            return self.gives_one_at_most(to);
        }
        let name = ty_label(ty);
        let head = type_head(&name);
        if self.declares(head) {
            return Some(false);
        }
        let args = type_args(&name);
        // One of which there is no other with the name is printed without its path.
        let (of, last) = std_path(head).and_then(|p| p.split_once("::")).unwrap_or(("", head));
        match (of, last) {
            ("option" | "result", "IntoIter" | "Iter" | "IterMut") => Some(true),
            ("iter", "Once" | "Empty") | ("iter" | "", "OnceWith") => Some(true),
            ("iter" | "", "Cloned" | "Copied" | "Filter" | "FilterMap" | "Map") => {
                self.gives_one_at_most(args.first()?)
            }
            ("array", "IntoIter") => ty_label(args.get(1)?).parse().ok().map(|n: u64| n < 2),
            // Or it is a parameter of the function, and any iterator.
            _ => self.item_of(ty).map(|_| false),
        }
    }

    /// Whether an iterator says of itself that it is over for good once it gave nothing.
    pub(super) fn is_fused(&self, ty: &Ty) -> bool {
        self.is_over(ty, true)
    }

    /// The same, where what the crate says of its own is only taken for true if `believes`.
    fn is_over(&self, ty: &Ty, believes: bool) -> bool {
        let name = ty_label(ty);
        if let Some(w) = self.walker(&name) {
            let mut over = type_args(&name).into_iter().take(w.over);
            return match w.fused {
                Fused::AsThat => over.all(|a| self.is_over(&a, believes)),
                fused => fused == Fused::Always,
            };
        }
        match ty {
            Ty::Ref { to, .. } => self.is_over(to, believes),
            _ => match self.declares(type_head(&name)) {
                true if !believes => false,
                true => self.krate.impls.iter().any(|b| {
                    let is_it = b.of.as_ref().is_some_and(|of| tail(&of.path) == "FusedIterator");
                    is_it && self.may_be(&b.ty, ty)
                }),
                false => !name.contains("FromFn"),
            },
        }
    }
}

/// The types as they stand between `<` and `>`.
fn labels(args: &[Ty]) -> String {
    args.iter().map(ty_label).collect::<Vec<_>>().join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_says_what_it_returns() {
        let of = |f: &str| returned(f).map(|t| t.label());
        assert_eq!(of("fn(u8) -> bool {is_odd}").as_deref(), Some("bool"));
        assert_eq!(of("fn(u8)").as_deref(), Some("()"));
        assert_eq!(
            of("for<'a> fn(&'a (u8, u8)) -> Option<u8> {f::<u8>}").as_deref(),
            Some("Option<u8>")
        );
        assert_eq!(of("fn(fn(u8) -> u16) -> u32").as_deref(), Some("u32"));
        assert_eq!(of("{closure@f.rs:1:1: 1:2}"), None);
    }
}
