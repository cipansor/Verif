//! Which method `x.m(…)` in a contract is, and which constant `S::K`.
//!
//! Nobody compiles a contract, and Rust looks for a method in an order of its own: one that takes
//! the value goes before one that takes a reference to it, then one of the type's own before that
//! of a trait, a trait counts only where it is in scope, and what is private elsewhere is passed
//! over. Where nothing is found it goes on with what the type derefs to. So a method is taken where
//! there is no other that could be meant, or where it certainly goes before all of these.

use crate::mir::exec::callee::{CalleeName, ONE_OF_SEVERAL, Resolved};
use crate::mir::exec::layout::{Layouts, Named, RecordDef};
use crate::mir::link::Linked;
use crate::mir::parse::Ty;
use crate::mir::parse::path::{std_path, tail, type_args, type_head};
use crate::mir::spec::bounds::Bound;
use crate::mir::spec::index::ImplOf;
use crate::mir::spec::krate::{Item, Owner, ScopeId, Sight, SourceFn, TraitId};
use crate::mir::spec::names::Res;
use std::collections::BTreeSet;

/// A method that a type has by a trait, or can have.
struct Rival {
    /// Whether it takes the value itself, where that is known.
    of_value: Option<bool>,
    /// Whether its trait is in scope, where that is known.
    in_scope: Option<bool>,
    /// What it runs, for a trait of the crate.
    runs: Option<Resolved>,
}

/// Why a method of a trait is not taken.
const SEVERAL_TRAITS: &str = "is a method of more than one trait, and it is not certain which of \
                              them is meant";
const OF_THE_TYPE: &str = "can be a method of the type itself, which goes before that of a trait";
/// Why one of the type's own is not.
const NOT_SEEN: &str = "is not for everybody, and something else can be meant here";

/// The traits of the library that are in scope everywhere and have a method.
const PRELUDE: [&str; 17] = [
    "AsMut",
    "AsRef",
    "Clone",
    "DoubleEndedIterator",
    "Drop",
    "Eq",
    "ExactSizeIterator",
    "Extend",
    "Fn",
    "FnMut",
    "FnOnce",
    "Into",
    "IntoIterator",
    "Iterator",
    "Ord",
    "PartialEq",
    "PartialOrd",
];

/// The methods that the types of the library have themselves are in the first line, after a `-`.
/// Each of the others has a trait of it with its methods. One with a `!` takes the value, and one
/// with a `?` can. `scripts/library_methods.py` writes this down.
const OF_LIBRARY: &str = include_str!("library_methods.txt");

/// What every type has by an `impl` of the library for all types, and whether it takes the value.
const OF_EVERY_TYPE: [(&str, bool); 8] = [
    ("borrow", false),
    ("borrow_mut", false),
    ("into", true),
    ("into_iter", true),
    ("to_owned", false),
    ("to_string", false),
    ("try_into", true),
    ("type_id", false),
];

impl Linked<'_> {
    /// The body that a method call in a contract runs. `from` is where the contract is written.
    pub(crate) fn method(
        &self,
        layouts: &Layouts<'_>,
        ty: &Ty,
        method: &str,
        from: Option<ScopeId>,
    ) -> Resolved {
        let call = CalleeName { self_ty: Some(ty.clone()), ..CalleeName::parse(method) };
        let own = self.own_method(layouts, &call);
        let Some(Resolved::Body(body, bound)) = own else {
            return own.unwrap_or_else(|| self.method_of_a_trait(layouts, ty, &call, from));
        };
        let of_value = self.first_type(body).is_some_and(|first| first == ty);
        let is_seen = self.source(body).is_some_and(|f| self.is_seen(f.sight, f.scope, from));
        // Nothing goes before one that takes the value.
        if !(is_seen && of_value) {
            let goes_first = |r: &Rival| !is_seen || !of_value && r.of_value != Some(false);
            let rivals = self.rivals(layouts, ty, method, from);
            if rivals.iter().any(|r| r.in_scope != Some(false) && goes_first(r)) {
                return Resolved::Unsure(if is_seen { SEVERAL_TRAITS } else { NOT_SEEN });
            }
        }
        match is_seen || !layouts.may_deref(ty) {
            true => Resolved::Body(body, bound),
            false => Resolved::Unsure(NOT_SEEN),
        }
    }

    fn method_of_a_trait(
        &self,
        layouts: &Layouts<'_>,
        ty: &Ty,
        call: &CalleeName,
        from: Option<ScopeId>,
    ) -> Resolved {
        let method = call.method.as_str();
        let mut rivals = self.rivals(layouts, ty, method, from);
        if rivals.iter().any(|r| r.in_scope == Some(true)) {
            rivals.retain(|r| r.in_scope != Some(false));
        }
        if !rivals.iter().any(|r| r.runs.is_some()) {
            return Resolved::Elsewhere;
        }
        let (Some(one), true) = (rivals.pop(), rivals.is_empty()) else {
            return Resolved::Unsure(SEVERAL_TRAITS);
        };
        if layouts.certain_blocks(call).is_err() {
            return Resolved::Unsure(ONE_OF_SEVERAL);
        }
        if self.may_have_its_own(layouts, ty, method) {
            return Resolved::Unsure(OF_THE_TYPE);
        }
        if one.in_scope != Some(true) && layouts.may_deref(ty) {
            return Resolved::Unsure(NOT_SEEN);
        }
        // It can be one of the type's own, which goes before that of a trait, unless only this one
        // takes the value itself.
        let goes_first = |first: &Ty| match first {
            Ty::Ref { to, .. } => one.of_value != Some(true) && layouts.may_be(to, ty),
            first => layouts.may_be(first, ty) || type_args(&first.label()).len() == 1,
        };
        match self.first_of_unread(method).any(goes_first) {
            true => Resolved::Unsure(ONE_OF_SEVERAL),
            false => one.runs.unwrap_or(Resolved::Elsewhere),
        }
    }

    /// Whether a type of another crate can have a method of this name itself.
    fn may_have_its_own(&self, layouts: &Layouts<'_>, ty: &Ty, method: &str) -> bool {
        match layouts.normal(ty) {
            Ty::Other(name) => {
                let head = type_head(&name);
                let is_elsewhere = head.contains("::") && std_path(head).is_none();
                let has_none = layouts.is_declared(head)
                    || head.contains(' ')
                    || self.specs.krate.all_params().contains(head);
                !has_none && (is_elsewhere || is_of_a_type_of_the_library(method))
            }
            _ => is_of_a_type_of_the_library(method),
        }
    }

    /// The methods of this name that a type has by traits, or can have.
    fn rivals(
        &self,
        layouts: &Layouts<'_>,
        ty: &Ty,
        method: &str,
        from: Option<ScopeId>,
    ) -> Vec<Rival> {
        let krate = &self.specs.krate;
        let mut out = Vec::new();
        let traits = krate.fns_named(method).iter().filter_map(|&i| match krate.fns[i].owner {
            Owner::Trait(t) => Some((t, &krate.fns[i])),
            _ => None,
        });
        let mut done = BTreeSet::new();
        for (t, f) in traits.filter(|(t, f)| takes_itself(f) != Takes::Nothing && done.insert(*t)) {
            let runs = match self.trait_method(layouts, ty, t, None, method) {
                Resolved::Elsewhere if !layouts.may_have_trait(ty, t) => continue,
                Resolved::Elsewhere => Resolved::Unsure(ONE_OF_SEVERAL),
                runs => runs,
            };
            let of_value = takes_itself(f).known();
            let in_scope = self.has_in_scope(layouts, from, &TraitId::Local(t));
            out.push(Rival { of_value, in_scope, runs: Some(runs) });
        }
        // Those of other crates.
        let ty = layouts.normal(ty);
        let blocks = krate.impls_for(ImplOf::Whatever, &ty).into_iter();
        let all: BTreeSet<usize> = blocks.chain(krate.impls_of_others().iter().copied()).collect();
        for b in all.into_iter().map(|i| (i, &krate.impls[i])) {
            let (i, b) = b;
            let Some(of) = b.of.as_ref().filter(|of| !matches!(of.id, TraitId::Local(_))) else {
                continue;
            };
            let of_value = match krate.fn_in(Owner::Impl(i), method) {
                Some(f) => match takes_itself(&krate.fns[f]) {
                    Takes::Nothing => continue,
                    takes => takes.known(),
                },
                None => match provided(&of.id, method) {
                    Provided::Nothing => continue,
                    Provided::Method(of_value) => of_value,
                    Provided::NotKnown => None,
                },
            };
            if layouts.may_be_of(b, &ty) {
                out.push(Rival {
                    of_value,
                    in_scope: self.has_in_scope(layouts, from, &of.id),
                    runs: None,
                });
            }
        }
        if let Some((_, of_value)) = OF_EVERY_TYPE.iter().find(|(name, _)| *name == method) {
            out.push(Rival { of_value: Some(*of_value), in_scope: None, runs: None });
        }
        out
    }

    /// Whether a trait is in scope where something is written. `None` where that is not certain.
    fn has_in_scope(
        &self,
        layouts: &Layouts<'_>,
        from: Option<ScopeId>,
        of: &TraitId,
    ) -> Option<bool> {
        let krate = &self.specs.krate;
        let is_it = |r: &Res| match (of, r) {
            (_, Res::Unknown) | (TraitId::Unknown, _) => None,
            (TraitId::Local(t), Res::Item(item)) => Some(*item == Item::Trait(*t)),
            (TraitId::Local(_), Res::External(p)) => {
                (std_path(p).is_some() || !krate.is_joined()).then_some(false)
            }
            (TraitId::External(a), Res::External(b)) => {
                layouts.is_trait(&Named::External(a), &TraitId::External(b.clone()))
            }
            (TraitId::External(a), Res::Item(_)) => {
                (std_path(a).is_some() || !krate.is_joined()).then_some(false)
            }
            _ => Some(false),
        };
        let path = match of {
            TraitId::Local(t) => krate.traits[*t].path.as_str(),
            TraitId::External(path) => path,
            TraitId::Unknown => return None,
        };
        let is_of_library = matches!(of, TraitId::External(path) if std_path(path).is_some());
        if is_of_library && PRELUDE.contains(&tail(path)) {
            return Some(true);
        }
        krate.trait_in_scope(from?, path, &is_it)
    }

    /// Whether what is this visible, and stands in `home`, can certainly be named in `from`.
    pub(crate) fn is_seen(&self, sight: Sight, home: ScopeId, from: Option<ScopeId>) -> bool {
        sight == Sight::Everyone
            || from.is_some_and(|from| self.specs.krate.is_within_module_of(from, home))
    }

    /// Whether the name of a constant or a function of a type can mean that of a trait where a
    /// contract is written, for the type's own is not for everybody.
    pub(crate) fn is_passed_over(
        &self,
        layouts: &Layouts<'_>,
        ty: &Ty,
        item: &str,
        from: ScopeId,
    ) -> bool {
        let krate = &self.specs.krate;
        let call = CalleeName { self_ty: Some(ty.clone()), ..CalleeName::parse(item) };
        let Ok(blocks) = layouts.certain_blocks(&call) else { return true };
        let is_seen = |owner: Owner| {
            let f = krate.fn_in(owner, item).map(|i| (krate.fns[i].sight, krate.fns[i].scope));
            let c =
                krate.const_in(owner, item).map(|i| (krate.consts[i].sight, krate.consts[i].scope));
            f.or(c).is_none_or(|(sight, home)| self.is_seen(sight, home, Some(from)))
        };
        if blocks.iter().all(|(i, _)| is_seen(Owner::Impl(*i))) {
            return false;
        }
        let of_a_trait = |owner: Owner| match owner {
            Owner::Trait(t) => layouts.may_have_trait(ty, t),
            _ => false,
        };
        let fns = krate.fns_named(item).iter().map(|&i| krate.fns[i].owner);
        let consts = krate.consts_ending(item).iter().map(|&i| krate.consts[i].owner);
        // One of another crate's has what only its `impl`s say, or less than that.
        let others = krate.impls_for(ImplOf::Whatever, &layouts.normal(ty)).into_iter();
        let others = others.chain(krate.impls_of_others().iter().copied());
        let mut others = others.filter(|&i| {
            let of = krate.impls[i].of.as_ref();
            of.is_some_and(|of| match &of.id {
                TraitId::Local(_) => false,
                id => provided(id, item) != Provided::Nothing,
            })
        });
        fns.chain(consts).any(of_a_trait)
            || others.any(|i| layouts.may_be_of(&krate.impls[i], ty))
            || self.is_unread(item)
    }

    /// The type of the first argument of a body.
    fn first_type(&self, body: usize) -> Option<&Ty> {
        let f = &self.prog.fns[body];
        f.ty_of(*f.arg_locals.first()?)
    }
}

impl Layouts<'_> {
    /// The type that a contract means by a path, which it is written with as Rust would let it
    /// be: by an import, by `Self`, or from the module that it is in. `None` where that is not
    /// known.
    pub(crate) fn type_meant(&self, path: &str, from: Option<ScopeId>) -> Option<Ty> {
        let written = Ty::Other(path.to_string());
        let Some(scope) = from else { return Some(written) };
        match self.krate.ty(&written, scope, &[]) {
            Ty::Other(full) if full.starts_with(['?', '<']) => None,
            Ty::Other(full) => Some(Ty::Other(type_head(&full).to_string())),
            other => Some(other),
        }
    }

    /// Whether the name of a field can mean that of another struct where a contract is written,
    /// for this one's is not for everybody.
    pub(crate) fn is_field_passed_over(
        &self,
        of: &RecordDef,
        field: &str,
        from: Option<ScopeId>,
    ) -> bool {
        let Ok(Some((_, Item::Struct(i)))) = self.krate.type_named(&of.name) else { return false };
        let def = &self.krate.structs[i];
        let is_seen = def.open.iter().any(|name| name == field)
            || from.is_some_and(|from| self.krate.is_within_module_of(from, def.scope));
        let args: Vec<String> = of.args.iter().map(Ty::label).collect();
        let args = if args.is_empty() { String::new() } else { format!("<{}>", args.join(", ")) };
        !is_seen && self.may_deref(&Ty::Other(format!("{}{args}", of.name)))
    }

    /// Whether a value of a type can be used like one of another type, that it derefs to.
    pub(crate) fn may_deref(&self, ty: &Ty) -> bool {
        let of = Bound { id: TraitId::External("std::ops::Deref".into()), args: Vec::new() };
        match self.normal(ty) {
            Ty::Other(name) if !self.is_declared(type_head(&name)) => {
                // What the library's others deref to is the library's too.
                !matches!(tail(type_head(&name)), "Option" | "Result" | "String" | "Vec")
            }
            ty @ Ty::Other(_) => !self.certainly_lacks(&ty, &of),
            _ => false,
        }
    }
}

/// How a function takes the value that it is a method of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Takes {
    Value,
    Pointer,
    /// It is no method.
    Nothing,
    NotKnown,
}

impl Takes {
    fn known(self) -> Option<bool> {
        match self {
            Takes::Value => Some(true),
            Takes::Pointer => Some(false),
            _ => None,
        }
    }
}

fn takes_itself(f: &SourceFn) -> Takes {
    let Some(params) = &f.params else { return Takes::NotKnown };
    match params.first() {
        Some(p) if p.name.as_deref() == Some("self") => match &p.ty {
            Ty::Ref { .. } => Takes::Pointer,
            Ty::Other(name) if name == "Self" => Takes::Value,
            _ => Takes::NotKnown,
        },
        _ => Takes::Nothing,
    }
}

/// What a trait of another crate has under a name.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Provided {
    Nothing,
    /// A method, and whether it takes the value.
    Method(Option<bool>),
    /// What the trait has is not known.
    NotKnown,
}

fn provided(of: &TraitId, method: &str) -> Provided {
    let TraitId::External(path) = of else { return Provided::NotKnown };
    let Some(path) = std_path(path) else { return Provided::NotKnown };
    let all = OF_LIBRARY.lines().map(str::split_ascii_whitespace);
    let found = all.into_iter().find_map(|mut line| (line.next()? == tail(path)).then_some(line));
    let Some(mut methods) = found else { return Provided::NotKnown };
    let how = methods.find_map(|m| {
        m.strip_prefix(method).filter(|how| how.len() < 2 && !how.starts_with(is_in_a_name))
    });
    match how {
        None => Provided::Nothing,
        Some("") => Provided::Method(Some(false)),
        Some("!") => Provided::Method(Some(true)),
        Some(_) => Provided::Method(None),
    }
}

fn is_in_a_name(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Whether some type of the library has a method of this name itself.
fn is_of_a_type_of_the_library(method: &str) -> bool {
    OF_LIBRARY.lines().next().is_some_and(|all| all.split_ascii_whitespace().any(|m| m == method))
}
