//! The dumps of several crates as that of one.
//!
//! Each dump names the items of its own crate from there, `m::S`, and those of another by a path
//! that everybody can use, which need not be where the item is: `b::S` for the `m::S` of `b`. Here
//! every path gets to be the one under which the source has the item among all of them, `b::m::S`.
//! What is not certain becomes a path that is nobody's.

use crate::mir::link::nested::{IMPL, NOBODY, closing, closure_end, is_word, word_len};
use crate::mir::parse::path::{impl_type_len, split_as};
use crate::mir::parse::{
    At, Callee, Const, ConstItem, Len, MirFn, MirProgram, Operand, Rvalue, Stmt, Term, Ty,
    literal_end,
};
use crate::mir::spec::joined::{Root, path_within};
use crate::mir::spec::krate::Crate;
use crate::mir::spec::names::Space;
use std::collections::{BTreeMap, BTreeSet};

/// Words of a type or a constant that are no names.
const WORDS: [&str; 21] = [
    "Self",
    "as",
    "bool",
    "char",
    "const",
    "copy",
    "dyn",
    "extern",
    "false",
    "fn",
    "for",
    "impl",
    "move",
    "mut",
    "no_retag",
    "ref",
    "str",
    "transmute",
    "true",
    "unsafe",
    "where",
];

/// Put the items of another crate's dump behind those of this one. Both have been
/// [named](Names::apply).
pub(crate) fn take_in(all: &mut MirProgram, mut other: MirProgram) {
    all.others_from.get_or_insert(all.fns.len());
    let by = u32::try_from(all.files.len()).unwrap_or(u32::MAX);
    let fns = other.fns.iter_mut();
    let fixed =
        other.consts.iter_mut().chain(&mut other.statics).filter_map(|c| match &mut c.item {
            ConstItem::Body(f) => Some(&mut **f),
            ConstItem::Value(_) => None,
        });
    for f in fns.chain(fixed) {
        let of_blocks = f.blocks.iter_mut().flat_map(|b| &mut b.at);
        of_blocks
            .chain(f.debug_bindings.iter_mut().map(|b| &mut b.at))
            .for_each(|at| shift(at, by));
    }
    all.fns.append(&mut other.fns);
    all.consts.append(&mut other.consts);
    all.statics.append(&mut other.statics);
    all.addresses.append(&mut other.addresses);
    all.files.append(&mut other.files);
    all.unread.append(&mut other.unread);
}

fn shift(at: &mut At, by: u32) {
    if at.line > 0 {
        at.file = at.file.saturating_add(by);
    }
}

/// Whether a text starts with an `impl` that is on the way to an item in it, like
/// `<impl m::Tr for S>::f`. In `<impl Tr as Tr>::f` and `f::<impl Tr>` there is the type of a
/// parameter.
fn is_an_impl(text: &str) -> bool {
    let end = Some(text).filter(|t| t.starts_with("<impl ")).and_then(closing);
    end.is_some_and(|end| {
        let goes_on = text[end..].strip_prefix("::").is_some_and(|t| t.starts_with(is_word));
        let is_promoted = text[end..].starts_with("::promoted[");
        goes_on && !is_promoted && split_as(&text[1..end - 1]).1.is_none()
    })
}

/// What a text of a dump is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Type,
    /// A function that is called, a constant or a static.
    Value,
    /// The name of what the dump has next, which is of the crate that it is the dump of.
    Definition,
    /// `impl Tr` for the type of a parameter, which is the name of that as somebody wrote it. What
    /// it says is to be the same wherever it is, and nothing else.
    Written,
}

/// What the paths in one of the dumps mean.
pub(crate) struct Names<'k> {
    krate: &'k Crate,
    /// The crate that it is the dump of, and whether that is the first of them.
    root: &'k Root,
    is_first: bool,
    params: BTreeSet<&'k str>,
    /// What a path starts with that can be for an item of a library and for one of this crate.
    of_two: BTreeSet<String>,
    /// The texts met so far, for most are there many times: those of types, and the others.
    types: BTreeMap<String, String>,
    values: BTreeMap<String, String>,
}

impl<'k> Names<'k> {
    /// For the dump of the crate that is this one among those that are joined.
    pub(crate) fn of(krate: &'k Crate, n: usize) -> Names<'k> {
        Names {
            krate,
            root: &krate.roots[n],
            is_first: n == 0,
            params: krate.all_params(),
            of_two: krate.of_two(&krate.roots[n]),
            types: BTreeMap::new(),
            values: BTreeMap::new(),
        }
    }

    /// Give every item in a dump, and whatever names one, its path among all of them.
    pub(crate) fn apply(&mut self, prog: &mut MirProgram) {
        prog.fns.iter_mut().for_each(|f| self.body(f));
        for c in prog.consts.iter_mut().chain(&mut prog.statics) {
            c.name = self.text(&c.name, Role::Definition);
            match &mut c.item {
                ConstItem::Value(c) => self.constant(c),
                ConstItem::Body(f) => self.body(f),
            }
        }
        let addresses = std::mem::take(&mut prog.addresses);
        for (address, mut of) in addresses {
            of.iter_mut().for_each(|name| self.change(name, Role::Value));
            prog.addresses.insert(self.address(&address), of);
        }
    }

    fn body(&mut self, f: &mut MirFn) {
        f.name = self.text(&f.name, Role::Definition);
        self.ty(&mut f.ret_ty);
        f.locals.values_mut().for_each(|ty| self.ty(ty));
        f.field_types.iter_mut().for_each(|(_, ty)| self.ty(ty));
        f.debug_bindings.iter_mut().filter_map(|b| b.value.as_mut()).for_each(|o| self.operand(o));
        for b in &mut f.blocks {
            for s in &mut b.stmts {
                match s {
                    Stmt::Assign(_, r) => self.rvalue(r),
                    Stmt::Assume(o) => self.operand(o),
                    Stmt::Nop | Stmt::Dead(_) | Stmt::Unknown(_) => {}
                }
            }
            match &mut b.term {
                Term::SwitchInt { discr, .. } => self.operand(discr),
                Term::Call { callee, args, .. } => {
                    if let Callee::Name(name) = callee {
                        self.change(name, Role::Value);
                    }
                    args.iter_mut().for_each(|o| self.operand(o));
                }
                Term::Assert { cond, msg_args, .. } => {
                    self.operand(cond);
                    msg_args.iter_mut().for_each(|o| self.operand(o));
                }
                Term::Goto(_) | Term::Return | Term::Drop { .. } | Term::Unreachable => {}
                Term::Unknown(_) => {}
            }
        }
    }

    fn rvalue(&mut self, r: &mut Rvalue) {
        match r {
            Rvalue::Use(o) | Rvalue::Unary(_, o) => self.operand(o),
            Rvalue::Binary(_, a, b) | Rvalue::CheckedBinary(_, a, b) => {
                self.operand(a);
                self.operand(b);
            }
            Rvalue::Cast(o, ty, _) => {
                self.operand(o);
                self.ty(ty);
            }
            Rvalue::Repeat(o, len) => {
                self.operand(o);
                if let Len::Param(name) = len {
                    self.change(name, Role::Value);
                }
            }
            Rvalue::Array(all) | Rvalue::Tuple(all) => {
                all.iter_mut().for_each(|o| self.operand(o));
            }
            Rvalue::Adt(name, all) => {
                self.change(name, Role::Type);
                all.iter_mut().for_each(|o| self.operand(o));
            }
            Rvalue::Ref(_) | Rvalue::Len(_) | Rvalue::Discriminant(_) | Rvalue::Unknown(_) => {}
        }
    }

    fn operand(&mut self, o: &mut Operand) {
        if let Operand::Const(c) = o {
            self.constant(c);
        }
    }

    fn constant(&mut self, c: &mut Const) {
        match c {
            Const::Other(text) => self.change(text, Role::Value),
            Const::UInt(_, Some(ty)) => self.ty(ty),
            _ => {}
        }
    }

    fn ty(&mut self, ty: &mut Ty) {
        match ty {
            Ty::Tuple(all) => all.iter_mut().for_each(|ty| self.ty(ty)),
            Ty::Array(of, _) | Ty::Slice(of) => self.ty(of),
            Ty::Ref { to, .. } | Ty::Ptr { to, .. } => self.ty(to),
            Ty::Other(text) => self.change(text, Role::Type),
            _ => {}
        }
    }

    fn change(&mut self, text: &mut String, role: Role) {
        let known = match role {
            Role::Type => &self.types,
            _ => &self.values,
        };
        if let Some(new) = known.get(text.as_str()) {
            text.clone_from(new);
            return;
        }
        let new = self.text(text, role);
        let old = std::mem::replace(text, new.clone());
        match role {
            Role::Type => self.types.insert(old, new),
            _ => self.values.insert(old, new),
        };
    }

    /// `alloc1`, which every dump has, as that of this one.
    fn address(&self, name: &str) -> String {
        match self.is_first {
            true => name.to_string(),
            false => format!("{name}#{}", self.root.name),
        }
    }

    /// A type, a constant or the name of a function with the paths in it replaced.
    fn text(&self, text: &str, role: Role) -> String {
        const STATIC: &str = "<static(DefId(";
        let mut out = String::with_capacity(text.len() + 16);
        let mut at = 0;
        while let Some(c) = text[at..].chars().next() {
            let rest = &text[at..];
            let goes_on = text[..at].ends_with("::");
            let end = if let Some(end) = literal_end(text, at) {
                out.push_str(&text[at..end]);
                end
            } else if rest.starts_with(STATIC) {
                let end = rest.find("))>").map_or(rest.len(), |i| i + 3);
                out.push_str(&self.of_a_static(&rest[..end]));
                at + end
            } else if rest.starts_with("<impl at ") {
                // One in the outermost module has nothing in front of it.
                if !goes_on && !self.is_first {
                    out.push_str(&format!("{}::", self.root.name));
                }
                let end = at + closing(rest).unwrap_or(rest.len());
                out.push_str(&text[at..end]);
                end
            } else if is_an_impl(rest) {
                if !goes_on && !self.is_first {
                    out.push_str(&format!("{}::", self.root.name));
                }
                out.push_str("<impl ");
                at + "<impl ".len()
            } else if rest.starts_with("impl ") && !self.is_first && role != Role::Written {
                // Mostly the name of a parameter that has no other.
                let len = impl_type_len(rest);
                out.push_str(&self.text(&rest[..len], Role::Written));
                at + len
            } else if let Some(len) = rest.strip_prefix('{').and_then(|inner| {
                let len = word_len(inner);
                (inner.starts_with("alloc") && inner[len..].starts_with(": ")).then_some(len)
            }) {
                out.push_str(&format!("{{{}", self.address(&rest[1..=len])));
                at + 1 + len
            } else if let Some(len) = (c == '{').then(|| closure_end(rest)).flatten() {
                out.push_str(&rest[..len]);
                at + len
            } else if c == '\'' {
                // The name of a lifetime.
                let len = 1 + word_len(&rest[1..]);
                out.push_str(&rest[..len]);
                at + len
            } else if is_word(c) {
                let mut len = word_len(rest);
                while !goes_on && rest[len..].starts_with("::") {
                    let more = word_len(&rest[len + 2..]);
                    if more == 0 {
                        break;
                    }
                    len += 2 + more;
                }
                match goes_on {
                    true => out.push_str(&rest[..len]),
                    false => {
                        // `fn() -> u8 {b::f}` is the type of `f`.
                        let role = match at == 0 || text[..at].ends_with('{') {
                            _ if role == Role::Written => role,
                            true if at > 0 => Role::Value,
                            true => role,
                            false => Role::Type,
                        };
                        out.push_str(&self.path(&rest[..len], &rest[len..], role));
                    }
                }
                at + len
            } else {
                out.push(c);
                at + c.len_utf8()
            };
            at = end;
        }
        out
    }

    /// `<static(DefId(0:6 ~ name[e670]::PATH))>`, a static of the crate `name`, which is this one
    /// where the number in front is 0.
    fn of_a_static(&self, text: &str) -> String {
        let parts = || {
            let (head, path) = text.split_once("]::")?;
            let (number, name) = head.split_once(" ~ ")?;
            let of = name.split('[').next()?;
            let index = number.rsplit_once(':')?.1;
            Some((number.contains("DefId(0:"), index, name, of, path.strip_suffix("))>")?))
        };
        let Some((is_own, index, name, of, path)) = parts() else { return text.to_string() };
        let path = match (is_own, self.krate.root_named(of)) {
            (true, _) if self.is_first => return text.to_string(),
            (true, _) => path_within(of, path, self.root.impls),
            (false, Some(_)) => path_within(of, path, 0),
            (false, None) => return text.to_string(),
        };
        format!("<static(DefId(0:{index} ~ {name}]::{path}))>")
    }

    /// One path, as far as it is made of names alone, with what comes `after` it.
    fn path(&self, path: &str, after: &str, role: Role) -> String {
        let mut names: Vec<&str> =
            path.split("::").map(|n| n.strip_prefix("r#").unwrap_or(n)).collect();
        let first = names[0];
        let is_alone = names.len() == 1 && !after.starts_with("::");
        // `S { x: 1 }`, and `dyn Iterator<Item = u8>`
        let is_a_field = is_alone && (after.starts_with(": ") || after.starts_with(" = "));
        let is_a_number = first.starts_with(|c: char| c.is_ascii_digit())
            || first.strip_prefix('_').is_some_and(|n| n.chars().all(|c| c.is_ascii_digit()));
        let is_a_type = !matches!(Ty::parse(first), Ty::Other(_));
        if is_a_field || is_a_number || is_a_type || WORDS.contains(&first) {
            return path.to_string();
        }
        let nobody = |path: &str| format!("{NOBODY}::{path}");
        // `f::<u8>`, and what belongs to a body is in the dump that the body is in.
        let is_given =
            names.len() == 1 && after.starts_with("::<") && !after.starts_with("::<impl ");
        let is_promoted = names.last() == Some(&"promoted") && after.starts_with('[');
        let is_own = role == Role::Definition;
        let is_either = !(is_own || is_alone || is_given || is_promoted);
        let goes_on = usize::from(after.starts_with("::"));
        let is_of_two =
            || (1..names.len() + goes_on).any(|n| self.of_two.contains(&names[..n].join("::")));
        if is_either && !self.of_two.is_empty() && is_of_two() {
            return match self.is_first {
                true => nobody(path),
                false => nobody(&format!("{}::{path}", self.root.name)),
            };
        }
        if matches!(first, "std" | "core" | "alloc") && !(is_own && self.of_two.contains(first)) {
            return path.to_string();
        }
        // What is in another crate has the name of that in front of it, or what this one calls it.
        let called = self.root.externs.get(first).filter(|of| *of != first);
        let called = called.filter(|_| is_either && role != Role::Written);
        let in_it = called.map(|of| {
            names[0] = of.as_str();
            names.join("::")
        });
        let (first, path) = (names[0], in_it.as_deref().unwrap_or(path));
        // A crate never has its own name in front of what is in it.
        let root = self.krate.root_named(first).filter(|r| self.is_first || *r != self.root.scope);
        if let (Some(root), false) = (root, is_alone) {
            let behind_an_impl = after.strip_prefix("::").is_some_and(is_an_impl);
            // `b::S::new` starts with a type.
            let space = match role {
                Role::Type | Role::Written => Space::Types,
                Role::Value | Role::Definition => Space::Values,
            };
            return match self.krate.declared_at(root, &names[1..], behind_an_impl, space) {
                Some((path, n)) => {
                    let left = names[1 + n..].iter().map(|name| format!("::{name}"));
                    left.fold(path, |path, name| path + &name)
                }
                None => nobody(path),
            };
        }
        if self.is_first {
            return path.to_string();
        }
        let is_here = self.krate.has_at_its_root(self.root.scope, first);
        if first.starts_with(IMPL) || is_here && role != Role::Written {
            return path_within(&self.root.name, path, self.root.impls);
        }
        // Nothing else has a path here that the first crate could have for something of its own.
        let is_free = !self.krate.may_have_at_its_root(0, first);
        let is_known = match is_alone {
            true => self.params.contains(first) || first.starts_with("__"),
            false => self.root.externs.values().any(|name| name == first),
        };
        match is_free && is_known {
            true => path.to_string(),
            false => nobody(&format!("{}::{path}", self.root.name)),
        }
    }
}
