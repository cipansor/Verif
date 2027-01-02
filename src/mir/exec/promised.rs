//! Which `impl` a type that is not known has a trait by.
//!
//! In `fn f<T: Tr>(x: &T)` it is one that whoever calls `f` picks, and in a `&dyn Tr` one that
//! whoever made it did. An `impl<U: Copy> Tr for U` in the crate can be for such a type and
//! need not be: the type can as well be one with an `impl` of its own, here or in a crate that
//! nobody has written yet. Only where the compiler had nothing else to go by than the `impl`s
//! that there are has it settled on one of them, and it is the same one for every caller.

use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::closed::{Param, Subject, is_blanket};
use crate::mir::exec::layout::{Layouts, Named};
use crate::mir::link::Linked;
use crate::mir::parse::path::{std_path, tail, type_args, type_head};
use crate::mir::parse::{Ty, split_top_level};
use crate::mir::spec::bounds::Bound;
use crate::mir::spec::krate::{Owner, TraitId, Where};
use std::collections::BTreeSet;

/// What the caller of a function has to see to for the types that it picks.
#[derive(Debug, Default)]
pub(crate) struct Promised {
    /// The type parameters that stand for a type that is not known.
    params: BTreeSet<String>,
    /// That a type has a trait.
    all: Vec<(Ty, TraitId)>,
    /// Whether there is something besides, of whatever type.
    more: bool,
}

/// The path in one of the bounds of a `dyn A + B`.
fn named_in(bound: &str) -> &str {
    let b = bound.trim();
    // `for<'a> Tr<'a>`
    let b = match b.strip_prefix("for<") {
        Some(rest) => rest.split_once("> ").map_or("", |(_, rest)| rest),
        None => b,
    };
    type_head(b.split('(').next().unwrap_or(b))
}

impl Linked<'_> {
    /// What the function under check may take for granted of its type parameters.
    pub(crate) fn promised(&self, of: &Subject<'_>) -> Promised {
        let krate = &self.specs.krate;
        let mut out = Promised { params: of.params.clone(), ..Promised::default() };
        let mut with = |p: &Param| {
            let me = Ty::Other(p.name.clone());
            for b in p.bounds.iter().flat_map(|b| krate.with_supers(b, &me)) {
                if !matches!(b.id, TraitId::Local(t) if !p.maybe_dyn && self.is_the_only_one(t)) {
                    out.all.push((me.clone(), b.id));
                }
            }
            if p.unnamed || krate.is_vague(&p.bounds) {
                out.all.push((me, TraitId::Unknown));
            }
        };
        of.asked.iter().for_each(&mut with);
        let Some(f) = of.source else {
            // What a macro or a `#[derive]` makes has its bounds nowhere.
            return Promised { more: !of.params.is_empty(), ..out };
        };
        self.asked_of(f).iter().for_each(&mut with);
        let mut wheres: Vec<(&Where, _)> = f.wheres.iter().map(|w| (w, f.scope)).collect();
        match f.owner {
            Owner::Impl(i) => {
                let b = &krate.impls[i];
                wheres.extend(b.wheres.iter().map(|w| (w, b.scope)));
            }
            Owner::Trait(t) => {
                let def = &krate.traits[t];
                wheres.extend(def.wheres.iter().map(|w| (w, def.scope)));
            }
            Owner::Free => {}
        }
        for (w, scope) in wheres {
            let ty = krate.ty(&w.ty, scope, &f.generics);
            let asked = krate.asked(&w.bounds, scope, &f.generics);
            for b in asked.written.iter().flat_map(|b| krate.with_supers(b, &ty)) {
                out.all.push((ty.clone(), b.id));
            }
            if asked.unnamed || krate.is_vague(&asked.written) {
                out.all.push((ty, TraitId::Unknown));
            }
        }
        out.more |= of.vague;
        out
    }

    /// Whether a trait has one `impl` that is for every type which has the trait.
    fn is_the_only_one(&self, t: usize) -> bool {
        let mut all = self.specs.krate.impls_of(t);
        all.next().is_some_and(is_blanket) && all.next().is_none() && self.is_closed(t)
    }
}

impl Layouts<'_> {
    /// Whether it can be for whoever calls the function to say by which `impl` the type in a
    /// path has the trait in it.
    pub(crate) fn is_promised(&self, path: &CalleeName) -> bool {
        let (Some(ty), Some(want)) = (&path.self_ty, &path.trait_path) else { return false };
        self.may_be_promised(&self.normal(ty), &path.trait_args, &self.trait_named(want))
    }

    pub(super) fn may_be_promised(&self, ty: &Ty, args: &[Ty], want: &Named<'_>) -> bool {
        if let Ty::Other(name) = ty {
            for kind in ["dyn ", "impl "] {
                if let Some(bounds) = name.strip_prefix(kind) {
                    return self.is_among(bounds, want);
                }
            }
        }
        let Promised { params, all, more } = &self.promised;
        let is_open = |ty: &Ty| {
            let text = ty.label();
            let mut words = text.split(|c: char| !c.is_alphanumeric() && c != '_');
            words.any(|w| params.contains(w))
        };
        if !is_open(ty) && !args.iter().any(is_open) {
            return false;
        }
        // What is asked of an associated type can be in its trait or in any bound.
        if *more || matches!(ty, Ty::Other(n) if n.starts_with('<')) {
            return true;
        }
        let is_param = |ty: &Ty| matches!(ty, Ty::Other(n) if params.contains(n));
        all.iter().any(|(of, id)| {
            let is_it = match is_param(of) {
                true => of == ty,
                false => self.may_be(of, ty),
            };
            is_it && self.is_trait(want, id) != Some(false)
        })
    }

    /// Whether a path is one of a method that a `dyn Tr` has because the type behind it has
    /// the trait: it is of that trait, or of one that this asks for.
    pub(crate) fn is_of_what_is_behind(&self, path: &CalleeName) -> bool {
        let (Some(Ty::Other(name)), Some(want)) = (&path.self_ty, &path.trait_path) else {
            return false;
        };
        let Some(bounds) = name.strip_prefix("dyn ") else { return false };
        let want = self.trait_named(want);
        split_top_level(bounds, '+').iter().any(|b| match self.trait_named(named_in(b)) {
            Named::Local(t) => {
                let itself = Bound { id: TraitId::Local(t), args: type_args(b) };
                let all = self.krate.with_supers(&itself, &Ty::Other("Self".into()));
                all.iter()
                    .any(|b| self.is_trait(&want, &b.id) == Some(true) && b.args == path.trait_args)
            }
            Named::External(name) => {
                // One that is alone with its name is printed without a path in the type, and has
                // one here.
                let is_short = |have: &str| match &want {
                    Named::External(want) if !have.contains("::") => tail(want) == have,
                    _ => false,
                };
                let is = |name: &str| {
                    let id = TraitId::External(name.into());
                    self.is_trait(&want, &id) == Some(true) || is_short(name)
                };
                let errors = ["std::fmt::Debug", "std::fmt::Display"];
                is(name) || std_path(name) == Some("error::Error") && errors.into_iter().any(is)
            }
            Named::Unclear => false,
        })
    }

    /// Whether a trait can be one of those in the text of a `dyn A + B`, or one that they ask
    /// for.
    fn is_among(&self, bounds: &str, want: &Named<'_>) -> bool {
        split_top_level(bounds, '+').iter().any(|b| {
            let name = named_in(b);
            if name.starts_with(['\'', '?']) {
                return false;
            }
            match self.trait_named(name) {
                Named::Local(t) => {
                    let me = Ty::Other("Self".into());
                    let itself = Bound { id: TraitId::Local(t), args: Vec::new() };
                    self.krate.is_vague(std::slice::from_ref(&itself))
                        || self
                            .krate
                            .with_supers(&itself, &me)
                            .iter()
                            .any(|b| self.is_trait(want, &b.id) != Some(false))
                }
                // No trait of another crate asks for one of this.
                Named::External(_) => !matches!(want, Named::Local(_)),
                Named::Unclear => true,
            }
        })
    }
}
