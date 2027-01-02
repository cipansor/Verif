//! Which `impl` a path goes through.

use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::closed::{is_basic, is_blanket, needed_by, through};
use crate::mir::exec::layout::{Layouts, Named};
use crate::mir::link::Bindings;
use crate::mir::parse::Ty;
use crate::mir::parse::path::{std_path, tail, type_head};
use crate::mir::spec::bounds::Bound;
use crate::mir::spec::index::ImplOf;
use crate::mir::spec::krate::{ImplDef, Owner, TraitId, TraitRef};

/// How far one `impl` may lead to another by what it asks for.
const MAX_ASKED: usize = 4;

/// Why it is not known through which `impl` a path goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Open {
    /// Whoever calls the function decides it, or none is known to be it.
    NotKnown,
    /// There is one that it can be, and there may be another.
    OneOfSeveral,
}

/// The `impl`s that a path can go through, with what their parameters are bound to.
struct Found {
    blocks: Vec<(usize, Bindings)>,
    /// Whether they apply whatever the path is of. Otherwise they are those that do if any does.
    apply: bool,
}

impl Layouts<'_> {
    /// The `impl`s a call or an associated type can go to, with what their parameters
    /// are bound to. There is none where that is not certain.
    pub(crate) fn blocks(&self, path: &CalleeName) -> Vec<(usize, Bindings)> {
        self.certain_blocks(path).unwrap_or_default()
    }

    /// The same, and why it is not certain.
    pub(crate) fn certain_blocks(&self, path: &CalleeName) -> Result<Vec<(usize, Bindings)>, Open> {
        self.found(path, 0).map(|found| found.blocks)
    }

    /// Whether a type certainly has a trait, which is given with its arguments.
    pub(crate) fn surely_has(&self, ty: &Ty, of: &Bound) -> bool {
        self.holds(ty, of, 0)
    }

    /// An `impl<T: A> Tr for T` applies only where its bounds hold. Where that is certain it is the
    /// one, for Rust has no two that are for one type. Where it is not, it is the one only if there
    /// is no other that could be, and if there is one at all.
    fn found(&self, path: &CalleeName, depth: usize) -> Result<Found, Open> {
        let krate = self.krate;
        let ty = self.normal(path.self_ty.as_ref().ok_or(Open::NotKnown)?);
        let of = path.trait_path.as_ref().map(|want| self.trait_named(want));
        let some = match &of {
            None => ImplOf::Nothing,
            Some(Named::Local(t)) => ImplOf::Trait(*t),
            Some(Named::External(path)) => ImplOf::Another(tail(path)),
            Some(Named::Unclear) => return Err(Open::NotKnown),
        };
        if of.as_ref().is_some_and(|of| self.may_be_promised(&ty, &path.trait_args, of)) {
            return Err(Open::NotKnown);
        }
        // One of no trait that does not have what is asked for is not asked.
        let has = |i: &usize| {
            let own = Owner::Impl(*i);
            of.is_some()
                || krate.fn_in(own, &path.method).is_some()
                || krate.const_in(own, &path.method).is_some()
        };
        let all = krate.impls_for(some, &ty).into_iter().filter(has);
        let applies = |i| Some((i, self.applies(&krate.impls[i], path, of.as_ref(), &ty)?));
        let fits = all.filter_map(applies).filter(|(i, bound)| !self.asks_too_much(*i, bound));
        let fits: Vec<(usize, Bindings)> = fits.collect();
        let (sure, open): (Vec<_>, Vec<_>) =
            fits.into_iter().partition(|(i, bound)| self.asks_for_nothing_else(*i, bound, depth));
        if !sure.is_empty() {
            return Ok(Found { blocks: sure, apply: true });
        }
        // Another one can name the type, or the trait, by another path. And `ty` can be from the
        // source, which has other names than rustc prints.
        let others = match &of {
            // What the library does for a type is not said here.
            Some(Named::External(_)) if open.is_empty() => {
                return Ok(Found { blocks: open, apply: false });
            }
            Some(of) => self.impls_alike(of),
            None => krate.own_impls_with(&path.method),
        };
        let is_it = |i: &usize| open.iter().any(|(hit, _)| hit == i);
        let may_be = |i: &usize| {
            let bound = self.may_apply(&krate.impls[*i], path, of.as_ref(), &ty);
            bound.is_some_and(|bound| !self.asks_too_much(*i, &bound))
        };
        let is_seen = self.code.is_none_or(|env| env.sees_every_impl(of.as_ref(), &path.method));
        let is_alone = open.len() < 2 && !others.iter().any(|i| !is_it(i) && may_be(i));
        match is_alone && (is_seen || of.is_none() && open.is_empty()) {
            true => Ok(Found { blocks: open, apply: false }),
            false if open.is_empty() => Err(Open::NotKnown),
            false => Err(Open::OneOfSeveral),
        }
    }

    /// Every `impl` that can be of a trait.
    fn impls_alike(&self, of: &Named<'_>) -> Vec<usize> {
        let krate = self.krate;
        let (name, mut all) = match of {
            Named::Local(t) => (tail(&krate.traits[*t].path), krate.impls_numbered(*t)),
            Named::External(path) => {
                let name = tail(type_head(path));
                (name, krate.impls_of_another(name))
            }
            Named::Unclear => ("", Vec::new()),
        };
        let is_alike = |i: &&usize| {
            let of = krate.impls[**i].of.as_ref().filter(|_| !krate.impls[**i].derived);
            of.is_some_and(|of| tail(&of.path) == name || krate.renames(name))
        };
        all.extend(krate.impls_of_unknown().iter().filter(is_alike));
        if krate.is_joined() || matches!(of, Named::External(_)) {
            all.extend(krate.impls_of_others());
        }
        all
    }

    /// Whether something that an `impl` asks for certainly does not hold, with its parameters bound
    /// so.
    fn asks_too_much(&self, i: usize, bound: &Bindings) -> bool {
        let b = &self.krate.impls[i];
        let known = |n: &str| bound.get(n).cloned();
        b.params.iter().filter(|p| !p.bounds.is_empty()).any(|p| {
            let Some(ty) = bound.get(&p.name) else { return false };
            self.krate.asked(&p.bounds, b.scope, &b.params).written.iter().any(|of| {
                let args = of.args.iter().map(|a| a.substitute(&known)).collect();
                self.certainly_lacks(ty, &Bound { id: of.id.clone(), args })
            })
        })
    }

    /// Whether a type certainly does not have a trait.
    ///
    /// An `impl` of a trait for a type is in the crate of one of the two. So there is none that
    /// nobody read where the type is one of the crate's, and where it is the library's and the
    /// trait is the crate's.
    pub(super) fn certainly_lacks(&self, ty: &Ty, of: &Bound) -> bool {
        let ty = self.normal(ty);
        let is_own = |ty: &Ty| matches!(ty, Ty::Other(n) if self.is_declared(type_head(n)));
        // `impl Tr<S> for u8` can be where the `S` is.
        if of.args.iter().any(|ty| !is_own(ty) && !self.is_of_the_language(ty)) {
            return false;
        }
        let is_own = is_own(&ty);
        let (path, needed) = match &of.id {
            TraitId::Local(t) if is_own || self.is_of_the_language(&ty) => {
                (self.krate.traits[*t].path.clone(), "")
            }
            TraitId::External(path) if is_own && std_path(path).is_some() => {
                let Some(needed) = needed_by(path) else { return false };
                (path.clone(), needed)
            }
            _ => return false,
        };
        let path = CalleeName { method: needed.into(), ..through(&ty, path, of.args.clone()) };
        let Some(want) = path.trait_path.as_ref().map(|want| self.trait_named(want)) else {
            return false;
        };
        let may_be =
            |i: &usize| self.may_apply(&self.krate.impls[*i], &path, Some(&want), &ty).is_some();
        !matches!(want, Named::Unclear)
            && !self.may_be_promised(&ty, &path.trait_args, &want)
            && !self.impls_alike(&want).iter().any(may_be)
            && self.code.is_some_and(|env| env.sees_every_impl(Some(&want), needed))
    }

    /// Whether a type is one that the language has, and has no other in it.
    fn is_of_the_language(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Other(_) => false,
            Ty::Ref { to, .. } | Ty::Ptr { to, .. } => self.is_of_the_language(to),
            Ty::Slice(of) | Ty::Array(of, _) => self.is_of_the_language(of),
            Ty::Tuple(all) => all.iter().all(|ty| self.is_of_the_language(ty)),
            _ => true,
        }
    }

    /// Whether all that an `impl` asks for certainly holds, with its parameters bound so.
    fn asks_for_nothing_else(&self, i: usize, bound: &Bindings, depth: usize) -> bool {
        let b = &self.krate.impls[i];
        let known = |n: &str| bound.get(n).cloned();
        let hold = |ty: &Ty, all: &[TraitRef], is_param: bool| {
            let asked = self.krate.asked(all, b.scope, &b.params);
            let holds = |of: &Bound| {
                let args = of.args.iter().map(|a| a.substitute(&known)).collect();
                self.holds(ty, &Bound { id: of.id.clone(), args }, depth + 1)
            };
            !asked.more
                && !asked.unnamed
                && (!is_param || asked.maybe_unsized || self.is_sized(ty))
                && asked.written.iter().all(holds)
        };
        b.sure()
            && b.params.iter().filter(|p| p.constant.is_none()).all(|p| {
                // `#[derive(Tr)]` asks for it of every parameter.
                let same = b.of.as_ref().filter(|_| b.derived);
                let same = same.map(|of| Bound { id: of.id.clone(), args: Vec::new() });
                bound.get(&p.name).is_some_and(|ty| {
                    hold(ty, &p.bounds, true)
                        && same.is_none_or(|same| self.holds(ty, &same, depth + 1))
                })
            })
            && b.wheres.iter().all(|w| {
                let ty = self.krate.ty(&w.ty, b.scope, &b.params).substitute(&known);
                hold(&ty, &w.bounds, false)
            })
    }

    fn holds(&self, ty: &Ty, of: &Bound, depth: usize) -> bool {
        let path = match &of.id {
            TraitId::Local(t) => self.krate.traits[*t].path.clone(),
            TraitId::External(path) => path.clone(),
            TraitId::Unknown => return false,
        };
        if matches!(of.id, TraitId::External(_)) && is_basic(ty, &path) {
            return true;
        }
        let path = through(ty, path, of.args.clone());
        // Whoever has a `dyn Tr` was given it with a `Tr`.
        depth <= MAX_ASKED
            && !self.is_promised(&path)
            && self.found(&path, depth).is_ok_and(|f| f.apply && f.blocks.len() == 1)
    }

    /// What the parameters of an `impl` can be when it is the one that a path goes through. `None`
    /// where it certainly is not.
    fn may_apply(
        &self,
        block: &ImplDef,
        path: &CalleeName,
        of: Option<&Named<'_>>,
        ty: &Ty,
    ) -> Option<Bindings> {
        let mut bound = Bindings::new();
        let can_be = match (of, &block.of) {
            (None, None) => true,
            (Some(want), Some(have)) => match self.is_trait(want, &have.id) {
                Some(false) => false,
                None => true,
                Some(true) => {
                    self.may_unify_all(&have.args, &block.params, &path.trait_args, &mut bound)
                }
            },
            _ => false,
        };
        (can_be && self.may_unify(&block.ty, &block.params, ty, &mut bound)).then_some(bound)
    }

    /// Whether a type can have a trait of the crate, by all that was read.
    pub(crate) fn may_have_trait(&self, ty: &Ty, t: usize) -> bool {
        let ty = self.normal(ty);
        let all = self.krate.impls_numbered(t).into_iter().map(|i| &self.krate.impls[i]);
        let mut all = all.filter(|b| !is_blanket(b));
        all.any(|b| self.may_unify(&b.ty, &b.params, &ty, &mut Bindings::new()))
    }
}
