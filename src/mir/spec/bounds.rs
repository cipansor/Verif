//! What is asked of a type parameter, and who can write an `impl` of a trait.

use crate::mir::parse::Ty;
use crate::mir::spec::krate::*;
use crate::mir::spec::names::{Res, Space};
use std::collections::BTreeSet;

/// A trait with its arguments, as it is asked of a type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Bound {
    pub(crate) id: TraitId,
    pub(crate) args: Vec<Ty>,
}

/// What is asked of a type parameter.
#[derive(Clone, Debug, Default)]
pub(crate) struct Asked {
    /// The traits that are written for it.
    pub(crate) written: Vec<Bound>,
    /// Whether something else is, or something of a trait.
    pub(crate) more: bool,
    /// Whether there is a trait that is not in `written`.
    pub(crate) unnamed: bool,
    /// Whether its types may be without a size.
    pub(crate) maybe_unsized: bool,
}

/// How many traits one may lead to.
const MAX_TRAITS: usize = 64;

impl Crate {
    /// Resolve the bounds that are written in `scope`, where `params` are the parameters in
    /// effect besides the scope's own.
    pub(crate) fn asked(&self, of: &[TraitRef], scope: ScopeId, params: &[Generic]) -> Asked {
        let mut out = Asked::default();
        for b in of {
            match b.path.as_str() {
                TraitRef::UNSIZED => out.maybe_unsized = true,
                TraitRef::OTHER => (out.more, out.unnamed) = (true, true),
                TraitRef::OF_IT => out.more = true,
                path => {
                    let id = match self.resolve(scope, path, Space::Types) {
                        Res::Item(Item::Trait(i)) => TraitId::Local(i),
                        Res::External(p) => TraitId::External(p),
                        _ => TraitId::Unknown,
                    };
                    let args = b.args.iter().map(|a| self.ty(a, scope, params)).collect();
                    out.more |= id == TraitId::Unknown;
                    out.written.push(Bound { id, args });
                }
            }
        }
        out
    }

    /// A trait, and every one that a type has with it.
    pub(crate) fn with_supers(&self, of: &Bound, me: &Ty) -> Vec<Bound> {
        let mut out = vec![of.clone()];
        let mut at = 0;
        while at < out.len() && out.len() < MAX_TRAITS {
            let b = out[at].clone();
            at += 1;
            let TraitId::Local(t) = b.id else { continue };
            let def = &self.traits[t];
            let known = |n: &str| match n {
                "Self" => Some(me.clone()),
                n => def.params.iter().position(|p| p.name == n).map(|i| match b.args.get(i) {
                    Some(a) if b.args.len() == def.params.len() => a.clone(),
                    // One with a default, which nothing prints.
                    _ => Ty::Other(format!("?{n}")),
                }),
            };
            for mut s in self.asked(&def.supers, def.scope, &[]).written {
                s.args.iter_mut().for_each(|a| *a = a.substitute(&known));
                if !out.contains(&s) {
                    out.push(s);
                }
            }
        }
        out
    }

    /// Whether what has these traits can have one that nobody read.
    pub(crate) fn is_vague(&self, of: &[Bound]) -> bool {
        let me = Ty::Other("Self".into());
        of.iter().flat_map(|b| self.with_supers(b, &me)).any(|b| match b.id {
            TraitId::Local(t) => {
                let def = &self.traits[t];
                self.asked(&def.supers, def.scope, &[]).unnamed
            }
            TraitId::External(_) => false,
            TraitId::Unknown => true,
        })
    }

    /// Whether there can be a `dyn Tr` of this trait: `false` only where there is certainly
    /// none.
    pub(crate) fn may_be_dyn(&self, t: usize) -> bool {
        let has_size = |of: &[TraitRef], scope: ScopeId| {
            self.asked(of, scope, &[]).written.iter().any(|b| b.implies_size())
        };
        if has_size(&self.traits[t].supers, self.traits[t].scope) {
            return false;
        }
        if !self.consts_in(Owner::Trait(t)).is_empty() {
            return false;
        }
        !self.fns_in(Owner::Trait(t)).iter().map(|&i| &self.fns[i]).any(|f| {
            let first = f.params.as_ref().and_then(|p| p.first());
            let on_a_value =
                f.params.is_none() || first.is_some_and(|p| p.name.as_deref() == Some("self"));
            f.sure() && (!f.generics.is_empty() || !on_a_value) && !has_size(&f.of_self, f.scope)
        })
    }

    /// The traits that code outside of the crate may be able to name. An `impl` of any other
    /// is in the crate.
    pub(crate) fn traits_named_outside(&self) -> BTreeSet<usize> {
        let every = || (0..self.traits.len()).collect();
        if self.not_seen.files {
            return every();
        }
        let mut traits = BTreeSet::new();
        // Each of those that are joined can be a crate that others have as well.
        let mut modules = BTreeSet::from([0]);
        modules.extend(self.roots.iter().map(|r| r.scope));
        let words = &self.not_seen.words;
        for named in self.scopes.iter().flat_map(|s| &s.names) {
            // What a macro that was not expanded can import again.
            for n in named.1.iter().filter(|_| words.contains(named.0)) {
                match n.item {
                    Item::Module(m) => drop(modules.insert(m)),
                    Item::Trait(t) => drop(traits.insert(t)),
                    _ => {}
                }
            }
        }
        let mut left: Vec<ScopeId> = modules.iter().copied().collect();
        while let Some(m) = left.pop() {
            let s = &self.scopes[m];
            let declared = s.names.values().flatten().filter(|n| n.sight == Sight::Everyone);
            let mut found: Vec<Item> = declared.map(|n| n.item).collect();
            for u in s.uses.iter().filter(|u| u.sight == Sight::Everyone) {
                match (&u.name, &u.glob) {
                    (Some(_), _) => match self.imported(m, u) {
                        Some(items) => found.extend(items),
                        None => return every(),
                    },
                    (None, Glob::Module(to)) => found.push(Item::Module(*to)),
                    (None, Glob::External(_) | Glob::Variants) => {}
                    (None, Glob::Pending | Glob::Unknown) => return every(),
                }
            }
            for item in found {
                match item {
                    Item::Module(m) if modules.insert(m) => left.push(m),
                    Item::Trait(t) => drop(traits.insert(t)),
                    _ => {}
                }
            }
        }
        traits
    }

    /// The items of the crate that an import by name brings in, or `None` when that is not
    /// known.
    fn imported(&self, scope: ScopeId, u: &Use) -> Option<Vec<Item>> {
        let mut out = Vec::new();
        let mut known = false;
        for space in [Space::Types, Space::Values] {
            match self.import(scope, u, space) {
                Res::Item(i) => out.push(i),
                Res::External(_) => {}
                _ => continue,
            }
            known = true;
        }
        // A macro or an enum's variant is nothing that is asked for here.
        let (name, before) = u.path.split_last()?;
        let of = Use { path: before.to_vec(), ..u.clone() };
        let variant = || matches!(self.import(scope, &of, Space::Types), Res::Item(Item::Enum(_)));
        (known || self.macros.contains(name) || variant()).then_some(out)
    }
}

impl Bound {
    /// Whether what has this trait has a size.
    pub(crate) fn implies_size(&self) -> bool {
        self.of_std().is_some_and(|name| matches!(name, "Sized" | "Copy" | "Clone" | "Default"))
    }

    pub(crate) fn is_copy(&self) -> bool {
        self.of_std() == Some("Copy")
    }

    /// The last word of its path, for a trait of the standard library.
    fn of_std(&self) -> Option<&str> {
        let TraitId::External(path) = &self.id else { return None };
        let std = path.split("::").next().is_some_and(|p| matches!(p, "std" | "core"));
        path.rsplit("::").next().filter(|_| std)
    }
}
