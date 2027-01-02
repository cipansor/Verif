//! The crate's source, read and resolved.

use crate::mir::parse::path::{is_path_suffix, std_path, tail};
use crate::mir::parse::{Int, Ty};
use crate::mir::spec::cfg::{CfgSet, Presence};
use crate::mir::spec::contract::FnContract;
use crate::mir::spec::krate::*;
use crate::mir::spec::names::{Res, Space};
use crate::mir::spec::read::{names, read_crate};
use crate::mir::verify::Site;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// What the reader has to know about a build besides its source.
#[derive(Clone, Debug, Default)]
pub struct Build {
    /// The options that decide which `#[cfg]` items it has.
    pub cfg: CfgSet,
    /// True before the 2018 edition.
    pub edition_2015: bool,
}

/// A crate's contracts, and the declarations they and the dump refer to.
#[derive(Clone, Debug, Default)]
pub struct Specs {
    pub(crate) krate: Crate,
    /// Where these are several crates, each of them alone, in the same order.
    pub(crate) parts: Arc<Vec<Specs>>,
    /// The crates of which there is a dump and that are not part of this, each with the reason.
    pub(crate) apart: Vec<String>,
    /// The methods that owe something by a trait of one of those, each with the crate.
    pub(crate) owed_apart: BTreeMap<String, String>,
}

/// Read the contracts in one file's text. A `mod name;` in it is not followed.
pub fn extract(text: &str) -> Specs {
    Specs::read(None, text, &Build::default())
}

/// Read a crate from its root file and that file's text.
pub fn extract_crate(root: &Path, text: &str) -> Specs {
    Specs::read(Some(root), text, &Build::default())
}

impl Specs {
    /// Read a crate as one build of it sees it.
    pub fn read(root: Option<&Path>, text: &str, build: &Build) -> Specs {
        Specs::of(read_crate(root, text, build))
    }

    fn of(mut krate: Crate) -> Specs {
        krate.settle();
        Specs { krate, ..Specs::default() }
    }

    /// Make one program of a crate and of those that it is built with, as far as each can be
    /// taken together with the ones before it. A path in one of them still means what it does
    /// there, and what is in one that is left out is not known.
    pub(crate) fn of_all(first: Crate, others: Vec<Crate>) -> Specs {
        let (mut apart, mut owed_apart) = (Vec::new(), BTreeMap::new());
        let of_two = first.roots.first().map(|root| first.of_two(root)).unwrap_or_default();
        let others_named: Vec<String> = others.iter().map(|k| k.roots[0].name.clone()).collect();
        let mut kept = vec![first];
        for k in others {
            let mut before = kept.iter().enumerate();
            match before.find_map(|(i, a)| a.is_at_odds_with(&k, i == 0)) {
                Some(why) => {
                    apart.push(format!("`{}`: {why}", k.roots[0].name));
                    owed_apart.extend(k.promises());
                }
                None => kept.push(k),
            }
        }
        for name in of_two.iter().filter(|n| !others_named.contains(*n)) {
            apart.push(format!("`{name}`: a path of it reads like one of this crate"));
        }
        if kept.len() == 1 {
            return Specs { apart, owed_apart, ..Specs::of(kept.remove(0)) };
        }
        let alone: Vec<Specs> = kept.iter().cloned().map(Specs::of).collect();
        let mut parts = Vec::new();
        let mut all: Option<Crate> = None;
        for (k, alone) in kept.into_iter().zip(alone) {
            match &mut all {
                None => all = Some(k),
                Some(all) => match alone.unreadable() {
                    Some(why) => {
                        apart.push(format!("`{}`: {why}", k.roots[0].name));
                        owed_apart.extend(k.promises());
                        continue;
                    }
                    None => all.take_in(k),
                },
            }
            parts.push(alone);
        }
        Specs { parts: Arc::new(parts), apart, owed_apart, ..Specs::of(all.unwrap_or_default()) }
    }

    /// The contract of the function at a path, or of the only one whose path ends so.
    pub fn get(&self, path: &str) -> Option<&FnContract> {
        let mut all = self.contracts();
        if let Some((_, c)) = all.find(|(p, _)| *p == path) {
            return Some(c);
        }
        let mut ends = self.contracts().filter(|(p, _)| is_path_suffix(p, path));
        let first = ends.next()?;
        ends.next().is_none().then_some(first.1)
    }

    /// Every contract, with the path of its function.
    pub fn contracts(&self) -> impl Iterator<Item = (&str, &FnContract)> {
        let fns = self.krate.fns.iter();
        fns.filter_map(|f| Some((f.path.as_str(), f.contract.as_ref()?)))
    }

    /// The text of every file that was read, for a key that must change with it.
    pub fn text(&self) -> &str {
        &self.krate.text
    }

    /// The files the crate is in, with its root first.
    pub fn files(&self) -> impl Iterator<Item = &Path> {
        self.krate.files.iter().flatten().map(PathBuf::as_path)
    }

    /// A place, as a report names it: the file, when there is more than one, and the line.
    pub(crate) fn locate(&self, at: Place) -> Site {
        let file = self.krate.files.get(at.file).cloned().flatten();
        Site { file, line: at.pos.line, col: at.pos.col }
    }

    /// Why nothing can be said of this crate: a type of its own that a dump prints like a
    /// primitive one, or a crate that it is built with and that has the name of something else.
    pub(crate) fn unreadable(&self) -> Option<String> {
        let of_a_type = self.krate.like_a_primitive().map(|n| {
            format!("the crate declares a type named `{n}`, which prints like the primitive one")
        });
        of_a_type.or_else(|| {
            let n = self.krate.built_with_a_double()?;
            Some(format!(
                "the crate is built with one named `{n}`, whose items print like those of the \
                 standard library or of a primitive type"
            ))
        })
    }
}

// The traits `#[derive]` knows by itself.
pub(crate) const DERIVED: [(&str, &str); 9] = [
    ("Clone", "clone"),
    ("Copy", "marker"),
    ("Debug", "fmt"),
    ("Default", "default"),
    ("Eq", "cmp"),
    ("Hash", "hash"),
    ("Ord", "cmp"),
    ("PartialEq", "cmp"),
    ("PartialOrd", "cmp"),
];

impl Crate {
    /// Resolve every type in the crate to the path of what it names, and compute the
    /// discriminants.
    fn settle(&mut self) {
        self.follow_globs();
        self.settle_defaults();
        let itself = |path: &str, params: &[Generic]| {
            let args = names(params).join(", ");
            Ty::Other(if args.is_empty() { path.to_string() } else { format!("{path}<{args}>") })
        };
        // `Self` in a type's own declaration is that type.
        let field = |ty: &Ty, scope: ScopeId, path: &str, params: &[Generic]| {
            let mut known = params.to_vec();
            known.push(Generic {
                name: "Self".into(),
                constant: None,
                bounds: Vec::new(),
                default: None,
            });
            let own = |n: &str| (n == "Self").then(|| itself(path, params));
            self.ty(ty, scope, &known).substitute(&own)
        };
        let fields = |f: &Fields, scope: ScopeId, path: &str, params: &[Generic]| Fields {
            tuple: f.tuple,
            list: f.list.iter().map(|(n, t)| (n.clone(), field(t, scope, path, params))).collect(),
        };
        let mut structs = self.structs.clone();
        for s in &mut structs {
            let known = s.fields.as_ref().filter(|_| !self.is_remade(&s.over));
            s.fields = known.map(|f| fields(f, s.scope, &s.path, &s.params));
        }
        let mut enums = self.enums.clone();
        for e in &mut enums {
            if self.is_remade(&e.over) {
                e.variants = None;
            }
            let Some(variants) = &mut e.variants else { continue };
            let mut next = Some(0i128);
            for v in variants.iter_mut() {
                v.fields = fields(&v.fields, e.scope, &e.path, &e.params);
                if let Some(text) = &v.explicit {
                    next = self.evaluate(text, e.scope, &e.params);
                }
                v.discriminant = next;
                next = next.map(|d| d + 1);
            }
        }
        let mut impls = self.impls.clone();
        for i in &mut impls {
            i.ty = self.ty(&i.ty, i.scope, &i.params);
            for it in i.types.values_mut() {
                let params: Vec<Generic> = i.params.iter().chain(&it.params).cloned().collect();
                it.ty = self.ty(&it.ty, i.scope, &params);
            }
            let derived = !matches!(self.scopes[i.scope].owner, Owner::Impl(_));
            if let Some(of) = &mut i.of {
                let own = |n: &str| (n == "Self").then(|| i.ty.clone());
                let args = of.args.iter().map(|a| self.ty(a, i.scope, &i.params).substitute(&own));
                of.args = args.collect();
                of.id = match derived {
                    true => self.trait_derived(&of.path, i.scope),
                    false => self.trait_named(&of.path, i.scope),
                };
                // `impl Add<S> for S` is `impl Add for S`, and that is what rustc prints.
                if of.args == [i.ty.clone()] && self.is_of_itself(&of.id) {
                    of.args.clear();
                }
            }
        }
        let mut fns = self.fns.clone();
        for f in &mut fns {
            for p in f.params.iter_mut().flatten() {
                p.ty = self.ty(&p.ty, f.scope, &f.generics);
            }
            f.ret = self.ty(&f.ret, f.scope, &f.generics);
        }
        let consts = self.consts.iter().map(|c| {
            let params: Vec<Generic> = self.generics(c.scope).into_iter().cloned().collect();
            self.ty(&c.ty, c.scope, &params)
        });
        let consts: Vec<Ty> = consts.collect();
        for (c, ty) in self.consts.iter_mut().zip(consts) {
            c.ty = ty;
        }
        self.structs = structs;
        self.enums = enums;
        self.impls = impls;
        self.fns = fns;
        self.settled = true;
        self.index();
    }

    /// Resolve what the parameters of the types stand for where they are left out.
    fn settle_defaults(&mut self) {
        let settled = |params: &[Generic], scope: ScopeId| {
            let mut out = params.to_vec();
            for p in &mut out {
                let Some(default) = &p.default else { continue };
                p.default = match (&p.constant, default) {
                    (Some(_), Ty::Other(text)) => {
                        self.evaluate(text, scope, params).map(|n| Ty::Other(n.to_string()))
                    }
                    _ => Some(self.ty(default, scope, params)),
                };
            }
            out
        };
        let structs: Vec<_> = self.structs.iter().map(|s| settled(&s.params, s.scope)).collect();
        let enums: Vec<_> = self.enums.iter().map(|e| settled(&e.params, e.scope)).collect();
        for (s, params) in self.structs.iter_mut().zip(structs) {
            s.params = params;
        }
        for (e, params) in self.enums.iter_mut().zip(enums) {
            e.params = params;
        }
    }

    /// Whether a trait with one parameter is of the type itself where nothing is said of it.
    fn is_of_itself(&self, of: &TraitId) -> bool {
        match of {
            TraitId::Local(t) => {
                let default = self.traits[*t].params.first().and_then(|p| p.default.as_ref());
                default.is_some_and(|ty| *ty == Ty::Other("Self".into()))
            }
            // All of these that have a parameter which can be left out.
            TraitId::External(path) => std_path(path).is_some_and(|p| {
                p.starts_with("ops::") || p == "cmp::PartialEq" || p == "cmp::PartialOrd"
            }),
            TraitId::Unknown => false,
        }
    }

    /// The trait a path names in an `impl` header.
    fn trait_named(&self, path: &str, scope: ScopeId) -> TraitId {
        match self.resolve(scope, path, Space::Types) {
            Res::Item(Item::Trait(i)) => TraitId::Local(i),
            Res::External(p) => TraitId::External(p),
            _ => TraitId::Unknown,
        }
    }

    /// The trait a path names in a `#[derive]`.
    ///
    /// What the library's macros make of a type is known without a look at it. A macro of another
    /// crate can have the same name and make anything, so a name that could be of one is of
    /// nothing that is known.
    fn trait_derived(&self, path: &str, scope: ScopeId) -> TraitId {
        let found = self.resolve(scope, path, Space::Types);
        let Some((name, module)) = DERIVED.iter().find(|(n, _)| *n == tail(path)) else {
            return match found {
                Res::External(p) => TraitId::External(p),
                _ => TraitId::Unknown,
            };
        };
        let is_it = |p: &str| {
            std_path(p).and_then(|p| p.strip_suffix(name)?.strip_suffix("::")).is_some_and(
                |within| {
                    within == *module || within == "prelude" || within.starts_with("prelude::")
                },
            )
        };
        let is_certain = match path == *name {
            false => matches!(&found, Res::External(p) if is_it(p)),
            // An import goes before what `#[macro_use]` brings in, and that before the prelude. A
            // macro is another item than a trait or a type, so the module can have one of these by
            // the same name.
            true => {
                let here = self.scopes[scope].module;
                let around = std::iter::successors(Some(scope), |&s| self.scopes[s].parent);
                let mut imports = around
                    .take_while(|&s| self.scopes[s].module == here)
                    .flat_map(|s| self.scopes[s].uses.iter().map(move |u| (s, u)))
                    .filter(|(_, u)| u.name.as_deref() == Some(*name))
                    .map(|(s, u)| self.import(s, u, Space::Types))
                    .peekable();
                match imports.peek() {
                    Some(_) => imports.all(|i| matches!(i, Res::External(p) if is_it(&p))),
                    None => !self.uses_macros_of_another || self.has_no_derives,
                }
            }
        };
        match is_certain {
            true => TraitId::External(format!("std::{module}::{name}")),
            false => TraitId::Unknown,
        }
    }

    /// The const parameters in effect in a scope, with their types.
    pub(crate) fn const_params(&self, scope: ScopeId) -> Vec<(&str, &Ty)> {
        let all = self.generics(scope).into_iter();
        all.filter_map(|p| Some((p.name.as_str(), p.constant.as_ref()?))).collect()
    }

    /// The names of the type and const parameters in effect in a scope.
    pub(crate) fn params(&self, scope: ScopeId) -> impl Iterator<Item = &str> {
        self.generics(scope).into_iter().map(|p| p.name.as_str())
    }

    pub(crate) fn generics(&self, mut scope: ScopeId) -> Vec<&Generic> {
        let mut out = Vec::new();
        loop {
            let s = &self.scopes[scope];
            out.extend(&s.params);
            match s.parent {
                Some(p) if s.module != scope => scope = p,
                _ => return out,
            }
        }
    }
}

impl EnumDef {
    /// Every variant with its discriminant, or `None` when one of them is not known.
    pub(crate) fn complete(&self) -> Option<Vec<(&VariantDef, i128)>> {
        self.variants.as_ref()?.iter().map(|v| Some((v, v.discriminant?))).collect()
    }
}

impl SourceFn {
    /// Whether the dump's signature can be this function's.
    ///
    /// The two agree on everything both spell out. A name on either side may be a
    /// parameter, an alias or an associated type, and is left to the other checks.
    pub(crate) fn agrees(&self, args: &[&Ty], ret: &Ty) -> bool {
        let Some(params) = &self.params else { return true };
        params.len() == args.len()
            && params.iter().zip(args).all(|(p, t)| compatible(&p.ty, t))
            && compatible(&self.ret, ret)
    }

    pub(crate) fn sure(&self) -> bool {
        self.presence == Presence::Yes
    }
}

impl ImplDef {
    pub(crate) fn sure(&self) -> bool {
        self.presence == Presence::Yes
    }
}

fn compatible(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Other(_), _) | (_, Ty::Other(_)) => true,
        (Ty::Ref { to: x, mutable: m }, Ty::Ref { to: y, mutable: n })
        | (Ty::Ptr { to: x, mutable: m }, Ty::Ptr { to: y, mutable: n }) => {
            m == n && compatible(x, y)
        }
        (Ty::Slice(x), Ty::Slice(y)) => compatible(x, y),
        (Ty::Array(x, n), Ty::Array(y, m)) => n == m && compatible(x, y),
        (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| compatible(x, y))
        }
        _ => Int::of(a) == Int::of(b) && a == b,
    }
}
