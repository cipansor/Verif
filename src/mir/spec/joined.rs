//! The items of several crates as those of one.
//!
//! A crate is read with those of its workspace that it is built with, each as a module that is
//! called like it: `b::m::S`. What a path means is still looked up from the crate that it is
//! written in, and only what `rustc` would find there is found.

use crate::mir::link::nested::IMPL;
use crate::mir::parse::path::is_path_suffix;
use crate::mir::parse::{Int, Real, Ty};
use crate::mir::spec::krate::*;
use crate::mir::spec::names::{Res, Space, is_std};
use std::collections::{BTreeMap, BTreeSet};

/// A crate among those that are joined.
#[derive(Clone, Debug, Default)]
pub(crate) struct Root {
    /// What it is called where it is compiled.
    pub(crate) name: String,
    /// Its outermost module. Those of its scopes come next, up to the root of another one.
    pub(crate) scope: ScopeId,
    /// What it calls the others.
    pub(crate) externs: BTreeMap<String, String>,
    /// Every crate that the compiler read for it, by its own name.
    pub(crate) libraries: BTreeSet<String>,
    /// The names that more than one of these have. `rustc` prints what is in them alike.
    pub(crate) shared: BTreeSet<String>,
    /// How many files and how many `impl`s come before its own.
    pub(crate) files: usize,
    pub(crate) impls: usize,
}

impl Root {
    /// The crates that this one has another name for, which is the first of the two. What is in
    /// them is printed with the one or with the other, as the compiler has it.
    pub(crate) fn called_otherwise(&self) -> impl Iterator<Item = (&str, &str)> {
        let all = self.externs.iter().map(|(name, of)| (name.as_str(), of.as_str()));
        all.filter(|(name, of)| name != of)
    }
}

/// By how much the numbers of a crate's items are greater among those of all of them.
#[derive(Clone, Copy, Debug, Default)]
struct Shift {
    scopes: usize,
    fns: usize,
    structs: usize,
    enums: usize,
    unions: usize,
    traits: usize,
    impls: usize,
    aliases: usize,
    consts: usize,
    files: usize,
}

/// A path of a crate as it is among those of all of them. `impls` is by how much the number of an
/// `impl` in it is greater.
pub(crate) fn path_within(name: &str, path: &str, impls: usize) -> String {
    let mut out = name.to_string();
    for part in path.split("::").filter(|p| !p.is_empty()) {
        if !out.is_empty() {
            out.push_str("::");
        }
        match part.strip_prefix(IMPL).and_then(|n| n.parse::<usize>().ok()) {
            Some(n) => out.push_str(&format!("{IMPL}{}", n + impls)),
            None => out.push_str(part),
        }
    }
    out
}

impl Shift {
    fn item(&self, item: Item) -> Item {
        match item {
            Item::Module(i) => Item::Module(i + self.scopes),
            Item::Struct(i) => Item::Struct(i + self.structs),
            Item::Enum(i) => Item::Enum(i + self.enums),
            Item::Union(i) => Item::Union(i + self.unions),
            Item::Trait(i) => Item::Trait(i + self.traits),
            Item::Alias(i) => Item::Alias(i + self.aliases),
            Item::Fn(i) => Item::Fn(i + self.fns),
            Item::Const(i) => Item::Const(i + self.consts),
            Item::Static => Item::Static,
        }
    }

    fn owner(&self, owner: Owner) -> Owner {
        match owner {
            Owner::Free => Owner::Free,
            Owner::Impl(i) => Owner::Impl(i + self.impls),
            Owner::Trait(i) => Owner::Trait(i + self.traits),
        }
    }

    fn place(&self, at: Place) -> Place {
        Place { file: at.file + self.files, pos: at.pos }
    }
}

impl Crate {
    /// Say how this crate is called and what it calls others, so that they can be joined to it.
    pub(crate) fn be_called(
        &mut self,
        name: &str,
        externs: BTreeMap<String, String>,
        all: Vec<String>,
    ) {
        let (mut libraries, mut shared) = (BTreeSet::new(), BTreeSet::new());
        for name in all {
            if !libraries.insert(name.clone()) {
                shared.insert(name);
            }
        }
        let name = name.to_string();
        self.roots = vec![Root { name, externs, libraries, shared, ..Root::default() }];
    }

    /// A crate that it is built with and whose items a dump prints like those of the standard
    /// library or of a primitive type, or whose name the source has for one that is not that.
    pub(crate) fn built_with_a_double(&self) -> Option<&str> {
        let is_taken = |name: &&String| is_std(name) || !matches!(Ty::parse(name), Ty::Other(_));
        let mut names = self.roots.iter().flat_map(|r| r.libraries.iter().chain(r.externs.keys()));
        names.find(is_taken).map(String::as_str)
    }

    /// Whether what a path is of can be in either of two crates with one name.
    pub(crate) fn is_in_either(&self, path: &str) -> bool {
        let of = path.split("::").next().unwrap_or_default();
        self.roots.iter().any(|r| r.shared.contains(of))
    }

    /// Whether there are two crates with one name.
    pub(crate) fn has_doubles(&self) -> bool {
        self.roots.iter().any(|r| !r.shared.is_empty())
    }

    /// With what a path in the dump of one of the crates starts that can be for an item of its own
    /// and for one of another crate: `m::f` is the `f` of the module `m` or of the crate.
    pub(crate) fn of_two(&self, root: &Root) -> BTreeSet<String> {
        const STD: [&str; 3] = ["std", "core", "alloc"];
        let called = root.called_otherwise().map(|(name, _)| name);
        let libraries: BTreeSet<&str> =
            root.libraries.iter().map(|n| n.as_str()).chain(called).chain(STD).collect();
        // A function has a path in front of what is declared in its body.
        let own = self.scopes.iter().enumerate().filter(|(i, _)| self.root_scope(*i) == root.scope);
        let own: Vec<(ScopeId, &Scope)> = own.collect();
        let has_a_body =
            |path: &str| own.iter().any(|(_, s)| s.path == path && !s.names.is_empty());
        let has_items = |name: &str| {
            let here = self.scopes[root.scope].names.get(name).into_iter().flatten();
            here.into_iter().any(|n| match n.item {
                Item::Fn(_) | Item::Const(_) | Item::Static => {
                    has_a_body(&path_within(&self.scopes[root.scope].path, name, 0))
                }
                _ => true,
            })
        };
        // A macro that was not expanded makes such an item with one of these words, and all that
        // the standard library has is in a module of it.
        let words = &self.not_seen.of_items;
        let can_make = |name: &str| {
            let kinds: &[&str] = match STD.contains(&name) {
                true => &["mod", "extern"],
                false => &[
                    "mod", "extern", "struct", "enum", "union", "trait", "type", "fn", "const",
                    "static",
                ],
            };
            words.contains(name) && kinds.iter().any(|k| words.contains(*k))
        };
        let of_both = libraries.iter().filter(|name| has_items(name) || can_make(name));
        let mut out: BTreeSet<String> = of_both.map(|name| name.to_string()).collect();
        // `--extern b=libc.rlib`, and then `b::f` is the `f` of `c` or of a crate called `b`.
        let called = root.called_otherwise().map(|(name, _)| name);
        out.extend(called.filter(|name| root.libraries.contains(*name)).map(String::from));
        // `extern crate b as c;`, and then `c::f` is the `f` of `b`.
        for &(i, s) in &own {
            for u in s.uses.iter().filter(|u| u.is_crate && u.presence != Presence::No) {
                let (Some(name), Some(of)) = (&u.name, u.path.get(1)) else { continue };
                let of = root.externs.get(of).unwrap_or(of);
                let is_std = |name: &String| STD.contains(&name.as_str());
                let is_anothers = i == root.scope
                    && libraries.contains(name.as_str())
                    && !(of == name || is_std(of) && is_std(name));
                let path = path_within(&s.path, name, 0);
                if of != "self" && (is_anothers || has_a_body(&path)) {
                    let within = self.scopes[root.scope].path.as_str();
                    let path = path.strip_prefix(within).unwrap_or(&path);
                    out.insert(path.trim_start_matches(':').to_string());
                }
            }
        }
        out
    }

    /// Whether this is more than one crate.
    pub(crate) fn is_joined(&self) -> bool {
        self.roots.len() > 1
    }

    /// Whether a place is in the crate itself and not in one that was joined to it.
    pub(crate) fn is_own(&self, at: Place) -> bool {
        self.roots.get(1).is_none_or(|other| at.file < other.files)
    }

    /// Whether a dump can print the path of an item of the crate like this: whole, or the end of
    /// it that no other item has where it was not asked for more.
    pub(crate) fn prints(&self, path: &str, printed: &str) -> bool {
        path == printed || !self.whole && is_path_suffix(path, printed)
    }

    /// Put the items of another crate into this one, as a module that is called like it. Both
    /// have said what they are called, and nothing in them is resolved.
    pub(crate) fn take_in(&mut self, mut other: Crate) {
        debug_assert!(!self.settled && !other.settled);
        let Some(mut root) = other.roots.pop() else { return };
        let by = Shift {
            scopes: self.scopes.len(),
            fns: self.fns.len(),
            structs: self.structs.len(),
            enums: self.enums.len(),
            unions: self.unions.len(),
            traits: self.traits.len(),
            impls: self.impls.len(),
            aliases: self.aliases.len(),
            consts: self.consts.len(),
            files: self.files.len(),
        };
        let name = root.name.clone();
        let path = |p: &str| path_within(&name, p, by.impls);
        for s in &mut other.scopes {
            s.parent = s.parent.map(|p| p + by.scopes);
            s.module += by.scopes;
            s.path = path(&s.path);
            s.names.values_mut().flatten().for_each(|n| n.item = by.item(n.item));
            s.owner = by.owner(s.owner);
        }
        for f in &mut other.fns {
            f.path = path(&f.path);
            f.owner = by.owner(f.owner);
            f.scope += by.scopes;
            f.at = by.place(f.at);
            for l in &mut f.loops {
                l.at = by.place(l.at);
                l.scope += by.scopes;
            }
        }
        for s in &mut other.structs {
            s.path = path(&s.path);
            s.scope += by.scopes;
            s.over.iter_mut().for_each(|o| o.scope += by.scopes);
            if let Some((_, at)) = &mut s.invariant {
                *at = by.place(*at);
            }
        }
        for e in &mut other.enums {
            e.path = path(&e.path);
            e.scope += by.scopes;
            e.over.iter_mut().for_each(|o| o.scope += by.scopes);
        }
        other.unions.iter_mut().for_each(|u| *u = path(u));
        for t in &mut other.traits {
            t.path = path(&t.path);
            t.scope += by.scopes;
        }
        for b in &mut other.impls {
            b.at = by.place(b.at);
            b.scope += by.scopes;
            b.within = path(&b.within);
        }
        other.aliases.iter_mut().for_each(|a| a.scope += by.scopes);
        for c in &mut other.consts {
            c.path = path(&c.path);
            c.owner = by.owner(c.owner);
            c.scope += by.scopes;
        }
        other.statics.iter_mut().for_each(|s| *s = path(s));
        (root.scope, root.files, root.impls) = (by.scopes, by.files, by.impls);
        self.roots.push(root);
        self.scopes.append(&mut other.scopes);
        self.fns.append(&mut other.fns);
        self.structs.append(&mut other.structs);
        self.enums.append(&mut other.enums);
        self.unions.append(&mut other.unions);
        self.traits.append(&mut other.traits);
        self.impls.append(&mut other.impls);
        self.aliases.append(&mut other.aliases);
        self.consts.append(&mut other.consts);
        self.statics.append(&mut other.statics);
        self.files.append(&mut other.files);
        self.text.push_str(&other.text);
        // What is not known of one of them is not known. What nobody checks here, and what is
        // left out, is said where the other crate is checked.
        self.macros.append(&mut other.macros);
        self.uses_macros_of_another |= other.uses_macros_of_another;
        self.has_no_derives &= other.has_no_derives;
        self.not_seen.calls.append(&mut other.not_seen.calls);
        self.not_seen.words.append(&mut other.not_seen.words);
        self.not_seen.of_items.append(&mut other.not_seen.of_items);
        self.not_seen.given.append(&mut other.not_seen.given);
        self.not_seen.others = self.not_seen.others.take().or(other.not_seen.others);
        self.not_seen.attributes = self.not_seen.attributes.take().or(other.not_seen.attributes);
        self.not_seen.files |= other.not_seen.files;
        self.library = self.library.of_both(other.library);
        self.minds_features |= other.minds_features;
        self.lets_keep |= other.lets_keep;
    }

    /// The crate that a scope is in.
    pub(super) fn root_of(&self, scope: ScopeId) -> Option<&Root> {
        self.roots.iter().rev().find(|r| r.scope <= scope)
    }

    /// The outermost module of the crate that a scope is in, which is `crate` there.
    pub(super) fn root_scope(&self, scope: ScopeId) -> ScopeId {
        self.root_of(scope).map_or(0, |r| r.scope)
    }

    /// The outermost module of what is called like this where a scope is, if it is one of the
    /// crates that are joined.
    pub(super) fn joined_as(&self, scope: ScopeId, name: &str) -> Option<ScopeId> {
        if !self.is_joined() {
            return None;
        }
        let of = self.root_of(scope)?.externs.get(name)?;
        self.root_named(of)
    }

    /// The outermost module of the joined crate of this name.
    pub(crate) fn root_named(&self, name: &str) -> Option<ScopeId> {
        self.roots.iter().skip(1).find(|r| r.name == name).map(|r| r.scope)
    }

    /// What a path in a joined crate leads to which `rustc` prints: the path of the item where it
    /// is declared, and how many of the names were needed for that.
    ///
    /// The one that is printed is a path by which everybody can get at the item, and that can be
    /// through a `pub use`. What is `behind_an_impl` is in an `impl` that stands in the module
    /// that the path is of. A value and a type can have one path, and `space` says which is meant.
    /// `None` where it is not certain which item it is.
    pub(crate) fn declared_at(
        &self,
        root: ScopeId,
        names: &[&str],
        behind_an_impl: bool,
        space: Space,
    ) -> Option<(String, usize)> {
        let mut at = root;
        for (i, name) in names.iter().enumerate() {
            let is_last = i + 1 == names.len() && !behind_an_impl;
            let of_types = match self.seen(at, name, Space::Types) {
                None => None,
                Some(Res::Item(item)) => Some(item),
                Some(_) => return None,
            };
            // `b::c` is also the crate `c` that `b` has a `pub use` of, whatever it calls it.
            let home = self.root_of(at)?;
            let is_given = home.libraries.contains(*name) || home.name == *name;
            let of_types = match self.root_named(name).filter(|_| is_given) {
                Some(krate) if of_types.is_none_or(|t| t == Item::Module(krate)) => {
                    Some(Item::Module(krate))
                }
                _ if is_given && of_types.is_some() => return None,
                _ => of_types,
            };
            let item = match (of_types, self.value_printed(at, name)?) {
                (Some(item), None) | (None, Some(item)) => item,
                (Some(_), Some(item)) if is_last && space == Space::Values => item,
                (Some(item), Some(_)) => item,
                (None, None) => return None,
            };
            match item {
                Item::Module(m) => at = m,
                Item::Static => {
                    return Some((path_within(&self.scopes[at].path, name, 0), i + 1));
                }
                item => return Some((self.item_path(item)?.to_string(), i + 1)),
            }
        }
        behind_an_impl.then(|| (self.scopes[at].path.clone(), names.len()))
    }

    /// The function, the constant or the static that `rustc` prints with this name as one of a
    /// module, if there is one. `None` where there can be several.
    ///
    /// A type has the name that a `pub use` gives it, and these have their own: with `pub use
    /// c::one as unit` in `b`, what is printed is `b::one`, like a `one` of `b` itself.
    fn value_printed(&self, module: ScopeId, name: &str) -> Option<Option<Item>> {
        let mut found = match self.seen(module, name, Space::Values) {
            None => None,
            Some(Res::Item(Item::Static)) => {
                // It is known by where it is, which an import does not say here.
                let here = self.scopes[module].names.get(name)?;
                here.iter().any(|n| matches!(n.item, Item::Static)).then_some(Item::Static)?.into()
            }
            Some(Res::Item(item)) => Some(item).filter(|i| self.is_called(*i, name)),
            Some(_) => return None,
        };
        let (mut left, mut done) = (vec![module], BTreeSet::new());
        while let Some(m) = left.pop().filter(|m| done.insert(*m)) {
            let for_others = |u: &&Use| u.presence != Presence::No && u.sight != Sight::Module;
            for u in self.scopes[m].uses.iter().filter(for_others) {
                if u.name.is_none() {
                    match &u.glob {
                        Glob::Module(to) => left.push(*to),
                        Glob::External(p) if is_std(p) => {}
                        Glob::Variants => {}
                        // Another crate can have given one of a third crate a name.
                        _ => return None,
                    }
                    continue;
                }
                match self.import(m, u, Space::Values) {
                    Res::Item(Item::Static) if u.name == u.path.last().cloned() => {}
                    Res::Item(Item::Static) => return None,
                    Res::Item(item) if !self.is_called(item, name) => {}
                    Res::Item(item) if found.is_none_or(|f| f == item) => found = Some(item),
                    Res::Item(_) => return None,
                    // `pub use std::cmp::max as biggest` is printed like a `max` of this one.
                    Res::External(p) if is_std(&p) && !p.ends_with(&format!("::{name}")) => {}
                    Res::Unknown if self.import(m, u, Space::Types) != Res::Unknown => {}
                    _ => return None,
                }
            }
        }
        Some(found)
    }

    fn is_called(&self, item: Item, name: &str) -> bool {
        self.item_path(item).is_some_and(|path| path.rsplit("::").next() == Some(name))
    }

    /// Whether a crate declares something in its outermost module that has this name.
    pub(crate) fn has_at_its_root(&self, root: ScopeId, name: &str) -> bool {
        self.scopes[root].names.contains_key(name)
    }

    /// The same, or may: a macro that was not expanded can make of a word what it likes.
    pub(crate) fn may_have_at_its_root(&self, root: ScopeId, name: &str) -> bool {
        self.has_at_its_root(root, name) || self.not_seen.of_items.contains(name)
    }

    /// The crates that were joined to this one and that say something which is taken to be true
    /// here and is shown where they are checked: an `invariant:`, or what a trait promises.
    pub(crate) fn taken_at_their_word(&self) -> Vec<String> {
        let invariants = self.structs.iter().filter(|s| s.by == By::Contract);
        let invariants = invariants.filter_map(|s| s.invariant.as_ref()).map(|(_, at)| at.file);
        let promises = self.fns.iter().filter(|f| f.contract.is_some() && !f.has_body);
        let files: BTreeSet<usize> = invariants.chain(promises.map(|f| f.at.file)).collect();
        let of = |file: &usize| self.roots.iter().rposition(|r| r.files <= *file).unwrap_or(0);
        let crates: BTreeSet<usize> = files.iter().map(of).filter(|n| *n > 0).collect();
        crates.into_iter().map(|n| self.roots[n].name.clone()).collect()
    }

    /// The methods of which a trait says something that each `impl` has to keep, with the name of
    /// the crate.
    pub(crate) fn promises(&self) -> Vec<(String, String)> {
        let name = self.roots.first().map_or("", |r| r.name.as_str());
        let of_a_trait = |f: &&SourceFn| matches!(f.owner, Owner::Trait(_)) && f.contract.is_some();
        self.fns.iter().filter(of_a_trait).map(|f| (f.name.clone(), name.to_string())).collect()
    }

    /// The names of every type and const parameter.
    pub(crate) fn all_params(&self) -> BTreeSet<&str> {
        let declared = self.scopes.iter().map(|s| &s.params);
        let declared = declared.chain(self.fns.iter().map(|f| &f.generics));
        let declared = declared.chain(self.structs.iter().map(|d| &d.params));
        let declared = declared.chain(self.enums.iter().map(|d| &d.params));
        let declared = declared.chain(self.traits.iter().map(|d| &d.params));
        let declared = declared.chain(self.impls.iter().map(|d| &d.params));
        declared.chain(self.aliases.iter().map(|d| &d.params)).flatten().map(|g| &*g.name).collect()
    }

    /// Why this crate and another one cannot be taken for one program, if they cannot.
    ///
    /// Everything here is about names that a dump has for two things. What would be taken for
    /// something else is worse than what is not known.
    pub(crate) fn is_at_odds_with(&self, other: &Crate, is_first: bool) -> Option<String> {
        let name = |k: &Crate| k.roots.first().map_or(String::new(), |r| r.name.clone());
        for (a, b) in [(self, other), (other, self)] {
            if a.edition_2015 {
                return Some(format!("`{}` is of the 2015 edition", name(a)));
            }
            if a.files.iter().any(Option::is_none) || a.not_seen.files {
                return Some(format!("not every file of `{}` was read", name(a)));
            }
            if let Some(m) = a.not_seen.others.as_ref().or(a.not_seen.attributes.as_ref()) {
                let of = name(a);
                return Some(format!(
                    "`{m}` in `{of}` is another crate's macro and can make anything"
                ));
            }
            // `b::S` is the `S` of the crate `b`, and could be that of a module which is called so.
            let declares = |k: &Crate, name: &str| k.may_have_at_its_root(0, name);
            // Nobody has the name of the first in front of a path.
            let is_named = !(is_first && std::ptr::eq(b, self));
            if is_named && declares(a, &name(b)) {
                return Some(format!("`{}` may have a module `{}`", name(a), name(b)));
            }
            let odd = |n: &&String| {
                let ty = Ty::parse(n);
                matches!(n.as_str(), "std" | "core" | "alloc")
                    || Int::of(&ty).is_some()
                    || Real::of(&ty).is_some()
                    || !matches!(ty, Ty::Other(_))
            };
            if let Some(n) = a.scopes[0].names.keys().find(odd) {
                return Some(format!("`{}` has something called `{n}`", name(a)));
            }
            // `T` is a parameter or a type.
            let (ours, theirs) = (a.all_params(), b.all_params());
            if let Some(n) = ours.union(&theirs).find(|n| declares(a, n)) {
                return Some(format!("`{}` has `{n}`, which is also a parameter", name(a)));
            }
        }
        if self.features != other.features {
            return Some("they are for two processors".into());
        }
        let shared = self.files.iter().find(|f| other.files.contains(f));
        shared.map(|_| "they have a file in common".into())
    }
}

impl Library {
    /// What two crates certainly have.
    fn of_both(self, other: Library) -> Library {
        let std = |l: Library| l.has_std || !l.no_std;
        let alloc = |l: Library| std(l) || l.has_alloc;
        Library {
            no_std: !(std(self) && std(other)),
            has_std: false,
            has_alloc: alloc(self) && alloc(other),
        }
    }
}
