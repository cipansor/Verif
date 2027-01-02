//! What a name in the source stands for.
//!
//! This follows Rust's rules for paths, imports and scopes closely enough that a wrong
//! answer is a bug. What it cannot follow (a glob over another crate, a macro's items, a
//! `cfg` nothing decides) is [`Res::Unknown`], which every caller refuses.

use crate::mir::parse::path::{split_as, split_last, std_path, type_args, type_head};
use crate::mir::parse::{Int, Ty, split_top_level};
use crate::mir::spec::cfg::Presence;
use crate::mir::spec::krate::*;
use crate::mir::spec::token::Tokens;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Res {
    Item(Item),
    /// A path that starts at another crate's root.
    External(String),
    /// A type or const parameter.
    Param,
    /// `Self`
    Owner(Owner),
    /// No item, or not certainly one.
    Unknown,
}

/// Types and values have names of their own: `struct S;` and `const S` can coexist.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Space {
    Types,
    Values,
}

impl Item {
    fn is_in(self, space: Space) -> bool {
        let value = matches!(self, Item::Fn(_) | Item::Const(_) | Item::Static);
        value == (space == Space::Values)
    }
}

/// How deep imports and aliases may lead to one another.
const MAX_DEPTH: usize = 24;

/// The imports that are being followed, innermost first.
#[derive(Clone, Copy)]
struct Trail<'t> {
    import: (ScopeId, usize),
    up: Option<&'t Trail<'t>>,
    len: usize,
}

type Via<'t> = Option<&'t Trail<'t>>;

/// Names every Rust module has without importing them, with where they come from.
const PRELUDE: [(&str, &str); 38] = [
    ("AsMut", "convert"),
    ("AsRef", "convert"),
    ("Box", "boxed"),
    ("Clone", "clone"),
    ("Copy", "marker"),
    ("Debug", "fmt"),
    ("Default", "default"),
    ("DoubleEndedIterator", "iter"),
    ("Drop", "ops"),
    ("Eq", "cmp"),
    ("ExactSizeIterator", "iter"),
    ("Extend", "iter"),
    ("Fn", "ops"),
    ("FnMut", "ops"),
    ("FnOnce", "ops"),
    ("From", "convert"),
    ("FromIterator", "iter"),
    ("Hash", "hash"),
    ("Into", "convert"),
    ("IntoIterator", "iter"),
    ("Iterator", "iter"),
    ("Option", "option"),
    ("Ord", "cmp"),
    ("PartialEq", "cmp"),
    ("PartialOrd", "cmp"),
    ("Result", "result"),
    ("Send", "marker"),
    ("Sized", "marker"),
    ("String", "string"),
    ("Sync", "marker"),
    ("ToOwned", "borrow"),
    ("ToString", "string"),
    ("TryFrom", "convert"),
    ("TryInto", "convert"),
    ("Unpin", "marker"),
    ("Vec", "vec"),
    ("char", ""),
    ("str", ""),
];

fn prelude(name: &str) -> Option<String> {
    let i = PRELUDE.binary_search_by_key(&name, |(n, _)| n).ok()?;
    Some(match PRELUDE[i].1 {
        "" => name.to_string(),
        module => format!("std::{module}::{name}"),
    })
}

pub(super) fn is_std(path: &str) -> bool {
    matches!(path.split("::").next(), Some("std" | "core" | "alloc"))
}

impl Crate {
    /// What a path written in `scope` names.
    pub(crate) fn resolve(&self, scope: ScopeId, path: &str, space: Space) -> Res {
        let path = path.strip_prefix("$crate").map_or(path.to_string(), |p| format!("crate{p}"));
        let segments: Vec<&str> = path.split("::").map(str::trim).collect();
        self.path(scope, &segments, space, false, None)
    }

    /// Whether a path leads into a module of the crate, such as one that is called `u8`.
    pub(crate) fn is_in_a_module(&self, scope: ScopeId, path: &str) -> bool {
        let of = path.rsplit_once("::").map(|(of, _)| self.resolve(scope, of, Space::Types));
        matches!(of, Some(Res::Item(Item::Module(_))))
    }

    /// What an import by name brings in.
    pub(super) fn import(&self, scope: ScopeId, u: &Use, space: Space) -> Res {
        let path: Vec<&str> = u.path.iter().map(String::as_str).collect();
        self.path(scope, &path, space, true, None)
    }

    fn path(&self, scope: ScopeId, path: &[&str], space: Space, import: bool, via: Via<'_>) -> Res {
        if via.is_some_and(|t| t.len > MAX_DEPTH) {
            return Res::Unknown;
        }
        let Some((&first, mut rest)) = path.split_first() else { return Res::Unknown };
        let here = self.scopes[scope].module;
        let mut at = match first {
            "crate" => Res::Item(Item::Module(self.root_scope(scope))),
            "self" => Res::Item(Item::Module(here)),
            "super" => {
                let mut module = here;
                let up = |m: usize| self.scopes[m].parent.map(|p| self.scopes[p].module);
                let Some(m) = up(module) else { return Res::Unknown };
                module = m;
                while let Some((&"super", more)) = rest.split_first() {
                    let Some(m) = up(module) else { return Res::Unknown };
                    (module, rest) = (m, more);
                }
                Res::Item(Item::Module(module))
            }
            // `::a::b` starts at a crate, or before 2018 at this one's root.
            "" if self.edition_2015 => Res::Item(Item::Module(0)),
            "" => match rest.split_first() {
                Some((krate, more)) => {
                    rest = more;
                    self.another(scope, krate)
                }
                None => return Res::Unknown,
            },
            "Self" => self.owner(scope),
            name => {
                let space = if rest.is_empty() { space } else { Space::Types };
                // Before 2018 an import's path starts at the crate's root.
                let from = if import && self.edition_2015 { 0 } else { scope };
                match self.lookup(from, name, space, import, via) {
                    Some(r) => r,
                    None if !rest.is_empty() || import => self.another(scope, name),
                    None => return Res::Unknown,
                }
            }
        };
        for (i, name) in rest.iter().enumerate() {
            let space = if i + 1 == rest.len() { space } else { Space::Types };
            at = match at {
                Res::Item(Item::Module(m)) => {
                    self.member(m, scope, name, space, false, via).unwrap_or(Res::Unknown)
                }
                Res::External(p) => Res::External(format!("{p}::{name}")),
                _ => Res::Unknown,
            };
        }
        at
    }

    /// The crate that is called like this where a scope is. What `rustc` prints has its own name.
    fn another(&self, scope: ScopeId, name: &str) -> Res {
        let own = self.root_of(scope).and_then(|r| r.externs.get(name)).map_or(name, |own| own);
        match self.joined_as(scope, name) {
            Some(root) => Res::Item(Item::Module(root)),
            None => Res::External(own.to_string()),
        }
    }

    /// What `name` is in a module, for somebody who stands there.
    pub(super) fn seen(&self, module: ScopeId, name: &str, space: Space) -> Option<Res> {
        self.member(module, module, name, space, false, None)
    }

    /// The `impl` or trait whose `Self` a scope is in.
    fn owner(&self, scope: ScopeId) -> Res {
        Res::Owner(self.scopes[scope].owner)
    }

    /// Look a single name up from a scope outwards. `None` when nothing declares it.
    fn lookup(
        &self,
        scope: ScopeId,
        name: &str,
        space: Space,
        import: bool,
        via: Via<'_>,
    ) -> Option<Res> {
        let mut at = scope;
        loop {
            let s = &self.scopes[at];
            if s.params.iter().any(|p| p.name == name) {
                return Some(Res::Param);
            }
            // An import does not find itself.
            if let Some(r) = self.member(at, scope, name, space, import, via) {
                return Some(r);
            }
            if s.module == at {
                break;
            }
            at = s.parent?;
        }
        if matches!(name, "std" | "core" | "alloc") {
            return Some(Res::External(name.to_string()));
        }
        (space == Space::Types).then(|| prelude(name).map(Res::External))?
    }

    /// Whether one of these attributes can be a macro. It is given the item and can put another one
    /// there, with other fields or in another order.
    ///
    /// What is none has its name from a `#[derive]`, and there is nothing else by that name.
    pub(crate) fn is_remade(&self, over: &[Over]) -> bool {
        over.iter().any(|Over { scope, path }| {
            if path.contains("::") || self.macros.contains(path) {
                return true;
            }
            match self.lookup(*scope, path, Space::Types, false, None) {
                None => self.uses_macros_of_another && !self.has_no_derives,
                Some(Res::External(of)) => of.contains("::"),
                Some(Res::Unknown) => !self.has_no_derives,
                Some(_) => false,
            }
        })
    }

    /// Find what each glob import of the crate is over.
    ///
    /// The path of a glob can itself lead through another one, so this goes on for as long
    /// as another module is found. What is left is another crate's, or not known.
    pub(crate) fn follow_globs(&mut self) {
        let mut pending: Vec<(ScopeId, usize)> = Vec::new();
        for (s, scope) in self.scopes.iter().enumerate() {
            let globs = scope.uses.iter().enumerate().filter(|(_, u)| u.name.is_none());
            pending.extend(globs.map(|(i, _)| (s, i)));
        }
        let mut before = pending.len() + 1;
        while pending.len() < before {
            before = pending.len();
            pending.retain(|&(s, i)| {
                let to = self.glob(s, i);
                let found = matches!(to, Glob::Module(_));
                if found {
                    self.scopes[s].uses[i].glob = to;
                }
                !found
            });
        }
        // Where two start with a name that nobody declares, each could declare the other's.
        let (certain, open): (Vec<_>, Vec<_>) = pending.into_iter().partition(|&(s, i)| {
            let first = self.scopes[s].uses[i].path.first();
            first.is_some_and(|p| p.is_empty() || is_std(p))
        });
        for (s, i) in certain {
            self.scopes[s].uses[i].glob = self.glob(s, i);
        }
        for &(s, i) in &open {
            self.scopes[s].uses[i].glob = Glob::Unknown;
        }
        let mut found = Vec::new();
        for &(s, i) in &open {
            self.scopes[s].uses[i].glob = Glob::Pending;
            found.push(self.glob(s, i));
            self.scopes[s].uses[i].glob = Glob::Unknown;
        }
        for ((s, i), to) in open.into_iter().zip(found) {
            self.scopes[s].uses[i].glob = to;
        }
    }

    /// What one glob import is over, by what is known of the others.
    fn glob(&self, scope: ScopeId, i: usize) -> Glob {
        match self.import(scope, &self.scopes[scope].uses[i], Space::Types) {
            Res::Item(Item::Module(m)) => Glob::Module(m),
            Res::Item(Item::Enum(_)) => Glob::Variants,
            Res::External(p) => Glob::External(p),
            _ => Glob::Unknown,
        }
    }

    /// What `name` is inside one scope: declared, imported, or seen through a glob.
    fn member(
        &self,
        at: ScopeId,
        from: ScopeId,
        name: &str,
        space: Space,
        import: bool,
        via: Via<'_>,
    ) -> Option<Res> {
        let mut found = self.named(at, name, space, import, via);
        let mut open = false;
        if found.is_empty() {
            let mut seen = vec![at];
            for sure in [true, false] {
                let mut left = seen.clone();
                while let Some(s) = left.pop() {
                    for u in self.scopes[s].uses.iter().filter(|u| u.name.is_none()) {
                        if sure && u.presence != Presence::Yes {
                            continue;
                        }
                        match &u.glob {
                            Glob::Module(m) if !seen.contains(m) => {
                                seen.push(*m);
                                if self.hides(*m, from, name, space) {
                                    continue;
                                }
                                let here = self.named(*m, name, space, false, via);
                                if here.is_empty() {
                                    left.push(*m);
                                }
                                let sure = |p| if sure { p } else { Presence::Unknown };
                                found.extend(here.into_iter().map(|(r, p)| (r, sure(p))));
                            }
                            Glob::Pending | Glob::Module(_) | Glob::Variants => {}
                            Glob::External(p) if brings(p, name) => {
                                // Those that are certainly there were found the first time.
                                if sure || u.presence != Presence::Yes {
                                    found.push((Res::External(format!("{p}::{name}")), u.presence));
                                }
                            }
                            Glob::External(p) => open |= !harmless(p, name),
                            Glob::Unknown => open = true,
                        }
                    }
                }
            }
        }
        let Some((first, _)) = found.first().cloned() else {
            return open.then_some(Res::Unknown);
        };
        let sure = found.iter().all(|(r, p)| *r == first && *p == Presence::Yes);
        Some(if sure { first } else { Res::Unknown })
    }

    /// What a scope itself says that `name` is, by a declaration or an import of it.
    fn named(
        &self,
        at: ScopeId,
        name: &str,
        space: Space,
        import: bool,
        via: Via<'_>,
    ) -> Vec<(Res, Presence)> {
        let s = &self.scopes[at];
        let declared = s.names.get(name).into_iter().flatten().filter(|n| n.item.is_in(space));
        let mut found: Vec<_> = declared.map(|n| (Res::Item(n.item), n.presence)).collect();
        for (i, u) in s.uses.iter().enumerate().filter(|(_, u)| u.name.as_deref() == Some(name)) {
            // `use a::a` brings in no module that its own path could go through.
            let on_the_way = std::iter::successors(via, |t| t.up).any(|t| t.import == (at, i));
            let path: Vec<&str> = u.path.iter().map(String::as_str).collect();
            // `use name;` alone, or an import looking for its own first word.
            if on_the_way || import && path[0] == name {
                continue;
            }
            let trail = Trail { import: (at, i), up: via, len: via.map_or(0, |t| t.len) + 1 };
            let to = |space| self.path(at, &path, space, true, Some(&trail));
            match to(space) {
                // An import brings in whichever spaces its path has. Where it has none
                // here, the name may still be another item's.
                Res::Unknown if to(other(space)) != Res::Unknown => {}
                r => found.push((r, u.presence)),
            }
        }
        found
    }

    /// Whether a scope is in the module that another one is in.
    pub(crate) fn is_within_module_of(&self, from: ScopeId, home: ScopeId) -> bool {
        let module = self.scopes[home].module;
        let mut up = std::iter::successors(Some(from), |s| self.scopes[*s].parent);
        up.any(|s| s == module)
    }

    /// Whether a trait has a name in a scope, or is brought in without one. `is_it` says whether
    /// what a name stands for is the one with this `path`. `None` where either is not certain.
    pub(crate) fn trait_in_scope(
        &self,
        scope: ScopeId,
        path: &str,
        is_it: &dyn Fn(&Res) -> Option<bool>,
    ) -> Option<bool> {
        let name = path.rsplit("::").next().unwrap_or(path);
        let mut certain = !self.not_seen.can_be_anything();
        let mut answer = |is_it: Option<bool>, presence: Presence| {
            certain &= is_it == Some(false) || is_it.is_some() && presence == Presence::No;
            is_it == Some(true) && presence == Presence::Yes
        };
        let module = self.scopes[scope].module;
        let up =
            std::iter::successors(Some(scope), |s| self.scopes[*s].parent.filter(|_| *s != module));
        let mut seen: Vec<ScopeId> = up.collect();
        let mut left = seen.clone();
        while let Some(at) = left.pop() {
            let s = &self.scopes[at];
            let is_open =
                |sight: Sight| sight != Sight::Module || self.is_within_module_of(scope, at);
            for n in s.names.values().flatten().filter(|n| is_open(n.sight)) {
                if answer(is_it(&Res::Item(n.item)), n.presence) {
                    return Some(true);
                }
            }
            for u in s.uses.iter().filter(|u| is_open(u.sight)) {
                let is_it = match (&u.name, &u.glob) {
                    (None, Glob::Module(m)) => {
                        if !seen.contains(m) {
                            seen.push(*m);
                            left.push(*m);
                        }
                        // What is in it is looked at as if it were here.
                        (u.presence == Presence::Yes).then_some(false)
                    }
                    (None, Glob::Variants) => Some(false),
                    // The library brings in nothing but what is its own.
                    (None, Glob::External(p)) if is_std(p) && !is_std(path) => Some(false),
                    (None, Glob::External(p)) => is_it(&Res::External(format!("{p}::{name}"))),
                    (None, _) => None,
                    _ => match self.import(at, u, Space::Types) {
                        Res::Unknown if self.import(at, u, Space::Values) != Res::Unknown => {
                            Some(false)
                        }
                        r => is_it(&r),
                    },
                };
                if answer(is_it, u.presence) {
                    return Some(true);
                }
            }
        }
        certain.then_some(false)
    }

    /// Whether everything called `name` in a module is private to it, and `from` is
    /// outside.
    fn hides(&self, module: ScopeId, from: ScopeId, name: &str, space: Space) -> bool {
        let mut at = Some(from);
        while let Some(s) = at {
            if s == module {
                return false;
            }
            at = self.scopes[s].parent;
        }
        let s = &self.scopes[module];
        let mut named = s.names.get(name).into_iter().flatten().filter(|n| n.item.is_in(space));
        let mut used = s.uses.iter().filter(|u| u.name.as_deref().is_none_or(|n| n == name));
        let is_elsewhere = self.root_scope(module) != self.root_scope(from);
        let private = |sight: Sight| match sight {
            Sight::Module => true,
            Sight::Crate => is_elsewhere,
            Sight::Everyone => false,
        };
        named.all(|n| private(n.sight)) && used.all(|u| private(u.sight))
    }

    /// The crate's own path of a type, trait or constant.
    pub(crate) fn item_path(&self, item: Item) -> Option<&str> {
        Some(match item {
            Item::Struct(i) => &self.structs[i].path,
            Item::Enum(i) => &self.enums[i].path,
            Item::Union(i) => &self.unions[i],
            Item::Trait(i) => &self.traits[i].path,
            Item::Const(i) => &self.consts[i].path,
            Item::Fn(i) => &self.fns[i].path,
            _ => return None,
        })
    }

    /// A type as the source writes it, with every name in it replaced by the path of
    /// what it names. A name that is not known gets a `?` in front, which nothing prints
    /// and so nothing matches.
    ///
    /// `params` are the type parameters in effect besides the scope's own, and stay as
    /// they are.
    pub(crate) fn ty(&self, ty: &Ty, scope: ScopeId, params: &[Generic]) -> Ty {
        self.ty_at(ty, scope, params, 0)
    }

    fn ty_at(&self, ty: &Ty, scope: ScopeId, params: &[Generic], depth: usize) -> Ty {
        let go = |t: &Ty| self.ty_at(t, scope, params, depth);
        let boxed = |t: &Ty| Box::new(go(t));
        match ty {
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(go).collect()),
            Ty::Array(t, n) => Ty::Array(boxed(t), *n),
            Ty::Slice(t) => Ty::Slice(boxed(t)),
            Ty::Ref { to, mutable } => Ty::Ref { to: boxed(to), mutable: *mutable },
            Ty::Ptr { to, mutable } => Ty::Ptr { to: boxed(to), mutable: *mutable },
            Ty::Other(name) => self.named_ty(name, scope, params, depth),
            other => other.clone(),
        }
    }

    /// The parameters of a type that the crate declares.
    pub(crate) fn params_of(&self, item: Item) -> &[Generic] {
        match item {
            Item::Struct(i) => &self.structs[i].params,
            Item::Enum(i) => &self.enums[i].params,
            _ => &[],
        }
    }

    fn named_ty(&self, name: &str, scope: ScopeId, params: &[Generic], depth: usize) -> Ty {
        let unknown = || Ty::Other(format!("?{name}"));
        if depth > MAX_DEPTH {
            return unknown();
        }
        if let Some(p) = params.iter().find(|p| p.name == name) {
            // A const parameter hides no type: `mode: Mode` in a `C<const Mode: usize>`.
            let ty = || self.resolve(scope, name, Space::Types);
            if p.constant.is_none() || !matches!(ty(), Res::Item(_)) {
                return Ty::Other(name.to_string());
            }
        }
        if let Some(inner) = name.strip_prefix('[').and_then(|n| n.strip_suffix(']')) {
            let parts = split_top_level(inner, ';');
            let [elem, len] = parts.as_slice() else { return unknown() };
            let elem = self.ty_at(&Ty::parse(elem), scope, params, depth);
            return match self.evaluate(len, scope, params).and_then(|n| u64::try_from(n).ok()) {
                Some(n) => Ty::Array(Box::new(elem), n),
                None => Ty::Other(format!("[{}; {len}]", elem.label())),
            };
        }
        if name.starts_with('<') {
            return self.projection(name, scope, params, depth).unwrap_or_else(unknown);
        }
        let word = name.split(|c: char| !(c.is_alphanumeric() || c == '_')).next().unwrap_or("");
        if !name.starts_with(|c: char| c.is_alphabetic() || c == '_' || c == ':')
            || matches!(word, "dyn" | "impl" | "fn" | "unsafe" | "extern" | "for" | "_")
        {
            return Ty::Other(name.to_string());
        }
        let args: Vec<Ty> =
            type_args(name).iter().map(|a| self.ty_at(a, scope, params, depth)).collect();
        let head = type_head(name);
        let with = |head: &str, args: &[Ty]| {
            // A type at the root of the crate that is called like a parameter is no use of
            // the parameter.
            let hidden = params.iter().any(|p| p.name == head);
            let head = if hidden { &format!("crate::{head}") } else { head };
            Ty::Other(match args.is_empty() {
                true => head.to_string(),
                false => {
                    format!("{head}<{}>", args.iter().map(Ty::label).collect::<Vec<_>>().join(", "))
                }
            })
        };
        if let Some(rest) = head.strip_prefix("Self::") {
            // `Self::Out` in an `impl` is the type the `impl` sets, in a trait whichever
            // one the type has.
            return match self.scopes[scope].owner {
                Owner::Impl(i) => match self.impls[i].types.get(rest) {
                    Some(t) if self.settled => t.with(&args).unwrap_or_else(unknown),
                    Some(t) => {
                        let known: Vec<Generic> = params.iter().chain(&t.params).cloned().collect();
                        let ty = self.ty_at(&t.ty, self.impls[i].scope, &known, depth + 1);
                        TypeDef { ty, ..t.clone() }.with(&args).unwrap_or_else(unknown)
                    }
                    None => unknown(),
                },
                Owner::Trait(i) => Ty::Other(format!("<Self as {}>::{rest}", self.traits[i].path)),
                Owner::Free => unknown(),
            };
        }
        // `P::Out` of a type parameter.
        let of = head.split_once("::").and_then(|(p, rest)| {
            let of = self.trait_with(p, rest, scope, params)?;
            Some(with(&format!("<{p} as {of}>::{rest}"), &args))
        });
        if let Some(of) = of {
            return of;
        }
        match self.resolve(scope, head, Space::Types) {
            Res::Param => Ty::Other(name.to_string()),
            Res::External(path) => with(&path, &args),
            Res::Item(Item::Alias(i)) => {
                let alias = &self.aliases[i];
                let ty = self.ty_at(&alias.ty, alias.scope, &alias.params, depth + 1);
                match alias.params.len() == args.len() {
                    true => ty.substitute(&|n| {
                        alias.params.iter().position(|p| p.name == n).map(|i| args[i].clone())
                    }),
                    false => unknown(),
                }
            }
            Res::Item(item) => {
                let args = Generic::as_printed(self.params_of(item), args.clone());
                self.item_path(item).map_or_else(unknown, |path| with(path, &args))
            }
            Res::Owner(Owner::Impl(i)) if self.settled => self.impls[i].ty.clone(),
            Res::Owner(Owner::Impl(i)) if head == name => {
                self.ty_at(&self.impls[i].ty, self.impls[i].scope, params, depth + 1)
            }
            Res::Owner(Owner::Trait(_)) => Ty::Other(name.to_string()),
            _ => unknown(),
        }
    }

    /// `<W as Tr>::Out` with what its names mean here: another module can have a `W` and a `Tr` of
    /// its own.
    fn projection(
        &self,
        name: &str,
        scope: ScopeId,
        params: &[Generic],
        depth: usize,
    ) -> Option<Ty> {
        let (of, out) = split_last(name);
        let (of, by) = split_as(of.strip_prefix('<')?.strip_suffix('>')?);
        let by = by?;
        let path = match self.resolve(scope, type_head(by), Space::Types) {
            Res::Item(Item::Trait(t)) => self.traits[t].path.clone(),
            Res::External(path) => path,
            _ => return None,
        };
        let of = self.ty_at(&Ty::parse(of), scope, params, depth).label();
        let args = |text: &str| {
            let args = type_args(text);
            let args: Vec<String> =
                args.iter().map(|a| self.ty_at(a, scope, params, depth).label()).collect();
            if args.is_empty() { String::new() } else { format!("<{}>", args.join(", ")) }
        };
        let (by, own) = (args(by), args(out));
        Some(Ty::Other(format!("<{of} as {path}{by}>::{}{own}", type_head(out))))
    }

    /// The trait that says what `P::Name` is of a type parameter `P`, as far as one of the crate
    /// without arguments does. rustc takes no program where two of them could.
    fn trait_with(
        &self,
        param: &str,
        name: &str,
        scope: ScopeId,
        params: &[Generic],
    ) -> Option<&str> {
        let declared = || self.generics(scope).into_iter().find(|p| p.name == param);
        let of = params.iter().find(|p| p.name == param).or_else(declared)?;
        let named = |b: &TraitRef, scope: ScopeId| match self.resolve(scope, &b.path, Space::Types)
        {
            Res::Item(Item::Trait(t)) if b.args.is_empty() => Some(t),
            _ => None,
        };
        let mut left: Vec<usize> = of.bounds.iter().filter_map(|b| named(b, scope)).collect();
        let mut seen = BTreeSet::new();
        while let Some(t) = left.pop() {
            let def = &self.traits[t];
            if def.types.iter().any(|n| n == name) {
                return def.params.is_empty().then_some(&def.path);
            }
            if seen.insert(t) {
                left.extend(def.supers.iter().filter_map(|b| named(b, def.scope)));
            }
        }
        None
    }

    /// The value of a constant expression, when it is made of numbers, other constants
    /// and the operators between them.
    ///
    /// rustc has accepted the expression, so no step of it overflows and the plain value
    /// is the value.
    pub(crate) fn evaluate(&self, text: &str, scope: ScopeId, params: &[Generic]) -> Option<i128> {
        self.evaluate_at(text, scope, params, 0)
    }

    fn evaluate_at(
        &self,
        text: &str,
        scope: ScopeId,
        params: &[Generic],
        depth: usize,
    ) -> Option<i128> {
        if depth > MAX_DEPTH {
            return None;
        }
        let t = Tokens::read(text).ok()?;
        let mut e = Arithmetic { krate: self, t: &t, at: 0, scope, params, depth };
        let v = e.binary(0)?;
        (e.at == t.list.len()).then_some(v)
    }
}

fn other(space: Space) -> Space {
    match space {
        Space::Types => Space::Values,
        Space::Values => Space::Types,
    }
}

/// Whether a glob over a module of another crate leaves what `name` means alone.
///
/// The standard library's modules declare no second type under a name of the prelude,
/// but for the `Result`s of `io`, `fmt` and `thread`. None has something called `std` in it.
fn harmless(glob: &str, name: &str) -> bool {
    let known = matches!(name, "std" | "core") || name != "Result" && prelude(name).is_some();
    glob.contains("::prelude") || (is_std(glob) && known)
}

/// Whether a module of the library certainly has this name in it.
fn brings(glob: &str, name: &str) -> bool {
    match std_path(glob) {
        // What begins like this is only the names of vectors and of what is done with them.
        Some("arch::x86_64" | "arch::x86") => name.starts_with("__m"),
        Some(module) => {
            HAS.iter().any(|(m, names)| *m == module && names.split(' ').any(|n| n == name))
        }
        None => false,
    }
}

/// Some of what the modules have that are often imported as a whole.
const HAS: [(&str, &str); 14] = [
    ("cell", "Cell Ref RefCell RefMut UnsafeCell"),
    ("collections", "BTreeMap BTreeSet BinaryHeap HashMap HashSet VecDeque"),
    ("cmp", "Eq Ord Ordering PartialEq PartialOrd Reverse"),
    (
        "fmt",
        "Arguments Binary Debug Display Error Formatter LowerExp LowerHex Octal Pointer \
         UpperExp UpperHex Write",
    ),
    (
        "iter",
        "Chain Cloned Copied Cycle DoubleEndedIterator Empty Enumerate ExactSizeIterator \
         Extend Filter FilterMap FlatMap Flatten FromFn FromIterator Fuse FusedIterator \
         Inspect IntoIterator Iterator Map MapWhile Once OnceWith Peekable Product Repeat \
         RepeatWith Rev Scan Skip SkipWhile StepBy Successors Sum Take TakeWhile Zip",
    ),
    ("marker", "Copy PhantomData Send Sized Sync"),
    ("mem", "ManuallyDrop MaybeUninit"),
    (
        "num",
        "NonZero NonZeroI128 NonZeroI16 NonZeroI32 NonZeroI64 NonZeroI8 NonZeroIsize \
         NonZeroU128 NonZeroU16 NonZeroU32 NonZeroU64 NonZeroU8 NonZeroUsize \
         ParseFloatError ParseIntError Saturating TryFromIntError Wrapping",
    ),
    (
        "ops",
        "Add AddAssign BitAnd BitAndAssign BitOr BitOrAssign BitXor BitXorAssign Bound \
         ControlFlow Deref DerefMut Div DivAssign Drop Fn FnMut FnOnce Index IndexMut Mul \
         MulAssign Neg Not Range RangeBounds RangeFrom RangeFull RangeInclusive RangeTo \
         RangeToInclusive Rem RemAssign Shl ShlAssign Shr ShrAssign Sub SubAssign",
    ),
    ("rc", "Rc Weak"),
    (
        "slice",
        "Chunks ChunksExact ChunksExactMut ChunksMut Iter IterMut RChunks RChunksExact \
         RChunksExactMut RChunksMut RSplit RSplitMut RSplitN RSplitNMut Split \
         SplitInclusive SplitInclusiveMut SplitMut SplitN SplitNMut Windows",
    ),
    (
        "str",
        "Bytes CharIndices Chars EncodeUtf16 FromStr Lines MatchIndices Matches \
         ParseBoolError RMatchIndices RMatches RSplit RSplitN RSplitTerminator Split \
         SplitAsciiWhitespace SplitInclusive SplitN SplitTerminator SplitWhitespace \
         Utf8Error",
    ),
    ("sync", "Arc Mutex Once RwLock Weak"),
    (
        "sync::atomic",
        "AtomicBool AtomicI16 AtomicI32 AtomicI64 AtomicI8 AtomicIsize AtomicPtr \
         AtomicU16 AtomicU32 AtomicU64 AtomicU8 AtomicUsize Ordering",
    ),
];

/// A reader of constant expressions.
struct Arithmetic<'a> {
    krate: &'a Crate,
    t: &'a Tokens<'a>,
    at: usize,
    scope: ScopeId,
    params: &'a [Generic],
    depth: usize,
}

impl Arithmetic<'_> {
    /// The binary operator at the cursor, its precedence and its length in tokens.
    fn operator(&self) -> Option<(&'static str, u8, usize)> {
        let two = |c: &str| self.t.text(self.at) == c && self.t.text(self.at + 1) == c;
        Some(match self.t.text(self.at) {
            _ if two("<") => ("<<", 4, 2),
            _ if two(">") => (">>", 4, 2),
            "|" => ("|", 1, 1),
            "^" => ("^", 2, 1),
            "&" => ("&", 3, 1),
            "+" => ("+", 5, 1),
            "-" => ("-", 5, 1),
            "*" => ("*", 6, 1),
            "/" => ("/", 6, 1),
            "%" => ("%", 6, 1),
            _ => return None,
        })
    }

    fn binary(&mut self, floor: u8) -> Option<i128> {
        let mut a = self.cast()?;
        while let Some((op, level, len)) = self.operator().filter(|o| o.1 > floor) {
            self.at += len;
            let b = self.binary(level)?;
            a = match op {
                "|" => a | b,
                "^" => a ^ b,
                "&" => a & b,
                "<<" => a.checked_mul(1i128.checked_shl(u32::try_from(b).ok()?)?)?,
                ">>" => a.checked_shr(u32::try_from(b).ok()?)?,
                "+" => a.checked_add(b)?,
                "-" => a.checked_sub(b)?,
                "*" => a.checked_mul(b)?,
                "/" => a.checked_div(b)?,
                _ => a.checked_rem(b)?,
            };
        }
        Some(a)
    }

    fn cast(&mut self) -> Option<i128> {
        let mut v = self.unary()?;
        while self.t.text(self.at) == "as" {
            let int = Int::of(&Ty::parse(self.t.text(self.at + 1)))?;
            v = int.number(int.bits(v))?;
            self.at += 2;
        }
        Some(v)
    }

    fn unary(&mut self) -> Option<i128> {
        let text = self.t.text(self.at);
        if text == "-" {
            self.at += 1;
            return self.unary()?.checked_neg();
        }
        if text == "(" {
            self.at += 1;
            let v = self.binary(0)?;
            self.at += 1;
            return (self.t.text(self.at - 1) == ")").then_some(v);
        }
        if let Some(v) = integer(text) {
            self.at += 1;
            return Some(v);
        }
        // A path: a constant of this crate, or a bound of an integer type.
        let from = self.at;
        while self.t.ident(self.at).is_some() {
            self.at += 1;
            match self.t.text(self.at) {
                "::" => self.at += 1,
                _ => break,
            }
        }
        let path = self.t.source(from, self.at);
        if path.is_empty() || self.params.iter().any(|p| p.name == path) {
            return None;
        }
        match self.krate.resolve(self.scope, &path, Space::Values) {
            Res::Item(Item::Const(i)) => {
                let c = &self.krate.consts[i];
                return self.krate.evaluate_at(c.init.as_ref()?, c.scope, &[], self.depth + 1);
            }
            Res::Item(_) => return None,
            _ if self.krate.is_in_a_module(self.scope, &path) => return None,
            _ => {}
        }
        let (ty, item) = path.split_once("::")?;
        let int = Int::of(&Ty::parse(ty))?;
        match item {
            "MAX" => int.number(int.max()),
            "MIN" => int.number(int.min()),
            "BITS" => Some(i128::from(int.width())),
            _ => None,
        }
    }
}

/// The value of an integer, `bool`, character or byte literal.
fn integer(text: &str) -> Option<i128> {
    match text {
        "true" => return Some(1),
        "false" => return Some(0),
        _ => {}
    }
    if let Some(c) = text.strip_prefix("b'").or(text.strip_prefix('\'')) {
        let mut chars = c.strip_suffix('\'')?.chars();
        let c = chars.next()?;
        return (c != '\\' && chars.next().is_none()).then_some(u32::from(c) as i128);
    }
    let digits: String = text.chars().filter(|c| *c != '_').collect();
    let (digits, radix) = match digits.get(..2) {
        Some("0x") => (&digits[2..], 16),
        Some("0b") => (&digits[2..], 2),
        Some("0o") => (&digits[2..], 8),
        _ => (&digits[..], 10),
    };
    let end = digits.find(|c: char| !c.is_digit(radix)).unwrap_or(digits.len());
    let suffix = &digits[end..];
    let typed = suffix.is_empty() || Int::of(&Ty::parse(suffix)).is_some();
    i128::from_str_radix(&digits[..end], radix).ok().filter(|_| typed)
}
