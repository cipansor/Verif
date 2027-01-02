//! Where the items of a crate are, by their names.
//!
//! A look-up that reads every item takes as long as the crate is big, and there is one for each
//! call: a crate of twice the size would take four times as long. Everything here is only a
//! first choice. What is found under a name may still be another item, and is compared in full.

use crate::mir::parse::Ty;
use crate::mir::parse::path::{is_std_alias, std_path, tail, type_head};
use crate::mir::spec::contract::FnContract;
use crate::mir::spec::krate::{
    By, Crate, Glob, ImplDef, Item, Library, Named, Owner, Place, SourceFn, TraitId,
};
use std::collections::{BTreeMap, BTreeSet};

/// Numbers of items by their names, and by what they belong to. Each list is in the order of
/// the source.
#[derive(Clone, Debug, Default)]
pub(crate) struct Index {
    /// By each end of their paths: `a::b::S` is under `S`, `b::S` and `a::b::S`.
    types: BTreeMap<String, Vec<Item>>,
    traits: BTreeMap<String, Vec<usize>>,
    consts: BTreeMap<String, Vec<usize>>,
    /// By the last name alone.
    fns: BTreeMap<String, Vec<usize>>,
    fns_in: BTreeMap<Owner, Vec<usize>>,
    consts_in: BTreeMap<Owner, Vec<usize>>,
    /// Every `impl`, and those of no trait, of each trait of the crate, and of each other one
    /// by its last name.
    impls: ByKind,
    own: ByKind,
    of_a_trait: BTreeMap<usize, ByKind>,
    of_another: BTreeMap<String, ByKind>,
    /// Those of a trait that is not known.
    unknown: Vec<usize>,
    /// Those of a trait of another crate, which is not the library.
    others: Vec<usize>,
    /// What has another name where it is imported.
    renamed: BTreeSet<String>,
    /// What is imported by a name of its own that need not be of the standard library.
    brought_in: BTreeSet<String>,
    /// Whether another crate can have brought in names that are not said.
    any_brought_in: bool,
    invariants: bool,
    /// The name of a type that is also one of a primitive type.
    primitive: Option<String>,
}

/// What `alloc` has and `core` does not.
const ONLY_IN_ALLOC: [&str; 22] = [
    "Arc",
    "BTreeMap",
    "BTreeSet",
    "BinaryHeap",
    "Box",
    "Cow",
    "FromUtf16Error",
    "FromUtf8Error",
    "Global",
    "LinkedList",
    "Rc",
    "String",
    "ToOwned",
    "ToString",
    "Vec",
    "VecDeque",
    "Wake",
    "Weak",
    "box_new",
    "exchange_malloc",
    "format",
    "from_elem",
];

/// What `std` has and the other two do not.
const ONLY_IN_STD: [&str; 21] = [
    "BufRead",
    "BufReader",
    "BufWriter",
    "Condvar",
    "DefaultHasher",
    "File",
    "HashMap",
    "HashSet",
    "Instant",
    "LazyLock",
    "Mutex",
    "Once",
    "OnceLock",
    "Path",
    "PathBuf",
    "RandomState",
    "Read",
    "RwLock",
    "SystemTime",
    "SystemTimeError",
    "ThreadId",
];

/// `impl`s by the kind of their type.
type ByKind = BTreeMap<String, Vec<usize>>;

/// The kind of a parameter, which any type can stand for, and of a type that was not found.
const ANY: &str = "";

/// A path and each end of it.
fn ends(path: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(path), |p| Some(p.split_once("::")?.1))
}

fn found<'i, T>(of: &'i BTreeMap<String, Vec<T>>, name: &str) -> &'i [T] {
    of.get(name).map_or(&[], Vec::as_slice)
}

impl Crate {
    /// Find everything once. The types in it have to be resolved.
    pub(super) fn index(&mut self) {
        let is_type = |n: &Named| {
            matches!(n.item, Item::Struct(_) | Item::Enum(_) | Item::Union(_) | Item::Alias(_))
        };
        let types =
            self.scopes.iter().flat_map(|s| &s.names).filter(|(_, n)| n.iter().any(is_type));
        let primitive = |n: &str| !matches!(Ty::parse(n), Ty::Other(_));
        let mut out = Index {
            invariants: self.structs.iter().any(|s| s.invariant.is_some()),
            primitive: types.map(|(n, _)| n).find(|n| primitive(n)).cloned(),
            ..Index::default()
        };
        let structs = self.structs.iter().enumerate().map(|(i, d)| (&d.path, Item::Struct(i)));
        let enums = self.enums.iter().enumerate().map(|(i, d)| (&d.path, Item::Enum(i)));
        let unions = self.unions.iter().enumerate().map(|(i, p)| (p, Item::Union(i)));
        for (path, item) in structs.chain(enums).chain(unions) {
            for end in ends(path) {
                out.types.entry(end.to_string()).or_default().push(item);
            }
        }
        for (i, t) in self.traits.iter().enumerate() {
            for end in ends(&t.path) {
                out.traits.entry(end.to_string()).or_default().push(i);
            }
        }
        for (i, f) in self.fns.iter().enumerate() {
            out.fns.entry(f.name.clone()).or_default().push(i);
            out.fns_in.entry(f.owner).or_default().push(i);
        }
        for (i, c) in self.consts.iter().enumerate() {
            for end in ends(&c.path) {
                out.consts.entry(end.to_string()).or_default().push(i);
            }
            out.consts_in.entry(c.owner).or_default().push(i);
        }
        let renamed = self.scopes.iter().flat_map(|s| &s.uses).filter_map(|u| {
            let from = u.path.last()?;
            u.name.as_ref().is_some_and(|n| n != from).then(|| from.clone())
        });
        out.renamed = renamed.collect();
        let is_std = |path: Option<&str>| matches!(path, Some("std" | "core" | "alloc"));
        for u in self.scopes.iter().flat_map(|s| &s.uses) {
            if let (Some(n), false) = (&u.name, is_std(u.path.first().map(String::as_str))) {
                out.brought_in.insert(n.clone());
            }
            out.any_brought_in |= match &u.glob {
                Glob::Unknown => true,
                Glob::External(path) => !is_std(path.split("::").next()),
                Glob::Pending => u.name.is_none(),
                Glob::Module(_) | Glob::Variants => false,
            };
        }
        out.any_brought_in |= self.uses_macros_of_another;
        self.index = out;
        // What kind a type is depends on which types there are.
        for i in 0..self.impls.len() {
            let b = &self.impls[i];
            let kind = match &b.ty {
                Ty::Other(n) if b.params.iter().any(|p| p.name == *n) => ANY.to_string(),
                Ty::Other(n) if self.is_not_found(type_head(n)) => ANY.to_string(),
                ty => self.kind(ty),
            };
            let id = b.of.as_ref().map(|of| of.id.clone());
            let index = &mut self.index;
            index.impls.entry(kind.clone()).or_default().push(i);
            let of = match id {
                None => &mut index.own,
                Some(TraitId::Local(t)) => index.of_a_trait.entry(t).or_default(),
                Some(TraitId::External(path)) => {
                    if std_path(&path).is_none() {
                        index.others.push(i);
                    }
                    index.of_another.entry(tail(&path).to_string()).or_default()
                }
                Some(TraitId::Unknown) => {
                    index.unknown.push(i);
                    continue;
                }
            };
            of.entry(kind).or_default().push(i);
        }
    }

    /// Whether a name may be of a type that the crate declares, and it is not certain of which.
    fn is_not_found(&self, name: &str) -> bool {
        match self.type_named(name) {
            Ok(Some(_)) => false,
            // One of another crate can be an alias, or have another name there.
            Ok(None) => std_path(name).is_none_or(|path| {
                let old = |of: &str| tail(path).len() > of.len() && tail(path).starts_with(of);
                is_std_alias(path) || old("NonZero") || old("Atomic")
            }),
            Err(()) => true,
        }
    }

    /// What two types have in common if one can be the other, whatever their parameters are.
    fn kind(&self, ty: &Ty) -> String {
        match ty {
            Ty::Array(..) => "[;]".into(),
            Ty::Slice(_) => "[]".into(),
            Ty::Tuple(_) => "()".into(),
            Ty::Ref { .. } => "&".into(),
            Ty::Ptr { .. } => "*".into(),
            Ty::Other(n) if n.starts_with('[') => "[;]".into(),
            Ty::Other(n) => match self.type_named(type_head(n)) {
                Ok(Some((path, _))) => format!("crate::{path}"),
                Ok(None) => tail(type_head(n)).to_string(),
                Err(()) => "?".into(),
            },
            // It has no parts.
            ty => ty.label(),
        }
    }

    /// Whether two types are of one kind, and it is known of which.
    pub(crate) fn is_one_kind(&self, a: &Ty, b: &Ty) -> bool {
        let kind = self.kind(a);
        kind != "?" && kind == self.kind(b)
    }

    /// The declaration of a type that `path` names: `Ok(None)` when it fits none, `Err` when it
    /// fits more than one.
    ///
    /// rustc prints a type by the shortest end of its path that is unique in the crate,
    /// so a path is the declaration whose whole path it is, or else the one it ends.
    ///
    /// A `Vec` in a crate that has no `alloc` is of a crate that nothing is known of. That is
    /// an `Err` too.
    pub(crate) fn type_named(&self, path: &str) -> Result<Option<(&str, Item)>, ()> {
        // The source reader writes `crate::T` for a `T` that is not the parameter `T`.
        let (path, whole) = match path.strip_prefix("crate::") {
            Some(p) => (p, true),
            None => (path, false),
        };
        let only = |same: bool| {
            let mut hits = self.types_ending(path).filter(|(p, _)| (*p == path) == same);
            match (hits.next(), hits.next()) {
                (first, None) => Ok(first),
                _ => Err(()),
            }
        };
        match only(true)? {
            Some(hit) => Ok(Some(hit)),
            None if whole || self.whole || std_path(path).is_some() => Ok(None),
            None => match only(false)? {
                None if self.is_of_another(path) => Err(()),
                hit => Ok(hit),
            },
        }
    }

    /// Whether a name that is printed without a path, and that the crate does not declare, is of
    /// another crate, although the standard library has one that is called so.
    ///
    /// rustc prints an item of any crate that this one depends on by its name alone, as long as
    /// there is one of that name in all of them. A crate with `#![no_std]` depends on neither
    /// `std` nor `alloc`, so what is called `Vec` there is not the library's.
    pub(crate) fn is_of_another(&self, name: &str) -> bool {
        let Library { no_std, has_std, has_alloc } = self.library;
        let has_std = has_std || !no_std;
        !has_std && (ONLY_IN_STD.contains(&name) || !has_alloc && ONLY_IN_ALLOC.contains(&name))
    }

    /// The structs, enums and unions whose paths are this one or end in it, with their paths.
    pub(crate) fn types_ending(&self, path: &str) -> impl Iterator<Item = (&str, Item)> {
        found(&self.index.types, path).iter().map(|&item| {
            let path = match item {
                Item::Struct(i) => &self.structs[i].path,
                Item::Enum(i) => &self.enums[i].path,
                Item::Union(i) => &self.unions[i],
                _ => unreachable!("it is a type"),
            };
            (path.as_str(), item)
        })
    }

    /// The traits whose paths are this one or end in it.
    pub(crate) fn traits_ending(&self, path: &str) -> &[usize] {
        found(&self.index.traits, path)
    }

    /// The constants whose paths are this one or end in it.
    pub(crate) fn consts_ending(&self, path: &str) -> &[usize] {
        found(&self.index.consts, path)
    }

    /// The functions of a name.
    pub(crate) fn fns_named(&self, name: &str) -> &[usize] {
        found(&self.index.fns, name)
    }

    /// What a report calls a function.
    pub(crate) fn label(&self, f: &SourceFn) -> String {
        match f.owner {
            Owner::Impl(i) => format!("{}::{}", self.impls[i].label, f.name),
            _ => f.path.clone(),
        }
    }

    /// The functions of an `impl` or a trait, or of neither.
    pub(crate) fn fns_in(&self, owner: Owner) -> &[usize] {
        self.index.fns_in.get(&owner).map_or(&[], Vec::as_slice)
    }

    /// The function of this name in an `impl` or a trait.
    pub(crate) fn fn_in(&self, owner: Owner, name: &str) -> Option<usize> {
        self.fns_in(owner).iter().copied().find(|&i| self.fns[i].name == name)
    }

    /// The constants of an `impl` or a trait, or of neither.
    pub(crate) fn consts_in(&self, owner: Owner) -> &[usize] {
        self.index.consts_in.get(&owner).map_or(&[], Vec::as_slice)
    }

    /// The constant of this name in an `impl` or a trait.
    pub(crate) fn const_in(&self, owner: Owner, name: &str) -> Option<usize> {
        self.consts_in(owner).iter().copied().find(|&i| tail(&self.consts[i].path) == name)
    }

    /// The name of a type of the crate that a dump prints like a primitive one.
    pub(crate) fn like_a_primitive(&self) -> Option<&str> {
        self.index.primitive.as_deref()
    }

    /// Whether some struct has an invariant.
    pub(crate) fn has_invariants(&self) -> bool {
        self.index.invariants
    }

    /// Whether the invariant of a struct is one that was found.
    pub(crate) fn is_found(&self, path: &str) -> bool {
        self.structs.iter().any(|s| s.path == path && s.by == By::Search && s.invariant.is_some())
    }

    /// Say what the invariant of a struct is that nobody wrote one for, and whose word that is.
    pub(crate) fn set_invariant(&mut self, of: usize, says: Vec<String>, by: By) {
        let contract = FnContract { invariants: says, ..FnContract::default() };
        let said = !contract.invariants.is_empty();
        let item = &mut self.structs[of];
        (item.invariant, item.by) = (said.then(|| (contract, Place::default())), by);
        self.index.invariants = self.structs.iter().any(|s| s.invariant.is_some());
    }

    /// Whether a function can do nothing undefined by itself: there is no `unsafe` in it, and it
    /// calls no macro that could have one in what it makes.
    pub(crate) fn is_safe_throughout(&self, f: &SourceFn) -> bool {
        const KNOWN: [&str; 30] = [
            "assert",
            "assert_eq",
            "assert_ne",
            "cfg",
            "column",
            "concat",
            "dbg",
            "debug_assert",
            "debug_assert_eq",
            "debug_assert_ne",
            "env",
            "eprint",
            "eprintln",
            "file",
            "format",
            "format_args",
            "include_bytes",
            "include_str",
            "line",
            "matches",
            "module_path",
            "option_env",
            "panic",
            "print",
            "println",
            "stringify",
            "unreachable",
            "vec",
            "write",
            "writeln",
        ];
        let is_known = |path: &String| {
            let name = match path.rsplit_once("::") {
                Some(("std" | "core" | "alloc", name)) => name,
                Some(_) => return false,
                // Another one can have been imported by that name.
                None if self.index.any_brought_in => return false,
                None if self.macros.contains(path) || self.index.brought_in.contains(path) => {
                    return false;
                }
                None => path,
            };
            KNOWN.binary_search(&name).is_ok()
        };
        !f.says_unsafe && f.calls.iter().all(is_known)
    }

    /// Whether something is called by another name where it is imported.
    pub(crate) fn renames(&self, name: &str) -> bool {
        self.index.renamed.contains(name)
    }

    /// The `impl`s of a trait of which it is not known which one that is.
    pub(crate) fn impls_of_unknown(&self) -> &[usize] {
        &self.index.unknown
    }

    /// The `impl`s of a trait of another crate than the library's.
    pub(crate) fn impls_of_others(&self) -> &[usize] {
        &self.index.others
    }

    /// Every `impl` of a trait of the crate.
    pub(crate) fn impls_of(&self, t: usize) -> impl Iterator<Item = &ImplDef> {
        self.impls_numbered(t).into_iter().map(|i| &self.impls[i])
    }

    /// Their numbers.
    pub(crate) fn impls_numbered(&self, t: usize) -> Vec<usize> {
        self.all(self.index.of_a_trait.get(&t))
    }

    /// Those of a trait of another crate, by its last name.
    pub(crate) fn impls_of_another(&self, name: &str) -> Vec<usize> {
        self.all(self.index.of_another.get(name))
    }

    /// Those of no trait that have a function or a constant of this name.
    pub(crate) fn own_impls_with(&self, name: &str) -> Vec<usize> {
        let fns = self.fns_named(name).iter().map(|&i| self.fns[i].owner);
        let consts = self.consts_ending(name).iter().map(|&i| self.consts[i].owner);
        let block = |owner| match owner {
            Owner::Impl(i) if self.impls[i].of.is_none() => Some(i),
            _ => None,
        };
        let all: BTreeSet<usize> = fns.chain(consts).filter_map(block).collect();
        all.into_iter().collect()
    }

    fn all(&self, of: Option<&ByKind>) -> Vec<usize> {
        let mut all: Vec<usize> =
            of.into_iter().flat_map(|k| k.values().flatten()).copied().collect();
        all.sort_unstable();
        all
    }

    /// The `impl`s that can be for a type.
    pub(crate) fn impls_for(&self, of: ImplOf<'_>, ty: &Ty) -> Vec<usize> {
        let of = match of {
            ImplOf::Whatever => Some(&self.index.impls),
            ImplOf::Nothing => Some(&self.index.own),
            ImplOf::Trait(t) => self.index.of_a_trait.get(&t),
            ImplOf::Another(name) => self.index.of_another.get(name),
        };
        let of = |kind: &str| of.and_then(|of| of.get(kind)).into_iter().flatten().copied();
        let mut all: Vec<usize> = of(&self.kind(ty)).chain(of(ANY)).collect();
        all.sort_unstable();
        all
    }
}

/// What `impl`s are of.
#[derive(Clone, Copy)]
pub(crate) enum ImplOf<'n> {
    /// Of any trait or of none.
    Whatever,
    Nothing,
    /// A trait of the crate.
    Trait(usize),
    /// Another one, by its last name.
    Another(&'n str),
}
