//! Every contract a crate carries, and which one a body answers to.

use crate::mir::spec::args::ArgRename;
use crate::mir::spec::contract::{FnContract, ParamSlot};
use crate::mir::spec::layout::{EnumDef, StructDef, struct_lookup};
use crate::mir::spec::scopes::{impl_file, impl_location};
use std::collections::{BTreeMap, BTreeSet};

/// An `impl` block's header.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImplBlock {
    /// Its own generic parameters. One of these in `ty` stands for every type; any
    /// other name there is one type.
    pub params: Vec<String>,
    /// The type it is written for, as the source spells it.
    pub ty: String,
    /// The module it stands in, from which `ty` is spelled.
    pub module: String,
}

/// Every function's contract, keyed by function name.
#[derive(Clone, Debug, Default)]
pub struct Specs {
    /// Contracts keyed by function name. A function with no entry has no
    /// contract, which means "check panic freedom on every input" rather than
    /// "skip it".
    pub by_fn: BTreeMap<String, FnContract>,
    /// Keys whose contract was declared more than once -- two `#[cfg]`-alternative
    /// modules that share a name (Rust compiles exactly one; the inliner reads both).
    /// Such a contract is *refused* by [`Self::contract_for_fn`] rather than silently
    /// applying the inactive module's claim: reading the inactive one was a false
    /// proof (a weaker claim) or a false refutation (a stronger one).
    pub ambiguous: BTreeSet<String>,
    /// The combined source text this `Specs` was read from -- the root file with
    /// every external module inlined. This is the *contract input*, and it is what
    /// the proof cache fingerprints: a module's contract lives here and not in the
    /// root source or the MIR, so keying on the root source alone would let a
    /// contract-only edit in a module reuse a stale verdict (a false proof). Empty
    /// for a `Specs` built by [`extract`](crate::mir::spec::extract) directly (tests), which have no cache.
    pub snapshot: String,
    /// Struct layouts read from the same source, keyed by struct name.
    ///
    /// A contract that names a field (`c.lo`) needs two things the MIR dump does
    /// not carry: which *index* that name is (declaration order), and the field's
    /// width and signedness. The dump prints `_1: &Config` and nothing about
    /// `Config`, so the layout has to come from the source — the same place the
    /// contract text itself comes from, which keeps the two consistent by
    /// construction. A struct with no entry here has no readable fields, and a
    /// contract naming one is refused rather than guessed.
    ///
    /// A struct declared inside a `mod` is keyed by its *module-qualified* path
    /// (`m::Outer`), with the bare name also inserted when it is unique
    /// crate-wide. Two modules that each declare `Outer` must not share one
    /// layout: the drop-glue check would read whichever `Outer` was inserted last,
    /// and if that one is glue-free a panicking field destructor disappears from
    /// the proof. Lookups go through [`Specs::struct_of`], which prefers the
    /// qualified key and falls back to the bare one.
    pub structs: BTreeMap<String, StructDef>,
    /// Enum layouts read from the same source, keyed by enum name.
    ///
    /// An enum argument has no width of its own, but its *tag* does, and the
    /// `switchInt` a `match` lowers to compares that tag against the variant
    /// indices. Those indices are not in the MIR dump -- it prints `_2 =
    /// discriminant(_1)` and `switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2]`,
    /// which is a number per arm and no name at all. So the same reasoning as
    /// [`Specs::structs`] applies: the layout has to come from the source, and a
    /// contract naming a variant is refused rather than guessed at when it is not
    /// there.
    pub enums: BTreeMap<String, EnumDef>,
    /// The names of `const` items declared at *module* scope (outside any `fn`
    /// body), read from the source.
    ///
    /// The MIR dump prints a crate-level `const` and a function-local one
    /// identically (`const L: u8 = const 3_u8;`), so the definition alone cannot
    /// say which it is. A crate-level item is *used* bare (`const L`) while a
    /// local one is used qualified (`const f::L`), and that use site is the usual
    /// tell -- but a crate-level item a contract names and the body never uses has
    /// no use site at all, so it would be dropped and the contract left
    /// unreadable. This set is the second tell: a name declared here is
    /// module-scoped and its bare definition must be kept. See
    /// [`crate_level_consts`](crate::mir::spec::crate_level_consts) and `parse::parse_program_scoped`.
    pub crate_consts: BTreeSet<String>,
    /// The names of `const` generic parameters declared anywhere in the source.
    ///
    /// A `const` generic parameter's *uses* print as a bare `const N`, the same
    /// spelling a crate-level item's use site gets, so the whole-crate bare-use
    /// heuristic would keep a function-local `const N` under a bare program-wide
    /// key and let an unrelated contract resolve `N` to that local's value -- a
    /// false proof. This set is what the parser subtracts from the bare uses. See
    /// [`const_generic_params`](crate::mir::spec::const_generic_params).
    pub const_generics: BTreeSet<String>,
    /// The owner type of each `impl` block, keyed by the 1-based `(line, column)`
    /// of its `impl` keyword -- the same location rustc prints in a method's
    /// definition name `<impl at FILE:L:C: L:C>::m`.
    ///
    /// The dump's method name identifies the `impl` by location and names no
    /// type; without this map there is no way to tell `A::value` from `B::value`
    /// (a lost proof: each is checked against the other's contract) or a local
    /// `impl Foo::from` from an external `u16::from` (a false proof: a call to the
    /// external function is answered by the local body). See `line_scopes`.
    pub impl_owners: BTreeMap<(usize, usize), String>,
    /// What each `impl` block is written for, keyed as [`Self::impl_owners`].
    pub impls: BTreeMap<(usize, usize), ImplBlock>,
    /// The *trait* each `impl` block implements, keyed by the same location as
    /// [`Self::impl_owners`]. Absent for an inherent `impl`, which is the common
    /// case. The value is the trait's *path* as written (`From`,
    /// `std::convert::From`), not just its last segment.
    ///
    /// This is the second half of telling a local `impl From<u8> for u16` from the
    /// standard library's: both print a call as `<u16 as From<u8>>::from` when the
    /// local `From` is in scope, and both have owner `u16`, so the *owner alone
    /// cannot separate them*. The trait path can, because the compiler qualifies
    /// the library trait in the call it resolved there
    /// (`<u16 as std::convert::From<u8>>::from`) and the local impl's bare `From`
    /// is not a suffix of that. See `impl_trait` and the executor's
    /// `resolve_callee`.
    pub impl_traits: BTreeMap<(usize, usize), String>,
    /// The *trait arguments* each `impl` block instantiates, keyed as
    /// [`Self::impl_traits`] and holding them as written (`u8` for
    /// `impl From<u8> for u16`). Absent for an inherent `impl` or a trait with no
    /// arguments.
    ///
    /// Path and owner cannot separate the library's `From<u8> for u16` from a local
    /// `From<Local> for u16`; both have owner `u16` and both answer the method tail
    /// `from`. The instantiation is what separates them, so a call to one is not
    /// answered from the other's body. See `impl_trait_args` and the executor's
    /// `resolve_callee`.
    pub impl_trait_args: BTreeMap<(usize, usize), String>,
    /// The traits the crate itself declares, as module-qualified paths: `From` for
    /// a crate-root trait, `m::Trait` for one inside `mod m`.
    ///
    /// rustc prints a trait in a call as its *shortest crate-unique* path, so a
    /// bare `Trait` in a dump names this crate's crate-root trait only when the
    /// crate declares no other trait of that name. Without this set a bare call
    /// name cannot be told apart from an unrelated same-named trait in another
    /// module, and a suffix match would let the wrong `impl` answer -- a false
    /// proof. See the executor's `trait_candidate_admits`.
    pub declared_traits: BTreeSet<String>,
    /// Contracts on methods, keyed by `(impl line, impl column, method name)`.
    ///
    /// A method's contract cannot live in [`Self::by_fn`] under its bare name: two
    /// `impl` blocks may each declare a `value`, and one entry would silently
    /// overwrite the other, so one method's body would be checked against the
    /// other's claim. The location disambiguates them, exactly as it does in the
    /// dump. [`Self::by_fn`] keeps free functions (whose bare name is unique
    /// within a file); a method is recorded here instead.
    pub by_method: BTreeMap<(usize, usize, String), FnContract>,
    /// Contracts on *trait method declarations*, keyed by `Trait::method` with the
    /// trait's module-qualified path (`Bump::bump`, `m::Bump::bump`).
    ///
    /// A declaration has no body, so rustc emits no MIR for it and it can never be
    /// a verification target on its own. Its contract is a promise the trait's
    /// *implementations* inherit, so it is checked on each impl rather than on the
    /// declaration.
    ///
    /// It must not live in [`Self::by_fn`], and that is not a filing preference:
    /// `by_fn` keys are matched by *unique path suffix*, so a key `Bump::bump`
    /// answers a lookup for a free function named `bump` -- a different item. A
    /// free `fn bump() -> u8 { 9 }` would then be checked against the trait's
    /// `ensures: ret == 9`, pass, and be reported as `Bump::bump: Verified`, which
    /// reads as "the trait's promise is discharged" when in fact *no* implementation
    /// was ever checked. A separate table is what keeps the two apart.
    pub by_trait: BTreeMap<String, FnContract>,
    /// The contracted functions declared with *no body* -- an `extern` block item,
    /// or a trait-free `fn …;`.
    ///
    /// Such a declaration has no MIR by construction, so it can never be a target,
    /// and its contract is *assumed* at each call instead (the modular case the
    /// executor's `CalleeEnv` answers). That is not a lost proof, so it must not be
    /// reported `missing` like a contract whose body was expected and not found --
    /// a file whose only external call verified was nevertheless `is_clean() ==
    /// false`, which is the false alarm that trains a reader to ignore the report.
    /// Recorded here so the report can tell the two apart.
    pub bodyless: BTreeSet<String>,
    /// Maps each 1-based line of [`Self::snapshot`] to the original `(file, line)` it
    /// came from, with `line == 0` for a synthetic line the inliner introduced (the
    /// `mod name {` / `}` wrapper, or a preserved trailing comment). The snapshot is a
    /// *flattened* view of a multi-file crate, so a method's `impl` gets a synthetic
    /// snapshot line that does not match rustc's original `impl at FILE:L:C`; this map
    /// lets [`Self::original_loc`] recover the original `(file, line)` so a method
    /// contract pairs with its body and a SARIF finding points at the module file a
    /// reviewer opened. Empty for a `Specs` built by [`extract`](crate::mir::spec::extract) directly (single
    /// file), where snapshot line == original line.
    pub line_map: Vec<(std::path::PathBuf, usize)>,
}

/// Whether two paths name the same file. A literal match wins; otherwise the paths are
/// canonicalised, so the same file spelled two ways (relative vs absolute, a `./` prefix)
/// compares equal while two *different* files that share a basename do not. A path that
/// cannot be canonicalised (it does not exist) only matches its literal spelling.
pub(crate) fn same_file(a: &std::path::Path, b: &std::path::Path) -> bool {
    if a == b {
        return true;
    }
    if let (Ok(x), Ok(y)) = (a.canonicalize(), b.canonicalize()) {
        if x == y {
            return true;
        }
    }
    // rustc prints a crate-unique file by its *bare* name. A bare filename on one side
    // therefore names the same file as the other side's path when the basenames agree.
    // Two full paths that merely share a basename are different files and must NOT match
    // (that is the same-basename cross-match this guard exists to prevent).
    let bare = |p: &std::path::Path| p.parent().is_none_or(|d| d.as_os_str().is_empty());
    (bare(a) || bare(b)) && a.file_name() == b.file_name()
}

/// Like [`same_file`] but WITHOUT the bare-basename fallback: true only for the same
/// path or a canonicalising match. Used where a loose basename match could pair one
/// body with another file's contract at the same coordinates.
pub(crate) fn same_file_exact(a: &std::path::Path, b: &std::path::Path) -> bool {
    if a == b {
        return true;
    }
    matches!((a.canonicalize(), b.canonicalize()), (Ok(x), Ok(y)) if x == y)
}

impl Specs {
    /// The original `(file, line)` a 1-based snapshot line came from, if known.
    /// Returns `(None, line)` for a synthetic line (a `mod name {` wrapper) or for a
    /// `Specs` with no line map (built by [`extract`](crate::mir::spec::extract) directly, where the snapshot *is*
    /// the file and snapshot line == original line).
    pub fn original_loc(&self, line: usize) -> (Option<std::path::PathBuf>, usize) {
        if line >= 1 {
            if let Some((f, l)) = self.line_map.get(line - 1) {
                if *l != 0 {
                    return (Some(f.clone()), *l);
                }
            }
        }
        (None, line)
    }

    /// The 1-based snapshot line whose original `(file, line)` matches, if known. The
    /// map is injective on `(file, line)` (the inliner emits each source line once), so
    /// at most one line matches -- the snapshot line is a unique handle for an original
    /// location.
    fn snapshot_line_for(&self, file: Option<&str>, line: usize) -> Option<usize> {
        // Use the SAME path-ranking as `resolve_targets`: prefer a unique exact/canonical
        // match, accept a unique bare-basename fallback, and REFUSE an ambiguous match.
        // `.position`-style "first match" let a same-basename file at the same line supply
        // the wrong contract, so the selected body was checked against another file's line
        // (a false proof). The map's file and rustc's `impl at FILE` share the root
        // spelling, so the exact match normally wins; ambiguity is a refusal, never a guess.
        let w = std::path::Path::new(file?);
        let exact: Vec<usize> = self
            .line_map
            .iter()
            .enumerate()
            .filter(|(_, (f, l))| *l == line && same_file_exact(f.as_path(), w))
            .map(|(i, _)| i + 1)
            .collect();
        if let Some(&first) = exact.first() {
            // Two `#[path]` inclusions of one file give it two line-map entries at the
            // same line; both are the same canonical file (a `same_file_exact` match),
            // so their contracts are identical -- pick either rather than refusing,
            // which would drop the contract and verify with no postcondition.
            return Some(first);
        }
        let loose: Vec<usize> = self
            .line_map
            .iter()
            .enumerate()
            .filter(|(_, (f, l))| *l == line && same_file(f.as_path(), w))
            .map(|(i, _)| i + 1)
            .collect();
        if loose.len() == 1 { Some(loose[0]) } else { None }
    }

    /// The *snapshot* `(line, col)` of the `impl` a MIR function name names, translating
    /// rustc's original `impl at FILE:L:C` line through the line map. `None` when the
    /// name is not a method, or when a multi-file map has no entry for that line. For a
    /// single-file `Specs` (empty map) the original line *is* the snapshot line.
    pub fn snapshot_impl_loc(&self, name: &str) -> Option<(usize, usize)> {
        let (orig_line, col) = impl_location(name)?;
        if self.line_map.is_empty() {
            return Some((orig_line, col));
        }
        let snap = self.snapshot_line_for(impl_file(name), orig_line)?;
        Some((snap, col))
    }
    /// The contract attached to `name`, if the source declared one.
    ///
    /// Only free functions are looked up: a method's contract is keyed by its
    /// `impl`'s location, so [`Self::resolve`] is the entry point that takes the
    /// MIR name. This stays for callers that already know they hold a bare name.
    pub fn get(&self, name: &str) -> Option<&FnContract> {
        self.by_fn.get(name)
    }

    /// The exact or suffix `by_fn` key `name` resolves to *if* it was declared twice
    /// (a `#[cfg]`-alternative). `None` when the name is unambiguous.
    pub(super) fn ambiguous_key<'a>(&'a self, name: &str) -> Option<&'a str> {
        // A *bare* MIR name cannot tell a crate-root `f` from a `#[cfg]`-alternative
        // module's `platform::f` that rustc shortened to `f` (it shortens when the module
        // fn is the only compiled one). So ANY ambiguous key whose `::`-tail is `name`
        // makes `name` unidentifiable -- refuse it, exact match or not. Refusing a
        // genuinely separate crate-root `f` is a safe lost proof; pairing it with the
        // wrong body (an active `platform::f` shortened to `f`) would be a false proof.
        if let Some((k, _)) = self.by_fn.get_key_value(name) {
            if self.ambiguous.contains(k) {
                return Some(k);
            }
        }
        self.by_fn
            .keys()
            .find(|k| is_path_suffix(k.as_str(), name) && self.ambiguous.contains(k.as_str()))
            .map(|s| s.as_str())
    }

    /// The contract for a function whose MIR definition name is `name`.
    ///
    /// The name is rustc's: a free function's path-qualified name (`f`, `a::f`,
    /// `f::g`), a trait default's `T::value`, or a method's
    /// `<impl at FILE:L:C: L:C>::m`. A method's contract is found by that
    /// `(line, column)` and the method's tail -- never by the tail alone, because
    /// two `impl` blocks may each declare `m` and a tail match would then hand one
    /// method the other's contract (a lost proof: a true postcondition refuted, or
    /// worse, a false one proved).
    ///
    /// A non-method contract is keyed by its *full source path* (see
    /// [`Specs::by_fn`]). rustc prints a definition by the shortest crate-unique
    /// path suffix, so the printed name is either the full path or a `::`-aligned
    /// tail of it: `f` when the name is unique crate-wide, `a::f` when two modules
    /// each declare `f`, `T::value` for a trait default. The match is exact first
    /// (so `a::f` and `b::a::f` stay apart -- rustc prints both in full once they
    /// collide), then a unique suffix. An ambiguous suffix is *refused*, not
    /// guessed: a wrong pairing is a lost or false proof, whereas a refusal makes
    /// the caller report the contract `missing`, which is visible.
    ///
    /// Matching only the exact name left every nested item's contract unresolved,
    /// and an unresolved contract is not a refusal: `verify_function` builds its
    /// precondition and postcondition from `contract`, so a missing one means
    /// `requires: true` and *no* `ensures` -- a function with a false postcondition
    /// was reported verified with zero obligations, the body never checked at all.
    pub fn resolve(&self, name: &str) -> Option<&FnContract> {
        if let Some(c) = self.by_fn.get(name) {
            return Some(c);
        }
        if let Some(loc) = self.snapshot_impl_loc(name) {
            let tail = name.rsplit("::").next()?;
            if let Some(c) = self.by_method.get(&(loc.0, loc.1, tail.to_string())) {
                return Some(c);
            }
            // No contract on the impl itself. The trait's *declaration* may carry
            // one, and an implementation inherits it: that is what a trait contract
            // means. Without this an impl of a contracted trait was checked against
            // nothing at all, and the trait's promise was reported `missing` with no
            // hint that an impl existed to carry it. See [`Self::by_trait`].
            return self.trait_contract(loc.0, loc.1, tail);
        }
        // A path-qualified non-method name (`a::f`, `T::value`): the contract may
        // be keyed by that exact path, or by a longer path it is a suffix of.
        // Collect every suffix match and take it only when it is unique.
        let mut hit: Option<&FnContract> = None;
        let mut count = 0usize;
        for (key, c) in &self.by_fn {
            if is_path_suffix(key, name) {
                hit = Some(c);
                count += 1;
            }
        }
        if count == 1 { hit } else { None }
    }

    /// The struct layout for a type name, qualified-first.
    ///
    /// `name` is a `Ty::Other` spelling, which may be module-qualified
    /// (`m::Outer`), carry generic arguments (`Vec<u8>`), or be bare. The lookup
    /// tries, in order:
    ///
    /// 1. the full name as written (`m::Outer`);
    /// 2. the name with generics stripped (`Vec`);
    /// 3. the bare tail (`Outer`), for a struct declared at the crate root or whose
    ///    qualified key was not recorded.
    ///
    /// The qualified key wins, which is what keeps two same-named structs in
    /// different modules apart. Falling back to the bare tail is only safe because
    /// the scanner inserts a bare key solely for a struct whose bare name is
    /// unique crate-wide; when two share a name, only the qualified keys exist and
    /// a bare-tail miss is a refusal (the caller reports "not modelled"), not a
    /// wrong layout.
    pub fn struct_of(&self, name: &str) -> Option<&StructDef> {
        struct_lookup(&self.structs, name)
    }

    /// A second contract the `impl` method `name` carries, when it has both its
    /// own and its trait's.
    ///
    /// `resolve` returns one contract, so when both exist the other is silently
    /// dropped whichever way it goes. Neither choice is defensible: preferring the
    /// impl's drops the trait's promise (the trait's contract was written to hold
    /// for *every* implementation), and preferring the trait's drops a claim the
    /// impl's author wrote about their own body. The caller refuses on this and
    /// names both, which is the only answer that loses nothing.
    pub fn contract_conflict(&self, name: &str) -> Option<String> {
        // Translate rustc's original `impl at FILE:L:C` to the snapshot line the maps
        // are keyed by; the raw `impl_location` misses for a multi-file method, so the
        // conflict went undetected and the trait's promise was silently dropped.
        let loc = self.snapshot_impl_loc(name)?;
        let tail = name.rsplit("::").next()?;
        if !self.by_method.contains_key(&(loc.0, loc.1, tail.to_string())) {
            return None;
        }
        let tr = self.impl_traits.get(&(loc.0, loc.1))?;
        // A trait imported with `use crate::T;` is recorded as `crate::T`, but
        // `by_trait` keys the declaration by its module path (`T::m` at the root); the
        // `crate::` prefix (crate root) is the same location, so strip it or the lookup
        // misses and the conflict goes undetected.
        let tr = tr.strip_prefix("crate::").unwrap_or(tr);
        if !self.by_trait.contains_key(&format!("{tr}::{tail}")) {
            return None;
        }
        Some(format!(
            "the implementation of `{tail}` declares its own contract and the trait `{tr}` declares one for the same method, so the two would have to agree; the frontend checks one specification per function and refuses rather than dropping either"
        ))
    }

    /// The contract the `impl` at `(line, col)` inherits from the trait it
    /// implements, for the method named `tail`.
    ///
    /// `None` when the impl implements no trait (an inherent `impl`), when the
    /// trait declares no contract for that method, or when the trait's path and the
    /// method tail do not name a declaration this scanner read. A `None` here is
    /// what makes [`Self::resolve`] fall through to "no contract", which the caller
    /// reports rather than treating as a promise.
    pub fn trait_contract(&self, line: usize, col: usize, tail: &str) -> Option<&FnContract> {
        let tr = self.impl_traits.get(&(line, col))?;
        let tr = tr.strip_prefix("crate::").unwrap_or(tr);
        self.by_trait.get(&format!("{tr}::{tail}"))
    }

    /// The contract for one *body* in the dump, together with the names it uses
    /// for that body's arguments.
    ///
    /// The inherited case is why this exists. An implementation may name its
    /// parameters differently from the trait it implements, and the declaration's
    /// contract names the *declaration's* parameters. [`Self::resolve`] returns the
    /// right contract but nothing about the alignment, so binding it by the
    /// implementation's own names would attach `ret == a` to whichever argument the
    /// implementation calls `a` -- the wrong value whenever the names are swapped,
    /// which is a false proof and not a lost one.
    ///
    /// `Err` when a trait contract is inherited but the two signatures cannot be
    /// aligned exactly (an unreadable signature, or a different number of slots).
    /// The caller refuses then: an inherited contract that cannot be bound
    /// positionally is not a contract that may be guessed at.
    /// True when one file is included by two `#[path]` modules that qualify this impl's
    /// trait path differently (`impl super::T for S`), so the inherited contract differs
    /// by inclusion and the MIR body does not say which one compiled. Applying either is
    /// a coin flip, so [`Self::contract_for_fn`] refuses the shape (a visible skip).
    fn inherited_contract_is_ambiguous(&self, name: &str) -> bool {
        let (Some((orig_line, col)), Some(file)) = (impl_location(name), impl_file(name)) else {
            return false;
        };
        let Some(tail) = name.rsplit("::").next() else {
            return false;
        };
        let w = std::path::Path::new(file);
        // The trait path each exact inclusion resolves to, and (for a *known* declaration)
        // that declaration's contract key for this method. `known` = the scanner read a
        // trait at that path (or it is a std/core trait); a path the scanner could NOT
        // resolve -- a `pub use` re-export it does not follow, say -- is *unknown*, and
        // two unknown paths cannot be assumed to impose the same contract.
        let mut paths: Vec<&str> = Vec::new();
        let mut keys: Vec<Option<String>> = Vec::new();
        let mut any_unresolved = false;
        for (i, (fl, l)) in self.line_map.iter().enumerate() {
            if *l != orig_line || !same_file_exact(fl.as_path(), w) {
                continue;
            }
            let Some(tr) = self.impl_traits.get(&(i + 1, col)) else {
                continue;
            };
            let tr = tr.strip_prefix("crate::").unwrap_or(tr);
            paths.push(tr);
            let known = self.declared_traits.contains(tr)
                || tr.starts_with("std::")
                || tr.starts_with("core::")
                || tr.starts_with("::std")
                || tr.starts_with("::core");
            any_unresolved |= !known;
            let key = format!("{tr}::{tail}");
            keys.push(self.by_trait.contains_key(&key).then_some(key));
        }
        if paths.len() < 2 {
            return false;
        }
        if paths.iter().all(|p| *p == paths[0]) {
            // One trait reached through more than one inclusion: identical contract.
            return false;
        }
        // Paths differ. An *unresolved* path means we cannot know the contracts agree, so
        // refuse (the safe direction) rather than apply an arbitrary one. If every path is
        // a known declaration, refuse only when the contract they impose differs (one
        // declares a contract for this method and the other does not).
        any_unresolved || keys.windows(2).any(|w| w[0] != w[1])
    }

    /// The contract for one *body* in the dump, with the argument-name alignment the
    /// body needs. `Err` when an inherited contract cannot be aligned positionally, or
    /// when one file is included by two modules whose trait contracts differ (an
    /// ambiguous shape that is refused rather than guessed).
    pub fn contract_for_fn<'a>(
        &'a self,
        f: &crate::mir::parse::MirFn,
    ) -> Result<(Option<&'a FnContract>, Option<ArgRename>), String> {
        if self.inherited_contract_is_ambiguous(&f.name) {
            return Err(format!(
                "`{}` is implemented in more than one module inclusion whose trait contracts \
                 differ; refusing rather than apply an arbitrary one",
                f.name
            ));
        }
        let Some(loc) = self.snapshot_impl_loc(&f.name) else {
            // A `#[cfg]`-alternative duplicate: refuse rather than apply the inactive
            // module's contract (a false proof, or a false refutation of the active one).
            if let Some(key) = self.ambiguous_key(&f.name) {
                return Err(format!(
                    "the contract for `{key}` is declared by two `#[cfg]`-alternative \
                     modules; refusing rather than apply the inactive one"
                ));
            }
            return Ok((self.resolve(&f.name), None));
        };
        let Some(tail) = f.name.rsplit("::").next() else {
            return Ok((self.resolve(&f.name), None));
        };
        // The impl's own contract wins and needs no rename: it was written against
        // this very signature.
        if let Some(c) = self.by_method.get(&(loc.0, loc.1, tail.to_string())) {
            return Ok((Some(c), None));
        }
        let Some(decl) = self.trait_contract(loc.0, loc.1, tail) else {
            return Ok((None, None));
        };
        let Some(tr) = self.impl_traits.get(&(loc.0, loc.1)) else {
            return Ok((Some(decl), None));
        };
        let rename = self.align_signature(decl, f, tr, tail)?;
        Ok((Some(decl), rename))
    }

    /// The map from a body's argument locals to the names the inherited contract
    /// uses, or `Err` when the two signatures cannot be aligned exactly.
    fn align_signature(
        &self,
        decl: &FnContract,
        f: &crate::mir::parse::MirFn,
        tr: &str,
        tail: &str,
    ) -> Result<Option<ArgRename>, String> {
        let Some(slots) = decl.slots.as_ref() else {
            return Err(format!(
                "the trait `{tr}` declares a contract for `{tail}`, but its signature could not be read, so the contract's parameters cannot be aligned with the implementation's by position"
            ));
        };
        // A body has one MIR local per parameter, receiver included, and the trait
        // declaration has one slot per parameter, receiver included. Equal counts
        // are what makes "the Nth name means the Nth local" true; a mismatch means
        // one of the two readings is short, and binding by position would then
        // attach a name to the wrong argument.
        if slots.len() != f.arg_locals.len() {
            return Err(format!(
                "the trait `{tr}` declares {} parameter slot(s) for `{tail}`, but the implementation has {} argument local(s), so the contract cannot be aligned with the body by position",
                slots.len(),
                f.arg_locals.len()
            ));
        }
        let mut map = BTreeMap::new();
        for (slot, &local) in slots.iter().zip(&f.arg_locals) {
            if let ParamSlot::Named(name) = slot {
                // The trait's name for this *position*. Recorded even when it
                // matches the body's own name, so the map is a complete statement
                // of what each argument means rather than a diff that a later
                // change could quietly get wrong.
                map.insert(local, name.clone());
            }
        }
        Ok(Some(ArgRename(map)))
    }
}

/// Whether `suffix` is a `::`-aligned tail of `path` (`f` and `b::f` are tails of
/// `a::b::f`; `b::f` is not a tail of `a::bf`).
///
/// This is the inverse of how rustc shortens a definition name: it prints the
/// shortest path suffix that is unique crate-wide, so the printed name is always a
/// `::`-aligned tail of the item's full path.
pub(crate) fn is_path_suffix(path: &str, suffix: &str) -> bool {
    if suffix.is_empty() || path.len() <= suffix.len() {
        return false;
    }
    if !path.ends_with(suffix) {
        return false;
    }
    path.as_bytes()[path.len() - suffix.len() - 1] == b':'
}
