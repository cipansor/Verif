//! Pairing contracts with MIR bodies.

use crate::mir::parse::{MirFn, MirProgram};
use crate::mir::spec::Specs;
use crate::mir::{parse, spec};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// The executor's view of each enum: names in declaration order, so a
/// `(base as Variant)` downcast resolves to the discriminant the `switchInt`
/// compares against.
///
/// The spec reader carries payload types the parser has no use for, so only the
/// names cross over. Both views are read from the same source in the same pass,
/// which is what keeps a downcast's index and a contract's `Enum::Variant`
/// constant in step by construction rather than by convention.
pub(super) fn enum_layouts(specs: &Specs) -> BTreeMap<String, parse::EnumLayout> {
    specs
        .enums
        .iter()
        .map(|(name, def)| {
            let variants = def.variants.iter().map(|(v, _, d)| (v.clone(), *d)).collect();
            (name.clone(), parse::EnumLayout { variants })
        })
        .collect()
}

/// The `(report key, function)` pairs for every function the source declared a
/// contract for, plus the contracted names the dump did not contain.
///
/// A free function's contract is keyed by its bare name, which is unique in a
/// file. A method's is keyed by the `(line, column)` of its `impl`, so it is
/// matched to the dump function carrying that same location -- never by the
/// method's bare name alone, which two `impl` blocks can share. A method the dump
/// does not contain is reported missing, exactly like a free function, so a
/// contract cannot be silently dropped.
///
/// The report key is the bare method name when no other contracted method shares
/// it, and `Owner::method` when one does: two methods named `value` would
/// otherwise collapse into one `outcomes` entry and only one of them would be
/// visible. The bare name is preferred because it is what a reader looks for, and
/// it is exactly what the MIR dump itself uses as the method's tail.
/// Whether a method's MIR definition name (`<impl at FILE:L:C: L:C>::m`) names the file
/// a contract came from. Compares the full path, then the basename (rustc prints the
/// path as it resolved it, which may differ in spelling from the path the caller used).
/// When either side has no file, it does not constrain -- the line and column alone do.
fn impl_file_matches(name: &str, want: Option<&Path>) -> bool {
    // Strict full-path comparison, mirroring `Specs::snapshot_line_for`: a basename
    // fallback would let two same-named files in different directories match, and an
    // absent file must not be treated as "no constraint" (that would match any file).
    // The map's file and rustc's `impl at FILE` share the root spelling, so the full
    // path agrees; a mismatch refuses the pairing (the method is `missing`).
    match (spec::impl_file(name), want) {
        (Some(f), Some(w)) => spec::same_file(Path::new(f), w),
        // A `None` want is a single-file `Specs` (no line map): pair by location alone.
        // The caller still requires a singleton candidate set, so ambiguity is refused.
        (Some(_), None) => true,
        _ => false,
    }
}

/// Like [`impl_file_matches`] but WITHOUT the bare-basename fallback: true only when
/// the impl file is the *same* path as the wanted file (or canonicalises to it). Used
/// to prefer an exact candidate over the loose basename one, so an unrelated
/// same-basename file at the same coordinates does not force an ambiguity refusal.
fn impl_file_matches_exact(name: &str, want: Option<&Path>) -> bool {
    match (spec::impl_file(name), want) {
        (Some(f), Some(w)) => {
            let fp = Path::new(f);
            fp == w || matches!((fp.canonicalize(), w.canonicalize()), (Ok(a), Ok(b)) if a == b)
        }
        (Some(_), None) => true,
        _ => false,
    }
}

/// Fill in every method's *snapshot* `impl` line, which is the key the contract
/// maps (`impl_owners`, `impl_traits`) are stored under.
///
/// The parser records the line rustc printed (`impl at FILE:L:C`), which is the
/// file's own numbering; the scanner keys the maps by the snapshot line (the
/// crate's sources concatenated, `mod a;` inlined). For a single file the two
/// numbers coincide, so nothing notices; with one module file every later `impl`
/// shifts, and the owner lookup missed for *every* method -- so a call to a local
/// associated function was "call to unmodelled function" (`semver`'s
/// `Identifier::empty` alone blocked 15 functions).
///
/// Both entry points that parse a dump call this. They did not, at first, and the
/// one that was missed was the one `cargo verif` uses: a fix in a single site is a
/// fix for the tests that site happens to run.
pub(super) fn fill_impl_snapshot(prog: &mut MirProgram, specs: &Specs) {
    for f in prog.fns.iter_mut() {
        f.impl_snap = specs.snapshot_impl_loc(&f.name);
    }
}

pub(super) fn resolve_targets<'a>(
    prog: &'a MirProgram,
    specs: &Specs,
) -> (Vec<(String, &'a MirFn)>, Vec<String>) {
    // Every method that will be a target, from its own contract or from a trait
    // declaration's, so the tail count below sees both kinds. Counting only
    // `by_method` let two impls of one contracted trait both be keyed by the bare
    // tail, and one `outcomes` entry then hid the other -- the same collapse the
    // location key exists to prevent.
    let method_targets = trait_method_targets(specs);
    // Counted over *distinct* functions, not table entries: a method that declares
    // its own contract and also inherits its trait's appears in both, and counting
    // it twice would spell its key `Owner::method` even though it is the only one
    // -- a key the tests and the report do not expect, for a method that is not
    // ambiguous at all.
    let mut distinct: BTreeSet<(usize, usize, String)> = specs.by_method.keys().cloned().collect();
    distinct.extend(method_targets.iter().cloned());
    let mut tail_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, _, method) in &distinct {
        *tail_counts.entry(method.as_str()).or_default() += 1;
    }

    let mut targets: Vec<(String, &MirFn)> = Vec::new();
    let mut missing: Vec<String> = Vec::new();

    // The contract key is the full source path; the MIR definition name is the
    // shortest crate-unique suffix of it. An exact match wins outright (so
    // `a::f` and `b::a::f` stay apart -- rustc prints both in full once they
    // collide); only when there is none does a unique `::`-aligned suffix count.
    //
    // Both directions of ambiguity are refused, not guessed at. A key that
    // suffix-matches several dump functions is refused, and so is a dump function
    // that several keys suffix-match: either pairing would check one body against
    // another's contract. The second case is the one a `#[cfg]`-excluded item
    // creates -- the key still comes from the source, but its body is not in the
    // dump, so its suffix lands on a *different* compiled function, which would
    // otherwise be reported `Verified` against the wrong contract and conceal
    // that the excluded item was never checked at all.
    let keys: Vec<&String> = specs.by_fn.keys().collect();
    let mut chosen: Vec<Option<usize>> = vec![None; keys.len()];
    let mut exact_owner: BTreeMap<usize, usize> = BTreeMap::new();
    for (ki, key) in keys.iter().enumerate() {
        if let Some(fi) = prog.fns.iter().position(|f| f.name == **key) {
            chosen[ki] = Some(fi);
            exact_owner.insert(fi, ki);
        }
    }
    // A key with exactly one suffix candidate proposes it; a candidate a key
    // already claimed exactly, or that more than one key proposes, is refused.
    let mut proposed: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (ki, key) in keys.iter().enumerate() {
        if chosen[ki].is_some() {
            continue;
        }
        let mut cand: Option<usize> = None;
        let mut count = 0usize;
        for (fi, f) in prog.fns.iter().enumerate() {
            if spec::is_path_suffix(key, &f.name) {
                cand = Some(fi);
                count += 1;
            }
        }
        if count == 1 {
            proposed.entry(cand.unwrap()).or_default().push(ki);
        }
    }
    for (fi, kis) in proposed {
        if kis.len() == 1 && !exact_owner.contains_key(&fi) {
            chosen[kis[0]] = Some(fi);
        }
    }
    for (ki, key) in keys.iter().enumerate() {
        match chosen[ki] {
            Some(fi) => targets.push(((*key).clone(), &prog.fns[fi])),
            // A declaration with no body is *assumed* at each call, which is the
            // modular case rather than a contract whose body went missing. It has
            // no MIR by construction, so reporting it `missing` would make every
            // file that calls an external function unclean.
            None if specs.bodyless.contains(*key) => {}
            None => missing.push((*key).clone()),
        }
    }
    // The report key for a method: the bare tail when it is unique, `Owner::method`
    // when two contracted methods share it.
    let method_key = |line: usize, col: usize, method: &str, f: &MirFn| {
        let ambiguous =
            tail_counts.get(method).copied().unwrap_or(0) > 1 || specs.by_fn.contains_key(method);
        if ambiguous {
            match prog.impl_owners.get(&(line, col)) {
                Some(owner) => format!("{owner}::{method}"),
                None => f.name.clone(),
            }
        } else {
            method.to_string()
        }
    };
    let mut seen: BTreeSet<(usize, usize, String)> = BTreeSet::new();
    for (line, col, method) in specs.by_method.keys() {
        seen.insert((*line, *col, method.clone()));
        let method = method.as_str();
        // The `by_method` key is a *snapshot* line; the MIR's `impl_loc` is rustc's
        // original line. Translate through the line map so a method in a module (whose
        // snapshot line differs from its file's) still pairs with its body, and check the
        // file so two `impl`s at the same line and column in different files stay apart.
        let (orig_file, orig_line) = specs.original_loc(*line);
        let candidates: Vec<&_> = prog
            .fns
            .iter()
            .filter(|f| {
                f.impl_loc == Some((orig_line, *col))
                    && f.name.rsplit("::").next() == Some(method)
                    && impl_file_matches(&f.name, orig_file.as_deref())
            })
            .collect();
        // Prefer the exact-file body over a bare-name fallback so an earlier
        // same-basename match cannot beat the exact file; with no file, or no exact
        // candidate, the pairing must be unambiguous (exactly one body) or it is refused.
        let chosen = match orig_file.as_deref() {
            Some(w) => {
                let exact: Vec<&_> = candidates
                    .iter()
                    .copied()
                    .filter(|f| spec::impl_file(&f.name).map(Path::new) == Some(w))
                    .collect();
                if exact.len() == 1 {
                    Some(exact[0])
                } else if exact.is_empty() && candidates.len() == 1 {
                    Some(candidates[0])
                } else {
                    None
                }
            }
            None if candidates.len() == 1 => Some(candidates[0]),
            None => None,
        };
        match chosen {
            Some(f) => targets.push((method_key(*line, *col, method, f), f)),
            None => missing.push(method.to_string()),
        }
    }
    // An `impl` that declares no contract of its own but implements a trait that
    // *does*: the implementation is where the promise is kept or broken, so it is a
    // target. Without this the trait's contract was inherited by `resolve` (so a
    // call to it was answered correctly) but never *checked* on any body, and the
    // declaration itself is not in `by_fn` to be reported missing either -- the
    // promise would be silently unenforced, which is the one outcome this frontend
    // treats as worse than a refusal.
    let mut enforced: BTreeSet<String> = BTreeSet::new();
    for (line, col, method) in method_targets {
        // The impl's own contract, if it has one, is already the entry above; the
        // trait's is then a *second* specification of the same function, and
        // `resolve` can only hand back one of them. Reporting it is the only
        // honest answer: silently preferring either would drop a claim the source
        // wrote. See `verify_function`, which refuses on `contract_conflict`.
        let (orig_file, orig_line) = specs.original_loc(line);
        let all: Vec<&MirFn> = prog
            .fns
            .iter()
            .filter(|f| {
                f.impl_loc == Some((orig_line, col))
                    && f.name.rsplit("::").next() == Some(method.as_str())
                    && impl_file_matches(&f.name, orig_file.as_deref())
            })
            .collect();
        // Prefer an exact-path candidate over the bare-basename fallback: an unrelated
        // file that merely shares a basename at the same coordinates must not force a
        // refusal. Only multiple candidates at the *same* location are truly ambiguous.
        let exact: Vec<&MirFn> = all
            .iter()
            .copied()
            .filter(|f| impl_file_matches_exact(&f.name, orig_file.as_deref()))
            .collect();
        let pool: &[&MirFn] = if !exact.is_empty() { &exact } else { &all };
        let Some(f) = pool.first().copied() else {
            continue;
        };
        if pool.len() > 1 {
            // Two `#[path]` inclusions of one file place the impl at the same file,
            // line and column, so this pairing cannot tell them apart. Picking either
            // would check one body and silently skip the other -- a clean verdict over
            // an unchecked impl. Refuse: report it visibly unchecked, do not mark the
            // declaration enforced.
            missing.push(format!(
                "{}::{method} (ambiguous: implemented in more than one module inclusion)",
                specs.impl_traits[&(line, col)]
            ));
            continue;
        }
        // Normalise the trait key the same way `trait_method_targets` does, or an
        // impl of a `use crate::Trait` imported name is *checked* (discovery strips
        // the prefix) yet its declaration is also reported `missing` under the
        // unstripped `crate::Trait::m` -- double-counted in coverage.
        let tr = &specs.impl_traits[&(line, col)];
        let tr = tr.strip_prefix("crate::").unwrap_or(tr);
        enforced.insert(format!("{tr}::{method}"));
        if seen.insert((line, col, method.clone())) {
            targets.push((method_key(line, col, &method, f), f));
        }
    }
    // A trait declaration whose contract no implementation in this file carries is
    // a promise with nothing to keep it. It has no MIR, so it can never be a
    // target, and leaving it unmentioned would make the run `is_clean()` while the
    // claim was never checked -- the silent-loss shape this frontend refuses
    // everywhere else. Reported like any other un-found contract, with the reason
    // spelled out so it is not mistaken for a missing body.
    for key in specs.by_trait.keys() {
        if !enforced.contains(key) {
            missing
                .push(format!("{key} (a trait declaration with no implementation in this file)"));
        }
    }
    (targets, missing)
}

/// Every `(impl line, impl column, method)` whose contract comes from a *trait
/// declaration* rather than from the implementation.
///
/// A declaration has no body and so can never be a target itself; the implementations
/// are where it has to be checked. This is the inverse of
/// [`crate::mir::spec::Specs::trait_contract`]: that one asks "what does this impl
/// inherit for this method", this one enumerates the pairs so they can be checked.
///
/// Only a trait declaration the scanner read is enumerated, so an `impl` of a trait
/// declared elsewhere (an external trait, or one whose declaration is in another
/// file) contributes nothing -- there is no contract text to check it against.
fn trait_method_targets(specs: &Specs) -> Vec<(usize, usize, String)> {
    let mut out = Vec::new();
    for ((line, col), tr) in &specs.impl_traits {
        // Every declaration the trait carries, which is every method of it this
        // scanner read a contract for. A trait with no contracted method
        // contributes nothing, so an impl of it is left as it was: checked for
        // panic freedom, with no postcondition to establish. Strip a `crate::`
        // prefix (an imported trait) the same way `trait_contract` does, or a method
        // with only an inherited contract never becomes a target.
        let tr = tr.strip_prefix("crate::").unwrap_or(tr);
        let prefix = format!("{tr}::");
        for key in specs.by_trait.keys() {
            if let Some(method) = key.strip_prefix(&prefix) {
                out.push((*line, *col, method.to_string()));
            }
        }
    }
    out
}

/// The targets to check: all of them when `only` is empty, otherwise those whose
/// report key or bare tail is named in `only`.
///
/// A name in `only` that matches no contracted target is still looked up in the
/// dump, so naming a function that carries no contract keeps checking it for panic
/// freedom rather than silently reporting nothing.
pub(super) fn select<'a>(
    prog: &'a MirProgram,
    targets: &[(String, &'a MirFn)],
    only: &[String],
) -> Vec<(String, &'a MirFn)> {
    if only.is_empty() {
        return targets.to_vec();
    }
    let mut out: Vec<(String, &'a MirFn)> = Vec::new();
    for want in only {
        let mut found = false;
        for (key, f) in targets {
            // `key` is the report key (a method's `Owner::method`, or a free
            // function's full source path). A request matches the key, the MIR
            // name, or a bare tail of either -- so `f`, `a::f` and `Owner::f` all
            // find their target without over-matching a different owner.
            if want == key
                || f.name == *want
                || key.rsplit("::").next() == Some(want.as_str())
                || f.name.rsplit("::").next() == Some(want.as_str())
            {
                out.push((key.clone(), *f));
                found = true;
            }
        }
        if !found {
            if let Some(f) = prog.get(want) {
                out.push((want.clone(), f));
            }
        }
    }
    out
}

/// A helper for tests and tools: parse a dump and return function names.
pub fn function_names(mir: &str) -> Vec<String> {
    parse::parse_program(mir).fns.iter().map(|f| f.name.clone()).collect()
}
