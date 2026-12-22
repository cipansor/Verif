//! The entry points: verify a file, or an already emitted dump.

use crate::mir::parse::MirFn;
use crate::mir::spec::Specs;
use crate::mir::verify::artifacts::check_probe_compiler;
use crate::mir::verify::emit::emit_mir_with_opts;
use crate::mir::verify::function::verify_function_budgeted;
use crate::mir::verify::options::MirOptions;
use crate::mir::verify::report::FileReport;
use crate::mir::verify::targets::{enum_layouts, fill_impl_snapshot, resolve_targets, select};
use crate::mir::{exec, parse, spec};
use crate::smt;
use std::path::Path;

/// Verify every contracted function in one source file.
///
/// `only` restricts the run to the named functions, which is what a per-file
/// contract test wants: verifying the whole file on every call would be slow and
/// would report unrelated functions.
pub fn verify_file(source: &Path, only: &[String]) -> Result<FileReport, String> {
    verify_file_opts(source, only, &MirOptions::default())
}

/// [`verify_file`] with the run's options (currently the edition).
pub fn verify_file_opts(
    source: &Path,
    only: &[String],
    opts: &MirOptions,
) -> Result<FileReport, String> {
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    verify_file_with_opts(&rustc, source, only, opts)
}

/// [`verify_file`] with the compiler named explicitly. See [`emit_mir_with`](crate::mir::verify::emit_mir_with).
pub fn verify_file_with(rustc: &str, source: &Path, only: &[String]) -> Result<FileReport, String> {
    verify_file_with_opts(rustc, source, only, &MirOptions::default())
}

/// [`verify_file_with`] with the run's options.
pub fn verify_file_with_opts(
    rustc: &str,
    source: &Path,
    only: &[String],
    opts: &MirOptions,
) -> Result<FileReport, String> {
    check_probe_compiler(rustc, opts)?;
    let text = std::fs::read_to_string(source)
        .map_err(|e| format!("could not read {}: {e}", source.display()))?;
    // The `--cfg` set is passed to the *reader* as well as to rustc, so a
    // `#[cfg]`-gated enum variant is present or absent here exactly as it is in the
    // compiled code. Without it a disabled variant widens the tag domain (a `match`
    // then looks like it can fall through to `unreachable`) and an enabled one
    // missing from a numbering shifts every later implicit discriminant.
    let specs = spec::extract_crate_with_cfgs(source, &text, &opts.rustc_args);
    let (mir, edition) = emit_mir_with_opts(rustc, source, opts)?;
    let mut prog = parse::parse_program_scoped(
        &mir,
        &enum_layouts(&specs),
        &specs.crate_consts,
        &specs.const_generics,
        &specs.impl_owners,
        &specs.impl_traits,
        &specs.impl_trait_args,
        &specs.declared_traits,
    );
    fill_impl_snapshot(&mut prog, &specs);

    let (targets, missing) = resolve_targets(&prog, &specs);
    let mut report = FileReport {
        source: source.to_path_buf(),
        edition: Some(edition),
        missing,
        ..Default::default()
    };
    // The cache key covers the MIR, the source (contracts), the edition, the `--cfg`
    // set the source was read with and the engine (via `VERIF_ENGINE_HASH`); a change
    // to any of them is a miss. The cfg set is there because the reader *evaluates*
    // it: turning a feature on can add an enum variant (and so widen the tag domain)
    // without changing a byte of MIR or source, and a key without it reused the old
    // proof across that change.
    let cache_key = opts.cache.as_ref().map(|_| {
        crate::mir::cache::file_key(
            &mir,
            &specs.snapshot,
            &format!("{edition:?}"),
            &opts.rustc_args,
        )
    });
    let cached = match (&opts.cache, &cache_key) {
        (Some(dir), Some(k)) => crate::mir::cache::load(dir, k),
        _ => crate::mir::cache::Entries::new(),
    };
    let mut fresh = crate::mir::cache::Entries::new();
    let mut recomputed = false;
    for (key, f) in select(&prog, &targets, only) {
        if let Some(c) = specs.resolve(&f.name) {
            let (file, line) = specs.original_loc(c.line);
            report.lines.insert(key.clone(), (file, line));
        }
        // Keyed by the MIR definition name (`f.name`), which is unique per function
        // -- two trait impls of one method share a *report label* (`S::check`) but not
        // a definition name (their impl locations differ). Keying on the label would
        // let one impl's verdict stand in for the other (a false proof).
        let outcome = match cached.get(&f.name) {
            Some(c) => c.to_outcome(),
            None => {
                let fresh_outcome = smt::with_fresh(|| {
                    verify_function_budgeted(&prog, f, &specs, opts.time_budget)
                });
                // Only a *cacheable* verdict this run computed is worth writing back:
                // a hit is already in the file, and a `Skipped`/`Incomplete` is never
                // stored, so counting it would create an empty entry on a cold run
                // and rewrite the file on a warm one.
                recomputed |= crate::mir::cache::Cached::of(&fresh_outcome).is_some();
                fresh_outcome
            }
        };
        if let Some(c) = crate::mir::cache::Cached::of(&outcome) {
            fresh.insert(f.name.clone(), c);
        }
        report.outcomes.push((key, outcome));
    }
    if let (Some(dir), Some(k)) = (&opts.cache, &cache_key) {
        if recomputed {
            // Merge with the previous entries, so a `--function` run does not drop
            // the verdicts it did not recompute.
            let mut merged = cached;
            for (n, c) in fresh {
                merged.insert(n, c);
            }
            let _ = crate::mir::cache::store(dir, k, &merged);
        }
    }
    for m in &report.missing {
        if let Some(c) = specs.by_fn.get(m) {
            let (file, line) = specs.original_loc(c.line);
            report.lines.insert(m.clone(), (file, line));
        }
    }
    Ok(report)
}

/// Verify a whole MIR dump, using contracts from a companion source file.
pub fn verify_mir_text(mir: &str, specs: &Specs, only: &[String]) -> Result<FileReport, String> {
    // No wall-clock budget: a verdict must not depend on the machine. The
    // whole-crate tools call [`verify_mir_text_budgeted`] with one.
    verify_mir_text_budgeted(mir, specs, only, None)
}

/// The per-function exploration budget the whole-crate tools use, read from
/// `VERIF_TIME_BUDGET_MS` (`0` = none) with [`DEFAULT_TIME_BUDGET`](crate::mir::exec::DEFAULT_TIME_BUDGET) as the
/// fallback. Re-exported here because `exec` is a private module and the tools
/// (`mir_coverage`, `cargo verif`) live outside it.
pub fn tool_time_budget() -> Option<std::time::Duration> {
    exec::time_budget_from_env()
}

/// [`verify_mir_text`] with an explicit exploration budget (`None` = none).
///
/// `mir_coverage` uses this with [`tool_time_budget`] so a whole-crate
/// run terminates; the library default stays deterministic.
pub fn verify_mir_text_budgeted(
    mir: &str,
    specs: &Specs,
    only: &[String],
    time_budget: Option<std::time::Duration>,
) -> Result<FileReport, String> {
    let mut prog = parse::parse_program_scoped(
        mir,
        &enum_layouts(specs),
        &specs.crate_consts,
        &specs.const_generics,
        &specs.impl_owners,
        &specs.impl_traits,
        &specs.impl_trait_args,
        &specs.declared_traits,
    );
    // `impl_owners`/`impl_traits` are keyed by the *snapshot* line (the crate's
    // sources concatenated, module files inlined), while the parser records the line
    // rustc printed -- the file's own. For a single-file crate the two are the same
    // number; for a crate with `mod a;` every later `impl` shifts, so *no*
    // `Type::method` call resolved and a local associated function was reported
    // "unmodelled" (`semver`'s `Identifier::empty`: 15 functions). Translating once,
    // here, keeps every consumer (`method_owner_type`, `impl_self_loc`, the
    // destructor resolver) on one key. A name whose line has no map entry becomes
    // `None`: an unknown owner is a refusal, not a guess.
    fill_impl_snapshot(&mut prog, specs);
    let (targets, missing) = resolve_targets(&prog, specs);
    let mut report = FileReport { missing, ..Default::default() };
    // A request matching both a bare tail and a full path (e.g. `f` and `m::f`)
    // selects the same MIR definition twice; dedupe by definition pointer so it is
    // verified once. Two *distinct* methods that share a display key (two traits'
    // `S::check`) have different pointers and both survive.
    let mut seen: Vec<*const MirFn> = Vec::new();
    for (key, f) in select(&prog, &targets, only) {
        let ptr = f as *const MirFn;
        if seen.contains(&ptr) {
            continue;
        }
        seen.push(ptr);
        let outcome = smt::with_fresh(|| verify_function_budgeted(&prog, f, specs, time_budget));
        report.outcomes.push((key, outcome));
    }
    Ok(report)
}
