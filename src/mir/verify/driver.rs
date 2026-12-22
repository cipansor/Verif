//! The entry points: verify a file, or an already emitted dump.

use crate::mir::link::Linked;
use crate::mir::spec::{Build, CfgSet, Specs};
use crate::mir::verify::artifacts::check_probe_compiler;
use crate::mir::verify::edition::{Edition, resolve_edition};
use crate::mir::verify::emit::emit_mir_with_opts;
use crate::mir::verify::function::check;
use crate::mir::verify::options::MirOptions;
use crate::mir::verify::report::{FileReport, FnOutcome};
use crate::mir::verify::targets::{Target, Targets};
use crate::mir::{exec, parse};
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
    // The reader sees the source as this build does, so an item a `#[cfg]` leaves out is
    // left out of both.
    let edition = resolve_edition(source, opts.edition)?;
    let build = Build {
        cfg: CfgSet::of_compiler(rustc, &opts.rustc_args)?,
        edition_2015: edition == Edition::Rust2015,
    };
    let specs = Specs::read(Some(source), &text, &build);
    let (mir, edition) = emit_mir_with_opts(rustc, source, opts)?;
    let prog = parse::parse_program(&mir);
    let env = Linked::new(&prog, &specs);
    let targets = Targets::find(&env);
    let mut report =
        FileReport { source: source.to_path_buf(), edition: Some(edition), ..Default::default() };
    // Everything a verdict depends on: the dump, the source with its contracts, the
    // edition, the compiler's arguments, the configuration the source was read with, and
    // the engine itself.
    let cache_key = opts.cache.as_ref().map(|_| {
        let mut args = opts.rustc_args.clone();
        args.push(build.cfg.describe());
        crate::mir::cache::file_key(&mir, specs.text(), &format!("{edition:?}"), &args)
    });
    let cached = match (&opts.cache, &cache_key) {
        (Some(dir), Some(k)) => crate::mir::cache::load(dir, k),
        _ => crate::mir::cache::Entries::new(),
    };
    let checks = overflow_checks(&opts.rustc_args);
    let mut fresh = crate::mir::cache::Entries::new();
    let mut recomputed = false;
    for t in targets.select(&env, only) {
        // Keyed by the dump's own name, which no two functions share.
        let name = &prog.fns[t.body].name;
        let outcome = match cached.get(name) {
            Some(c) => c.to_outcome(),
            None => {
                let outcome = smt::with_fresh(|| check(&env, t.body, opts.time_budget, checks));
                // Only a verdict is stored, so only one is worth writing for.
                recomputed |= crate::mir::cache::Cached::of(&outcome).is_some();
                outcome
            }
        };
        if let Some(c) = crate::mir::cache::Cached::of(&outcome) {
            fresh.insert(name.clone(), c);
        }
        report.add(&env, t, outcome);
    }
    if let (Some(dir), Some(k)) = (&opts.cache, &cache_key) {
        if recomputed {
            // Merge with the previous entries, so a `--function` run does not drop
            // the verdicts it did not recompute.
            let mut merged = cached;
            merged.extend(fresh);
            let _ = crate::mir::cache::store(dir, k, &merged);
        }
    }
    (report.missing, report.left_out) = (targets.missing, targets.left_out);
    Ok(report)
}

impl FileReport {
    /// Add a function's outcome, with where the function is.
    fn add(&mut self, env: &Linked<'_>, t: Target, outcome: FnOutcome) {
        if let Some(f) = env.source(t.body) {
            self.lines.insert(t.label.clone(), env.specs.locate(f.at));
        }
        self.outcomes.push((t.label, outcome));
    }
}

/// Whether these compiler arguments leave the overflow checks in.
///
/// They decide the checks in the crate's own MIR, and the same flag decides whether
/// `pow` or `abs` from `core` panics.
fn overflow_checks(args: &[String]) -> bool {
    let mut explicit = None;
    let mut debug_assertions = None;
    let mut optimized = false;
    let mut settings = Vec::new();
    let mut args = args.iter();
    while let Some(a) = args.next() {
        match a.strip_prefix("-C") {
            Some("") => settings.extend(args.next().cloned()),
            Some(s) => settings.push(s.to_string()),
            None if a == "-O" => optimized = true,
            None => {}
        }
    }
    for s in settings {
        let (key, value) = s.split_once('=').unwrap_or((&s, "on"));
        let on = !matches!(value, "off" | "no" | "n" | "false" | "0");
        match key.trim() {
            "overflow-checks" => explicit = Some(on),
            "debug-assertions" => debug_assertions = Some(on),
            "opt-level" => optimized = on,
            _ => {}
        }
    }
    explicit.or(debug_assertions).unwrap_or(!optimized)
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
    let prog = parse::parse_program(mir);
    let env = Linked::new(&prog, specs);
    let targets = Targets::find(&env);
    let mut report = FileReport::default();
    for t in targets.select(&env, only) {
        let outcome = smt::with_fresh(|| check(&env, t.body, time_budget, true));
        report.add(&env, t, outcome);
    }
    (report.missing, report.left_out) = (targets.missing, targets.left_out);
    Ok(report)
}
