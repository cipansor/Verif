//! Shared drivers: which compiler, which corpus, and how a verdict is asserted.

use crate::driver::probe_opts;
use verif::mir::verify;
use verif::mir::verify::FnOutcome;

pub(super) const TARGET: &str = "examples/mir_targets/actuator.rs";

/// The compiler to read MIR from, or `None` so the test can skip.
///
/// `VERIF_RUSTC` wins when it is set (CI points it at a nightly, so the dump
/// format is exercised on the bleeding edge). Otherwise the `rustc` on `PATH` is
/// used, because `--emit=mir` is a stable flag and a test that silently checks
/// nothing is worse than one that runs on a stable compiler. The skip is now
/// reserved for a machine with no `rustc` at all, which cannot build this crate.
pub(super) fn rustc() -> Option<String> {
    if let Some(p) = std::env::var("VERIF_RUSTC").ok().filter(|s| !s.is_empty()) {
        return Some(p);
    }
    let out = std::process::Command::new("rustc").arg("--version").output().ok()?;
    if !out.status.success() {
        return None;
    }
    Some("rustc".to_string())
}

pub(super) fn verify_all() -> Option<verify::FileReport> {
    let rustc = rustc()?;
    let only: Vec<String> = [
        "clamp",
        "rate_limit",
        "sat_add",
        "sat_sub",
        "shift_const",
        "shift_left",
        "sat_shift",
        "sat_mul",
        "unchecked_add",
        "unchecked_sub",
        "unchecked_div",
        "unchecked_mul",
        "off_by_one_guard",
        "clamp_signed",
        "checked_div_signed",
        "unchecked_div_signed",
        "signed_add_misguarded",
        "signed_add_guarded",
        "signed_mul_guarded",
        "signed_mul_negative",
        "checked_neg",
        "inline_saves_arg",
        "inline_clobber_would_pass",
        "bool_ret_false",
        "bool_ret_true",
        "nested_parens",
        "vacuous_precondition",
        "add_always_overflows",
        "div_by_always_zero",
        "clamp_bounds",
        "first_of",
        "slice_alias_tripwire",
        "assert_guarded",
        "assert_misguarded",
        "panic_guarded",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    match verify::verify_file_with(&rustc, std::path::Path::new(TARGET), &only) {
        Ok(r) => Some(r),
        Err(e) => panic!("frontend failed: {e}"),
    }
}

pub(super) fn outcome<'a>(report: &'a verify::FileReport, name: &str) -> &'a FnOutcome {
    report
        .outcomes
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, o)| o)
        .unwrap_or_else(|| panic!("{name} missing from the report"))
}

/// Assert a function is *refuted* -- `Failed`, with a counterexample.
///
/// `!o.is_verified()` accepts `Skipped` and `Incomplete` too, so it does not
/// establish that a false postcondition produced a counterexample, which is the
/// only thing a tripwire is for: a tripwire that "passes" because the function
/// was skipped has never been pulled. This requires the refutation itself. A
/// shape that is *honestly* undecided must be asserted `!is_verified()` on
/// purpose, with a comment saying so.
pub(super) fn assert_refuted(report: &verify::FileReport, name: &str) {
    let o = outcome(report, name);
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`{name}` must be refuted with a counterexample, got: {o}"
    );
}

pub(super) fn report_source_hint() -> &'static str {
    "hint: the frontend reads the MIR of examples/mir_targets/actuator.rs; \
     run examples/mir_demo.rs to see the per-function report"
}

/// Pull the values of a function's two arguments out of a rendered counterexample.
///
/// A witness is rendered with the source names the MIR `debug` bindings recorded
/// (`a = 128, b = 128`), so the argument names are passed in. A variable with no
/// source name keeps its `v{index}:u{width}` spelling, and the arguments here are
/// always locals `_1` and `_2`, so the fallback keys `v1:` / `v2:` are accepted
/// too -- the helper reads a named or an unnamed witness alike.
pub(super) fn parse_cex_args(detail: &str, names: (&str, &str)) -> (Option<u64>, Option<u64>) {
    let mut first = None;
    let mut second = None;
    for part in detail.split(',') {
        let part = part.trim();
        let Some((lhs, rhs)) = part.split_once('=') else {
            continue;
        };
        let lhs = lhs.trim();
        let val: u64 = rhs.trim().parse().unwrap_or(0);
        if lhs == names.0 || lhs.starts_with("v1:") {
            first = Some(val);
        } else if lhs == names.1 || lhs.starts_with("v2:") {
            second = Some(val);
        }
    }
    (first, second)
}

const REALISTIC: &str = "examples/mir_targets/realistic.rs";

/// Deliberately runs on the *default* test-thread stack (2 MiB), not a worker with
/// a larger one.
///
/// The corpus contains a nested shift amount (`x >> ((2 << 7) + 1)`), and the
/// parser recurses once per nesting level, so this call is sensitive to the size of
/// a parser frame. It used to abort here: `smt::evaluate` owns a 12 KiB memo as a
/// stack local, the optimiser inlined it into the recursive parser, and every level
/// of nesting then cost 12 KiB of stack. The fix is `#[inline(never)]` on
/// `evaluate` (see its doc comment), which brings the parse depth to ~15 KiB. This
/// test is the *gate* on that: reverting the attribute re-inflates the frames and
/// this aborts, so the fix cannot be quietly undone. A 64 MiB worker thread here
/// would have hidden the bug instead of catching it.
pub(super) fn verify_realistic(only: &[&str]) -> Option<verify::FileReport> {
    let rustc = rustc()?;
    let only: Vec<String> = only.iter().map(|s| s.to_string()).collect();
    match verify::verify_file_with(&rustc, std::path::Path::new(REALISTIC), &only) {
        Ok(r) => Some(r),
        Err(e) => panic!("frontend failed: {e}"),
    }
}

/// The chain is really evaluated: a false postcondition about `a[i]` produces a
/// counterexample that pins the index to an in-range value.
///
/// Without this, "verified" above would be consistent with the chain being a
/// constant the postcondition happened to accept. `body_only` claims `ret <= 9`
/// for an arbitrary `u8` element, which is false, so it must FAIL -- and the
/// counterexample must show the element's value, which only exists if the chain
/// selected a real element variable.
/// Verify one function from an inline source and return its outcome.
///
/// Each test below needs its own file, because the property under test is about
/// what the *frontend* does with a specific shape and the corpus is shared.
/// Writing the source to a temp dir keeps that shape next to its assertion.
///
/// Returns `None` only when no nightly `rustc` is configured, which is the one
/// legitimate reason to skip. A named function that is *absent* from the report
/// is a panic, not a skip: it means the frontend dropped it, and a test written
/// as `let Some(o) = verify_src(..) else { return }` would then pass without
/// checking anything. That is how `a_whole_struct_assignment_invalidates_its_fields`
/// hid a one-line struct that swallowed every following function. A vacuous pass
/// is worse than a failure, so this refuses to be quiet about it.
///
/// The guard `verify_src` applies: a contracted function that is absent from the
/// report is a failure, whatever `report.missing` says. `missing` is the same
/// drop from the frontend's side (a contract with no MIR function), and accepting
/// it as a pass reopened the hole the guard exists to close: a test whose function
/// the frontend drops -- for *any* reason, including one a future bug adds --
/// would assert nothing. The only source without a contract is one that carries no
/// `///` at all, which is a caller mistake, not a frontend drop.
///
/// Split out so the branch that made the guard vacuous -- `missing` naming the
/// function -- can be tested *without* a nightly `rustc`. The guard is about what
/// counts as a pass, and a test that needed the frontend could not check the one
/// case that mattered.
#[track_caller]
pub(super) fn assert_not_dropped(name: &str, src: &str, present: bool, missing: &[String]) {
    // "Has a contract" must cover both spellings. It used to test only for `///`,
    // which is the doc-comment form: a source whose only contract is a `spec!`
    // block looked contract-free, so a dropped function passed the guard. The
    // marker is the clause *keyword*, which both spellings carry.
    let has_contract = src.contains("///")
        || ["requires", "ensures", "invariant", "decreases", "variant", "unwind"]
            .iter()
            .any(|k| src.contains(&format!("{k}:")));
    assert!(
        present || !has_contract,
        "`{name}` was dropped from the report: it has a contract but no outcome, so this test \
         would have passed without checking anything (missing: {missing:?})"
    );
}

/// A source file of its own for one probe, removed when the value is dropped.
///
/// Tests run in parallel, so every probe needs a path nobody else has. The counter
/// is deliberately shared by *every* helper below: each used to own one, two of
/// them spelled their directory the same way, and a pair of tests then wrote and
/// deleted each other's `probe.rs` whenever their counts happened to line up.
struct Probe {
    dir: std::path::PathBuf,
    file: std::path::PathBuf,
}

impl Probe {
    fn new(src: &str) -> Probe {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("verif-probe-{}-{seq}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("create the probe directory");
        let file = dir.join("probe.rs");
        std::fs::write(&file, src).expect("write probe");
        Probe { dir, file }
    }

    fn verify(&self, rustc: &str, opts: &verify::MirOptions) -> verify::FileReport {
        verify::verify_file_with_opts(rustc, &self.file, &[], opts).expect("frontend")
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// The outcome of `name` in a one-off source, or `None` with no `rustc` to ask.
pub(super) fn verify_src(name: &str, src: &str) -> Option<FnOutcome> {
    verify_src_with(name, src, &probe_opts())
}

/// [`probe_opts`] with a `--cfg` set, so a `#[cfg]`-gated item is read the way the
/// compiler read it.
pub(super) fn probe_opts_with_cfgs(cfgs: &[&str]) -> verify::MirOptions {
    let mut args = Vec::new();
    for c in cfgs {
        args.push("--cfg".to_string());
        args.push((*c).to_string());
    }
    verify::MirOptions {
        edition: Some(verify::Edition::Rust2024),
        rustc_args: args,
        ..Default::default()
    }
}

/// [`verify_src`], with the run's options named. Used where the *options* are part of
/// the property under test (the `cfg` set, which decides a gated enum variant).
pub(super) fn verify_src_with(
    name: &str,
    src: &str,
    opts: &verify::MirOptions,
) -> Option<FnOutcome> {
    let report = Probe::new(src).verify(&rustc()?, opts);
    let o = report.outcomes.into_iter().find(|(n, _)| n == name).map(|(_, o)| o);
    assert_not_dropped(name, src, o.is_some(), &report.missing);
    o
}

/// Every outcome and the `missing` list for one source, without the
/// "must be present" guard of [`verify_src`] -- for the trait-contract tests,
/// whose whole point is that a declaration has *no* outcome of its own.
pub(super) fn verify_all_outcomes(src: &str) -> (Vec<(String, FnOutcome)>, Vec<String>) {
    let rustc = rustc().expect("a toolchain to dump MIR with");
    let report = Probe::new(src).verify(&rustc, &probe_opts());
    (report.outcomes, report.missing)
}

/// The `(name, outcome)` pairs for one source, for a test that needs more than one
/// function out of the same file.
///
/// [`verify_src`] returns one outcome and asserts the function was not dropped,
/// which is what a single-function test wants. The modular-call tests need to
/// read a *caller* and confirm what happened to a *callee* in the same run, so
/// this hands back every outcome and lets the test pick.
pub(super) fn verify_all_src(src: &str) -> Option<Vec<(String, FnOutcome)>> {
    Some(Probe::new(src).verify(&rustc()?, &probe_opts()).outcomes)
}

/// The outcome for `name` out of a multi-function run.
pub(super) fn pick<'a>(outcomes: &'a [(String, FnOutcome)], name: &str) -> &'a FnOutcome {
    outcomes.iter().find(|(n, _)| n == name).map(|(_, o)| o).unwrap_or_else(|| {
        let seen: Vec<&str> = outcomes.iter().map(|(n, _)| n.as_str()).collect();
        panic!("`{name}` missing from {seen:?}")
    })
}
