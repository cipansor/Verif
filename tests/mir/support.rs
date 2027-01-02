//! Shared drivers: which compiler, which corpus, and how a verdict is asserted.

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use verif::mir::verify::{Edition, FnOutcome, MirOptions};
use verif::mir::{spec, verify};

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

/// The `97` of `rustc 1.97.0`.
pub(super) fn minor_of(rustc: &str) -> u32 {
    let out = std::process::Command::new(rustc).arg("--version").output().unwrap();
    let said = String::from_utf8(out.stdout).unwrap();
    said.split('.').nth(1).unwrap().parse().unwrap()
}

pub(super) fn verify_all() -> Option<verify::FileReport> {
    rustc()?;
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
    match verify::verify_file(std::path::Path::new(TARGET), &only, &verify::MirOptions::default()) {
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

/// The values a rendered counterexample gives two arguments, as bit patterns.
pub(super) fn parse_cex_args(detail: &str, names: (&str, &str)) -> (Option<u64>, Option<u64>) {
    let of = |name: &str| {
        let value = detail.split(", ").find_map(|p| p.split_once(" = ").filter(|p| p.0 == name))?.1;
        Some(value.parse::<i64>().map_or_else(|_| value.parse().unwrap(), |v| v as u64))
    };
    (of(names.0), of(names.1))
}

const REALISTIC: &str = "examples/mir_targets/realistic.rs";

/// Verify functions of the corpus.
///
/// The compiler runs once for the whole suite. The rest is done anew in every test, on
/// the 2 MiB stack a test thread gets by default: a contract nested deeply enough to
/// overflow it would take down a user's build the same way.
pub(super) fn verify_realistic(only: &[&str]) -> Option<verify::FileReport> {
    static DUMP: std::sync::OnceLock<Option<(String, spec::Specs)>> = std::sync::OnceLock::new();
    let (mir, specs) = DUMP
        .get_or_init(|| {
            let source = std::path::Path::new(REALISTIC);
            rustc()?;
            let dump = verify::Dump::of_file(source, &verify::MirOptions::default());
            let dump = dump.expect("the corpus compiles");
            let specs = dump.specs().expect("the corpus is there");
            Some((dump.mir, specs))
        })
        .as_ref()?;
    let only: Vec<String> = only.iter().map(|s| s.to_string()).collect();
    Some(verify::verify_mir(mir, specs, &only, &verify::MirOptions::default()))
}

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

/// The options for a file that is in no package: the edition is this crate's own.
pub(super) fn probe_opts() -> verify::MirOptions {
    verify::MirOptions { edition: Some(verify::Edition::Rust2024), ..Default::default() }
}

/// What an outcome is, without its details.
pub(super) fn verdict(o: &FnOutcome) -> &'static str {
    match o {
        FnOutcome::Verified { .. } => "verified",
        FnOutcome::Failed { .. } => "failed",
        FnOutcome::Incomplete { .. } => "incomplete",
        FnOutcome::Skipped { .. } => "skipped",
    }
}

/// Some source files in a directory of their own, removed with the value.
///
/// Tests run in parallel, so no two of these have the same directory.
pub(super) struct Files(std::path::PathBuf);

impl Files {
    pub(super) fn new(files: &[(&str, &str)]) -> Files {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("verif-probe-{}-{seq}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create the probe directory");
        // One path for each file, so that a report's can be compared with it.
        let out = Files(std::fs::canonicalize(&dir).expect("the directory is there"));
        files.iter().for_each(|(name, text)| out.write(name, text));
        out
    }

    pub(super) fn path(&self, name: &str) -> std::path::PathBuf {
        self.0.join(name)
    }

    pub(super) fn write(&self, name: &str, text: &str) {
        let path = self.path(name);
        std::fs::create_dir_all(path.parent().expect("a file is in a directory")).unwrap();
        std::fs::write(path, text).expect("write a source file");
    }

    pub(super) fn verify(&self, root: &str, opts: &verify::MirOptions) -> verify::FileReport {
        verify::verify_file(&self.path(root), &[], opts).expect("the files compile")
    }

    /// Compile `NAME.rs` as a crate of a kind, and give the options of a crate that uses it.
    pub(super) fn with_library(&self, name: &str, kind: &str) -> verify::MirOptions {
        let end = if kind == "proc-macro" { "so" } else { "rlib" };
        let library = self.path(&format!("lib{name}.{end}"));
        let mut cmd = Command::new(rustc().expect("there is a compiler"));
        cmd.args(["--crate-type", kind, "--edition=2021", "-o"]).arg(&library);
        let done = cmd.arg(self.path(&format!("{name}.rs"))).status().expect("rustc runs");
        assert!(done.success(), "{name} compiles");
        let with = format!("{name}={}", library.display());
        verify::MirOptions { rustc_args: vec!["--extern".into(), with], ..probe_opts() }
    }
}

impl Drop for Files {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The report on one source text, or `None` with no `rustc` to ask.
fn report_on(src: &str, opts: &verify::MirOptions) -> Option<verify::FileReport> {
    rustc()?;
    Some(Files::new(&[("probe.rs", src)]).verify("probe.rs", opts))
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
    let report = report_on(src, opts)?;
    let o = report.outcomes.into_iter().find(|(n, _)| n == name).map(|(_, o)| o);
    assert_not_dropped(name, src, o.is_some(), &names(&report.missing));
    o
}

/// The names of the contracts nothing was checked against.
pub(super) fn names(missing: &[verify::Unchecked]) -> Vec<String> {
    missing.iter().map(|m| m.name.clone()).collect()
}

/// Every outcome and the `missing` list for one source, without the
/// "must be present" guard of [`verify_src`] -- for the trait-contract tests,
/// whose whole point is that a declaration has *no* outcome of its own.
pub(super) fn verify_all_outcomes(src: &str) -> (Vec<(String, FnOutcome)>, Vec<String>) {
    let report = report_on(src, &probe_opts()).expect("a toolchain to dump MIR with");
    (report.outcomes, names(&report.missing))
}

/// The `(name, outcome)` pairs for one source, for a test that needs more than one
/// function out of the same file.
///
/// [`verify_src`] returns one outcome and asserts the function was not dropped,
/// which is what a single-function test wants. The modular-call tests need to
/// read a *caller* and confirm what happened to a *callee* in the same run, so
/// this hands back every outcome and lets the test pick.
pub(super) fn verify_all_src(src: &str) -> Option<Vec<(String, FnOutcome)>> {
    Some(report_on(src, &probe_opts())?.outcomes)
}

/// The outcome for `name` out of a multi-function run.
pub(super) fn pick<'a>(outcomes: &'a [(String, FnOutcome)], name: &str) -> &'a FnOutcome {
    outcomes.iter().find(|(n, _)| n == name).map(|(_, o)| o).unwrap_or_else(|| {
        let seen: Vec<&str> = outcomes.iter().map(|(n, _)| n.as_str()).collect();
        panic!("`{name}` missing from {seen:?}")
    })
}

/// What `verif::spec!` expands to, for a source that is compiled on its own.
pub(crate) const SPEC: &str = "macro_rules! spec { ($($c:ident : $b:expr),* $(,)?) => {}; }\n";

/// Check every function of a source. Those called `…_cannot_prove_this` have to fail, and
/// the rest to hold.
pub(crate) fn told_apart(source: &str) {
    if rustc().is_none() {
        return;
    }
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &probe_opts());
    assert!(report.outcomes.len() > 1 && report.missing.is_empty(), "{report}");
    // One that the report does not mention could be anything.
    for false_ in declared(source).filter(|n| n.ends_with("_cannot_prove_this")) {
        assert!(report.outcomes.iter().any(|(n, _)| n.ends_with(false_)), "`{false_}`:\n{report}");
    }
    for (name, o) in &report.outcomes {
        match name.ends_with("_cannot_prove_this") {
            true => assert!(matches!(o, FnOutcome::Failed { .. }), "{name}: {o}"),
            false => assert!(o.is_verified(), "{name}: {o}"),
        }
    }
}

/// Check all functions of a source, contract or not. Those called `…_cannot_prove_this` have to
/// fail, those called `…_is_not_known` have to be left open, and the rest have to hold. What is
/// in a function goes by its own name, and what is of a type by the name of that too.
#[track_caller]
pub(crate) fn sorted(source: &str) {
    if rustc().is_none() {
        return;
    }
    // A feature is asked for in front of everything.
    let begin = source.strip_prefix("#![").and_then(|s| s.find('\n')).map_or(0, |end| end + 3);
    let (asks, rest) = source.split_at(begin);
    let files = Files::new(&[("f.rs", &format!("{asks}{SPEC}{rest}"))]);
    let report = files.verify("f.rs", &MirOptions { all_functions: true, jobs: 4, ..probe_opts() });
    assert!(report.outcomes.len() > 1, "{report}");
    for (name, o) in &report.outcomes {
        let (of, own) = name.rsplit_once("::").unwrap_or(("", name));
        let is_type = |n: &&str| n.trim_start_matches('<').starts_with(char::is_uppercase);
        let mut parts = of.split("::").filter(is_type).chain([own]);
        let is_right = match o {
            FnOutcome::Failed { .. } => parts.any(|n| n.contains("_cannot_prove_this")),
            FnOutcome::Incomplete { .. } => own.ends_with("_is_not_known"),
            _ => {
                let says = |n: &str| n.contains("_prove_this") || n.contains("_not_known");
                o.is_verified() && !parts.any(says)
            }
        };
        assert!(is_right, "{name}: {o}\n{report}");
    }
}

/// The names of the functions, constants and statics that a source declares.
fn declared(source: &str) -> impl Iterator<Item = &str> {
    let word = |s: &'static str| source.match_indices(s).map(move |(at, _)| at + s.len());
    ["fn ", "const ", "static "].into_iter().flat_map(word).map(|at| {
        let name = &source[at..];
        &name[..name.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(name.len())]
    })
}

/// Check every function of a source whose contracts are all false of what they are over. One
/// that is proved is a false proof, and one that nothing is said of is as good as proved.
pub(crate) fn none_is_proved(source: &str) {
    if rustc().is_none() {
        return;
    }
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &MirOptions { jobs: 4, ..probe_opts() });
    for (name, o) in &report.outcomes {
        assert!(!o.is_verified(), "`{name}` does not hold: {o}");
    }
    let said = report.outcomes.len() + report.missing.len() + report.left_out.len();
    let (mut claims, mut over) = (0, 0);
    for line in source.lines() {
        over += line.matches("ensures:").count();
        over += usize::from(over == 0 && line.contains("steps:"));
        if line.contains("fn ") {
            // One over a declaration is not checked but believed.
            let is_declared = line.trim().starts_with("fn ") && line.ends_with(';');
            claims += if is_declared { 0 } else { over };
            over = 0;
        }
    }
    claims += over;
    assert!(said >= claims, "{claims} contracts, and {said} are in the report:\n{report}");
}

/// Compile some functions, each with the statements that `calls` gives for it, and run them.
/// The line that each prints, without those that do not compile.
pub(super) fn compile_and_run(
    rustc: &str,
    dir: &std::path::Path,
    head: &str,
    functions: &[String],
    calls: impl Fn(usize) -> String,
) -> BTreeMap<usize, String> {
    let mut keep: BTreeSet<usize> = (0..functions.len()).collect();
    let mut optimize: &[&str] = &[];
    let (src, exe) = (dir.join("run.rs"), dir.join("run"));
    loop {
        let mut text = head.to_string();
        let mut starts = Vec::new();
        for &i in &keep {
            starts.push((text.lines().count() + 1, i));
            text += &format!("{}fn call{i}() {{\n{}}}\n", functions[i], calls(i));
        }
        let end = text.lines().count();
        text += "fn main() {\n    std::panic::set_hook(Box::new(|_| ()));\n";
        keep.iter().for_each(|i| text += &format!("    call{i}(); println!();\n"));
        std::fs::write(&src, text + "}\n").unwrap();
        let out = Command::new(rustc)
            .args(["--edition", "2021", "-Cdebuginfo=0", "--error-format=short"])
            .args(optimize)
            .arg("-o")
            .args([&exe, &src])
            .output()
            .unwrap();
        if out.status.success() {
            break;
        }
        let before = keep.len();
        let errors = String::from_utf8_lossy(&out.stderr);
        // LLVM fails on some sums of 128 bits when it does not optimize.
        if errors.contains("LLVM ERROR") && optimize.is_empty() {
            optimize = &["-Copt-level=1", "-Coverflow-checks=on", "-Cdebug-assertions=on"];
            continue;
        }
        for line in errors.lines().filter(|l| l.contains(": error")) {
            let at = line.split("run.rs:").nth(1).and_then(|r| r.split(':').next()?.parse().ok());
            let Some(at) = at.filter(|a: &usize| *a <= end) else { continue };
            if let Some((_, i)) = starts.iter().rev().find(|(s, _)| *s <= at) {
                keep.remove(i);
            }
        }
        assert!(keep.len() < before, "rustc failed for no function's sake:\n{errors}");
    }
    let out = Command::new(&exe).output().unwrap();
    let rows = String::from_utf8(out.stdout).unwrap();
    keep.into_iter().zip(rows.lines().map(String::from)).collect()
}

/// What a random test chooses with.
pub(super) struct Dice(u64);

impl Dice {
    pub(super) fn roll(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % n
    }

    pub(super) fn pick<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[self.roll(of.len())]
    }
}

/// The seed, how many programs to make, and the dice, from `VERIF_RANDOM_SEED` and
/// `VERIF_RANDOM_CASES`.
pub(super) fn sweep(cases: u64) -> (u64, u64, Dice) {
    let var = |n: &str, or: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(or);
    let seed = var("VERIF_RANDOM_SEED", 1);
    (seed, var("VERIF_RANDOM_CASES", cases), Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)))
}

/// Check functions of which it is known whether they hold. One that does not must not be
/// verified and one that does must not be refuted, and most of both have to be decided.
///
/// `wanted` has the name of each, the program it is of, and whether it holds.
pub(super) fn agrees(
    dir: &std::path::Path,
    text: &str,
    wanted: &[(String, usize, bool)],
    show: impl Fn(usize) -> String,
) {
    agrees_within(4, dir, text, wanted, show);
}

/// The same, with so many seconds for each. How far one gets in them depends on what else the
/// machine does, so it has to be some more than most need.
pub(super) fn agrees_within(
    seconds: u64,
    dir: &std::path::Path,
    text: &str,
    wanted: &[(String, usize, bool)],
    show: impl Fn(usize) -> String,
) {
    let src = dir.join("check.rs");
    std::fs::write(&src, text).unwrap();
    // Where to leave what was checked, to look at one of them on its own.
    if let Ok(to) = std::env::var("VERIF_RANDOM_KEEP") {
        std::fs::write(to, text).unwrap();
    }
    let opts = MirOptions {
        edition: Some(Edition::Rust2021),
        time_budget: Some(std::time::Duration::from_secs(seconds)),
        jobs: 4,
        ..MirOptions::default()
    };
    let only: Vec<String> = wanted.iter().map(|w| w.0.clone()).collect();
    let outcomes = verify::verify_file(&src, &only, &opts).expect("a report").outcomes;
    std::fs::remove_dir_all(dir).unwrap();

    let by_name: BTreeMap<&str, &FnOutcome> =
        outcomes.iter().map(|(n, o)| (n.as_str(), o)).collect();
    let (mut wrong, mut proved, mut refuted) = (Vec::new(), 0, 0);
    for (name, i, may) in wanted {
        let Some(o) = by_name.get(name.as_str()) else { panic!("`{name}` was not reported") };
        match (o, may) {
            (FnOutcome::Verified { .. }, true) => proved += 1,
            (FnOutcome::Failed { .. }, false) => refuted += 1,
            (FnOutcome::Verified { .. }, false) | (FnOutcome::Failed { .. }, true) => {
                wrong.push(format!("{name}: {o}\n{}", show(*i)));
            }
            _ if std::env::var("VERIF_RANDOM_SHOW").is_ok_and(|s| o.to_string().contains(&s)) => {
                println!("{name}: {o}\n{}", show(*i));
            }
            _ => {}
        }
    }
    let good = wanted.iter().filter(|w| w.2).count();
    let bad = wanted.len() - good;
    println!("{proved} of {good} proved, {refuted} of {bad} refuted");
    assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n\n"));
    assert!(proved * 2 > good, "only {proved} of {good} true contracts were proved");
    assert!(refuted * 2 > bad, "only {refuted} of {bad} false contracts were refuted");
}

/// What the programs of [`hold_what_they_gave`] are run with.
const INPUTS: [(u32, bool); 4] = [(0, false), (3, true), (6, false), (0xFFFF_FFFF, true)];

/// Check random programs, of which each takes a number and a `bool` and gives `gives` numbers.
/// What the machine gave for a few inputs becomes their contract, once as it is, and once with
/// one number changed. A `twin` of one that does what is undefined must not be proved either.
#[allow(clippy::too_many_arguments)]
pub(super) fn hold_what_they_gave(
    rustc: &str,
    (what, seed): (&str, u64),
    head: &str,
    bodies: &[String],
    gives: usize,
    dice: &mut Dice,
    function: &dyn Fn(&str, &str) -> String,
    twin: &dyn Fn(usize) -> Option<String>,
) -> usize {
    let dir = std::env::temp_dir().join(format!("verif-{what}-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let programs = bodies.iter().enumerate().map(|(i, b)| function(&format!("f{i}"), b));
    let rows = compile_and_run(rustc, &dir, head, &programs.collect::<Vec<_>>(), |i| {
        let each = INPUTS.iter().map(|(x, k)| format!("print!(\"{{:?}};\", f{i}({x}, {k}));\n"));
        each.collect()
    });
    assert!(rows.len() * 4 > bodies.len() * 3, "only {} of {} compile", rows.len(), bodies.len());

    let mut text = format!("{SPEC}{head}");
    let mut wanted = Vec::new();
    for (&i, row) in &rows {
        let given: Vec<Vec<u32>> = row
            .trim_end_matches(';')
            .split(';')
            .map(|r| r.trim_matches(['[', ']']).split(", ").map(|n| n.parse().unwrap()).collect())
            .collect();
        let is = |(x, k): (u32, bool)| format!("(x == {x} && k == {k})");
        let any: Vec<String> = INPUTS.iter().map(|x| is(*x)).collect();
        let says = |of: &[u32]| {
            let all = of.iter().enumerate().map(|(j, n)| format!("ret[{j}] == {n}"));
            all.collect::<Vec<_>>().join(" && ")
        };
        let mut add = |name: String, may: bool, ensures: &[String], body: &str| {
            text += &format!("/// requires: {}\n", any.join(" || "));
            ensures.iter().for_each(|e| text += &format!("/// ensures: {e}\n"));
            text += &function(&name, body);
            wanted.push((name, i, may));
        };
        let good = INPUTS.iter().zip(&given).map(|(x, r)| format!("!{} || {}", is(*x), says(r)));
        add(format!("good{i}"), true, &good.collect::<Vec<_>>(), &bodies[i]);
        let (at, one) = ((i + seed as usize) % INPUTS.len(), dice.roll(gives));
        let wrong = given[at][one] ^ (1 << dice.roll(3));
        let bad = format!("!{} || ret[{one}] == {wrong}", is(INPUTS[at]));
        add(format!("bad{i}"), false, &[bad], &bodies[i]);
        if let Some(body) = twin(i) {
            add(format!("undefined{i}"), false, &["true".into()], &body);
        }
    }
    agrees(&dir, &text, &wanted, |i| {
        let twin = twin(i).unwrap_or_default();
        format!("{}\nrust: {}\ntwin: {twin}", bodies[i], rows[&i])
    });
    rows.len()
}
