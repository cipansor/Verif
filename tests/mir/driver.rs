//! The driver: caches, replay, time budgets, externs, multi-file crates.

use crate::support::{probe_opts_with_cfgs, rustc, verify_src_with};
use verif::mir::verify;
use verif::mir::verify::FnOutcome;

/// A warm run can hit one cached verdict and recompute an **undecided** function
/// (a `Skipped` is never stored). That must not write the cache: a write keyed on
/// "we ran the verifier" would rewrite the file on every run.
#[test]
fn the_cache_is_not_written_when_only_an_undecided_function_is_recomputed() {
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif_mixed_cache_{}_{seq}", std::process::id()));
    let cache = dir.join("cache");
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let file = dir.join("f.rs");
    // `undecided` is a `Skipped` (unreadable contract); `pending` is an `Incomplete`
    // (a call the frontend does not model). Neither is cacheable, and a warm run
    // reaches both through the recompute path.
    let src = "/// ensures: ret == 0\npub fn decided() -> u8 { 0 }\n\
               /// ensures: ret == NOT_A_NAME\npub fn undecided() -> u8 { 0 }\n\
               unsafe extern \"C\" { fn ext_call() -> u8; }\n\
               /// ensures: ret <= 9\npub fn pending() -> u8 { unsafe { ext_call() } }\n";
    std::fs::write(&file, src).expect("write fixture");
    let opts = {
        let mut o = probe_opts_with_cfgs(&[]);
        o.cache = Some(cache.clone());
        o
    };
    let entries = || std::fs::read_dir(&cache).map(|d| d.count()).unwrap_or(0);
    let outcome = |r: &verif::mir::verify::FileReport, n: &str| {
        r.outcomes.iter().find(|(k, _)| k == n).map(|(_, o)| o.clone())
    };
    let first = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    assert!(matches!(outcome(&first, "decided"), Some(FnOutcome::Verified { .. })));
    assert!(
        !matches!(outcome(&first, "undecided"), Some(FnOutcome::Verified { .. })),
        "an unreadable contract is not a verdict"
    );
    assert!(
        matches!(outcome(&first, "pending"), Some(FnOutcome::Incomplete { .. })),
        "an unmodelled call is an `Incomplete`, not a verdict"
    );
    assert_eq!(entries(), 1, "only the decided verdict is stored");
    let path = std::fs::read_dir(&cache)
        .expect("cache dir")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .next()
        .expect("one entry");
    let before = std::fs::metadata(&path).and_then(|m| m.modified()).ok();
    let warm = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    assert!(matches!(outcome(&warm, "decided"), Some(FnOutcome::Verified { .. })));
    assert_eq!(entries(), 1, "the warm run adds no entry");
    assert_eq!(
        std::fs::metadata(&path).and_then(|m| m.modified()).ok(),
        before,
        "and rewrites nothing"
    );
}

/// A source file may *name* `verif` -- `use verif::spec;` above an in-code
/// contract block -- but the frontend runs `rustc` on a single file with no Cargo
/// graph behind it, so without an `--extern` entry that import is `E0432`. This
/// pins both halves: the same source is refused with no extern and verified with
/// one, so a `--extern` that never reaches the command line cannot pass.
#[test]
fn an_in_code_contract_can_name_verif_through_an_extern() {
    // Lookup and emission must name ONE compiler: a rlib's metadata is
    // compiler-specific, so probing with one toolchain and emitting with another
    // fails `E0514` even when both are installed and each has its own artifact.
    //
    // The compiler here is the one the *emitter* will use, and it is cargo's: the
    // rlib this test binary links was built by it, and a test binary has no `RUSTC`
    // in its environment. `--emit=mir` is stable, so no nightly is needed. The test
    // deliberately does NOT read `VERIF_RUSTC`: CI points that at a nightly, and
    // probing the stable-built rlib with a nightly is exactly the mismatch this
    // test exists to catch.
    let rustc = std::env::var("RUSTC")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "rustc".to_string());
    if std::process::Command::new(&rustc)
        .arg("--version")
        .output()
        .map(|o| !o.status.success())
        .unwrap_or(true)
    {
        return;
    }

    // `build_script_roots()` needs `OUT_DIR`, which a test binary does not have, so
    // the profile directory is found from the test binary's own path instead.
    // Cargo's layout is its own business (`deps/` or `build/<pkg>/<hash>/out/`, and
    // a stale rlib from an earlier build can sit beside a fresh one), so the walk
    // covers the whole profile and the choice is made by *trying* candidates
    // newest-first until one compiles -- the same rule `extern_options_with` uses.
    let exe = std::env::current_exe().expect("current exe");
    let profile = exe
        .ancestors()
        .find(|a| a.file_name().is_some_and(|n| n == "debug" || n == "release"))
        .expect("a debug or release profile directory above the test binary");

    fn walk(dir: &std::path::Path, depth: u32, out: &mut Vec<std::path::PathBuf>) {
        if depth == 0 {
            return;
        }
        let Ok(entries) = std::fs::read_dir(dir) else { return };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, depth - 1, out);
            } else if p
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("libverif") && n.ends_with(".rlib"))
            {
                out.push(p);
            }
        }
    }

    let mut rlibs = Vec::new();
    walk(profile, 6, &mut rlibs);
    let mut search: Vec<std::path::PathBuf> =
        rlibs.iter().filter_map(|p| p.parent().map(|d| d.to_path_buf())).collect();
    search.sort();
    search.dedup();
    let mut verif_rlibs: Vec<std::path::PathBuf> = rlibs
        .into_iter()
        .filter(|p| {
            p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("libverif-"))
        })
        .collect();
    verif_rlibs.sort();
    verif_rlibs.dedup();
    verif_rlibs
        .sort_by_key(|p| std::cmp::Reverse(std::fs::metadata(p).and_then(|m| m.modified()).ok()));
    assert!(!verif_rlibs.is_empty(), "an rlib of `verif` must exist under {}", profile.display());

    let src = "use verif::spec;\n\nspec! {\n    requires: n <= 200,\n    ensures: ret == n + 1,\n}\npub fn inc(n: u8) -> u8 { n + 1 }\n";

    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-extern-e2e-{}-{seq}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join("probe.rs");
    std::fs::write(&file, src).expect("write probe");

    // Without the extern, `use verif::spec;` cannot resolve: the frontend reports it.
    let bare = verify::verify_file_with_opts(&rustc, &file, &[], &probe_opts());
    assert!(
        bare.is_err(),
        "an import of `verif` must fail without an extern, got: {:?}",
        bare.map(|r| r.outcomes.len())
    );

    // With the extern, the same source verifies. Candidates are tried newest-first,
    // because a stale rlib from another compiler fails the probe (`E0514`) and the
    // next one is the answer -- which is the *same* compiler that emits the MIR.
    let mut verified = false;
    let mut last_err = String::new();
    for rlib in &verif_rlibs {
        let mut opts = probe_opts();
        opts.externs = vec![("verif".to_string(), rlib.clone())];
        opts.search_paths = search.clone();
        match verify::verify_file_with_opts(&rustc, &file, &[], &opts) {
            Ok(report) => {
                verified = report
                    .outcomes
                    .iter()
                    .find(|(n, _)| n == "inc")
                    .is_some_and(|(_, o)| o.is_verified());
                if verified {
                    break;
                }
                last_err = format!("{:?}", report.outcomes);
            }
            Err(e) => last_err = e,
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        verified,
        "with a working extern the in-code contract must verify; last error: {last_err}"
    );
}

/// Options for a probe written to a loose temp file.
///
/// A probe has no `Cargo.toml` above it, so the edition cannot be resolved from a
/// manifest -- and it is never guessed. The tests name the crate's own edition
/// (2024) explicitly. The corpus files (`actuator.rs`, `realistic.rs`) do live
/// under this repository's `Cargo.toml`, so those tests use the plain entry point
/// and exercise the manifest resolution path instead.
pub(super) fn probe_opts() -> verify::MirOptions {
    verify::MirOptions { edition: Some(verify::Edition::Rust2024), ..Default::default() }
}

/// A slow function must produce a *verdict*, not silence: the exploration budget
/// turns a run that would outlast any caller into `Incomplete`, and the same
/// function with no budget still verifies. Both directions matter -- a budget
/// that reported `Incomplete` for everything would pass the first half alone.
///
/// The fixture is a loop with a division in it, which is the shape that made
/// `ryu 1.0.18` run past 500 s: the *path* budget does not bound it, because
/// each path's diagram is larger than the last.
#[test]
fn a_slow_function_reports_the_time_budget_instead_of_running_on() {
    // A *zero* budget, not a small one: the property is "the clock is consulted
    // before the work", and a 1 ms budget would only prove it on a machine slow
    // enough to miss the deadline -- an optimised build can finish this fixture
    // inside a millisecond, which is exactly how the first version of this test
    // failed. `Duration::ZERO` is expired at the first check by construction.
    let src = r#"
/// requires: n <= 20
/// unwind: 20
/// ensures: ret <= 20
pub fn counted(n: u8) -> u8 {
    let mut i = 0u8;
    let mut c = 0u8;
    while i < n {
        let d = (i as u32) / 7;
        if d == 0 { c += 1; }
        i += 1;
    }
    c
}
"#;
    let zero = verify::MirOptions {
        edition: Some(verify::Edition::Rust2024),
        time_budget: Some(std::time::Duration::ZERO),
        ..Default::default()
    };
    let Some(o) = verify_src_with("counted", src, &zero) else { return };
    match &o {
        FnOutcome::Incomplete { reasons, .. } => {
            assert!(
                reasons
                    .iter()
                    .any(|r| r.contains("time budget") && r.contains("VERIF_TIME_BUDGET_MS")),
                "the refusal must name the budget and how to raise it: {reasons:?}"
            );
            // Zero paths: the clock is checked *before* the first query, so an
            // expired budget stops the function before any exploration. A clock
            // started at the first path would report at least one.
            assert!(
                reasons.iter().any(|r| r.contains("stopped after 0 paths")),
                "an expired budget must stop before the first path: {reasons:?}"
            );
        }
        other => panic!("an expired budget must refuse, not decide: {other:?}"),
    }
    let unlimited = verify::MirOptions {
        edition: Some(verify::Edition::Rust2024),
        time_budget: None,
        ..Default::default()
    };
    let Some(o) = verify_src_with("counted", src, &unlimited) else { return };
    assert!(
        matches!(o, FnOutcome::Verified { .. }),
        "with no budget the same function must verify, got {o:?}"
    );
}

/// The clock starts before the *contract's* solver calls, not at the first path.
///
/// The distinguishing case is a contract the frontend would otherwise refuse: an
/// unbounded symbolic index makes `verify_function_budgeted` run a `prove` for the
/// bound, so a budget that began later would report that refusal (`Skipped`)
/// instead of the timeout. Reporting the timeout is the evidence the clock was
/// already running when the contract was checked.
#[test]
fn an_expired_budget_stops_the_contract_checks_too() {
    // The *contract* names the index, which is what registers the guard the
    // frontend proves: a body-only read registers nothing, so a fixture without
    // it would pass even with the guard removed (measured -- the first version of
    // this test did exactly that).
    let src = r#"
/// ensures: ret == a[i]
pub fn first(a: [u8; 4], i: usize) -> u8 {
    a[i]
}
"#;
    let zero = verify::MirOptions {
        edition: Some(verify::Edition::Rust2024),
        time_budget: Some(std::time::Duration::ZERO),
        ..Default::default()
    };
    let Some(o) = verify_src_with("first", src, &zero) else { return };
    match &o {
        FnOutcome::Incomplete { reasons, .. } => assert!(
            reasons.iter().any(|r| r.contains("time budget")),
            "the timeout must be the reported reason: {reasons:?}"
        ),
        FnOutcome::Skipped { reason } => {
            panic!("the index bound was proved before the clock was consulted: {reason}")
        }
        other => panic!("an expired budget must refuse, not decide: {other:?}"),
    }
}

/// U3: a counterexample becomes a compiling, failing-then-fixed `#[test]`.
///
/// The emitted test calls the refuted function at the counterexample's inputs.
/// While the bug exists the call panics, so the test **fails**; fixing the body
/// makes the *same* test **pass** -- which is what makes it a regression test and
/// not a restatement of the bug. The two halves are the point: a test that passes
/// on both versions proves nothing.
#[test]
fn a_counterexample_becomes_a_failing_then_fixed_test() {
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif_emit_test_{}_{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch dir");

    let buggy = "/// ensures: ret <= 100\n\
                 pub fn bad(n: u8) -> u8 {\n    100 / (n - 5)\n}\n";
    let file = dir.join("buggy.rs");
    std::fs::write(&file, buggy).expect("write fixture");
    let report = verify::verify_file_with_opts(&rustc, &file, &[], &probe_opts())
        .expect("verify the fixture");
    let emitted = verify::emit_test_source(&file, &report, "bad", verify::Profile::Debug)
        .expect("a panic counterexample must become a test");
    assert!(emitted.contains("#[test]"), "must be a `#[test]`:\n{emitted}");
    assert!(
        emitted.contains("bad(0)"),
        "must call at the counterexample input (`n = 0`):\n{emitted}"
    );

    // The buggy body: the emitted test compiles and *fails* (the call panics).
    let buggy_src = format!("{buggy}\n{emitted}");
    let buggy_bin = dir.join("buggy_test");
    compile_emitted_test(&rustc, &dir, "buggy_test.rs", &buggy_src, &buggy_bin);
    let out = std::process::Command::new(&buggy_bin).output().expect("run the test binary");
    assert!(
        !out.status.success(),
        "the emitted test must FAIL on the buggy function (it panics), but it passed"
    );

    // The fixed body: the *same* test passes.
    let fixed = "/// ensures: ret <= 100\n\
                 pub fn bad(n: u8) -> u8 {\n    if n < 5 { 0 } else { 100 / (n - 5) }\n}\n";
    let fixed_src = format!("{fixed}\n{emitted}");
    let fixed_bin = dir.join("fixed_test");
    compile_emitted_test(&rustc, &dir, "fixed_test.rs", &fixed_src, &fixed_bin);
    let out = std::process::Command::new(&fixed_bin).output().expect("run the test binary");
    assert!(
        out.status.success(),
        "the same test must PASS on the fixed function, got:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let _ = std::fs::remove_dir_all(&dir);
}

/// Compile a `#[test]`-bearing source with `rustc --test` into an executable.
fn compile_emitted_test(
    rustc: &str,
    dir: &std::path::Path,
    name: &str,
    src: &str,
    out: &std::path::Path,
) {
    let path = dir.join(name);
    std::fs::write(&path, src).expect("write test source");
    let status = std::process::Command::new(rustc)
        .args(["--test", "--edition", "2024", "-C", "overflow-checks=on", "-o"])
        .arg(out)
        .arg(&path)
        .status()
        .expect("spawn rustc");
    assert!(status.success(), "the emitted test must compile: {}", path.display());
}

/// U7: the proof cache reuses a decided verdict when nothing changed, and a change
/// to the program invalidates it.
///
/// A cached `verified` surviving a change to the rule that produced it would be a
/// false proof, so the test proves both halves: the cache *is* consulted (a tampered
/// entry shows through), and a change to the source is a *miss* (the real verdict
/// returns). The key covers the MIR, the contracts, the edition and the engine.
#[test]
fn the_proof_cache_reuses_a_decided_verdict_and_a_change_is_a_miss() {
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif_cache_{}_{seq}", std::process::id()));
    let cache = dir.join("cache");
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let file = dir.join("f.rs");
    let src = "/// ensures: ret == n\npub fn id(n: u8) -> u8 { n }\n\n\
               /// ensures: ret == 7\npub fn wrong(n: u8) -> u8 { n }\n";
    std::fs::write(&file, src).expect("write fixture");

    let mut opts = probe_opts();
    opts.cache = Some(cache.clone());

    let kind = |r: &verify::FileReport, name: &str| {
        r.outcomes.iter().find(|(n, _)| n == name).map(|(_, o)| match o {
            FnOutcome::Verified { .. } => "verified",
            FnOutcome::Failed { .. } => "failed",
            FnOutcome::Incomplete { .. } => "incomplete",
            FnOutcome::Skipped { .. } => "skipped",
        })
    };

    // First run: real verdicts, and a cache entry is written.
    let r1 = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    assert_eq!(kind(&r1, "id"), Some("verified"), "id holds");
    assert_eq!(kind(&r1, "wrong"), Some("failed"), "wrong is refuted");
    let entry =
        std::fs::read_dir(&cache).expect("cache dir").next().expect("one entry").unwrap().path();

    // Second run: same verdicts (reused or recomputed, the answers must agree).
    let r2 = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    assert_eq!(kind(&r2, "id"), Some("verified"));
    assert_eq!(kind(&r2, "wrong"), Some("failed"));

    // Tamper the cache: `id` marked Failed{TAMPERED}. If the cache is consulted the
    // tampered kind shows through -- the only way to observe a hit without timing,
    // and it is exactly the stale value a wrong key would trust.
    std::fs::write(&entry, "F\tid\tTAMPERED\tx\n").expect("tamper cache");
    let r3 = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    let id3 = r3.outcomes.iter().find(|(n, _)| n == "id").map(|(_, o)| o).unwrap();
    assert!(
        matches!(id3, FnOutcome::Failed { kind, .. } if kind.contains("TAMPERED")),
        "the cache must be consulted: a tampered entry should show through, got {id3:?}"
    );

    // Change the source: a new key, so a *miss* -- the real verdict returns, not the
    // tampered one.
    let src2 = "/// ensures: ret == n\npub fn id(n: u8) -> u8 { n }\n\n\
                /// ensures: ret == 8\npub fn wrong(n: u8) -> u8 { n }\n";
    std::fs::write(&file, src2).expect("rewrite fixture");
    let r4 = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    assert_eq!(
        kind(&r4, "id"),
        Some("verified"),
        "a changed source is a cache miss, so the real verdict returns (not the tampered one)"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

/// A1: a contract-only edit in an external module must invalidate the cache.
///
/// The contract lives in the *inlined module text*, not the root source and not the
/// MIR, so keying the cache on the root source alone would let the edit reuse the
/// old verdict — a false proof. The key fingerprints the combined snapshot.
#[test]
fn a_contract_only_edit_in_a_module_invalidates_the_cache() {
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif_modcache_{}_{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let cache = dir.join("cache");
    let lib = dir.join("lib.rs");
    let math = dir.join("math.rs");
    std::fs::write(&lib, "pub mod math;\n").expect("root");
    std::fs::write(&math, "/// ensures: ret == 7\npub fn seven() -> u8 { 7 }\n").expect("math");
    let mut opts = probe_opts();
    opts.cache = Some(cache.clone());

    fn seven(r: &verify::FileReport) -> Option<&FnOutcome> {
        r.outcomes.iter().find(|(k, _)| k == "math::seven" || k == "seven").map(|(_, o)| o)
    }
    let r1 = verify::verify_file_with_opts(&rustc, &lib, &[], &opts).expect("verify");
    assert!(
        matches!(seven(&r1), Some(FnOutcome::Verified { .. })),
        "cold: the module contract holds; got {:?}",
        r1.outcomes
    );
    // Edit *only* the module's contract. The MIR is unchanged; the snapshot is not.
    std::fs::write(&math, "/// ensures: ret == 8\npub fn seven() -> u8 { 7 }\n").expect("math2");
    let r2 = verify::verify_file_with_opts(&rustc, &lib, &[], &opts).expect("verify");
    assert!(
        matches!(seven(&r2), Some(FnOutcome::Failed { .. })),
        "a contract-only module edit must invalidate the cache (else a stale `verified` \
         proves a false contract); got {:?}",
        r2.outcomes
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A2: two trait impls of one method share a *report label* (`S::check`) but must
/// keep *distinct* cache entries — keyed by the MIR definition name, not the label.
#[test]
fn two_trait_impls_of_one_method_get_distinct_cached_verdicts() {
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif_traitcache_{}_{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let cache = dir.join("cache");
    let file = dir.join("lib.rs");
    let src = "pub struct S;\n\
               pub trait A { fn check(&self) -> u8; }\n\
               pub trait B { fn check(&self) -> u8; }\n\
               impl A for S {\n    /// ensures: ret == 9\n    fn check(&self) -> u8 { 1 }\n}\n\
               impl B for S {\n    /// ensures: ret == 1\n    fn check(&self) -> u8 { 1 }\n}\n";
    std::fs::write(&file, src).expect("fixture");
    let mut opts = probe_opts();
    opts.cache = Some(cache.clone());

    let tally = |r: &verify::FileReport| {
        let (mut v, mut f) = (0, 0);
        for (k, o) in &r.outcomes {
            if k.ends_with("::check") {
                match o {
                    FnOutcome::Verified { .. } => v += 1,
                    FnOutcome::Failed { .. } => f += 1,
                    _ => {}
                }
            }
        }
        (v, f)
    };
    let r1 = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    assert_eq!(tally(&r1), (1, 1), "cold: one pass, one fail; got {:?}", r1.outcomes);
    let r2 = verify::verify_file_with_opts(&rustc, &file, &[], &opts).expect("verify");
    assert_eq!(
        tally(&r2),
        (1, 1),
        "warm: the two impls must keep their own verdicts, not share one; got {:?}",
        r2.outcomes
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// U3/finding 3: the emitted replay call uses the *real* declaration's parameter
/// order, not a comment above it that reads the parameters the other way round.
#[test]
fn a_replay_call_uses_the_real_declaration_not_a_comment() {
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif_replay_{}_{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let file = dir.join("f.rs");
    // The comment swaps the order; the real declaration is (a, b). `requires: b == 1`
    // makes the panic happen at `a == 0, b == 1`, so the right call is `bad(0, 1)`.
    std::fs::write(
        &file,
        "// fn bad(b: u8, a: u8)\n/// requires: b == 1\npub fn bad(a: u8, b: u8) -> u8 { 100 / a }\n",
    )
    .expect("fixture");
    let report = verify::verify_file_with_opts(&rustc, &file, &[], &probe_opts()).expect("verify");
    let emitted = verify::emit_test_source(&file, &report, "bad", verify::Profile::Debug)
        .expect("a panic counterexample");
    assert!(
        emitted.contains("bad(0, 1)"),
        "the real parameter order (a, b) must be used, not the comment's; got:\n{emitted}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_multifile_method_contract_is_verified_or_refuted_by_original_location() {
    // A method's contract is keyed by a *snapshot* line; the MIR's `impl_loc` is rustc's
    // original line. The line map translates between them, so a method in a module file
    // and a root method below a `mod` declaration both pair with their own body: a true
    // contract is `Verified`, a false one `Failed` -- never a `missing` (a lost proof) nor
    // a wrong-body `Verified` (a false proof).
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-mf2-{}-{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("lib.rs"), "pub mod m;\npub struct Root;\nimpl Root {\n    /// ensures: ret == 7\n    pub fn rok(&self) -> u8 { 7 }\n    /// ensures: ret == 7\n    pub fn rbad(&self) -> u8 { 8 }\n}\n").unwrap();
    std::fs::write(dir.join("m.rs"), "pub struct Foo;\nimpl Foo {\n    /// ensures: ret == 1\n    pub fn ok(&self) -> u8 { 1 }\n    /// ensures: ret == 1\n    pub fn bad(&self) -> u8 { 2 }\n}\n").unwrap();
    let report = verify::verify_file_with_opts(&rustc, &dir.join("lib.rs"), &[], &probe_opts())
        .expect("frontend");
    let _ = std::fs::remove_dir_all(&dir);
    let get = |n: &str| report.outcomes.iter().find(|(k, _)| k == n).map(|(_, o)| o);
    assert!(
        matches!(get("ok"), Some(FnOutcome::Verified { .. })),
        "module method, true contract -> Verified, got {:?}",
        get("ok")
    );
    assert!(
        matches!(get("bad"), Some(FnOutcome::Failed { .. })),
        "module method, false contract -> Failed, got {:?}",
        get("bad")
    );
    assert!(
        matches!(get("rok"), Some(FnOutcome::Verified { .. })),
        "root method below `mod m;`, true contract -> Verified, got {:?}",
        get("rok")
    );
    assert!(
        matches!(get("rbad"), Some(FnOutcome::Failed { .. })),
        "root method, false contract -> Failed, got {:?}",
        get("rbad")
    );
    assert!(report.missing.is_empty(), "no method should be missing now: {:?}", report.missing);
    // Item 2: the report's `(file, line)` points at the module file, not the root, so a
    // SARIF finding lands in the file that actually holds the function.
    match report.lines.get("ok") {
        Some((Some(f), line)) => {
            assert!(
                f.to_string_lossy().ends_with("m.rs"),
                "module method's report file must be m.rs, got {f:?}"
            );
            assert_eq!(*line, 4, "`fn ok` is at m.rs line 4");
        }
        other => panic!("report.lines[ok] must be (Some(m.rs), 4), got {other:?}"),
    }
    match report.lines.get("rok") {
        Some((Some(f), _)) => assert!(
            f.to_string_lossy().ends_with("lib.rs"),
            "root method's report file must be lib.rs, got {f:?}"
        ),
        other => panic!("report.lines[rok] must be (Some(lib.rs), ..), got {other:?}"),
    }
}

#[test]
fn a_same_named_method_in_two_same_basename_files_is_paired_by_file() {
    // Two module files with the same basename and the SAME method name at the SAME line
    // and column: only the file distinguishes them, so target selection must use the path
    // (not the bare name), or one body gets the other's contract.
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-snn-{}-{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("a")).unwrap();
    std::fs::create_dir_all(dir.join("b")).unwrap();
    std::fs::create_dir_all(dir.join("c")).unwrap();
    std::fs::write(dir.join("lib.rs"), "pub mod a;\npub mod b;\npub mod c;\n").unwrap();
    std::fs::write(dir.join("a.rs"), "pub mod m;\n").unwrap();
    std::fs::write(dir.join("b.rs"), "pub mod m;\n").unwrap();
    std::fs::write(dir.join("c.rs"), "pub mod m;\n").unwrap();
    std::fs::write(
        dir.join("a/m.rs"),
        "pub struct A;\nimpl A {\n    /// ensures: ret == 1\n    pub fn f(&self) -> u8 { 1 }\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("b/m.rs"),
        "pub struct B;\nimpl B {\n    /// ensures: ret == 2\n    pub fn f(&self) -> u8 { 2 }\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("c/m.rs"),
        "pub struct C;\nimpl C {\n    /// ensures: ret == 9\n    pub fn f(&self) -> u8 { 1 }\n}\n",
    )
    .unwrap();
    let report = verify::verify_file_with_opts(&rustc, &dir.join("lib.rs"), &[], &probe_opts())
        .expect("frontend");
    let _ = std::fs::remove_dir_all(&dir);
    // A::f (body 1, ret==1) and B::f (body 2, ret==2) both verify *only* when each gets
    // its own contract and body; a body swap or a contract swap makes BOTH fail.
    let a = report.outcomes.iter().find(|(k, _)| k.contains("A::")).map(|(_, o)| o);
    let b = report.outcomes.iter().find(|(k, _)| k.contains("B::")).map(|(_, o)| o);
    // `Verified { obligations: 0 }` means a dropped contract, which also reads as
    // success -- so require a non-zero obligation count, not merely `Verified`.
    assert!(
        matches!(a, Some(FnOutcome::Verified { obligations, .. }) if *obligations > 0),
        "A::f (ret==1 body 1) must verify with a real obligation; outcomes {:?}",
        report.outcomes
    );
    assert!(
        matches!(b, Some(FnOutcome::Verified { obligations, .. }) if *obligations > 0),
        "B::f (ret==2 body 2) must verify with a real obligation; a swap breaks both; outcomes {:?}",
        report.outcomes
    );
    // A third method with a FALSE contract (ret==9 on a body of 1) must be refuted, so
    // the test cannot pass on two empty `Verified { obligations: 0 }` rows.
    let c = report.outcomes.iter().find(|(k, _)| k.contains("C::")).map(|(_, o)| o);
    assert!(
        matches!(c, Some(FnOutcome::Failed { .. })),
        "C::f (ret==9 body 1) must be refuted on its postcondition; outcomes {:?}",
        report.outcomes
    );
}

#[test]
fn a_multifile_method_with_two_contracts_is_refused() {
    // A module-file method that declares its own contract AND inherits a contracted
    // trait's must be refused (Skipped), not silently checked against one. Before the
    // line-map the method was `missing`; the line-map makes it a target, so
    // `contract_conflict` must translate the line too or the conflict is missed and the
    // trait's promise is dropped.
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-mfc-{}-{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.rs"),
        "pub trait Bump {\n    /// ensures: ret == 9\n    fn bump(&self) -> u8;\n}\npub mod m;\n",
    )
    .unwrap();
    std::fs::write(dir.join("m.rs"), "use crate::Bump;\npub struct S;\nimpl Bump for S {\n    /// ensures: ret == 7\n    fn bump(&self) -> u8 { 7 }\n}\n").unwrap();
    let report = verify::verify_file_with_opts(&rustc, &dir.join("lib.rs"), &[], &probe_opts())
        .expect("frontend");
    let _ = std::fs::remove_dir_all(&dir);
    let o = report.outcomes.iter().find(|(k, _)| k == "bump").map(|(_, o)| o);
    assert!(
        matches!(o, Some(FnOutcome::Skipped { .. })),
        "a module method with its own and an inherited contract must be refused (Skipped), got {o:?}"
    );
}

#[test]
fn a_same_basename_module_does_not_cross_match() {
    // Two module files with the same basename (`m.rs`) in different directories, each with
    // an impl at the same line and column. A basename-only file comparison would pair one
    // body with the other's contract (a false proof); the full-path match keeps them apart.
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-sbn-{}-{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("a")).unwrap();
    std::fs::create_dir_all(dir.join("b")).unwrap();
    std::fs::write(dir.join("lib.rs"), "pub mod a;\npub mod b;\n").unwrap();
    std::fs::write(dir.join("a.rs"), "pub mod m;\n").unwrap();
    std::fs::write(dir.join("b.rs"), "pub mod m;\n").unwrap();
    std::fs::write(
        dir.join("a/m.rs"),
        "pub struct S;\nimpl S {\n    /// ensures: ret == 1\n    pub fn af(&self) -> u8 { 1 }\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("b/m.rs"),
        "pub struct S;\nimpl S {\n    /// ensures: ret == 2\n    pub fn bf(&self) -> u8 { 1 }\n}\n",
    )
    .unwrap();
    let report = verify::verify_file_with_opts(&rustc, &dir.join("lib.rs"), &[], &probe_opts())
        .expect("frontend");
    let _ = std::fs::remove_dir_all(&dir);
    let get = |n: &str| report.outcomes.iter().find(|(k, _)| k == n).map(|(_, o)| o);
    assert!(
        matches!(get("af"), Some(FnOutcome::Verified { .. })),
        "a::m::af (contract 1, body 1) must verify, got {:?}",
        get("af")
    );
    assert!(
        matches!(get("bf"), Some(FnOutcome::Failed { .. })),
        "b::m::bf (contract 2, body 1) must be refuted, got {:?} (a basename cross-match would wrongly verify it)",
        get("bf")
    );
}

/// The cache key covers the `--cfg` set, because the cfg set shapes an enum's tag
/// domain without touching a byte of MIR or source.
///
/// A `#[cfg]`-gated variant is present or absent exactly as in the compiled code, so
/// turning a feature on can widen the tag domain while `rustc` emits *identical* MIR
/// for a function that never inspects the enum. A key over MIR + source + edition +
/// engine alone would then reuse a proof about a different program -- the reviewer's
/// example is a contract `m == M::B || m == M::C`, a theorem on `{B, C}` and false
/// once `A` exists.
///
/// The assertion is on the *key*, observed through the cache directory: one entry
/// after the first run, and a **second** entry once the cfg set changes. That is the
/// property the soundness argument rests on, and it is observable without needing the
/// verdict to move (which today it does not for that example -- an argument enum's
/// tag domain is not conjoined into the path, a separate completeness gap).
#[test]
fn the_cache_key_covers_the_cfg_set_that_shapes_an_enum() {
    let Some(rustc) = rustc() else { return };
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif_cfg_cache_{}_{seq}", std::process::id()));
    let cache = dir.join("cache");
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let file = dir.join("f.rs");
    let src = "pub enum M { B, C, #[cfg(feature = \"extra\")] A }\n\
               /// ensures: ret == 0\n\
               pub fn f(m: M) -> u8 { let _ = m; 0 }\n\
               /// requires: m == M::A\n\
               /// ensures: ret == 0\n\
               pub fn a_only(m: M) -> u8 { let _ = m; 0 }\n";
    std::fs::write(&file, src).expect("write fixture");
    let with = |cfgs: &[&str]| {
        let mut opts = probe_opts_with_cfgs(cfgs);
        opts.cache = Some(cache.clone());
        opts
    };
    let entries = || std::fs::read_dir(&cache).map(|d| d.count()).unwrap_or(0);

    // The `off` run *decides* `extra` (it is in a set of features that does not
    // contain it) rather than leaving it unknown, so the two runs differ in the
    // enum's layout as well as in the key -- a run with no `--cfg` at all leaves
    // every feature undecidable and the layout the same.
    let off = with(&["feature=\"std\""]);
    let report = verify::verify_file_with_opts(&rustc, &file, &[], &off).expect("verify");
    let outcome = |r: &verif::mir::verify::FileReport, n: &str| {
        r.outcomes.iter().find(|(k, _)| k == n).map(|(_, o)| o.clone())
    };
    assert!(
        !matches!(outcome(&report, "a_only"), Some(FnOutcome::Verified { .. })),
        "with `extra` off, `M::A` does not exist and the contract naming it is a refusal"
    );
    assert_eq!(entries(), 1, "the first run writes one entry");
    // The same options reuse that entry rather than writing a second one.
    verify::verify_file_with_opts(&rustc, &file, &[], &off).expect("verify");
    assert_eq!(entries(), 1, "the same cfg set is the same key");

    // The domain changes with `extra`, and the MIR does not. A key without the cfg
    // set would reuse the first entry here, which is the stale hit a wider domain
    // makes a false proof.
    let on = with(&["feature=\"std\"", "feature=\"extra\""]);
    let report = verify::verify_file_with_opts(&rustc, &file, &[], &on).expect("verify");
    assert!(
        matches!(outcome(&report, "a_only"), Some(FnOutcome::Verified { .. })),
        "with `extra` on, `M::A` exists and the contract about it is checked"
    );
    assert_eq!(entries(), 2, "a different cfg set is a different key");

    // Running `off` again must *not* replay the `on` verdict: both entries exist, so
    // the only thing that can keep them apart is the key. This is the on-to-off
    // direction, which is the one a stale hit would prove a false claim in.
    let report = verify::verify_file_with_opts(&rustc, &file, &[], &off).expect("verify");
    assert!(
        !matches!(outcome(&report, "a_only"), Some(FnOutcome::Verified { .. })),
        "the `on` entry must not answer an `off` run"
    );
    assert_eq!(entries(), 2, "the off run reuses its own entry");

    // Reuse, not just isolation: a second `on` run must hit every entry and write
    // nothing, so the directory is unchanged. Asserted on the configuration where
    // every function decides -- a `skipped` function is never cached, so it would
    // recompute (and rewrite) on every run.
    let stamps = |dir: &std::path::Path| -> Vec<(String, std::time::SystemTime)> {
        let mut v: Vec<_> = std::fs::read_dir(dir)
            .map(|d| {
                d.filter_map(|e| e.ok())
                    .map(|e| {
                        let m = e.metadata().and_then(|m| m.modified()).ok();
                        (
                            e.file_name().to_string_lossy().to_string(),
                            m.unwrap_or(std::time::UNIX_EPOCH),
                        )
                    })
                    .collect()
            })
            .unwrap_or_default();
        v.sort();
        v
    };
    let before = stamps(&cache);
    verify::verify_file_with_opts(&rustc, &file, &[], &on).expect("verify");
    assert_eq!(stamps(&cache), before, "a pure cache hit rewrites nothing");

    // A *mixed* warm run: `f` is a hit and `a_only` is recomputed (its contract is a
    // refusal under `on` too, since `M::A` exists but the tag is not reusable), so a
    // write keyed on "we ran the verifier" would rewrite the file. Only a cacheable
    // verdict may write, so the directory must still be untouched.
    let before = stamps(&cache);
    let report = verify::verify_file_with_opts(&rustc, &file, &[], &on).expect("verify");
    assert!(
        matches!(outcome(&report, "f"), Some(FnOutcome::Verified { .. })),
        "the cached verdict is reused on the mixed run"
    );
    assert_eq!(stamps(&cache), before, "an undecided function writes no entry");
}
