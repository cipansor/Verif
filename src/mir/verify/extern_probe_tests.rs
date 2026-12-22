//! Dependency artifacts and profiles, against real Cargo builds.

use crate::mir::verify::artifacts::{canonical_compiler, check_probe_compiler, extern_compiles};
use crate::mir::verify::edition::Edition;
use crate::mir::verify::manifest::{dependency_names, extern_name};
use crate::mir::verify::options::MirOptions;
use std::process::Command;

/// `dependency_names` reads the `[dependencies]` table and *only* it: dev and
/// build dependencies are not linked by the verified source, so naming them would
/// add an `--extern` for a crate the file never sees. Both value shapes
/// (`name = "1"`, `name = { … }`) and the `[dependencies.name]` sub-table are read.
#[test]
fn dependency_names_reads_the_dependencies_table_only() {
    let toml = "[package]\nname = \"x\"\n\
                    [dependencies]\n\
                    serde = \"1\"\n\
                    foo = { path = \"../foo\" }\n\
                    [dev-dependencies]\n\
                    criterion = \"0.5\"\n\
                    [build-dependencies]\n\
                    cc = \"1\"\n\
                    [dependencies.bar]\n\
                    version = \"1\"\n";
    assert_eq!(dependency_names(toml), vec!["bar", "foo", "serde"]);
    // No `[dependencies]` at all -> nothing, so `crate_options` is the default.
    assert!(dependency_names("[package]\nname = \"x\"\n").is_empty());
}

/// A hyphenated manifest key becomes an underscored extern, because that is the
/// name Rust spells (`use embedded_hal`), and a hyphenated `--extern
/// embedded-hal=...` names nothing the source can `use`. Found by the external
/// crate demo (C8): `embedded-hal` resolved to no extern and the file failed
/// `E0433` even though the rlib was found.
#[test]
fn a_listed_toolchain_matches_its_short_name() {
    // The selection rule, with the runnability filter injected: that is the rule
    // `have` applies, so a test of `compiler_runs` alone would keep passing if
    // `have` stopped consulting it.
    let all = |_: &str| true;
    // The *installed* name is returned, because that is what `rustup which` is
    // asked for -- and a name from the list cannot install anything, while the
    // short name can.
    assert_eq!(
        select_listed(&["stable-x86_64-unknown-linux-gnu"], "stable", all),
        Some("stable-x86_64-unknown-linux-gnu")
    );
    assert_eq!(
        select_listed(&["1.85-x86_64-unknown-linux-gnu"], "1.85", all),
        Some("1.85-x86_64-unknown-linux-gnu")
    );
    // The exact name wins over a suffixed one.
    assert_eq!(
        select_listed(&["stable-x86_64-unknown-linux-gnu", "stable"], "stable", all),
        Some("stable")
    );
    // A dated nightly and a pinned date both resolve to the install that carries
    // them, and the lookup stays local so neither costs a download.
    assert_eq!(
        select_listed(&["nightly-2026-10-23-x86_64-unknown-linux-gnu"], "nightly", all),
        Some("nightly-2026-10-23-x86_64-unknown-linux-gnu")
    );
    assert_eq!(
        select_listed(&["nightly-2026-10-23-x86_64-unknown-linux-gnu"], "nightly-2026-10-23", all),
        Some("nightly-2026-10-23-x86_64-unknown-linux-gnu")
    );
    // The selection is over *runnable* installs: a foreign one is skipped, and a
    // later runnable install of the same channel is used instead of skipping the
    // whole probe. Returning the foreign one would make the compatibility test
    // pass on a failed spawn -- green, having compiled nothing.
    assert_eq!(
        select_listed(
            &["stable-aarch64-apple-darwin", "stable-x86_64-unknown-linux-gnu"],
            "stable",
            |n| n.contains("x86_64")
        ),
        Some("stable-x86_64-unknown-linux-gnu")
    );
    assert_eq!(
        select_listed(&["stable-aarch64-apple-darwin"], "stable", |_| false),
        None,
        "nothing runnable is a skip, never a selection"
    );
    // A prefix that is not the same channel is not a match.
    assert_eq!(select_listed(&["stableness"], "stable", all), None);
    assert_eq!(select_listed(&["stable-x86_64-unknown-linux-gnu"], "1.85", all), None);
    assert_eq!(select_listed(&[], "stable", all), None);

    // The runner itself: a missing path and a directory are not compilers, and
    // the active one is.
    assert!(!compiler_runs("/nonexistent/rustc"));
    let dir = std::env::temp_dir().join(format!("verif-norun-{}", std::process::id()));
    std::fs::create_dir_all(&dir).ok();
    assert!(!compiler_runs(&dir.to_string_lossy()), "a directory is not a compiler");
    let _ = std::fs::remove_dir_all(&dir);
    if let Some((path, _)) = active() {
        assert!(compiler_runs(&path), "the active compiler runs: {path}");
    }
}

#[test]
fn a_hyphenated_dependency_name_is_an_underscored_extern() {
    assert_eq!(extern_name("embedded-hal"), "embedded_hal");
    assert_eq!(extern_name("scratch_dep"), "scratch_dep");
}

/// The *path* and the *identity* of a toolchain's `rustc`, when it is installed.
///
/// The two are deliberately returned together, because they are not
/// interchangeable: `canonical_compiler` yields an identity (`commit-hash/host`),
/// which is what the probe guard compares, but it is **not** an executable --
/// `Command::new` on it fails. A test that used the identity as the program
/// would skip itself at the first spawn and report `ok` having tested nothing,
/// which is the defect this helper exists to make impossible to write by accident.
///
/// The installed name to ask `rustup which` for: the first matching one that
/// actually *runs*.
///
/// `rustup toolchain list` prints `stable-x86_64-unknown-linux-gnu (default)`,
/// not `stable`, so the match has to accept the `-<triple>` suffix -- otherwise
/// the compatibility tests skip their assertions on a machine where CI installed
/// exactly the toolchains they need.
///
/// The *runnable* filter is what makes a second install of one channel usable:
/// the list can carry one for another host, which matches by name and cannot run
/// here. Returning it would be worse than returning nothing -- `canonical_compiler`
/// falls back to the path when the binary cannot answer `-vV`, so the identity
/// would differ from the producer's and the compatibility test's "a different
/// toolchain must not accept this rlib" would pass on the failed *spawn*: green,
/// having compiled nothing.
///
/// The returned name is also what keeps the lookup local: a name taken from the
/// installed list cannot install anything, while the *short* name can (`rustup
/// which --toolchain nightly` downloads nightly).
fn select_listed<'a>(
    installed: &[&'a str],
    toolchain: &str,
    runs: impl Fn(&str) -> bool,
) -> Option<&'a str> {
    let matching = |n: &str| {
        n == toolchain || n.strip_prefix(toolchain).is_some_and(|rest| rest.starts_with('-'))
    };
    // The exact name wins, then any suffixed one -- each only if it runs.
    installed
        .iter()
        .copied()
        .filter(|n| matching(n))
        .find(|n| *n == toolchain && runs(n))
        .or_else(|| installed.iter().copied().filter(|n| matching(n)).find(|n| runs(n)))
}

fn have(toolchain: &str) -> Option<(String, String)> {
    // `rustup which --toolchain X` *installs* a missing `X`, silently and over the
    // network: a test would block for minutes (or forever, with no network) instead
    // of skipping. `rustup toolchain list` answers from the local state.
    let listed = Command::new("rustup").args(["toolchain", "list"]).output().ok()?;
    let installed = String::from_utf8(listed.stdout).ok()?;
    // Only names the list carries: asking for the short name is what installs a
    // missing toolchain, and `rustup show` (the other way to learn the host) can
    // do the same when the default toolchain is absent.
    let names: Vec<&str> = installed.split_whitespace().filter(|w| !w.starts_with('(')).collect();
    let resolved = select_listed(&names, toolchain, compiler_runs)?;
    let out =
        Command::new("rustup").args(["which", "--toolchain", resolved, "rustc"]).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let path = String::from_utf8(out.stdout).ok()?.trim().to_string();
    if path.is_empty() || !compiler_runs(&path) {
        return None;
    }
    let id = canonical_compiler(&path);
    Some((path, id))
}

/// Does this compiler answer `-vV` on *this* machine?
///
/// `have` resolves an *installed* name, and an install for another host is
/// installed but not runnable here. Returning it would be worse than returning
/// nothing: `canonical_compiler` falls back to the path when the binary cannot
/// answer, so the identity would differ from the producer's, and the
/// compatibility test's "a different toolchain must not accept this rlib" would
/// pass on the failed *spawn* -- green, having compiled nothing.
fn compiler_runs(path: &str) -> bool {
    Command::new(path).arg("-vV").output().is_ok_and(|o| o.status.success())
}

/// The path `rustc` on `PATH` actually runs, and that path's identity.
///
/// `rustup which rustc` (no `--toolchain`) resolves the *active* toolchain, which
/// is the one a bare `rustc` dispatches to -- including a directory override. Using
/// `--toolchain stable` here would be wrong under an override: the bare name would
/// then name a different build than the one asked about.
fn active() -> Option<(String, String)> {
    let out = Command::new("rustup").args(["which", "rustc"]).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let path = String::from_utf8(out.stdout).ok()?.trim().to_string();
    if path.is_empty() {
        return None;
    }
    let id = canonical_compiler(&path);
    Some((path, id))
}

#[test]
fn the_probe_answers_for_the_compiler_that_will_read_the_rlib() {
    // The compiler that built this test binary's `verif` rlib. The *path* is what
    // gets spawned; the identity is only ever compared.
    let producer_path =
        std::env::var("RUSTC").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| "rustc".into());
    let producer = canonical_compiler(&producer_path);
    // A *different* toolchain, if one is installed. Without one there is nothing
    // to compare against, and the test says so rather than passing vacuously.
    let other =
        ["1.85", "nightly", "stable"].into_iter().filter_map(have).find(|(_, id)| *id != producer);
    let Some((other_path, other_id)) = other else {
        eprintln!(
            "skipped: no second toolchain installed, so there is no cross-compiler \
                 case to test (producer identity {producer})"
        );
        return;
    };

    // Build a tiny rlib with `producer`, then ask both compilers to read it.
    let dir = std::env::temp_dir().join(format!("verif-extern-cross-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("lib.rs");
    std::fs::write(&src, "pub fn seven() -> u8 { 7 }\n").unwrap();
    let rlib = dir.join("libprobe_crate.rlib");
    let built = Command::new(&producer_path)
        .args(["--crate-type=lib", "--crate-name", "probe_crate", "-o"])
        .arg(&rlib)
        .arg(&src)
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !built {
        let _ = std::fs::remove_dir_all(&dir);
        panic!(
            "the producing compiler ({producer_path}, identity {producer}) must be able \
                 to build a trivial rlib; without it there is nothing to probe"
        );
    }

    let opts =
        MirOptions { externs: vec![("probe_crate".into(), rlib.clone())], ..MirOptions::default() };
    // The producing compiler reads its own rlib. `extern_compiles` *spawns* the
    // compiler, so it takes the path -- passing the identity here would fail to
    // spawn and read as "rejected", which is why the two are kept apart.
    assert!(
        extern_compiles(&producer_path, &opts),
        "the compiler that built the rlib must accept it ({producer_path}, {producer})"
    );
    // A different toolchain must not -- and that is exactly why the probe and
    // the emitter have to name one compiler. The identities are asserted apart
    // first, so a wrong `other` (the same build under another spelling) cannot
    // make the negative assertion below pass for the wrong reason.
    assert_ne!(producer, other_id, "the cross toolchain must be a different build");
    assert!(
        !extern_compiles(&other_path, &opts),
        "a different toolchain ({other_path}, {other_id}) must not accept an rlib \
             built by {producer_path} ({producer})"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A probed-extern set may only be used by the compiler that probed it.
///
/// This is the invariant the whole `extern_options_with` signature exists for, so
/// it is checked rather than documented: a mismatch is refused with both compilers
/// named. The `None` case (hand-built options) is *not* refused -- a caller may
/// legitimately point at a prebuilt rlib -- so the guard cannot pass by refusing
/// everything.
#[test]
fn a_probed_extern_set_is_refused_by_a_different_compiler() {
    let dir = std::env::temp_dir().join(format!("verif-probe-guard-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("lib.rs");
    std::fs::write(&src, "pub fn one() -> u8 { 1 }\n").unwrap();

    // Hand-built options are not checked: `probed_with` is `None`.
    let hand_built = MirOptions { edition: Some(Edition::Rust2021), ..MirOptions::default() };
    assert!(
        check_probe_compiler("rustc", &hand_built).is_ok(),
        "a hand-built option set names its own rlib and must not be refused"
    );

    // A probed set records its compiler and refuses any other. `check_probe_compiler`
    // canonicalises whatever it is given, so it must be handed an *executable path*
    // here: an identity is not a program, and passing one would exercise the
    // fallback that returns the string unchanged rather than a second compiler.
    let probed = MirOptions {
        edition: Some(Edition::Rust2021),
        probed_with: Some(canonical_compiler("rustc")),
        ..MirOptions::default()
    };
    assert!(
        check_probe_compiler("rustc", &probed).is_ok(),
        "the probing compiler must be accepted"
    );
    let active_id = canonical_compiler("rustc");
    if let Some((other_path, other_id)) =
        ["1.85", "nightly", "stable"].into_iter().filter_map(have).find(|(_, id)| *id != active_id)
    {
        let err = check_probe_compiler(&other_path, &probed)
            .expect_err("a different compiler must be refused");
        // The error names the *identity* of the emitting compiler, which is what the
        // guard compares; asserting on the identity is what proves the second
        // toolchain was actually identified rather than failing to spawn.
        assert!(
            err.contains(&other_id),
            "the error must name the emitting compiler's identity {other_id}: {err}"
        );
        assert_ne!(active_id, other_id, "the two must be different builds");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A bare name and the absolute path naming the same compiler are one identity.
///
/// This is the whole point of [`canonical_compiler`], and it is easy to get wrong.
/// `rustc` on `PATH` is the rustup *shim*, a different file from the toolchain
/// binary, so neither `fs::canonicalize` nor a `PATH` search equates them -- only
/// the compiler's own `-vV` does. The previous version of the guard test could not
/// see that: it canonicalised *both* operands with the same helper, so a helper
/// that returned its input unchanged still compared equal. This test compares a
/// bare name against an absolute path obtained independently, from `rustup which`.
///
/// The absolute path is the **active** toolchain's, resolved by `rustup which rustc`
/// with no `--toolchain`, not `stable`'s: a bare `rustc` dispatches to whatever the
/// override selects, so asking for `stable` explicitly would compare two different
/// builds whenever a directory override points elsewhere, and fail while the
/// identification was correct.
#[test]
fn a_bare_compiler_name_and_its_absolute_path_are_one_identity() {
    let Some((abs, abs_id)) = active() else {
        eprintln!("skipped: no rustup, so there is no shim/path pair to compare");
        return;
    };
    let bare = canonical_compiler("rustc");
    assert_eq!(
        bare, abs_id,
        "a bare `rustc` (the rustup shim) and `rustup which`'s path ({abs}) name one \
             compiler and must canonicalise to one identity; got {bare:?} vs {abs_id:?}"
    );
    // The property the guard depends on: a probed set built from the absolute path
    // accepts the bare name rather than refusing it as a second toolchain.
    let probed =
        MirOptions { probed_with: Some(canonical_compiler(&abs)), ..MirOptions::default() };
    assert!(
        check_probe_compiler("rustc", &probed).is_ok(),
        "a bare name naming the probed compiler must not be refused"
    );
}

/// Two different toolchains are two identities.
///
/// The guard is only useful if it can tell them apart, so the identity is not
/// "some string that two binaries might share". `1.85` and stable are different
/// builds and must differ.
#[test]
fn two_toolchains_are_two_identities() {
    let (Some((a_path, a)), Some((b_path, b))) = (have("stable"), have("1.85")) else {
        eprintln!("skipped: stable and 1.85 must both be installed to compare them");
        return;
    };
    assert_ne!(
        a, b,
        "stable ({a_path}) and 1.85 ({b_path}) are different builds and must not \
             share an identity"
    );
}
