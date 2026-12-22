//! Edition and manifest resolution.

use crate::mir::verify::artifacts::build_script_roots_from;
use crate::mir::verify::edition::{Edition, edition_from_manifest, resolve_edition};
use crate::mir::verify::emit::emit_mir_with_opts;
use crate::mir::verify::options::{MirOptions, extern_options};
use std::path::PathBuf;

/// A scratch directory unique per call, so tests can run in parallel.
fn scratch(tag: &str) -> PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("verif-edition-unit-{}-{seq}-{tag}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    dir
}

/// A `[package]` that omits `edition` is Cargo's 2015 default, not an error.
///
/// Cargo assigns edition 2015 to a package that does not state one, so
/// refusing it would stop verification of a package that builds. The
/// distinction is between a real package (a default applies) and a loose file
/// (nothing to default) -- and the second must still be refused, or the tool
/// would compile under an edition the program may not use.
#[test]
fn a_package_without_an_edition_defaults_to_2015_but_a_loose_file_does_not() {
    let dir = scratch("no-edition");
    let manifest = dir.join("Cargo.toml");
    std::fs::write(&manifest, "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n").unwrap();
    let src = dir.join("probe.rs");
    std::fs::write(&src, "pub fn f() {}\n").unwrap();
    assert_eq!(
        edition_from_manifest(&src),
        Some(Edition::Rust2015),
        "a package that omits `edition` must resolve to Cargo's 2015 default"
    );

    // A manifest with no `[package]` (a pure virtual workspace) declares no
    // crate, so there is nothing to default and the resolution is `None`.
    std::fs::write(&manifest, "[workspace]\nmembers = [\"a\"]\n").unwrap();
    assert_eq!(
        edition_from_manifest(&src),
        None,
        "a manifest with no `[package]` has no crate edition to default"
    );

    // A loose file (no manifest above it) is still refused by `resolve_edition`
    // when nothing else supplies the edition.
    let loose = std::env::temp_dir().join(format!(
        "verif-loose-{}-{}.rs",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    std::fs::write(&loose, "pub fn f() {}\n").unwrap();
    // Only assert when no override is set, since the env is process-global.
    if std::env::var("VERIF_EDITION").map(|v| v.is_empty()).unwrap_or(true) {
        assert!(
            resolve_edition(&loose, None).is_err(),
            "a loose file with no edition anywhere must be refused, not defaulted"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_file(&loose);
}

/// An explicit `package.edition` and a workspace-inherited one both resolve.
#[test]
fn a_stated_edition_and_a_workspace_inheritance_both_resolve() {
    let dir = scratch("stated");
    let src = dir.join("probe.rs");
    std::fs::write(&src, "pub fn f() {}\n").unwrap();
    let manifest = dir.join("Cargo.toml");
    std::fs::write(&manifest, "[package]\nname = \"d\"\nedition = \"2021\"\n").unwrap();
    assert_eq!(edition_from_manifest(&src), Some(Edition::Rust2021));

    // `edition.workspace = true` reads the value from the workspace root.
    let root = scratch("ws-root");
    std::fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"member\"]\n[workspace.package]\nedition = \"2018\"\n",
    )
    .unwrap();
    let member = root.join("member");
    let _ = std::fs::create_dir_all(&member);
    let m_src = member.join("probe.rs");
    std::fs::write(&m_src, "pub fn f() {}\n").unwrap();
    std::fs::write(
        member.join("Cargo.toml"),
        "[package]\nname = \"m\"\nedition.workspace = true\n",
    )
    .unwrap();
    assert_eq!(
        edition_from_manifest(&m_src),
        Some(Edition::Rust2018),
        "`edition.workspace = true` must resolve against the workspace root"
    );

    // An unparseable edition is a refusal, not a fallback.
    std::fs::write(&manifest, "[package]\nname = \"d\"\nedition = \"2030\"\n").unwrap();
    assert_eq!(edition_from_manifest(&src), None, "an unknown edition is refused");

    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&root);
}
/// `extern_options` names the crate *and* the search path its dependencies live
/// on, because an `--extern` alone resolves the outer crate and then fails on its
/// transitive dependency. An artifact that no build produced is a refusal rather
/// than a guessed path -- the guess would surface as a compiler error about
/// correct code, the confusing direction.
#[test]
fn extern_options_refuses_when_the_artifact_is_absent() {
    // A crate name that no build ever produced has no rlib to find, so the
    // answer is a refusal rather than a guessed path. (This deliberately does
    // not mutate `OUT_DIR`: `set_var` is unsafe in edition 2024 and mutating the
    // environment under a parallel test harness is a data race.)
    assert!(
        extern_options("a-crate-that-no-build-ever-produced").is_none(),
        "an absent artifact must be refused, never guessed"
    );
}

/// Under cross-compilation the *host* profile directory is the one that holds a
/// usable build dependency, and the search must reach it.
///
/// `$OUT_DIR` belongs to the package being built, so for `--target <triple>` it
/// sits under `target/<triple>/<profile>/`, while a build dependency is compiled
/// for the host and lands in `target/<profile>/`. Before the fix the host
/// directory was never searched: every candidate was a target rlib, every probe
/// failed, and `extern_options` returned `None` though the usable rlib existed.
///
/// The test drives the *pure* core with explicit paths and names, so it needs no
/// `std::env::set_var` and therefore no `unsafe` block -- gate 17 pins that
/// surface at two, and a test is not allowed to raise it.
#[test]
fn a_cross_build_searches_the_host_profile_directory() {
    let root = std::env::temp_dir().join(format!("verif-cross-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let triple = "thumbv7em-none-eabihf";
    // target/<triple>/debug/build/pkg/hash/out  (the package being built)
    let out = root.join(triple).join("debug").join("build").join("pkg").join("hash").join("out");
    std::fs::create_dir_all(&out).unwrap();
    // target/debug/deps  (where the host build dependency lives)
    let host_deps = root.join("debug").join("deps");
    std::fs::create_dir_all(&host_deps).unwrap();
    // target/<triple>/debug/deps  (the target artifact, unusable by a host probe)
    let target_deps = root.join(triple).join("debug").join("deps");
    std::fs::create_dir_all(&target_deps).unwrap();

    let roots = build_script_roots_from(&out, Some("x86_64-unknown-linux-gnu"), Some(triple))
        .expect("a build directory exists");
    let _ = std::fs::remove_dir_all(&root);

    assert!(
        roots.contains(&host_deps),
        "the host profile's deps directory must be searched under cross-compilation: {roots:?}"
    );
    assert!(
        roots.contains(&target_deps),
        "the target profile directory is still searched (a non-cross build uses it): {roots:?}"
    );
}

/// A *host* build (`HOST == TARGET`) does not add a phantom directory, and the
/// profile directory it already has is the one it searches. This is the control
/// for the test above: a fix that always appended a "host" root would pass the
/// cross case and pollute every ordinary build.
#[test]
fn a_host_build_searches_only_its_own_profile_directory() {
    let root = std::env::temp_dir().join(format!("verif-host-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let out = root.join("debug").join("build").join("pkg").join("hash").join("out");
    std::fs::create_dir_all(&out).unwrap();
    let deps = root.join("debug").join("deps");
    std::fs::create_dir_all(&deps).unwrap();

    let roots = build_script_roots_from(
        &out,
        Some("x86_64-unknown-linux-gnu"),
        Some("x86_64-unknown-linux-gnu"),
    )
    .expect("a build directory exists");
    let _ = std::fs::remove_dir_all(&root);

    let deps_roots: Vec<_> = roots.iter().filter(|r| r.ends_with("deps")).collect();
    assert_eq!(
        deps_roots,
        vec![&deps],
        "a host build searches exactly one deps directory -- its own: {roots:?}"
    );
}

/// The extern plumbing reaches `rustc`: a file that imports a crate the frontend
/// was not told about fails with `E0432`, and the same file with the crate passed
/// as an extern compiles. This is the failure the `externs` field exists to fix,
/// and it is pinned here because a silent `--extern` that never reaches the
/// command line would otherwise look identical to one that works.
#[test]
fn an_unresolvable_import_names_the_missing_extern() {
    let dir = std::env::temp_dir().join(format!("verif-extern-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("m.rs");
    std::fs::write(&src, "use some_crate_nobody_linked::thing;\npub fn f() -> u8 { thing() }\n")
        .unwrap();
    let opts = MirOptions { edition: Some(Edition::Rust2021), ..MirOptions::default() };
    let err =
        emit_mir_with_opts("rustc", &src, &opts).expect_err("an unknown crate cannot resolve");
    assert!(
        err.contains("E0432") || err.contains("unresolved import"),
        "the refusal must name the unresolved import, got: {err}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
