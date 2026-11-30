//! The `cargo verif` binary (U2): end to end.
//!
//! These tests run the *built* binary (`CARGO_BIN_EXE_cargo-verif`, which cargo
//! sets for an integration test of the same package) on a throwaway crate, and
//! assert the exit code and the printed report. That is the only way to check
//! what a user actually sees: the library tests pin `FileReport`, and these pin
//! the command that renders it and maps it to a process exit code.
//!
//! A true contract must exit `0` and print "all contracts held"; a false one must
//! exit `1` and name the failing obligation. A `--function` filter must verify
//! only that function, so a clean function in a file with a broken one still
//! exits `0`.
#![cfg(feature = "std")]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

static SEQ: AtomicU32 = AtomicU32::new(0);

/// A throwaway crate directory, so the frontend resolves an edition from a real
/// `Cargo.toml` rather than a loose file.
fn scratch_crate(lib_rs: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "verif-cargo-verif-{}-{}",
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("create scratch crate");
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
    )
    .expect("write manifest");
    std::fs::write(dir.join("src").join("lib.rs"), lib_rs).expect("write lib.rs");
    dir
}

/// Run the built binary on a file and return `(exit code, combined output)`.
fn run(args: &[&str], file: &Path) -> (i32, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cargo-verif"));
    if let Ok(rustc) = std::env::var("VERIF_RUSTC") {
        cmd.env("VERIF_RUSTC", rustc);
    }
    // `crate_options` honours `CARGO_TARGET_DIR`, so an ambient value would send the
    // probe looking outside the fixture's own `target/` -- and the test would fail
    // (or, worse, pass against another build) for a reason that has nothing to do
    // with what it checks.
    cmd.env_remove("CARGO_TARGET_DIR");
    cmd.arg("--file").arg(file);
    for a in args {
        cmd.arg(a);
    }
    let out = cmd.output().expect("run cargo-verif");
    let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&out.stderr));
    (out.status.code().unwrap_or(-1), text)
}

/// True when a compiler is reachable, so the test does not fail on a machine
/// with none. Reported, not silently passed.
fn have_rustc() -> bool {
    if let Ok(rustc) = std::env::var("VERIF_RUSTC") {
        return Command::new(rustc).arg("--version").output().map(|o| o.status.success()).unwrap_or(false);
    }
    Command::new("rustc").arg("--version").output().map(|o| o.status.success()).unwrap_or(false)
}

const TWO_FNS: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: x > 0, ensures: ret == x, }
pub fn id_pos(x: u32) -> u32 { x }
spec! { requires: true, ensures: ret == 7, }
pub fn wrong(x: u32) -> u32 { x }
"#;

#[test]
fn a_true_contract_exits_zero() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(TWO_FNS);
    let lib = dir.join("src").join("lib.rs");
    let (code, text) = run(&["--function", "id_pos"], &lib);
    assert_eq!(code, 0, "a true contract must exit 0, output:\n{text}");
    assert!(text.contains("all contracts held"), "output:\n{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_false_contract_exits_one_and_names_the_failure() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(TWO_FNS);
    let lib = dir.join("src").join("lib.rs");
    let (code, text) = run(&[], &lib);
    assert_eq!(code, 1, "a false contract must exit 1, output:\n{text}");
    assert!(text.contains("FAILED"), "the report must name the failure, output:\n{text}");
    assert!(
        text.contains("postcondition"),
        "the failing obligation is the postcondition, output:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn json_output_is_a_single_object_with_a_summary() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(TWO_FNS);
    let lib = dir.join("src").join("lib.rs");
    let (code, text) = run(&["--format", "json"], &lib);
    // `wrong` fails, so the run is not clean and exits 1 -- but the JSON is still
    // emitted (a machine consumer wants the report, not just the exit code).
    assert_eq!(code, 1, "a false contract must exit 1, output:\n{text}");
    let json = text.trim();
    assert!(json.starts_with('{') && json.ends_with('}'), "one JSON object:\n{json}");
    for key in ["\"file\":", "\"outcomes\":", "\"summary\":", "\"clean\":false", "\"failed\":1"] {
        assert!(json.contains(key), "JSON must carry {key}:\n{json}");
    }
    assert!(json.contains("\"name\":\"wrong\""), "JSON must name the failing function:\n{json}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sarif_output_is_a_2_1_0_run_with_one_result_per_failure() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    // A failing function: one `error` result naming it, at version 2.1.0.
    let dir = scratch_crate(TWO_FNS);
    let lib = dir.join("src").join("lib.rs");
    let (code, text) = run(&["--format", "sarif"], &lib);
    assert_eq!(code, 1, "a false contract must exit 1, output:\n{text}");
    let sarif = text.trim();
    for key in [
        "\"version\":\"2.1.0\"",
        "\"runs\":",
        "\"results\":",
        "\"ruleId\":\"verif.failed\"",
        "\"level\":\"error\"",
        "\"text\":\"wrong:",
        "\"region\":{\"startLine\":",
    ] {
        assert!(sarif.contains(key), "SARIF must carry {key}:\n{sarif}");
    }
    let _ = std::fs::remove_dir_all(&dir);

    // A clean function: `results` is empty, so code scanning has nothing to report.
    let dir = scratch_crate(TWO_FNS);
    let lib = dir.join("src").join("lib.rs");
    let (code, text) = run(&["--format", "sarif", "--function", "id_pos"], &lib);
    assert_eq!(code, 0, "a true contract must exit 0, output:\n{text}");
    let sarif = text.trim();
    assert!(
        sarif.contains("\"results\":[]"),
        "a clean run must emit an empty results array:\n{sarif}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_function_filter_ignores_the_broken_sibling() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    // The same file has a broken `wrong`, but selecting `id_pos` must still be
    // clean -- the filter is a real restriction, not a label.
    let dir = scratch_crate(TWO_FNS);
    let lib = dir.join("src").join("lib.rs");
    let (code, text) = run(&["--fn", "id_pos"], &lib);
    assert_eq!(code, 0, "--function id_pos must ignore `wrong`, output:\n{text}");
    assert!(!text.contains("wrong"), "the broken sibling must not be reported:\n{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A multi-file crate: `cargo verif --file src/lib.rs` reads the contracts from the
/// module files (`mod a;` -> `src/a.rs`), keyed by the `mod`-qualified path, so a
/// crate's modules are verified -- not silently reported clean. A clean module
/// verifies (exit 0) and a false contract in the module is refuted (exit 1), each
/// naming the module function.
#[test]
fn a_multi_module_crate_is_verified_through_its_root() {
    if !have_rustc() {
        eprintln!("skipping a_multi_module_crate_is_verified_through_its_root: no rustc");
        return;
    }
    let dir = scratch_crate("pub mod a;\n");
    let lib = dir.join("src").join("lib.rs");
    let module = dir.join("src").join("a.rs");

    std::fs::write(
        &module,
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         spec! { requires: x <= 100, ensures: ret <= 100, }\n\
         pub fn clampish(x: u8) -> u8 { if x > 100 { 100 } else { x } }\n",
    )
    .expect("write module");
    let (code, out) = run(&[], &lib);
    assert_eq!(code, 0, "a clean module must verify: {out}");
    assert!(out.contains("a::clampish"), "the module function must be named: {out}");

    std::fs::write(
        &module,
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         spec! { requires: true, ensures: ret == 99, }\n\
         pub fn bad(x: u8) -> u8 { x }\n",
    )
    .expect("rewrite module");
    let (code, out) = run(&[], &lib);
    assert_eq!(code, 1, "a false module contract must fail: {out}");
    assert!(out.contains("a::bad"), "the failing module function must be named: {out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// `--function clampish` selects the report's `a::clampish`; the unmatched-name guard
/// must accept that tail match rather than exit 2 without printing the verdict.
#[test]
fn a_function_filter_accepts_a_module_function_by_its_short_name() {
    if !have_rustc() {
        eprintln!("skipping a_function_filter_accepts_a_module_function_by_its_short_name: no rustc");
        return;
    }
    let dir = scratch_crate("pub mod a;\n");
    let lib = dir.join("src").join("lib.rs");
    let module = dir.join("src").join("a.rs");
    std::fs::write(
        &module,
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         spec! { requires: x <= 100, ensures: ret <= 100, }\n\
         pub fn clampish(x: u8) -> u8 { if x > 100 { 100 } else { x } }\n",
    )
    .expect("write module");

    let (code, out) = run(&["--function", "clampish"], &lib);
    assert_eq!(code, 0, "--function clampish must accept the module function: {out}");
    assert!(out.contains("a::clampish"), "the verdict must be printed: {out}");

    let (code, out) = run(&["--function", "a::clampish"], &lib);
    assert_eq!(code, 0, "--function a::clampish must work too: {out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A crate that `use`s a *path dependency*: `cargo verif` finds the dependency's rlib
/// in the crate's own `target` and passes it as `--extern`, so the file compiles and
/// its contract is checked. Without this the frontend's `rustc` fails `E0432`
/// (unresolved import) and the tool reports "could not run" over a crate that builds
/// fine under cargo -- C8's dependency half. A clean contract verifies and a false one
/// is still refuted, so the dependency did not hide the check.
#[test]
fn a_crate_with_a_dependency_is_verified() {
    if !have_rustc() {
        eprintln!("skipping a_crate_with_a_dependency_is_verified: no rustc");
        return;
    }
    let cargo_ok = Command::new("cargo")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !cargo_ok {
        eprintln!("skipping a_crate_with_a_dependency_is_verified: no cargo");
        return;
    }
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let root = std::env::temp_dir().join(format!("verif-dep-{}-{}", std::process::id(), n));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("dep").join("src")).unwrap();
    std::fs::create_dir_all(root.join("app").join("src")).unwrap();
    std::fs::write(
        root.join("dep").join("Cargo.toml"),
        "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    std::fs::write(
        root.join("dep").join("src").join("lib.rs"),
        "pub struct Wrapper(pub u32);\n",
    )
    .unwrap();
    std::fs::write(
        root.join("app").join("Cargo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\
         [dependencies]\ndep = { path = \"../dep\" }\n",
    )
    .unwrap();
    let lib = root.join("app").join("src").join("lib.rs");
    let true_src = "use dep::Wrapper;\n\
         macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         spec! { requires: x <= 100, ensures: ret <= 100, }\n\
         pub fn clampish(x: u8) -> u8 { if x > 100 { 100 } else { x } }\n\
         #[allow(dead_code)]\n\
         fn uses(_w: Wrapper) {}\n";
    std::fs::write(&lib, true_src).unwrap();
    // Build so the dependency's rlib exists, with the compiler the frontend will use
    // (an rlib from another toolchain is unreadable -- `E0514`).
    let mut build = Command::new("cargo");
    build
        .current_dir(root.join("app"))
        .arg("build")
        .arg("--offline")
        .arg("-q");
    if let Ok(rustc) = std::env::var("VERIF_RUSTC") {
        build.env("RUSTC", rustc);
    }
    let built = build.output().expect("run cargo build");
    assert!(
        built.status.success(),
        "cargo build of the path-dep fixture failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );

    let (code, out) = run(&[], &lib);
    assert_eq!(code, 0, "a crate with a dependency must verify: {out}");
    assert!(out.contains("clampish"), "the function must be named: {out}");

    std::fs::write(
        &lib,
        "use dep::Wrapper;\n\
         macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         spec! { requires: true, ensures: ret == 99, }\n\
         pub fn bad(x: u8) -> u8 { x }\n\
         #[allow(dead_code)]\n\
         fn uses(_w: Wrapper) {}\n",
    )
    .unwrap();
    let (code, out) = run(&[], &lib);
    assert_eq!(code, 1, "a false contract in a crate with a dependency must fail: {out}");
    assert!(out.contains("bad"), "the failing function must be named: {out}");
    let _ = std::fs::remove_dir_all(&root);
}

/// An *associated function* call (`S::new()`) must resolve to its own body in a
/// crate that has module files.
///
/// The owner and trait maps are keyed by the *snapshot* line (the crate's sources
/// concatenated, `mod a;` inlined), while the parser recorded the line rustc
/// printed. For a single-file crate the two coincide; with one module file every
/// later `impl` shifts, so *no* `Type::method` call resolved and a local
/// associated function was reported "call to unmodelled function" -- `semver`'s
/// `Identifier::empty` alone blocked 15 functions.
#[test]
fn an_associated_function_call_resolves_in_a_multi_file_crate() {
    if !have_rustc() {
        eprintln!("skipping an_associated_function_call_resolves_in_a_multi_file_crate: no rustc");
        return;
    }
    let dir = scratch_crate(
        "pub mod a;\n\
         macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         pub struct S;\n\
         impl S {\n\
         spec! { requires: true, ensures: true, }\n\
         pub fn new() -> S { S }\n\
         }\n\
         spec! { requires: true, ensures: ret == 1, }\n\
         pub fn caller_root() -> u8 { let _ = S::new(); 1 }\n",
    );
    let lib = dir.join("src").join("lib.rs");
    std::fs::write(
        dir.join("src").join("a.rs"),
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         pub struct A;\n\
         impl A {\n\
         spec! { requires: true, ensures: true, }\n\
         pub const fn cnew() -> A { A }\n\
         }\n\
         spec! { requires: true, ensures: ret == 1, }\n\
         pub fn caller_mod() -> u8 { let _ = A::cnew(); 1 }\n",
    )
    .expect("write module");

    let (code, out) = run(&[], &lib);
    assert_eq!(code, 0, "a local associated function must be inlined: {out}");
    for name in ["caller_root", "a::caller_mod", "new", "cnew"] {
        assert!(out.contains(name), "the report must name `{name}`: {out}");
    }
    assert!(
        !out.contains("unmodelled function"),
        "no call may be unmodelled here: {out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// `match c.op` on an *enum-typed field* of a struct argument decides.
///
/// The field's tag is an input like any other, so it is seeded with the variant
/// discriminants as its domain; without that the field read was `Unknown`, the
/// `switchInt` reported "unmodelled switch discriminant", and every function that
/// matched on a struct field was undecided. The false half is asserted too: a
/// postcondition that holds for only one variant must be *refuted*, which is what
/// shows the tag is symbolic rather than a constant.
#[test]
fn a_match_on_an_enum_typed_field_decides_and_a_false_one_refutes() {
    if !have_rustc() {
        eprintln!("skipping a_match_on_an_enum_typed_field_decides_and_a_false_one_refutes: no rustc");
        return;
    }
    let body = |ensures: &str| {
        format!(
            "macro_rules! spec {{ ($($c:ident : $b:expr,)*) => {{}}; }}\n\
             pub enum Op {{ Exact, Greater, Less }}\n\
             pub struct C {{ pub op: Op }}\n\
             spec! {{ requires: true, ensures: {ensures}, }}\n\
             pub fn pick(c: &C) -> u8 {{\n\
             match c.op {{ Op::Exact => 1, Op::Greater => 2, Op::Less => 3 }}\n\
             }}\n"
        )
    };
    let dir = scratch_crate(&body("ret >= 1"));
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    // A field's enum tag is seeded from the *source* declaration, and that seed is
    // withdrawn under A1 (`FIELD_ENUM_SEEDS` in `src/mir/spec.rs`): three review
    // rounds each found a shape where the source named the wrong enum, and a wrong
    // tag domain excludes real variants -- a false proof. So this shape is
    // undecided (`1`), not proved, until the type can be confirmed from the dump.
    assert_eq!(code, 1, "with the source-derived seed withdrawn, no proof: {out}");
    assert!(out.contains("pick"), "the function must be named: {out}");

    std::fs::write(&lib, body("ret == 1")).expect("rewrite");
    let (code, out) = run(&[], &lib);
    // With the seed withdrawn this is `incomplete` rather than `failed`, so the
    // assertion is the direction that survives either verdict: no proof comes out
    // for a claim that holds on one variant only.
    assert_eq!(code, 1, "a claim that holds for one variant must not be proved: {out}");
    // Exit 1 covers a skip and a missing body as well, so the verdict must be about
    // `pick`'s *own* line. Two ways a naive search goes wrong: the tally prints
    // "0 skipped, 0 missing" whatever happened, and a missing body prints `MISSING`
    // in upper case -- so the line is selected by its `name:line` prefix and the
    // verdict word is required, not merely the absence of the others.
    let line = out
        .lines()
        .find(|l| l.trim_start().starts_with("pick:"))
        .unwrap_or("");
    // The report spells a refutation `FAILED:` and an undecided run `incomplete`, so
    // the comparison is case-folded -- a lowercase-only search rejected exactly the
    // verdict it wanted, the same trap as `MISSING` one round earlier.
    let verdict = line.to_lowercase();
    assert!(
        verdict.contains("incomplete") || verdict.contains("failed"),
        "the verdict must be a reached, non-proof answer about `pick` itself, output:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A `Drop` impl with a 128-bit local is refused, not a crash.
///
/// The destructor's body is *executed* by the inliner, and the root's
/// `first_unrepresentable_type` cannot see a callee's locals, so a `u128` cast in
/// a destructor reached `smt::truncate` and aborted the whole run. A panic is not
/// a refusal: it reports nothing and takes the process down.
#[test]
fn an_inlined_destructor_with_a_128_bit_local_is_refused_not_panicked() {
    if !have_rustc() {
        eprintln!("skipping an_inlined_destructor_with_a_128_bit_local_is_refused_not_panicked: no rustc");
        return;
    }
    let dir = scratch_crate(
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\
         pub struct W;\n\
         impl Drop for W {\n\
         fn drop(&mut self) { let b = 1u64 as u128 * 3; let _ = b; }\n\
         }\n\
         spec! { requires: true, ensures: ret == 1, }\n\
         pub fn f() -> u8 { let _w = W; 1 }\n",
    );
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    assert_ne!(code, -1, "the run must not be killed: {out}");
    assert!(
        !out.contains("width must be 1..=64"),
        "a 128-bit destructor local must be a refusal, not a panic: {out}"
    );
    // The width message alone. The earlier form accepted `not modelled` too, and
    // that arm is satisfied when the destructor was never *found* -- so the test
    // could pass without ever reaching the guard it exists to check.
    assert!(
        out.contains("64-bit engine"),
        "the refusal must name the engine's width limit: {out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A field assignment replaces the field's *tag* as well as its value.
///
/// The tag store and the field store are separate, and a write that updated only
/// the value left the seeded tag behind: `c.op = Op::B; match c.op` took the arm
/// for the tag the field held before the write. Both directions are asserted,
/// because a fix that dropped the tag entirely would refuse (and a fix that kept
/// the stale one would prove the false twin).
const FIELD_WRITE: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Op { A, B }
pub struct C { pub op: Op }
spec! { requires: true, ensures: ret == 2, }
pub fn assign_then_match() -> u8 {
    let mut c = C { op: Op::A };
    c.op = Op::B;
    match c.op { Op::A => 1, Op::B => 2 }
}
spec! { requires: true, ensures: ret == 1, }
pub fn assign_then_match_bad() -> u8 {
    let mut c = C { op: Op::A };
    c.op = Op::B;
    match c.op { Op::A => 1, Op::B => 2 }
}
// `d` is taken by value: `c = *d` through a `&C` is `E0507` (a non-`Copy` struct
// cannot be moved out of a shared reference), so the fixture would not compile
// and the test would report a frontend failure instead of the shape it names.
spec! { requires: true, ensures: ret >= 1, }
pub fn copy_then_match(d: C) -> u8 {
    let mut c = C { op: Op::A };
    c = d;
    match c.op { Op::A => 1, Op::B => 2 }
}
spec! { requires: true, ensures: ret == 1, }
pub fn copy_then_match_bad(d: C) -> u8 {
    let mut c = C { op: Op::A };
    c = d;
    match c.op { Op::A => 1, Op::B => 2 }
}
// The tag here is *seeded* from the argument (a local struct literal has no
// field tag at all), so this is the shape that exercises replacing one -- and
// through a `&mut`, so the write reaches the same store the read consults.
spec! { requires: c.op == 0, ensures: ret == 2, }
pub fn assign_arg_then_match(c: &mut C) -> u8 {
    c.op = Op::B;
    match c.op { Op::A => 1, Op::B => 2 }
}
spec! { requires: c.op == 0, ensures: ret == 1, }
pub fn assign_arg_then_match_bad(c: &mut C) -> u8 {
    c.op = Op::B;
    match c.op { Op::A => 1, Op::B => 2 }
}
// A helper that writes the field is **not** in this fixture: `set_b(&mut c);
// match c.op` with `ensures: ret == 1` is reported `verified` (measured in CI),
// which is a false proof -- the caller's tag and field both keep the pre-call
// value. Recorded as the top open item (`N1`) in `ROADMAP.md` -- not in
// `SOUNDNESS.md`, whose every row must name a fixture that fails when the fix is
// reverted, and no fixture can hold an open bug. A fixture asserting the opposite
// would fail; one asserting this would pin a bug as correct.
fn pick(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }
spec! { requires: true, ensures: ret >= 1, }
pub fn helper_match(c: &C) -> u8 { pick(c) }
spec! { requires: true, ensures: ret == 1, }
pub fn helper_match_bad(c: &C) -> u8 { pick(c) }
"#;

#[test]
fn a_field_write_updates_the_tag_a_match_reads() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(FIELD_WRITE);
    let lib = dir.join("src").join("lib.rs");
    // The *safety* direction only, for the four field-write shapes: the false twin
    // must never be reported `verified`, whichever way it is answered (a
    // counterexample and a refusal are both honest; a proof of the pre-write arm is
    // not). The *positive* direction -- the true contract deciding -- is still open
    // for this shape and is recorded in `ROADMAP.md`; asserting it here would claim
    // a fix that is not demonstrated.
    for f in [
        "assign_then_match_bad",
        "copy_then_match_bad",
        "helper_match_bad",
        "assign_arg_then_match_bad",
    ] {
        let (code, out) = run(&["--function", f], &lib);
        // `1`, not merely "non-zero": exit 2 is "the tool could not run" (a missing
        // target, an unreadable file), which would make a *broken* run look like a
        // refused claim.
        assert_eq!(code, 1, "`{f}` claims the pre-write arm and must be refused or refuted:\n{out}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A `requires` that names a tag outside the field's own enum domain is
/// unsatisfiable -- but only once the type fact is part of the predicate, which is
/// why the vacuity check has to run *after* the domain is conjoined.
const IMPOSSIBLE_TAG: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Op { A, B, C }
pub struct C { pub op: Op }
spec! { requires: c.op == 3, ensures: ret == 1, }
pub fn impossible_tag(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2, Op::C => 3 } }
"#;

#[test]
fn an_impossible_field_tag_precondition_is_vacuous() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(IMPOSSIBLE_TAG);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    // `1` = a verdict was reached and it is a finding. `2` would mean the tool could
    // not run, which proves nothing.
    assert_eq!(code, 1, "an unsatisfiable `requires` is a finding, not a proof:\n{out}");
    assert!(
        !out.contains("all contracts held"),
        "the run must not claim the contracts held:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Two modules that each declare `Op` must keep their own variant domains. Keyed
/// by the bare name, the later declaration overwrote the earlier, so `a`'s field
/// was constrained to `b`'s tags and a real arm became unreachable -- the false
/// `ret == 1` below would then verify.
const SAME_ENUM_NAME: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub mod a {
    pub enum Op { A, B }
    pub struct C { pub op: Op }
    spec! { requires: true, ensures: ret >= 1, }
    pub fn f(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }
    spec! { requires: true, ensures: ret == 1, }
    pub fn f_bad(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }
}
pub mod b {
    pub enum Op { Other }
}
"#;

#[test]
fn two_modules_with_one_enum_name_keep_their_own_domains() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(SAME_ENUM_NAME);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "f"], &lib);
    // A field's enum tag is seeded from the *source* declaration, and that seed is
    // withdrawn under A1 (`FIELD_ENUM_SEEDS` in `src/mir/spec.rs`): three review
    // rounds each found a shape where the source named the wrong enum, and a wrong
    // tag domain excludes real variants -- a false proof. So this shape is
    // undecided (`1`), not proved, until the type can be confirmed from the dump.
    assert_eq!(code, 1, "with the source-derived seed withdrawn, no proof:\n{out}");
    let (code, out) = run(&["--function", "f_bad"], &lib);
    assert_ne!(code, 0, "`a::f_bad` claims a false arm and must not verify:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A `#[cfg]`-disabled field does not exist in the compiled struct, so a layout
/// that keeps it seeds every later field's tag from the wrong index. The layout is
/// dropped instead, which makes the claim *unreadable* -- and the one outcome the
/// test forbids is `verified`.
const CFG_FIELD: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Small { Only }
pub enum Op { A, B }
pub struct C {
    #[cfg(any())]
    pub spare: Small,
    pub op: Op,
}
spec! { requires: true, ensures: ret == 1, }
pub fn cfg_field_bad(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }
"#;

#[test]
fn a_cfg_disabled_field_never_seeds_the_wrong_tag() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(CFG_FIELD);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    assert_eq!(code, 1, "the false arm must be refused or refuted, not proved:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A struct in a module whose field names the module's own enum. Keyed by the bare
/// name, the crate-root `Op { Only }` answered for `a::C.op`, whose domain then
/// admitted only tag 0 -- so `a`'s `B` arm was unreachable and the false
/// `ret == 1` verified.
const SCOPED_FIELD_ENUM: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Op { Only }
pub mod a {
    pub enum Op { A, B }
    pub struct C { pub op: Op }
    spec! { requires: true, ensures: ret >= 1, }
    pub fn f(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }
    spec! { requires: true, ensures: ret == 1, }
    pub fn f_bad(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }
}
"#;

#[test]
fn a_module_field_enum_is_not_the_crate_root_one() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(SCOPED_FIELD_ENUM);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "f"], &lib);
    // A field's enum tag is seeded from the *source* declaration, and that seed is
    // withdrawn under A1 (`FIELD_ENUM_SEEDS` in `src/mir/spec.rs`): three review
    // rounds each found a shape where the source named the wrong enum, and a wrong
    // tag domain excludes real variants -- a false proof. So this shape is
    // undecided (`1`), not proved, until the type can be confirmed from the dump.
    assert_eq!(code, 1, "with the source-derived seed withdrawn, no proof:\n{out}");
    let (code, out) = run(&["--function", "f_bad"], &lib);
    assert_ne!(code, 0, "`a::f_bad` claims an unreachable arm and must not verify:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A payload match on a *uniquely named* module enum. The bare key is an alias of
/// one declaration, so counting it as a second claimant refused the payload read.
const MODULE_PAYLOAD: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub mod m {
    pub enum Choice { Empty, Full(u8) }
}
spec! { requires: true, ensures: ret <= 255, }
pub fn payload(c: &m::Choice) -> u8 { match c { m::Choice::Empty => 0, m::Choice::Full(v) => *v } }
"#;

#[test]
fn a_payload_match_on_a_module_enum_is_read() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(MODULE_PAYLOAD);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    // The *payload* read does not depend on the source-derived tag seed (which is
    // withdrawn under A1): it binds the variant's field directly, so this shape is
    // still decided -- and the contract is true, so it must verify.
    assert_eq!(code, 0, "the payload read must be modelled, output:\n{out}");
    // Exit 0 alone is not evidence: an empty run (no function reached) also exits 0,
    // and the tally contains the word "verified" whatever happened. The line is
    // selected by its `name:line` prefix -- a bare `contains("payload")` matched the
    // `verifying <path>` header whenever the temp directory was named `payload`.
    let line = out
        .lines()
        .find(|l| l.trim_start().starts_with("payload:"))
        .unwrap_or("");
    assert!(
        line.contains("verified"),
        "the report must show `payload` verified, output:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A field typed by the struct's own *type parameter* names whatever the caller
/// instantiated. Resolving it to a same-named module enum assumed that enum's
/// discriminants as the tag domain, and the concrete argument here is the *other*
/// `Op` -- so the model admitted only tag 0 and could certify an arm Rust never
/// takes.
const GENERIC_FIELD_ENUM: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Op { A, B }
pub mod a {
    pub enum Op { Only }
    pub struct C<Op> { pub op: Op }
}
spec! { requires: true, ensures: ret == 1, }
pub fn generic_field_bad(c: &a::C<crate::Op>) -> u8 {
    match c.op { crate::Op::A => 1, crate::Op::B => 2 }
}
"#;

#[test]
fn a_type_parameter_field_does_not_borrow_a_module_enum() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(GENERIC_FIELD_ENUM);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    // `1` = a verdict was reached and it is not a proof. Exit 2 would mean the tool
    // could not run, which proves nothing.
    assert_eq!(code, 1, "the `B` arm is reachable and must not be ruled out:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A nongeneric inline struct whose *field* mentions a generic type. The generic
/// list is only what follows the struct's own name, so `PhantomData<Op>` must not
/// declare a parameter `Op` -- if it did, the concrete `op: Op` field would lose
/// its tag and the match on it would go undecided.
const PHANTOM_FIELD: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Op { A, B }
pub struct C { pub op: Op, pub marker: core::marker::PhantomData<Op> }
spec! { requires: true, ensures: ret >= 1, }
pub fn phantom_field(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }
"#;

#[test]
fn a_field_generic_argument_is_not_a_struct_parameter() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(PHANTOM_FIELD);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    // A field's enum tag is seeded from the *source* declaration, and that seed is
    // withdrawn under A1 (`FIELD_ENUM_SEEDS` in `src/mir/spec.rs`): three review
    // rounds each found a shape where the source named the wrong enum, and a wrong
    // tag domain excludes real variants -- a false proof. So this shape is
    // undecided (`1`), not proved, until the type can be confirmed from the dump.
    assert_eq!(code, 1, "with the source-derived seed withdrawn, no proof:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A comment between the struct's name and its generic list. The list is still
/// read (`Op` *is* a parameter), so the field must not borrow a same-named module
/// enum's smaller domain -- the fixture pins that no proof comes out. The
/// *unreadable*-head fallback (a `//` comment, which cannot be stepped over on one
/// line) is pinned by `mir::spec::tests::a_head_that_cannot_be_read_refuses_the_params`,
/// which needs no compiler.
const COMMENTED_GENERICS: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Op { A, B }
pub mod a {
    pub enum Op { Only }
    pub struct C /* the parameter */ <Op> { pub op: Op }
}
spec! { requires: true, ensures: ret == 1, }
pub fn commented_generics_bad(c: &a::C<crate::Op>) -> u8 {
    match c.op { crate::Op::A => 1, crate::Op::B => 2 }
}
"#;

#[test]
fn a_commented_generic_list_never_borrows_an_enum_domain() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(COMMENTED_GENERICS);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    assert_eq!(code, 1, "an unreadable head must not produce a proof:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A `const` parameter after a nested bound. A const generic lives in the value
/// namespace, so it shadows no type: `mode: Mode` is still the enum and must keep
/// its tag.
const CONST_PARAM: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Mode { A, B }
pub struct C<T: core::marker::Copy, const Mode: usize> {
    pub mode: Mode,
    pub marker: T,
}
spec! { requires: true, ensures: ret >= 1, }
pub fn const_param(c: &C<u8, 4>) -> u8 { match c.mode { Mode::A => 1, Mode::B => 2 } }
"#;

#[test]
fn a_const_parameter_does_not_shadow_a_concrete_enum() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(CONST_PARAM);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    // A field's enum tag is seeded from the *source* declaration, and that seed is
    // withdrawn under A1 (`FIELD_ENUM_SEEDS` in `src/mir/spec.rs`): three review
    // rounds each found a shape where the source named the wrong enum, and a wrong
    // tag domain excludes real variants -- a false proof. So this shape is
    // undecided (`1`), not proved, until the type can be confirmed from the dump.
    assert_eq!(code, 1, "with the source-derived seed withdrawn, no proof:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A tuple struct's parameter list must be recorded like a named struct's. Left
/// unset it read as "unreadable head", so a concrete `Wrapper(Mode)` lost its tag
/// and the match on `w.0` went undecided.
const TUPLE_FIELD_ENUM: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
pub enum Mode { A, B }
pub struct Wrapper(Mode);
spec! { requires: true, ensures: ret >= 1, }
pub fn tuple_enum(w: &Wrapper) -> u8 { match w.0 { Mode::A => 1, Mode::B => 2 } }
spec! { requires: true, ensures: ret == 1, }
pub fn tuple_enum_bad(w: &Wrapper) -> u8 { match w.0 { Mode::A => 1, Mode::B => 2 } }
"#;

#[test]
fn a_tuple_struct_field_keeps_its_enum_tag() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(TUPLE_FIELD_ENUM);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "tuple_enum"], &lib);
    // The source-derived seed is withdrawn under A1, so the tuple field is
    // undecided rather than proved; the false twin below still pins that the `B`
    // arm is never ruled out.
    assert_eq!(code, 1, "with the source-derived seed withdrawn, no proof:\n{out}");
    let (code, out) = run(&["--function", "tuple_enum_bad"], &lib);
    assert_eq!(code, 1, "the `B` arm is reachable and must not be ruled out:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The shape N1 recorded as a *false proof*: a helper writes an enum-typed field
/// through `&mut`, then the caller matches on that field. Whatever the verdict is
/// now, it must never be `verified` -- the claim below is false of the program (the
/// match takes the `B` arm and returns 2). This fixture exists to *measure* the
/// shape: before the source-derived tag seed was withdrawn it was reported
/// `verified`; with the seed off it is expected to be undecided. Either way, a proof
/// here is a bug.
const HELPER_FIELD_WRITE: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
#[derive(Clone, Copy)]
pub enum Op { A, B }
pub struct C { pub op: Op }
fn set_b(c: &mut C) { c.op = Op::B; }
spec! { requires: true, ensures: ret == 1, }
pub fn helper_write_then_match_bad(c: &mut C) -> u8 {
    set_b(c);
    match c.op { Op::A => 1, Op::B => 2 }
}
"#;

#[test]
fn a_helper_write_to_an_enum_field_is_never_proved() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(HELPER_FIELD_WRITE);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&[], &lib);
    assert_eq!(
        code, 1,
        "the `B` arm is reachable through the helper's write, so no proof:\n{out}"
    );
    let line = out
        .lines()
        .find(|l| l.trim_start().starts_with("helper_write_then_match_bad:"))
        .unwrap_or("");
    let verdict = line.to_lowercase();
    assert!(
        verdict.contains("incomplete") || verdict.contains("failed"),
        "the verdict must be a reached, non-proof answer, output:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A crate with a **dependency**: the frontend compiles one file with no Cargo
/// graph behind it, so every `use dep::…` is `E0432` unless the caller supplies the
/// rlib. Measured on `serde_json/src/lib.rs` before `--extern` existed: exit 2 with
/// `E0463`, i.e. the *tool* could not run -- not a verdict about the code.
///
/// The two directions are both asserted, because either alone is satisfiable by a
/// wrong implementation: a pure function must still verify (so the flags did not
/// break the ordinary path), and a function that *calls* the dependency must be
/// `incomplete` rather than proved (the callee's body is not in the dump, so the
/// only sound answer is "undecided").
const WITH_DEP: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: x <= 100, ensures: ret == x + 1, }
pub fn pure(x: u8) -> u8 { x + 1 }
spec! { requires: true, ensures: ret == 3, }
pub fn uses_dep(x: u8) -> u8 { dep::triple(x) }
"#;

#[test]
fn a_dependency_is_resolvable_and_a_call_into_it_is_not_proved() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(WITH_DEP);
    // A real rlib, built by the same compiler the frontend will run.
    let dep_src = dir.join("dep.rs");
    std::fs::write(&dep_src, "pub fn triple(x: u8) -> u8 { x * 3 }\n").expect("write dep");
    let dep_rlib = dir.join("libdep.rlib");
    let built = Command::new(&rustc)
        .args(["--edition=2024", "--crate-type=lib", "--crate-name", "dep", "-o"])
        .arg(&dep_rlib)
        .arg(&dep_src)
        .output()
        .expect("build the dependency rlib");
    assert!(
        built.status.success(),
        "the dependency must build: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    let lib = dir.join("src").join("lib.rs");
    let extern_arg = format!("--extern=dep={}", dep_rlib.display());
    let (code, out) = run(&[&extern_arg, "--function", "pure"], &lib);
    assert_eq!(code, 0, "a pure function beside a dependency must verify:\n{out}");
    let (code, out) = run(&[&extern_arg, "--function", "uses_dep"], &lib);
    assert_eq!(
        code, 1,
        "a call into a dependency has no body in the dump, so it must not be proved:\n{out}"
    );
    let line = out
        .lines()
        .find(|l| l.trim_start().starts_with("uses_dep:"))
        .unwrap_or("");
    assert!(
        line.to_lowercase().contains("incomplete"),
        "the verdict must name the unmodelled call, output:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Build a dependency rlib with the same compiler the frontend runs.
fn build_rlib(rustc: &str, name: &str, src: &str, out: &Path, search: Option<&Path>, leaf: Option<(&str, &Path)>) {
    let dir = out.parent().expect("an output directory");
    std::fs::create_dir_all(dir).expect("create the output directory");
    let src_path = dir.join(format!("{name}.rs"));
    std::fs::write(&src_path, src).expect("write the dependency source");
    let mut cmd = Command::new(rustc);
    cmd.args(["--edition=2024", "--crate-type=lib", "--crate-name", name, "-o"])
        .arg(out)
        .arg(&src_path);
    if let Some(d) = search {
        cmd.arg("-L").arg(d);
    }
    if let Some((n, p)) = leaf {
        cmd.arg("--extern").arg(format!("{n}={}", p.display()));
    }
    let built = cmd.output().expect("build the dependency rlib");
    assert!(
        built.status.success(),
        "`{name}` must build: {}",
        String::from_utf8_lossy(&built.stderr)
    );
}

const WITH_TRANSITIVE_DEP: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: x <= 10, ensures: ret == x + 1, }
pub fn pure(x: u8) -> u8 { x + 1 }
spec! { requires: true, ensures: ret == 3, }
pub fn uses_dep(x: u8) -> u8 { dep::quad(x) }
"#;

/// A manual `--extern` for an alias the manifest probe already resolved must
/// **replace** it. Two candidates for one alias is `E0464` -- the run does not
/// start at all -- so the user's explicit artifact would be unusable exactly when
/// they need it (a crate with a normal `[dependencies]` entry).
///
/// The two artifacts are *not* interchangeable: each exports a `quad!` macro with a
/// different expansion, so which one rustc loaded is decided by the verdict, not
/// merely by the run starting. Keeping only the probed artifact would leave the
/// crate compiling -- and this test passing -- without exercising a replacement.
#[test]
fn a_manual_extern_replaces_the_probed_one() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(WITH_TRANSITIVE_DEP);
    // The manifest names `dep`, and a built artifact exists where the probe looks.
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
         [dependencies]\ndep = \"1\"\n",
    )
    .expect("write manifest with a dependency");
    let probed = dir.join("target").join("debug").join("deps").join("libdep-probed.rlib");
    build_rlib(&rustc, "dep", MACRO_FOUR, &probed, None, None);
    let manual = dir.join("alt").join("libdep.rlib");
    build_rlib(&rustc, "dep", MACRO_FIVE, &manual, None, None);
    let lib = dir.join("src").join("lib.rs");
    std::fs::write(&lib, MACRO_PROBE).expect("write the probed crate");
    let extern_arg = format!("--extern=dep={}", manual.display());
    // The manual artifact's expansion is the one that must be checked.
    let (code, out) = run(&[&extern_arg, "--function", "wants_five"], &lib);
    assert_eq!(
        code, 0,
        "the explicit artifact must be the one used (and not join the probed one, E0464):\n{out}"
    );
    // ... and the probed artifact's expansion must *not* be, which a verdict of
    // "verified" for the other claim would contradict.
    let (code, out) = run(&[&extern_arg, "--function", "wants_four"], &lib);
    assert_eq!(
        code, 1,
        "the probed artifact must be replaced, not merely tolerated:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Each dependency build exports the same macro with a different expansion, so the
/// *loaded* artifact is observable through a verdict: no dependency function has to be
/// modelled for the discriminator to work (a macro expands before MIR).
const MACRO_FOUR: &str = "#[macro_export]\nmacro_rules! quad { ($x:expr) => { $x * 4 } }\n";
const MACRO_FIVE: &str = "#[macro_export]\nmacro_rules! quad { ($x:expr) => { $x * 5 } }\n";

const MACRO_PROBE: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: x <= 50, ensures: ret == x * 4, }
pub fn wants_four(x: u8) -> u8 { dep::quad!(x) }
spec! { requires: x <= 50, ensures: ret == x * 5, }
pub fn wants_five(x: u8) -> u8 { dep::quad!(x) }
"#;

/// A caller-supplied `--search-path` is for a dependency's *transitive* crates; it
/// must not displace the artifact Cargo selected for a direct dependency. Measured
/// before the fix: a newer `libdep-zzz.rlib` in the supplied directory switched the
/// macro expansion and turned a `verified` into a `panic` -- the tool was checking a
/// build the crate does not use.
#[test]
fn a_search_path_does_not_replace_a_direct_dependency() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(MACRO_PROBE);
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
         [dependencies]\ndep = \"1\"\n",
    )
    .expect("write manifest with a dependency");
    let own = dir.join("target").join("debug").join("deps").join("libdep-own.rlib");
    build_rlib(&rustc, "dep", MACRO_FOUR, &own, None, None);
    // A *newer* artifact of the same package, in the directory supplied for
    // transitive resolution only.
    let foreign_dir = dir.join("altdeps");
    let foreign = foreign_dir.join("libdep-zzz.rlib");
    build_rlib(&rustc, "dep", MACRO_FIVE, &foreign, None, None);
    // Make sure mtime ordering would prefer the foreign one if it were scanned.
    let now = std::time::SystemTime::now() + std::time::Duration::from_secs(3600);
    if let Ok(f) = std::fs::File::options().write(true).open(&foreign) {
        let _ = f.set_modified(now);
    }
    let lib = dir.join("src").join("lib.rs");
    let path_arg = format!("--search-path={}", foreign_dir.display());
    let (code, out) = run(&[&path_arg, "--function", "wants_four"], &lib);
    assert_eq!(
        code, 0,
        "the crate's own artifact must still be the one verified:\n{out}"
    );
    let (code, out) = run(&[&path_arg, "--function", "wants_five"], &lib);
    assert_eq!(
        code, 1,
        "a supplied search path must not switch a direct dependency's build:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// `--search-path` must reach the *probe*, not only the final compiler. A
/// dependency whose own transitive crate lives only in that directory fails the
/// probe without it, and the probe then drops the mapping -- so adding the
/// directory afterwards recovers nothing, and the run dies on `E0433`.
#[test]
fn a_search_path_reaches_the_probe() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(WITH_TRANSITIVE_DEP);
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
         [dependencies]\ndep = \"1\"\n",
    )
    .expect("write manifest with a dependency");
    // `leaf` exists only in `altdeps`; `dep` needs it.
    let altdeps = dir.join("altdeps");
    let leaf = altdeps.join("libleaf.rlib");
    build_rlib(&rustc, "leaf", "pub fn twice(x: u8) -> u8 { x * 2 }\n", &leaf, None, None);
    let dep = dir.join("target").join("debug").join("deps").join("libdep-probed.rlib");
    build_rlib(
        &rustc,
        "dep",
        "pub fn quad(x: u8) -> u8 { leaf::twice(leaf::twice(x)) }\n",
        &dep,
        Some(&altdeps),
        Some(("leaf", &leaf)),
    );
    let lib = dir.join("src").join("lib.rs");
    let path_arg = format!("--search-path={}", altdeps.display());
    let (code, out) = run(&[&path_arg, "--function", "pure"], &lib);
    assert_eq!(
        code, 0,
        "the probe must see the supplied search directory, or the dependency is dropped:\n{out}"
    );
    // The negative half: without the directory the run cannot start at all, which is
    // what makes the assertion above evidence rather than a happy path.
    let (code, out) = run(&["--function", "pure"], &lib);
    assert_eq!(
        code, 2,
        "without the directory the dependency's own crate is unresolvable:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A value given as a separate argv must not be mistaken for the next flag:
/// `--search-path $UNSET --format=json` used to swallow `--format=json`, and rustc
/// accepts a nonexistent `-L` silently -- so the run went green with the wrong
/// output format. An attached value is unambiguous and stays allowed.
#[test]
fn an_option_like_separate_value_is_refused() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let dir = scratch_crate(TWO_FNS);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--search-path", "--format=json"], &lib);
    assert_eq!(code, 2, "a missing path must be refused, not taken as the next flag:\n{out}");
    assert!(
        out.contains("looks like an option"),
        "the refusal must say what happened:\n{out}"
    );
    // The attached form is unambiguous: `--my-dir` really is the value, and the run
    // proceeds (rustc tolerates a `-L` directory that does not exist).
    let (code, out) = run(&["--search-path=--my-dir", "--format=json"], &lib);
    assert_eq!(code, 1, "an attached value must be accepted (TWO_FNS has a false contract):\n{out}");
    assert!(out.trim_start().starts_with('{'), "and --format=json must still be honoured:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The profile a direct dependency is read from must be decided by *directory*
/// order, not by which artifact happens to be newest: a stale release build must not
/// shadow the debug build the crate's own `cargo build` produced. The two builds
/// export a `quad!` with different expansions, so the loaded one is visible in the
/// verdict.
#[test]
fn a_stale_release_build_does_not_shadow_the_debug_one() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(MACRO_PROBE);
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
         [dependencies]\ndep = \"1\"\n",
    )
    .expect("write manifest with a dependency");
    let debug = dir.join("target").join("debug").join("deps").join("libdep-dbg.rlib");
    build_rlib(&rustc, "dep", MACRO_FOUR, &debug, None, None);
    let release = dir.join("target").join("release").join("deps").join("libdep-rel.rlib");
    build_rlib(&rustc, "dep", MACRO_FIVE, &release, None, None);
    // The release artifact is *newer*, which is exactly the race: a global
    // newest-wins scan picks it and the debug build is silently replaced.
    let later = std::time::SystemTime::now() + std::time::Duration::from_secs(3600);
    if let Ok(f) = std::fs::File::options().write(true).open(&release) {
        let _ = f.set_modified(later);
    }
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "wants_four"], &lib);
    assert_eq!(code, 0, "the debug build must be the one verified:\n{out}");
    let (code, out) = run(&["--function", "wants_five"], &lib);
    assert_eq!(code, 1, "a newer release artifact must not replace it:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A release rebuild must not be judged against a stale debug artifact: the profile
/// preference is the caller's, and `--profile release` must resolve inside release
/// even though a loadable debug build exists.
#[test]
fn a_release_profile_does_not_use_a_stale_debug_artifact() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(MACRO_PROBE);
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
         [dependencies]\ndep = \"1\"\n",
    )
    .expect("write manifest with a dependency");
    let debug = dir.join("target").join("debug").join("deps").join("libdep-dbg.rlib");
    build_rlib(&rustc, "dep", MACRO_FOUR, &debug, None, None);
    let release = dir.join("target").join("release").join("deps").join("libdep-rel.rlib");
    build_rlib(&rustc, "dep", MACRO_FIVE, &release, None, None);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--profile", "release", "--function", "wants_five"], &lib);
    assert_eq!(code, 0, "the release build must be the one verified:\n{out}");
    let (code, out) = run(&["--profile", "release", "--function", "wants_four"], &lib);
    assert_eq!(code, 1, "a stale debug artifact must not decide the verdict:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// If the preferred profile's artifact cannot be loaded (a partial write, or another
/// compiler's), the other profile must be tried rather than dropping every mapping --
/// which would turn a usable build into "the tool could not run".
#[test]
fn an_unloadable_preferred_artifact_falls_back_to_the_other_profile() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(MACRO_PROBE);
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
         [dependencies]\ndep = \"1\"\n",
    )
    .expect("write manifest with a dependency");
    // A loadable release build, and garbage where the debug one should be.
    let release = dir.join("target").join("release").join("deps").join("libdep-rel.rlib");
    build_rlib(&rustc, "dep", MACRO_FIVE, &release, None, None);
    let debug = dir.join("target").join("debug").join("deps").join("libdep-dbg.rlib");
    std::fs::create_dir_all(debug.parent().unwrap()).expect("create debug/deps");
    std::fs::write(&debug, b"not an rlib").expect("write a corrupt artifact");
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "wants_five"], &lib);
    assert_eq!(
        code, 0,
        "an unloadable preferred artifact must fall back, not drop the dependency:\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

const MACRO_TRIPLE: &str = "#[macro_export]\nmacro_rules! trip { ($x:expr) => { $x * 3 } }\n";

/// Two dependencies, so a failed probe of one can be repaired without losing the
/// other. `dep` expands to `x * 4` in debug; `fmtx` expands to `x * 3` in release.
const TWO_DEPS_PROBE: &str = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: x <= 50, ensures: ret == x * 4, }
pub fn wants_four(x: u8) -> u8 { dep::quad!(x) }
spec! { requires: x <= 50, ensures: ret == x * 3, }
pub fn wants_three(x: u8) -> u8 { fmtx::trip!(x) }
spec! { requires: x <= 50, ensures: ret == x * 5, }
pub fn wants_five(x: u8) -> u8 { dep::quad!(x) }
"#;

fn two_dep_manifest(dir: &Path) {
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
         [dependencies]\ndep = \"1\"\nfmtx = \"1\"\n",
    )
    .expect("write manifest with two dependencies");
}

/// The retry after a failed probe must keep the preferred profile's *working*
/// mappings and only substitute the one that cannot be loaded. Measured before the
/// fix: the retry rebuilt from the other profile alone, so `dep` -- which exists only
/// in debug -- vanished and the crate did not compile at all.
#[test]
fn a_failed_probe_keeps_a_preferred_only_dependency() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(TWO_DEPS_PROBE);
    two_dep_manifest(&dir);
    let dbg = dir.join("target").join("debug").join("deps");
    let rel = dir.join("target").join("release").join("deps");
    // `dep` is built only in debug; `fmtx`'s debug artifact is corrupt, so the
    // preferred set cannot load and the release `fmtx` must be substituted.
    build_rlib(&rustc, "dep", MACRO_FOUR, &dbg.join("libdep-dbg.rlib"), None, None);
    std::fs::create_dir_all(&dbg).expect("create debug/deps");
    std::fs::write(dbg.join("libfmtx-bad.rlib"), b"not an rlib").expect("write corrupt artifact");
    build_rlib(&rustc, "fmtx", MACRO_TRIPLE, &rel.join("libfmtx-rel.rlib"), None, None);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "wants_four"], &lib);
    assert_eq!(code, 0, "the preferred profile's working mapping must survive:\n{out}");
    let (code, out) = run(&["--function", "wants_three"], &lib);
    assert_eq!(code, 0, "the substituted release artifact must be used:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// ...and the substitution must not go further than necessary: with both artifacts
/// loadable after the substitution, the preferred profile's macro must still be the
/// one that expands. Measured before the fix: the retry took the whole other profile,
/// so a *newer release* `dep` decided a debug run's verdict.
#[test]
fn a_failed_probe_does_not_replace_a_working_preferred_macro() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let dir = scratch_crate(TWO_DEPS_PROBE);
    two_dep_manifest(&dir);
    let dbg = dir.join("target").join("debug").join("deps");
    let rel = dir.join("target").join("release").join("deps");
    build_rlib(&rustc, "dep", MACRO_FOUR, &dbg.join("libdep-dbg.rlib"), None, None);
    std::fs::create_dir_all(&dbg).expect("create debug/deps");
    std::fs::write(dbg.join("libfmtx-bad.rlib"), b"not an rlib").expect("write corrupt artifact");
    build_rlib(&rustc, "fmtx", MACRO_TRIPLE, &rel.join("libfmtx-rel.rlib"), None, None);
    // A release `dep` that expands differently: it must *not* be preferred.
    build_rlib(&rustc, "dep", MACRO_FIVE, &rel.join("libdep-rel.rlib"), None, None);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "wants_four"], &lib);
    assert_eq!(code, 0, "the debug macro must still be the one expanded:\n{out}");
    let (code, out) = run(&["--function", "wants_five"], &lib);
    assert_eq!(code, 1, "a release artifact must not replace a working debug one:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Cargo's release profile changes what the code *means*: `cfg!(debug_assertions)`
/// picks a branch. Verifying a release crate with the debug defaults checks a program
/// Cargo does not build.
#[test]
fn the_release_profile_turns_debug_assertions_off() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let src = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: true, ensures: ret == 1, }
pub fn wants_one() -> u8 { if cfg!(debug_assertions) { 1 } else { 2 } }
spec! { requires: true, ensures: ret == 2, }
pub fn wants_two() -> u8 { if cfg!(debug_assertions) { 1 } else { 2 } }
"#;
    let dir = scratch_crate(src);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "wants_one"], &lib);
    assert_eq!(code, 0, "debug is the default, so the debug branch holds:\n{out}");
    let (code, out) = run(&["--function", "wants_two"], &lib);
    assert_eq!(code, 1, "and the release branch must not:\n{out}");
    let (code, out) = run(&["--profile", "release", "--function", "wants_two"], &lib);
    assert_eq!(code, 0, "--profile release must compile the release configuration:\n{out}");
    let (code, out) = run(&["--profile", "release", "--function", "wants_one"], &lib);
    assert_eq!(code, 1, "and the debug branch must no longer hold:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Cargo's release profile may *enable* overflow checks, and the verifier must read
/// the crate's effective settings rather than assuming the defaults: otherwise a
/// panic the shipped build really has is reported as a wrap.
#[test]
fn a_release_overflow_checks_override_is_honoured() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let src = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: true, ensures: ret == x + 1, }
pub fn inc(x: u8) -> u8 { x + 1 }
"#;
    let dir = scratch_crate(src);
    let lib = dir.join("src").join("lib.rs");
    // The default release profile does not check overflow, so `x + 1` wraps.
    let (code, out) = run(&["--profile", "release", "--function", "inc"], &lib);
    assert_eq!(code, 0, "wrapping release build: the identity holds:\n{out}");
    // With the crate's override the same source panics at x == 255.
    let mut manifest = std::fs::read_to_string(dir.join("Cargo.toml")).expect("read manifest");
    manifest.push_str("\n[profile.release]\noverflow-checks = true\n");
    std::fs::write(dir.join("Cargo.toml"), manifest).expect("write manifest");
    let (code, out) = run(&["--profile", "release", "--function", "inc"], &lib);
    assert_eq!(code, 1, "the crate's overflow-checks override must be honoured:\n{out}");
    assert!(out.contains("overflow"), "the failure must name the overflow:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Rust masks a shift amount to the operand's width when the shift is compiled
/// without the overflow check. The engine's `shift_var` zero-fills past the width,
/// so a release run modelled `1u8 << 8` as `0` where the compiled function returns
/// `1` -- a refuted true contract, and the mirror claim provable.
#[test]
fn a_release_shift_masks_its_amount_like_rust() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let src = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: n == 8, ensures: ret == x, }
pub fn masked_is_identity(x: u8, n: u32) -> u8 { x << n }
spec! { requires: n == 8, ensures: ret == 0, }
pub fn masked_is_zero(x: u8, n: u32) -> u8 { x << n }
// A *symbolic* count: `requires: n == 8` pins the argument to a literal, which takes
// the constant path. These two leave `n` symbolic and still separate the masked model
// from the saturating one (which returns 0 for `n == 8` and `n == 11`).
spec! { requires: (n & 7) == 0, ensures: ret == x, }
pub fn symbolic_low_bits_zero(x: u8, n: u32) -> u8 { x << n }
spec! { requires: (n & 7) == 3, ensures: ret == x << 3, }
pub fn symbolic_low_bits_three(x: u8, n: u32) -> u8 { x << n }
"#;
    let dir = scratch_crate(src);
    let lib = dir.join("src").join("lib.rs");
    // In release the count is masked, so `x << 8` is `x << 0`, i.e. `x`.
    let (code, out) = run(&["--profile", "release", "--function", "masked_is_identity"], &lib);
    assert_eq!(code, 0, "a masked count leaves the value unchanged:\n{out}");
    let (code, out) = run(&["--profile", "release", "--function", "masked_is_zero"], &lib);
    assert_eq!(code, 1, "the zero-fill model must not be used in release:\n{out}");
    let (code, out) = run(&["--profile", "release", "--function", "symbolic_low_bits_zero"], &lib);
    assert_eq!(code, 0, "a symbolic amount is masked too:\n{out}");
    let (code, out) = run(&["--profile", "release", "--function", "symbolic_low_bits_three"], &lib);
    assert_eq!(code, 0, "the masked amount is the low bits of the count:\n{out}");
    // In debug the same shift is a checked overflow: a panic, not a value.
    let (code, out) = run(&["--function", "masked_is_identity"], &lib);
    assert_eq!(code, 1, "debug keeps the shift-overflow check:\n{out}");
    assert!(out.contains("shift"), "the failure must name the shift:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// An emitted reproduction must say which profile it was found under: a panic that
/// exists only with overflow checks on passes silently under `cargo test --release`,
/// so the test has to name the command that reproduces it.
#[test]
fn an_emitted_reproduction_names_its_profile() {
    if !have_rustc() {
        eprintln!("cargo_verif: no rustc; skipping");
        return;
    }
    let src = r#"
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }
spec! { requires: x == 255, ensures: ret == x, }
pub fn boom(x: u8) -> u8 { x + 1 }
"#;
    let dir = scratch_crate(src);
    let lib = dir.join("src").join("lib.rs");
    let (code, out) = run(&["--function", "boom", "--emit-test", "boom"], &lib);
    assert_eq!(code, 0, "emitting a reproduction is a success:\n{out}");
    assert!(
        out.contains("cargo test --profile dev"),
        "the reproduction must name the dev profile, not `cargo test`'s test profile:\n{out}"
    );
    let (code, out) = run(
        &["--profile", "release", "--function", "boom", "--emit-test", "boom"],
        &lib,
    );
    assert_eq!(
        code, 2,
        "release without checks does not panic, so there is nothing to emit (exit 2, \
         the tool could not run -- not 1, which would read as a refuted contract):\n{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
