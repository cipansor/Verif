//! `verif-wrap`: a build that fails when a contract does.

use crate::{FAILS, HOLDS, Project, manifest};

#[test]
fn a_contract_that_fails_fails_the_build() {
    for variable in ["RUSTC_WORKSPACE_WRAPPER", "RUSTC_WRAPPER"] {
        let p = Project::library(HOLDS);
        p.wrapped(variable, "build").exits(0);
        p.write("src/lib.rs", FAILS);
        let run = p.wrapped(variable, "build").exits(101);
        run.says(&["src/lib.rs do not all hold", "seven", "postcondition", "x = 0"]);
        // Cargo does not take what failed for built.
        p.wrapped(variable, "build").exits(101);
        p.write("src/lib.rs", HOLDS);
        p.wrapped(variable, "build").exits(0);
        assert!(p.path("target/debug/libdemo.rlib").exists());
    }
    let p = Project::library("pub fn f() -> u8 { \"\" }\n");
    let run = p.wrapped("RUSTC_WORKSPACE_WRAPPER", "build").exits(101);
    assert_eq!(run.stderr.matches("mismatched types").count(), 1, "{}", run.stderr);
}

/// An unwrapped build leaves nothing that would keep the crate from being checked.
#[test]
fn a_build_without_the_wrapper_does_not_stand_in_for_one_with_it() {
    let p = Project::library(FAILS);
    let mut cargo = std::process::Command::new("cargo");
    p.run(".", {
        cargo.arg("build");
        cargo
    })
    .exits(0);
    p.wrapped("RUSTC_WORKSPACE_WRAPPER", "build").exits(101).says(&["seven"]);
}

/// The same source holds in one build and not in another.
#[test]
fn the_contract_is_checked_on_the_build_that_is_made() {
    let source = "/// ensures: ret == 0\npub fn slow() -> u8 { cfg!(feature = \"fast\") as u8 }\n\
                  /// ensures: true\npub fn add(a: u8) -> u8 { a.wrapping_add(1) }\n";
    let p = Project::library(source);
    p.write("Cargo.toml", &manifest("demo", "[features]\nfast = []\n"));
    p.wrapped("RUSTC_WORKSPACE_WRAPPER", "build").exits(0);
    p.wrapped("RUSTC_WORKSPACE_WRAPPER", "build --features fast").exits(101).says(&["slow"]);

    // An optimised build has no overflow checks and no debug assertions.
    let source = "/// ensures: true\npub fn add(a: u8) -> u8 { a + 1 }\n\
                  /// ensures: ret == 0\npub fn d() -> u8 { cfg!(debug_assertions) as u8 }\n";
    let p = Project::library(source);
    p.wrapped("RUSTC_WORKSPACE_WRAPPER", "build").exits(101).says(&["add", "overflow", "d "]);
    p.wrapped("RUSTC_WORKSPACE_WRAPPER", "build --release").exits(0);
}

/// Only what the build is of has to hold. A build script and its dependencies compile as
/// they would, and a crate is not one for its name.
#[test]
fn what_the_crate_depends_on_is_compiled_and_not_checked() {
    let p = Project::new(&[
        (
            "Cargo.toml",
            &manifest(
                "build_script_like",
                "[dependencies]\ndep = { path = \"dep\" }\n\
                 [build-dependencies]\ntool = { path = \"tool\" }\n",
            ),
        ),
        ("build.rs", "fn main() { tool::run(); }\n"),
        ("src/lib.rs", HOLDS),
        // A program that uses the package's own library, renamed by nobody.
        ("src/main.rs", "fn main() { assert_eq!(build_script_like::inc(dep::seven(1)), 2); }\n"),
        ("dep/Cargo.toml", &manifest("dep", "")),
        ("dep/src/lib.rs", FAILS),
        ("tool/Cargo.toml", &manifest("tool", "")),
        ("tool/src/lib.rs", "pub fn run() {}\n"),
    ]);
    p.wrapped("RUSTC_WRAPPER", "run").exits(0);
    p.write("src/lib.rs", &format!("{HOLDS}{FAILS}"));
    p.wrapped("RUSTC_WRAPPER", "build").exits(101).says(&["seven"]);
}
