//! `cargo verif`.

use crate::json::Json;
use crate::{FAILS, HOLDS, Project, manifest, repository};

/// The result is in the exit code, and "there is no result" has one of its own.
#[test]
fn the_exit_code_tells_a_failure_from_a_run_that_was_none() {
    let p = Project::library(HOLDS);
    p.verif("").exits(0).says(&["demo (lib)", "inc", "1 verified, 0 failed", "all contracts held"]);
    p.write("src/lib.rs", FAILS);
    p.verif("").exits(1).says(&[
        "seven",
        "FAILED: postcondition `ret == 7` — x = 0",
        "did not pass",
        "at src/lib.rs:2",
    ]);
    // A contract nobody can read is not a pass.
    p.write("src/lib.rs", &HOLDS.replace("ret == x + 1", "ret == nonsense"));
    p.verif("").exits(1).says(&["skipped", "nonsense"]);
    p.write("src/lib.rs", "pub fn f() -> u8 { 1 }\n");
    p.verif("").exits(0).says(&["nothing was verified"]);
    p.write("src/lib.rs", "pub fn f() -> u8 { \"\" }\n");
    p.verif("").exits(2).says(&["mismatched types", "cargo check failed"]);
    p.verif("--format=yaml").exits(2).says(&["--format is human, json or sarif"]);
    p.verif("no.rs").exits(2).says(&["there is no file"]);
    p.verif("-p other").exits(2).says(&["no package `other`", "demo"]);
    p.verif("--help").exits(0).says(&["Usage: cargo verif"]);
    p.verif("-V").exits(0).says(&[concat!("cargo-verif ", env!("CARGO_PKG_VERSION"))]);
    let nowhere = Project::new(&[]);
    nowhere.verif("").exits(2).says(&["no Cargo.toml"]);
}

/// Every flag Cargo gives `rustc` is part of the program.
#[test]
fn the_program_is_the_one_cargo_builds() {
    let p = Project::new(&[
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"app\", \"util\"]\ndefault-members = [\"app\"]\n\
             resolver = \"2\"\n[profile.release]\noverflow-checks = false\n\
             [profile.checked]\ninherits = \"release\"\noverflow-checks = true\n",
        ),
        (
            "app/Cargo.toml",
            &manifest(
                "the-app",
                "[features]\ndefault = [\"fast\"]\nfast = []\n\
                 [dependencies]\nhelp = { path = \"../util\", package = \"util\" }\n",
            ),
        ),
        (
            "app/build.rs",
            "fn main() {\n    println!(\"cargo::rustc-check-cfg=cfg(tuned)\");\n    \
             println!(\"cargo::rustc-cfg=tuned\");\n    println!(\"cargo::rustc-env=LIMIT=limit\");\n}\n",
        ),
        (
            "app/src/lib.rs",
            "pub mod part;\n\
             /// ensures: ret == 1\npub fn fast() -> u8 { cfg!(feature = \"fast\") as u8 }\n\
             /// ensures: ret == 1\npub fn tuned() -> u8 { cfg!(tuned) as u8 }\n\
             /// ensures: ret == 4\npub fn quad() -> u8 { help::four!() }\n\
             /// ensures: ret == 5\npub fn env() -> usize { env!(\"LIMIT\").len() }\n\
             /// ensures: ret == 0\npub fn version() -> usize { env!(\"CARGO_PKG_VERSION\").len() - 5 }\n\
             /// ensures: ret == a\npub fn debug(a: u8) -> u8 { if cfg!(debug_assertions) { a } else { 0 } }\n",
        ),
        ("app/src/part.rs", "/// ensures: true\npub fn add(a: u8) -> u8 { a + 1 }\n"),
        ("app/src/main.rs", "/// ensures: ret == 2\nfn two() -> u8 { 2 }\nfn main() { two(); }\n"),
        (
            "app/examples/shown.rs",
            "/// ensures: ret == 3\nfn three() -> u8 { 3 }\nfn main() { three(); }\n",
        ),
        ("util/Cargo.toml", &manifest("util", "")),
        (
            "util/src/lib.rs",
            "#[macro_export]\nmacro_rules! four { () => { 4 }; }\n\
             /// ensures: ret == 0\npub fn wrong() -> u8 { 1 }\n",
        ),
    ]);
    let lib = |changed: &[(&str, &str)]| {
        let mut all = [
            ("debug", "verified"),
            ("env", "verified"),
            ("fast", "verified"),
            ("part::add", "failed"),
            ("quad", "verified"),
            ("tuned", "verified"),
            ("version", "verified"),
        ];
        for (name, outcome) in changed {
            all.iter_mut().filter(|f| f.0 == *name).for_each(|f| f.1 = outcome);
        }
        all.iter().map(|(f, o)| format!("the-app (lib)/{f}: {o}")).collect::<Vec<_>>()
    };
    let with = |mut lib: Vec<String>, more: &[&str]| {
        lib.extend(more.iter().map(|s| s.to_string()));
        lib.sort();
        lib
    };
    let main = "the-app (bin the-app)/two: verified";
    let shown = "the-app (example shown)/three: verified";
    let util = "util (lib)/wrong: failed";
    let (unchecked, slow) =
        ([("part::add", "verified"), ("debug", "failed")], [("fast", "failed")]);
    let checked = [("debug", "failed")];
    for (dir, args, code, want) in [
        (".", "", 1, with(lib(&[]), &[main])),
        ("app/src", "", 1, with(lib(&[]), &[main])),
        ("util", "", 1, vec![util.into()]),
        (".", "--workspace --lib", 1, with(lib(&[]), &[util])),
        (".", "-p util", 1, vec![util.into()]),
        (".", "--manifest-path util/Cargo.toml", 1, vec![util.into()]),
        ("app", "--no-default-features --lib", 1, lib(&slow)),
        ("app", "--no-default-features --features fast --lib", 1, lib(&[])),
        ("app", "--release --lib", 1, lib(&unchecked)),
        ("app", "--profile checked --lib", 1, lib(&checked)),
        (".", "--bin the-app", 0, vec![main.into()]),
        (".", "--example shown", 0, vec![shown.into()]),
        // A file is the crate it is the root of, or its own part of one.
        ("util", "../app/src/main.rs", 0, vec![main.into()]),
        ("util", "../app/examples/shown.rs", 0, vec![shown.into()]),
        (".", "app/src/part.rs", 1, vec!["the-app (lib)/part::add: failed".into()]),
        (".", "app/src/part.rs --release", 0, vec!["the-app (lib)/part::add: verified".into()]),
        (
            ".",
            "--function add --function two",
            1,
            vec![main.into(), "the-app (lib)/part::add: failed".into()],
        ),
    ] {
        let run = p.verif_in(dir, &format!("{args} --format json --quiet")).exits(code);
        assert_eq!(run.outcomes(), want, "`cargo verif {args}` in {dir}\n{}", run.stderr);
    }
    p.verif("--function nobody").exits(2).says(&["no function `nobody`"]);
    p.verif("--bin nothing").exits(2).says(&["nothing", "cargo check failed"]);
}

/// The verdicts and the dumps of the last run are used again, and only while they are of
/// the program there is.
#[test]
fn a_second_run_is_of_the_source_as_it_is_now() {
    let p = Project::library(HOLDS);
    p.verif("").exits(0);
    let verdicts = p.path("target/cargo-verif/verdicts");
    assert_eq!(std::fs::read_dir(&verdicts).unwrap().count(), 1);
    p.verif("").exits(0);
    p.write("src/lib.rs", FAILS);
    p.verif("").exits(1).says(&["seven"]);
    // Cargo takes the crate for compiled, and the dump of it is gone.
    let find = "for f in $(find target/cargo-verif -name '*.verif'); do rm $f; done";
    let mut sh = std::process::Command::new("sh");
    sh.args(["-c", find]);
    p.run(".", sh).exits(0);
    p.verif("").exits(1).says(&["seven"]);
    let p = Project::library(HOLDS);
    p.verif("--no-cache").exits(0);
    assert!(!p.path("target/cargo-verif/verdicts").exists());
    p.verif("--cache kept").exits(0);
    assert_eq!(std::fs::read_dir(p.path("kept")).unwrap().count(), 1);
}

#[test]
fn a_file_in_no_package_is_compiled_by_itself() {
    let p = Project::new(&[
        ("one.rs", HOLDS),
        ("two.rs", FAILS),
        ("three.rs", "/// ensures: ret == 1\npub fn f() -> u8 { cfg!(on) as u8 }\n"),
    ]);
    if std::env::var_os("VERIF_EDITION").is_none() {
        p.verif("one.rs").exits(2).says(&["no Rust edition", "VERIF_EDITION"]);
    }
    p.verif("one.rs --edition 2021").exits(0).says(&["one.rs", "edition 2021"]);
    p.verif("one.rs two.rs --edition 2021").exits(1).says(&["inc", "seven"]);
    p.verif("three.rs --edition 2021").exits(1);
    p.verif("three.rs --edition 2021 -- --cfg on").exits(0);
    // One in a package that no target of it uses is, too.
    let p = Project::library(HOLDS);
    p.write("extra/x.rs", FAILS);
    p.verif("extra/x.rs").exits(1).says(&["in no library or program of `demo`", "seven"]);
}

#[test]
fn json_and_sarif_say_where_each_function_is() {
    let p = Project::library(&format!("pub mod \"m\";\n{HOLDS}").replace("\"m\"", "m"));
    p.write(
        "src/m.rs",
        &format!(
            "{FAILS}/// ensures: ret == \"é\"\npub fn odd() -> u8 {{ 1 }}\n\
                  pub trait T {{\n    /// ensures: true\n    fn owed(&self);\n}}\n"
        ),
    );
    let run = p.verif("--format json").exits(1);
    let report = Json::read(run.stdout.trim()).unwrap();
    let [c] = report.get("crates").list() else { panic!("one crate") };
    let find = |name: &str| c.get("outcomes").list().iter().find(|o| o.get("name").text() == name);
    let seven = find("m::seven").unwrap();
    assert_eq!((seven.get("file").text(), seven.get("line")), ("src/m.rs", &2usize.into()));
    assert_eq!(
        (seven.get("obligation").text(), seven.get("detail").text()),
        ("postcondition", "x = 0")
    );
    assert_eq!(find("inc").unwrap().get("obligations"), &2usize.into());
    assert!(find("m::odd").unwrap().get("reasons").list()[0].get("why").text().contains('é'));
    assert_eq!(c.get("not_checked").list()[0].get("name").text(), "m::T::owed");
    let summary = report.get("summary");
    let count = |k: &str| summary.get(k).to_string();
    let counts = ["verified", "failed", "incomplete", "skipped", "not_checked", "clean"].map(count);
    assert_eq!(counts, ["1", "1", "0", "1", "1", "false"]);

    let run = p.verif("--format sarif").exits(1);
    let log = Json::read(run.stdout.trim()).unwrap();
    assert_eq!(log.get("version").text(), "2.1.0");
    let [sarif] = log.get("runs").list() else { panic!("one run") };
    let found: Vec<String> = sarif
        .get("results")
        .list()
        .iter()
        .map(|r| {
            let place = r.get("locations").list()[0].get("physicalLocation").clone();
            let line = place.get("region").get("startLine").to_string();
            let uri = place.get("artifactLocation").get("uri").text().to_string();
            format!("{} {} {uri}:{line}", r.get("ruleId").text(), r.get("level").text())
        })
        .collect();
    let want = [
        "verif.failed error src/m.rs:2",
        "verif.skipped warning src/m.rs:4",
        "verif.not_checked warning src/m.rs:7",
    ];
    assert_eq!(found, want);
    let rules = sarif.get("tool").get("driver").get("rules").list();
    let ids: Vec<&str> = rules.iter().map(|r| r.get("id").text()).collect();
    assert!(found.iter().all(|f| ids.contains(&f.split(' ').next().unwrap())));
}

#[test]
fn a_panic_is_printed_as_a_test() {
    let p = Project::library(
        "pub fn div(a: u8, b: u8) -> u8 { a / b }\n/// ensures: ret == 1\npub fn f() -> u8 { 2 }\n",
    );
    p.verif("--emit-test div").exits(0).says(&["#[test]", "div(0, 0)", "--profile dev"]);
    p.verif("--emit-test div --release").exits(0).says(&["--profile release"]);
    p.verif("--emit-test f").exits(2).says(&["postcondition"]);
    p.verif("--emit-test g").exits(2).says(&["no function `g`"]);
    // Without a contract it is checked when it is asked for, or when all of them are.
    p.verif("--function div").exits(1).says(&["attempt to divide"]);
    p.verif("").exits(1).says(&["0 verified, 1 failed"]);
    p.verif("--all-functions").exits(1).says(&["0 verified, 2 failed"]);
}

/// The second time what is true of the struct was kept, and it is proved with it again.
#[test]
fn what_was_found_of_a_struct_is_said() {
    let p = Project::library(
        "pub struct Few { xs: [u8; 4], len: usize }
         impl Few {
             pub fn new() -> Few { Few { xs: [0; 4], len: 0 } }
             pub fn push(&mut self, x: u8) {
                 if self.len < 4 { self.xs[self.len] = x; self.len += 1; }
             }
             pub fn all(&self) -> &[u8] { &self.xs[..self.len] }
         }\n",
    );
    for _ in 0..2 {
        let run = p.verif("--all-functions --format json").exits(0);
        let report = Json::read(run.stdout.trim()).unwrap();
        let c = &report.get("crates").list()[0];
        let [few] = c.get("found").list() else { panic!("one struct: {}", run.stdout) };
        assert_eq!(few.get("struct").text(), "Few");
        assert!(few.get("says").list().iter().any(|s| s.text() == "self.len <= self.xs.len()"));
        let outcomes = c.get("outcomes").list();
        let all = outcomes.iter().find(|o| o.get("name").text() == "all").unwrap();
        assert_eq!(all.get("given").list()[0].text(), "Few");
    }
    p.verif("--all-functions").exits(0).says(&["every `Few` has `self.len <= self.xs.len()`"]);
    p.verif("--all-functions --no-search").exits(1).says(&["2 verified, 1 failed"]);
}

/// The second time the bound is one that was kept, and a function without one is asked again.
#[test]
fn a_function_that_is_not_linear_is_found() {
    let sum = "pub fn sum(s: &[u8]) -> u8 { let mut t = 0; for x in s { t ^= x; } t }\n";
    let pairs = "pub fn pairs(s: &[u8]) -> u8 {\n    let mut t = 0;\n    \
                 for x in s { for y in s { t ^= x & y; } }\n    t\n}\n";
    let p = Project::library(sum);
    for _ in 0..2 {
        let run = p.verif("--all-functions --linear --format json").exits(0);
        let report = Json::read(run.stdout.trim()).unwrap();
        let one = &report.get("crates").list()[0].get("outcomes").list()[0];
        assert_eq!(one.get("steps").text(), "2 * s.len() + 16");
    }
    p.verif("--all-functions --linear").exits(0).says(&["steps() <= 2 * s.len() + 16"]);
    p.verif("--all-functions").exits(0);
    p.write("src/lib.rs", &format!("{sum}{pairs}"));
    p.verif("--all-functions").exits(0);
    p.verif("--all-functions --linear").exits(1).says(&["1 verified", "linear in `s.len()`"]);
}

/// The contracts of a crate that uses this one, both ways of writing them.
#[test]
fn a_contract_can_be_written_with_the_macro() {
    let verif = repository().display();
    let dep = format!("[dependencies]\nverif = {{ path = \"{verif}\" }}\n");
    let p = Project::new(&[
        ("Cargo.toml", &manifest("demo", &dep)),
        (
            "src/lib.rs",
            "use verif::spec;\nspec! {\n    requires: n <= 200,\n    ensures: ret == n + 1,\n}\n\
             pub fn inc(n: u8) -> u8 { n + 1 }\n\
             spec! { ensures: ret == n, }\npub fn wrong(n: u8) -> u8 { n / 2 }\n",
        ),
    ]);
    let run = p.verif("--format json --offline").exits(1);
    assert_eq!(run.outcomes(), ["demo (lib)/inc: verified", "demo (lib)/wrong: failed"]);
}
