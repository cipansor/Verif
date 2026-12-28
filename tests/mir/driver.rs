//! From files to a report: several files, the verdict store, time, and replays.

use crate::support::{Files, probe_opts, probe_opts_with_cfgs, rustc, verdict, verify_src_with};
use std::path::{Path, PathBuf};
use std::time::Duration;
use verif::mir::verify::{self, Dump, FileReport, FnOutcome, MirOptions, Unchecked};

/// `name: verdict` for each function, sorted.
pub(super) fn verdicts(report: &FileReport) -> Vec<String> {
    let mut all: Vec<String> =
        report.outcomes.iter().map(|(n, o)| format!("{n}: {}", verdict(o))).collect();
    all.sort();
    all
}

/// The files of a verdict store, with when each was written.
fn stored(cache: &Path) -> Vec<(PathBuf, std::time::SystemTime)> {
    let Ok(dir) = std::fs::read_dir(cache) else { return Vec::new() };
    let mut all: Vec<_> =
        dir.flatten().map(|e| (e.path(), e.metadata().unwrap().modified().unwrap())).collect();
    all.sort();
    all
}

fn with_cache(files: &Files, mut opts: MirOptions) -> (MirOptions, PathBuf) {
    let cache = files.path("cache");
    opts.cache = Some(cache.clone());
    (opts, cache)
}

#[test]
fn a_verdict_is_used_again_until_something_it_depends_on_changes() {
    let Some(_) = rustc() else { return };
    let source = "/// ensures: ret == n\npub fn id(n: u8) -> u8 { n }\n\
                  /// ensures: ret == 7\npub fn wrong(n: u8) -> u8 { n }\n";
    let files = Files::new(&[("f.rs", source)]);
    let (opts, cache) = with_cache(&files, probe_opts());
    let first = files.verify("f.rs", &opts);
    assert_eq!(verdicts(&first), ["id: verified", "wrong: failed"]);

    // What a store says is believed, which is how a hit is told from a second run.
    let [(entry, _)] = &stored(&cache)[..] else { panic!("one store") };
    std::fs::write(entry, "F\tid\tFROM THE STORE\tx\t\n").unwrap();
    assert_eq!(verdicts(&files.verify("f.rs", &opts)), ["id: failed", "wrong: failed"]);

    files.write("f.rs", &source.replace("7", "8"));
    let changed = files.verify("f.rs", &opts);
    assert_eq!(verdicts(&changed), ["id: verified", "wrong: failed"], "a stale verdict");
}

/// The dump is the same before and after: only the source has the contract.
#[test]
fn a_contract_changed_in_a_module_is_checked_again() {
    let Some(_) = rustc() else { return };
    let seven = "/// ensures: ret == 7\npub fn seven() -> u8 { 7 }\n";
    let files = Files::new(&[("lib.rs", "pub mod math;\n"), ("math.rs", seven)]);
    let (opts, _) = with_cache(&files, probe_opts());
    assert_eq!(verdicts(&files.verify("lib.rs", &opts)), ["math::seven: verified"]);
    files.write("math.rs", &seven.replace("== 7", "== 8"));
    assert_eq!(verdicts(&files.verify("lib.rs", &opts)), ["math::seven: failed"]);
}

/// Neither the dump nor the text of the source says which variants an enum has.
#[test]
fn another_configuration_has_verdicts_of_its_own() {
    let Some(_) = rustc() else { return };
    let source = "pub enum M { B, C, #[cfg(feature = \"extra\")] A }\n\
                  /// requires: m == M::A\n/// ensures: ret == 0\n\
                  pub fn a_only(m: M) -> u8 { let _ = m; 0 }\n\
                  /// ensures: ret == 0\npub fn f(m: M) -> u8 { let _ = m; 0 }\n";
    let files = Files::new(&[("f.rs", source)]);
    let (off, cache) = with_cache(&files, probe_opts_with_cfgs(&["feature=\"std\""]));
    let (on, _) =
        with_cache(&files, probe_opts_with_cfgs(&["feature=\"std\"", "feature=\"extra\""]));
    let absent = ["a_only: skipped", "f: verified"];
    let present = ["a_only: verified", "f: verified"];
    assert_eq!(verdicts(&files.verify("f.rs", &off)), absent);
    assert_eq!(verdicts(&files.verify("f.rs", &on)), present);
    assert_eq!(stored(&cache).len(), 2);
    assert_eq!(verdicts(&files.verify("f.rs", &off)), absent, "the other build's verdict");
    // Every verdict is known now, and what is not one is not written.
    let before = stored(&cache);
    files.verify("f.rs", &on);
    files.verify("f.rs", &off);
    assert_eq!(stored(&cache), before);
}

/// The report calls both methods `S::check`, and the dump gives each a name.
#[test]
fn two_methods_of_one_label_keep_a_verdict_each() {
    let Some(_) = rustc() else { return };
    let source = "pub struct S;\n\
                  pub trait A { fn check(&self) -> u8; }\n\
                  pub trait B { fn check(&self) -> u8; }\n\
                  impl A for S {\n    /// ensures: ret == 9\n    fn check(&self) -> u8 { 1 }\n}\n\
                  impl B for S {\n    /// ensures: ret == 1\n    fn check(&self) -> u8 { 1 }\n}\n";
    let files = Files::new(&[("f.rs", source)]);
    let (opts, _) = with_cache(&files, probe_opts());
    let want = ["<S as A>::check: failed", "<S as B>::check: verified"];
    for run in ["first", "second"] {
        assert_eq!(verdicts(&files.verify("f.rs", &opts)), want, "{run} run");
    }
}

/// A method of a type's own `impl` and one of a trait that has the same name, and one trait
/// with two arguments, go by names of their own, and can be asked for by them.
#[test]
fn every_method_has_a_name_of_its_own() {
    let Some(_) = rustc() else { return };
    let source = "pub struct S(pub u8);\n\
                  pub trait L { fn len(&self) -> u8; }\n\
                  impl S {\n    /// ensures: ret == 1\n    pub fn len(&self) -> u8 { 1 }\n}\n\
                  impl L for S {\n    /// ensures: ret == 2\n    fn len(&self) -> u8 { 1 }\n}\n\
                  impl From<u8> for S {\n    /// ensures: ret.0 == x\n    \
                  fn from(x: u8) -> S { S(x) }\n}\n\
                  impl From<u16> for S {\n    /// ensures: ret.0 == 0\n    \
                  fn from(x: u16) -> S { S(x as u8) }\n}\n";
    let files = Files::new(&[("f.rs", source)]);
    let all = verdicts(&files.verify("f.rs", &probe_opts()));
    let want = [
        "<S as From<u16>>::from: failed",
        "<S as From<u8>>::from: verified",
        "<S as L>::len: failed",
        "<S>::len: verified",
    ];
    assert_eq!(all, want);
    let path = files.path("f.rs");
    for (asked, got) in [
        ("<S>::len", "<S>::len: verified"),
        ("<crate::S as L>::len", "<S as L>::len: failed"),
        ("<S as std::convert::From<u8>>::from", "<S as From<u8>>::from: verified"),
    ] {
        let only = [asked.to_string()];
        let report = verify::verify_file(&path, &only, &probe_opts()).unwrap();
        assert_eq!(verdicts(&report), [got], "asked for {asked}");
    }
}

/// Where the traits of two modules have one name, their paths tell the methods apart, and not
/// the lines that they are in.
#[test]
fn a_method_is_called_by_the_whole_path_of_its_trait() {
    let Some(_) = rustc() else { return };
    let of = |m: &str, n: u8| {
        format!(
            "pub mod {m} {{ pub trait L {{ fn len(&self) -> u8; }}\n\
             impl L for u8 {{\n    /// ensures: ret == {n}\n    fn len(&self) -> u8 {{ 1 }}\n}} }}\n"
        )
    };
    let files = Files::new(&[("f.rs", &(of("a", 1) + &of("b", 2)))]);
    let all = verdicts(&files.verify("f.rs", &probe_opts()));
    assert_eq!(all, ["<u8 as a::L>::len: verified", "<u8 as b::L>::len: failed"]);
}

/// The number of threads and the time a verdict takes do not show in a report.
#[test]
fn the_functions_of_a_file_can_be_checked_at_once() {
    let Some(_) = rustc() else { return };
    let source: String = (0..40)
        .map(|i| {
            let claim = if i % 3 == 0 { i } else { 0 };
            format!("/// ensures: ret >= {claim}\npub fn f{i}(x: u8) -> u8 {{ x / 2 }}\n")
        })
        .collect();
    let files = Files::new(&[("f.rs", &source)]);
    let one = files.verify("f.rs", &probe_opts());
    let many = files.verify("f.rs", &MirOptions { jobs: 7, ..probe_opts() });
    assert_eq!(one.outcomes.len(), 40);
    assert_eq!(one.to_string(), many.to_string());
}

/// A limit that is over before it begins stops the first question, whether the body or the
/// contract asks it.
#[test]
fn a_time_limit_ends_in_no_verdict_and_says_so() {
    let loops = "/// requires: n <= 20\n/// unwind: 20\n/// ensures: ret <= 20\n\
                 pub fn f(n: u8) -> u8 {\n    let (mut i, mut c) = (0u8, 0u8);\n    \
                 while i < n {\n        if (i as u32) / 7 == 0 { c += 1; }\n        i += 1;\n    }\n    c\n}\n";
    let bound = "/// requires: i < 4\n/// ensures: ret == a[i]\n\
                 pub fn f(a: [u8; 4], i: usize) -> u8 { a[i] }\n";
    for source in [loops, bound] {
        let limited = MirOptions { time_budget: Some(Duration::ZERO), ..probe_opts() };
        let Some(o) = verify_src_with("f", source, &limited) else { return };
        let FnOutcome::Incomplete { reasons, .. } = &o else { panic!("a verdict in no time: {o}") };
        let named = |r: &verify::Reason| {
            let r = &r.why;
            r.contains("time budget")
                && r.contains("VERIF_TIME_BUDGET_MS")
                && r.contains("stopped after 0 paths")
        };
        assert!(reasons.iter().any(named), "{o}");
        let o = verify_src_with("f", source, &probe_opts()).unwrap();
        assert!(o.is_verified(), "without a limit: {o}");
    }
}

#[test]
fn names_and_files_choose_what_is_checked() {
    let Some(_) = rustc() else { return };
    let files = Files::new(&[
        ("lib.rs", "pub mod a;\n/// ensures: ret == 1\npub fn one() -> u8 { 1 }\n"),
        (
            "a.rs",
            "/// ensures: ret == 2\npub fn two() -> u8 { 1 }\npub fn plain(x: u8) -> u8 { x + 1 }\n\
             /// ensures: ret == 3\n#[cfg(any())]\npub fn gone() -> u8 { 3 }\n\
             pub trait T {\n    /// ensures: ret == 0\n    fn owed(&self) -> u8;\n}\n",
        ),
    ]);
    let lib = files.path("lib.rs");
    let check = |only: &[&str], files: &[PathBuf]| {
        let only: Vec<String> = only.iter().map(|s| s.to_string()).collect();
        let opts = MirOptions { files: files.to_vec(), ..probe_opts() };
        verify::verify_file(&lib, &only, &opts).unwrap()
    };
    let unchecked =
        |all: &[Unchecked]| all.iter().map(|m| m.name.clone()).collect::<Vec<_>>().join(" ");
    let all = check(&[], &[]);
    assert_eq!(verdicts(&all), ["a::two: failed", "one: verified"]);
    assert_eq!(
        (unchecked(&all.missing), unchecked(&all.left_out)),
        ("a::T::owed".into(), "a::gone".into())
    );

    // One file. Its own trouble is reported, and nobody else's.
    let root = check(&[], std::slice::from_ref(&lib));
    assert_eq!(verdicts(&root), ["one: verified"]);
    assert!(root.is_clean() && root.left_out.is_empty());
    let module = check(&[], &[files.path("a.rs")]);
    assert_eq!(verdicts(&module), ["a::two: failed"]);
    assert_eq!(module.missing.len(), 1);

    // Asked for by name or with all the others, a function needs no contract.
    let every = MirOptions { all_functions: true, ..probe_opts() };
    let every = verdicts(&verify::verify_file(&lib, &[], &every).unwrap());
    assert_eq!(every, ["a::plain: failed", "a::two: failed", "one: verified"]);
    let named = check(&["plain", "one"], &[]);
    assert_eq!(verdicts(&named), ["a::plain: failed", "one: verified"]);
    assert!(named.missing.is_empty() && named.unknown.is_empty());
    let absent = check(&["a::gone", "nobody"], &[]);
    assert_eq!(
        (unchecked(&absent.left_out), absent.unknown.join(" ")),
        ("a::gone".into(), "nobody".into())
    );
    assert!(!absent.is_clean(), "a name that is misspelt is not a function that holds");
}

/// `panic!()` declares a function that panics, right where it stands, with some compilers.
#[test]
fn what_a_macro_of_the_library_declares_is_not_checked() {
    let Some(_) = rustc() else { return };
    let source =
        "pub fn f(x: u8) -> u8 { if x > 3 { panic!() } x }\npub fn g(x: u8) -> u8 { x / 2 }\n";
    let every = MirOptions { all_functions: true, ..probe_opts() };
    let report = Files::new(&[("f.rs", source)]).verify("f.rs", &every);
    assert_eq!(verdicts(&report), ["f: failed", "g: verified"], "{report}");
}

/// A dump has in it all a verdict needs besides the source.
#[test]
fn a_saved_dump_gives_the_same_report() {
    let Some(_) = rustc() else { return };
    let source = "/// ensures: ret == 1\npub fn f() -> u8 { if cfg!(feature = \"x\") { 1 } else { 2 } }\n\
                  /// ensures: ret >= a\npub fn g(a: u8) -> u8 { a + 1 }\n";
    let files = Files::new(&[("f.rs", source)]);
    let mut opts = probe_opts_with_cfgs(&["feature=\"x\""]);
    opts.rustc_args.push("-Coverflow-checks=off".into());
    let dump = Dump::of_file(&files.path("f.rs"), &opts).unwrap();
    assert!(!dump.overflow_checks);
    dump.save(&files.path("dump")).unwrap();
    let loaded = Dump::load(&files.path("dump")).unwrap();
    assert_eq!(loaded, dump);
    let report = loaded.verify(&loaded.specs().unwrap(), &[], &MirOptions::default()).unwrap();
    assert_eq!(report.to_string(), files.verify("f.rs", &opts).to_string());
    assert_eq!(verdicts(&report), ["f: verified", "g: failed"]);
    files.write("dump", "verif dump 0\nanother version's\n\n");
    assert_eq!(Dump::load(&files.path("dump")), None);
}

/// `usize` is 64 bits in the executor, and so is every proof about one.
#[test]
fn a_target_that_is_not_modelled_has_no_verdict() {
    let Some(_) = rustc() else { return };
    let source = "/// ensures: ret == 1\npub fn f() -> u8 { 1 }\n";
    let files = Files::new(&[("f.rs", source)]);
    let dump = Dump::of_file(&files.path("f.rs"), &probe_opts()).unwrap();
    dump.save(&files.path("dump")).unwrap();
    let text = std::fs::read_to_string(files.path("dump")).unwrap();
    for (from, to) in [
        ("target_pointer_width=\"64\"", "target_pointer_width=\"32\""),
        ("target_endian=\"little\"", "target_endian=\"big\""),
    ] {
        files.write("dump", &text.replace(from, to));
        let other = Dump::load(&files.path("dump")).unwrap();
        let report = other.verify(&other.specs().unwrap(), &[], &MirOptions::default());
        assert!(report.is_err(), "{to}");
    }
}

/// The test fails on the function as it is and passes once that is mended, so it is about
/// the bug and not about this run.
#[test]
fn a_counterexample_becomes_a_test_that_fails_until_the_bug_is_gone() {
    // The comment has the parameters the other way round.
    let small = "// fn bad(b: u8, a: u8)\n/// requires: b == 1\n\
                 pub fn bad(a: u8, b: u8) -> u8 { 100 / (a - b) }\n\
                 /// ensures: ret == 1\npub fn wrong() -> u8 { 2 }\n";
    fails_until_mended(
        small,
        "bad(0, 1)",
        ("100 / (a - b)", "if a <= b { 0 } else { 100 / (a - b) }"),
    );
    let large = "/// requires: true\npub fn bad(a: i128, b: u128) -> (i128, u128) { (-a, b + 1) }\n\
                 /// ensures: ret == 1\npub fn wrong() -> u8 { 2 }\n";
    let min = format!("bad({}, 0)", i128::MIN);
    fails_until_mended(large, &min, ("(-a, b + 1)", "(a.wrapping_neg(), b.wrapping_add(1))"));
    let large = large.replace("-a", "a");
    let max = format!("bad(0, {})", u128::MAX);
    fails_until_mended(&large, &max, ("b + 1", "b.wrapping_add(1)"));
}

fn fails_until_mended(bad: &str, call: &str, (from, to): (&str, &str)) {
    let Some(rustc) = rustc() else { return };
    let files = Files::new(&[("f.rs", bad)]);
    let dump = Dump::of_file(&files.path("f.rs"), &probe_opts()).unwrap();
    let specs = dump.specs().unwrap();
    let report = dump.verify(&specs, &[], &MirOptions::default()).unwrap();
    let test = verify::emit_test_source(&specs, &report, "bad", "dev").unwrap();
    assert!(test.contains(call) && test.contains("cargo test --profile dev"), "{test}");
    for name in ["wrong", "nobody"] {
        assert!(verify::emit_test_source(&specs, &report, name, "dev").is_err(), "{name}");
    }
    let mended = bad.replace(from, to);
    for (name, body, passes) in [("before", bad, false), ("after", &mended, true)] {
        files.write("t.rs", &format!("{body}\n{test}"));
        let exe = files.path(name);
        let mut cmd = std::process::Command::new(&rustc);
        cmd.args(["--test", "--edition=2024", "-o"]).arg(&exe).arg(files.path("t.rs"));
        assert!(cmd.output().unwrap().status.success(), "{test}");
        let run = std::process::Command::new(&exe).output().unwrap();
        assert_eq!(run.status.success(), passes, "{name}");
    }
}

/// `impl at FILE:LINE:COLUMN` is all a dump says of whose method a body is.
#[test]
fn a_multifile_method_contract_is_verified_or_refuted_by_original_location() {
    let Some(_) = rustc() else { return };
    let files = Files::new(&[
        (
            "lib.rs",
            "pub mod m;\npub struct Root;\nimpl Root {\n    /// ensures: ret == 7\n    \
             pub fn rok(&self) -> u8 { 7 }\n    /// ensures: ret == 7\n    \
             pub fn rbad(&self) -> u8 { 8 }\n}\n",
        ),
        (
            "m.rs",
            "pub struct Foo;\nimpl Foo {\n    /// ensures: ret == 1\n    \
             pub fn ok(&self) -> u8 { 1 }\n    /// ensures: ret == 1\n    \
             pub fn bad(&self) -> u8 { 2 }\n}\n",
        ),
    ]);
    let report = files.verify("lib.rs", &probe_opts());
    assert_eq!(verdicts(&report), ["bad: failed", "ok: verified", "rbad: failed", "rok: verified"]);
    assert!(report.missing.is_empty(), "{:?}", report.missing);
    for (name, file, line) in [("ok", "m.rs", 4), ("rok", "lib.rs", 5)] {
        let at = &report.places[name];
        assert_eq!((&at.file, at.line), (&Some(files.path(file)), line), "{name}");
    }
}

/// Only the directories tell these files apart: the names, the lines and the methods are
/// the same.
#[test]
fn a_same_named_method_in_two_same_basename_files_is_paired_by_file() {
    let Some(_) = rustc() else { return };
    let method = |ty: &str, says: u8, does: u8| {
        format!(
            "pub struct {ty};\nimpl {ty} {{\n    /// ensures: ret == {says}\n    \
             pub fn f(&self) -> u8 {{ {does} }}\n}}\n"
        )
    };
    let inner = "pub mod m;\n";
    let files = Files::new(&[
        ("lib.rs", "pub mod a;\npub mod b;\npub mod c;\n"),
        ("a.rs", inner),
        ("b.rs", inner),
        ("c.rs", inner),
        ("a/m.rs", &method("A", 1, 1)),
        ("b/m.rs", &method("B", 2, 2)),
        ("c/m.rs", &method("C", 9, 1)),
    ]);
    let report = files.verify("lib.rs", &probe_opts());
    let want = ["A::f: verified", "B::f: verified", "C::f: failed"];
    assert_eq!(verdicts(&report), want);
    // One without a contract would be verified too.
    let owed = |o: &FnOutcome| !matches!(o, FnOutcome::Verified { obligations: 0, .. });
    assert!(report.outcomes.iter().all(|(_, o)| owed(o)));
}

#[test]
fn a_same_basename_module_does_not_cross_match() {
    let Some(_) = rustc() else { return };
    let method = |name: &str, says: u8| {
        format!(
            "pub struct S;\nimpl S {{\n    /// ensures: ret == {says}\n    \
             pub fn {name}(&self) -> u8 {{ 1 }}\n}}\n"
        )
    };
    let files = Files::new(&[
        ("lib.rs", "pub mod a;\npub mod b;\n"),
        ("a.rs", "pub mod m;\n"),
        ("b.rs", "pub mod m;\n"),
        ("a/m.rs", &method("af", 1)),
        ("b/m.rs", &method("bf", 2)),
    ]);
    let report = files.verify("lib.rs", &probe_opts());
    assert_eq!(verdicts(&report), ["af: verified", "bf: failed"]);
}

/// A method with a contract of its own and one its trait promises owes both, and checking
/// it against either would leave the other unchecked without a word.
#[test]
fn a_multifile_method_with_two_contracts_is_refused() {
    let Some(_) = rustc() else { return };
    let files = Files::new(&[
        (
            "lib.rs",
            "pub trait Bump {\n    /// ensures: ret == 9\n    fn bump(&self) -> u8;\n}\npub mod m;\n",
        ),
        (
            "m.rs",
            "use crate::Bump;\npub struct S;\nimpl Bump for S {\n    /// ensures: ret == 7\n    \
             fn bump(&self) -> u8 { 7 }\n}\n",
        ),
    ]);
    assert_eq!(verdicts(&files.verify("lib.rs", &probe_opts())), ["bump: skipped"]);
}

/// An argument of each kind of type, as part of a counterexample that has to be written
/// down whole.
const ARGUMENTS: &str = r#"
use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;
pub struct P { pub a: u8, pub b: (i16, bool) }
pub struct T(pub u8, pub [u8; 2]);
pub enum E { A, B(u8, u8), C { x: i32 } }
pub mod m {
    #[derive(Clone, Copy)]
    pub struct S { pub v: u8 }
    impl S { pub fn bump(&mut self, by: u8) { self.v += by; } }
    impl core::ops::Add for S {
        type Output = S;
        fn add(self, o: S) -> S { S { v: self.v + o.v } }
    }
}
pub fn slice(xs: &[u32], n: usize) -> u32 { xs[n] }
pub fn slice_mut(xs: &mut [i8]) { if xs.len() == 3 { xs[1] = -xs[2]; } }
pub fn array(xs: [u8; 3]) -> u8 { xs[0] + xs[2] }
pub fn named(p: &P) -> u8 { if p.b.1 && p.b.0 < 0 { p.a + 1 } else { 0 } }
pub fn tuple(t: T) -> u8 { t.1[0] + t.0 }
pub fn choice(e: E) -> i32 {
    match e { E::A => 0, E::B(x, y) => x as i32 + y as i32, E::C { x } => -x }
}
pub fn other(e: &E) -> u8 { if let E::B(x, y) = e { x - y } else { 0 } }
pub fn std_enums(x: Option<u8>, r: Result<u8, i32>) -> u8 {
    match (x, r) { (Some(a), Err(e)) if e < 0 => a + 200, _ => 0 }
}
pub fn vector(v: Vec<u16>) -> u16 { if v.len() == 2 { v[0] + v[1] } else { 0 } }
pub fn length(s: &str) -> usize { 10 - s.len() }
pub fn text(s: &str, t: String) -> u8 {
    let (s, t) = (s.as_bytes(), t.as_bytes());
    if s.len() > 5 && s[1] == 0xED && t.len() == 2 && t[1] >= 0x80 { t[0] - 0xC5 } else { 0 }
}
pub fn nested(p: &[(u8, Option<bool>)]) -> u8 {
    if p.len() == 2 && p[1].1 == Some(true) { p[0].0 - p[1].0 } else { 0 }
}
pub fn boxed(c: char, b: Box<u8>) -> u8 { if c == ',' { 1 - *b } else { 0 } }
pub fn pointer(p: *const u8, n: u8) -> u8 { if p.is_null() { n - 1 } else { n } }
pub fn cell(c: &std::cell::Cell<u8>) -> u8 { 100 / c.get() }
pub fn one_cell(a: &std::cell::Cell<u8>, b: &std::cell::Cell<u8>) { a.set(1); b.set(2); assert!(a.get() == 1) }
pub fn free_cell(r: &std::cell::RefCell<u8>) { *r.borrow_mut() = 1; assert!(r.replace(2) == 2) }
pub fn shared_cell(r: &std::cell::RefCell<u8>) { if r.try_borrow().is_ok() { *r.borrow_mut() = 1; } }
pub fn held_cell(r: &std::cell::RefCell<Vec<u8>>) -> usize { r.borrow().len() }

pub struct Node { pub v: u8, pub next: Option<Rc<Node>> }
pub fn shared(a: &Rc<u8>) { assert!(**a != 77) }
pub fn shared_vec(a: Arc<Vec<u8>>) { assert!(a.len() != 2 || a[1] != 77) }
pub fn shared_text(a: Arc<str>) { assert!(a.len() != 2) }
pub fn shared_slice(a: &Rc<[u16]>) { assert!(a.len() != 2 || a[0] != 9 || Rc::strong_count(a) != 2) }
pub fn others(a: Rc<u8>) { assert!(Rc::strong_count(&a) != 3) }
pub fn weak_ones(mut a: Rc<u8>) { assert!(Rc::get_mut(&mut a).is_some() || Rc::strong_count(&a) > 1) }
pub fn others_of_next(a: Rc<Node>) {
    if let Some(n) = &a.next { assert!(n.v != 3 || Rc::strong_count(n) != 2) }
}
pub fn one_of_two(a: Rc<Cell<u8>>, b: Rc<Cell<u8>>) { a.set(1); b.set(2); assert!(a.get() == 1) }
pub fn one_of_three(a: Rc<Cell<u8>>, b: &Rc<Cell<u8>>, c: Rc<Cell<u8>>) {
    a.set(1);
    b.set(2);
    assert!(a.get() == 1 || Rc::strong_count(&a) != 5);
    c.set(3);
}
pub fn one_with_a_cell(a: &Cell<u8>, b: Rc<Cell<u8>>) { a.set(1); b.set(2); assert!(a.get() == 1) }
"#;

#[test]
fn a_test_can_have_arguments_of_any_type() {
    let Some(rustc) = rustc() else { return };
    let files = Files::new(&[("f.rs", ARGUMENTS)]);
    let dump = Dump::of_file(&files.path("f.rs"), &probe_opts()).unwrap();
    let specs = dump.specs().unwrap();
    let names = "slice slice_mut array named tuple choice other std_enums vector length text \
                 nested boxed bump add cell one_cell free_cell shared_cell held_cell shared \
                 shared_vec shared_text shared_slice others weak_ones others_of_next one_of_two \
                 one_of_three one_with_a_cell";
    let names: Vec<String> = names.split(' ').map(String::from).collect();
    let report = dump.verify(&specs, &names, &MirOptions::default()).unwrap();
    let write = |name: &String| verify::emit_test_source(&specs, &report, name, "dev").unwrap();
    let tests: String = names.iter().map(write).collect();
    files.write("t.rs", &format!("{ARGUMENTS}\n{tests}"));
    let exe = files.path("t");
    let mut cmd = std::process::Command::new(&rustc);
    cmd.args(["--test", "--edition=2024", "-o"]).arg(&exe).arg(files.path("t.rs"));
    let built = cmd.output().unwrap();
    assert!(built.status.success(), "{}\n{tests}", String::from_utf8_lossy(&built.stderr));
    let ran = String::from_utf8(std::process::Command::new(&exe).output().unwrap().stdout).unwrap();
    assert!(ran.contains(&format!("0 passed; {} failed", names.len())), "{ran}\n{tests}");

    // The report is about its pointer, which no literal is.
    let report = dump.verify(&specs, &["pointer".into()], &MirOptions::default()).unwrap();
    assert!(verify::emit_test_source(&specs, &report, "pointer", "dev").is_err());
}

/// No test can name what is in the body of a function.
#[test]
fn what_is_in_a_function_is_not_called_from_a_test() {
    let Some(_) = rustc() else { return };
    let source = r#"
pub struct V<T>(T);
impl<T> V<T> {
    pub fn f(&self) -> u8 {
        struct P { a: u8 }
        impl P { fn in_a_method(&self) -> u8 { self.a + 1 } }
        P { a: 1 }.in_a_method()
    }
}
pub fn g() -> u8 {
    struct Q { a: u8 }
    impl Q { fn in_a_function(&self) -> u8 { self.a + 1 } }
    fn alone(a: u8) -> u8 { a + 1 }
    Q { a: 1 }.in_a_function() + alone(2)
}
pub mod m {
    pub struct R { pub a: u8 }
    impl R { pub fn in_a_module(&self) -> u8 { self.a + 1 } }
}
"#;
    let files = Files::new(&[("f.rs", source)]);
    let options = MirOptions { all_functions: true, search: false, ..probe_opts() };
    let dump = Dump::of_file(&files.path("f.rs"), &options).unwrap();
    let specs = dump.specs().unwrap();
    let report = dump.verify(&specs, &[], &options).unwrap();
    let write = |name: &str| verify::emit_test_source(&specs, &report, name, "dev");
    for name in ["in_a_method", "in_a_function"] {
        let why = write(name).unwrap_err();
        assert!(why.contains("declared in the body of a function"), "{why}");
        assert!(!why.contains('#'), "{why}");
    }
    assert!(write("in_a_module").unwrap().contains("<crate::m::R>::in_a_module(&crate::m::R {"));
    let alone = report.outcomes.iter().find(|(n, _)| n.ends_with("alone")).unwrap();
    assert!(write(&alone.0).is_err(), "{}", alone.0);
}
