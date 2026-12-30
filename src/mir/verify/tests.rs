//! What Cargo and its files are read as.

use crate::mir::parse::Ty;
use crate::mir::verify::call::Call;
use crate::mir::verify::dump::Checks;
use crate::mir::verify::edition::{Edition, edition_from_manifest};
use crate::mir::verify::externs::{ScratchDir, library_dirs, library_in};
use crate::mir::verify::replay::scalar;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

fn call(args: &[&str]) -> Result<Option<Call>, String> {
    let args: Vec<OsString> = args.iter().map(OsString::from).collect();
    Call::read(&"rustc".into(), &args)
}

/// The arguments the dump is made with, for a crate at `/x/lib.rs`.
fn kept(args: &[&str]) -> String {
    let call = call(&[&["/x/lib.rs"], args].concat()).unwrap().unwrap();
    assert_eq!(call.source(), Path::new("/x/lib.rs"));
    call.args().join(" ")
}

const DEBUG: &str = "-Coverflow-checks=on -Cdebug-assertions=on";

#[test]
fn a_call_keeps_what_the_program_is_and_drops_where_it_goes() {
    // As Cargo writes it.
    let args = [
        "--crate-name",
        "app",
        "--edition=2021",
        "/x/lib.rs",
        "--error-format=json",
        "--json=artifacts",
        "--crate-type",
        "lib",
        "--emit=dep-info,metadata",
        "-C",
        "embed-bitcode=no",
        "--cfg",
        "feature=\"fast\"",
        "--check-cfg",
        "cfg(docsrs)",
        "-C",
        "metadata=12",
        "-C",
        "extra-filename=-ab",
        "--out-dir",
        "/t/deps",
        "-C",
        "incremental=/t/inc",
        "-L",
        "dependency=/t/deps",
        "--extern",
        "b=/t/deps/libb.rmeta",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--force-warn=unused_crate_dependencies",
    ];
    let c = call(&args).unwrap().unwrap();
    assert_eq!(c.source(), Path::new("/x/lib.rs"));
    assert_eq!(c.dump_path(), Some(Path::new("/t/deps/app-ab.verif")));
    let want = "--crate-name app --crate-type lib -C embed-bitcode=no --cfg feature=\"fast\" \
                --check-cfg cfg(docsrs) -C metadata=12 -L dependency=/t/deps \
                --extern b=/t/deps/libb.rmeta --target x86_64-unknown-linux-gnu \
                --force-warn unused_crate_dependencies";
    assert_eq!(c.args().join(" "), format!("{want} {DEBUG}"));

    // Joined, and with `=`.
    assert_eq!(
        kept(&["-Cpanic=abort", "-Dwarnings", "--test"]),
        format!("-C panic=abort -D warnings --test {DEBUG}")
    );
    assert_eq!(kept(&["-Copt-level=3", "-o", "out", "-g"]), DEBUG.replace("=on", "=off"));
}

#[test]
fn a_call_that_compiles_nothing_is_none_and_one_that_is_not_understood_an_error() {
    for args in [&["-vV"][..], &["-", "--crate-name", "___", "--print=cfg"]] {
        assert!(call(args).unwrap().is_none(), "{args:?}");
    }
    for args in [&["a.rs", "b.rs"][..], &["a.rs", "--edition=2030"], &["@/no/such/file"]] {
        assert!(call(args).is_err(), "{args:?}");
    }
    let dir = ScratchDir::new().unwrap();
    let file = dir.0.join("args");
    std::fs::write(&file, "/x/lib.rs\n--cfg\nname with space\n").unwrap();
    let c = call(&[&format!("@{}", file.display())]).unwrap().unwrap();
    assert_eq!(c.args().join(" "), format!("--cfg name with space {DEBUG}"));
}

#[test]
fn the_checks_of_a_build_are_the_ones_rustc_would_leave_in() {
    for (args, overflow, debug_assertions) in [
        ("", true, true),
        ("-O", false, false),
        ("-C opt-level=0", true, true),
        ("-Copt-level=s", false, false),
        ("-C debug-assertions=off", false, false),
        ("-C opt-level=3 -C debug-assertions", true, true),
        ("--codegen opt-level=2 --codegen=overflow-checks=yes", true, false),
        ("-Coverflow-checks=off", false, true),
        ("-C overflow-checks=off -C overflow-checks=on -C opt-level=1", true, false),
    ] {
        let list: Vec<String> = args.split_whitespace().map(String::from).collect();
        assert_eq!(Checks::of(&list), Checks { overflow, debug_assertions }, "{args}");
    }
}

/// A directory with these files in it.
fn tree(files: &[(&str, &str)]) -> ScratchDir {
    let dir = ScratchDir::new().unwrap();
    for (name, text) in files {
        let path = dir.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

#[test]
fn the_edition_is_the_one_cargo_would_use() {
    use Edition::*;
    let member = "[package]\nname = \"m\"\nedition.workspace = true\n";
    let root = "[workspace]\nmembers = [\"m\"]\n[workspace.package]\nedition = \"2018\"\n";
    let cases: [(&str, &str, &str, Option<Edition>); 13] = [
        ("stated", "", "[package]\nedition = \"2021\" # not 2018\n", Some(Rust2021)),
        ("quoted", "", "[package]\n\"edition\" = '2024'\n", Some(Rust2024)),
        ("not said", "", "[package]\nname = \"m\"\n", Some(Rust2015)),
        ("in a table below", "", "[package.metadata]\nedition = \"2021\"\n", Some(Rust2015)),
        ("in a comment", "", "[package]\n#edition = \"2021\"\nname = \"a#b\"\n", Some(Rust2015)),
        ("not an edition", "", "[package]\nedition = \"2030\"\n", None),
        ("no package", "", "[workspace]\nmembers = []\n", None),
        ("inherited", root, member, Some(Rust2018)),
        (
            "inherited in a table",
            root,
            &member.replace(".workspace = true", " = { workspace=true }"),
            Some(Rust2018),
        ),
        (
            "inherited from itself",
            "",
            "[package]\nedition.workspace = true\n[workspace.package]\nedition = \"2021\"\n",
            Some(Rust2021),
        ),
        ("inherited from nothing", "[package]\n", member, None),
        (
            "a root elsewhere",
            "",
            "[package]\nworkspace = \"../ws\"\nedition.workspace = true\n",
            Some(Rust2021),
        ),
        (
            "no root there",
            root,
            "[package]\nworkspace = \"../no\"\nedition.workspace = true\n",
            None,
        ),
    ];
    for (what, root, manifest, want) in cases {
        let ws = "[workspace.package]\nedition = \"2021\"\n";
        let mut files = vec![("m/Cargo.toml", manifest), ("m/src/a.rs", ""), ("ws/Cargo.toml", ws)];
        if !root.is_empty() {
            files.push(("Cargo.toml", root));
        }
        let dir = tree(&files);
        assert_eq!(edition_from_manifest(&dir.0.join("m/src/a.rs")), want, "{what}");
    }
}

/// In a cross build the script's own libraries are the host's.
#[test]
fn libraries_are_looked_for_where_cargo_puts_them() {
    let dir = tree(&[
        ("arm/debug/build/pkg/1/out/x", ""),
        ("arm/debug/deps/x", ""),
        ("debug/deps/x", ""),
        ("debug/build/dep/2/out/x", ""),
        ("debug/build/old-3/out/x", ""),
        ("release/deps/x", ""),
    ]);
    let found = |out: &str, target: &str| {
        let dirs = library_dirs(&dir.0.join(out), Some("x86"), Some(target));
        let mut dirs: Vec<String> =
            dirs.iter().map(|d| d.strip_prefix(&dir.0).unwrap().display().to_string()).collect();
        dirs.sort();
        dirs.join(" ")
    };
    let host = "debug/build/dep/2/out debug/deps";
    assert_eq!(found("debug/build/old-3/out", "x86"), host);
    let both = format!("arm/debug/build/pkg/1/out arm/debug/deps {host}");
    assert_eq!(found("arm/debug/build/pkg/1/out", "arm"), both);
    assert_eq!(found("elsewhere", "x86"), "");
}

/// Metadata is readable by the compiler that wrote it, so the one that is asked is the one
/// the options name.
#[test]
fn a_library_is_the_newest_the_compiler_can_read() {
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or("rustc".into());
    let dir = tree(&[("x.rs", "pub fn f() {}\n")]);
    let (good, bad) = (dir.0.join("libx_y-1.rlib"), dir.0.join("libx_y-2.rlib"));
    let mut cmd = Command::new(&rustc);
    cmd.args(["--crate-type=rlib", "--crate-name=x_y", "-o"]).arg(&good).arg(dir.0.join("x.rs"));
    let built = cmd.output().expect("a compiler to run");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    std::fs::write(&bad, "another compiler's").unwrap();
    let opts = library_in(&rustc, "x-y", vec![dir.0.clone()]).expect("the readable one");
    assert_eq!((opts.rustc.as_str(), &opts.externs[0].1), (rustc.as_str(), &good));
    assert!(library_in(&rustc, "x", vec![dir.0.clone()]).is_none(), "another crate's");
    std::fs::remove_file(&good).unwrap();
    assert!(library_in(&rustc, "x-y", vec![dir.0.clone()]).is_none(), "none it can read");
}

#[test]
fn a_counterexample_value_is_an_argument_of_its_type() {
    for (ty, value, ok) in [
        (Ty::U8, "3", true),
        (Ty::I32, "-3", true),
        (Ty::Bool, "true", true),
        (Ty::Char, "'\\n'", true),
        (Ty::Bool, "1", false),
        (Ty::U8, "'a'", false),
        (Ty::U128, "340282366920938463463374607431768211455", true),
        (Ty::I128, "-170141183460469231731687303715884105728", true),
        (Ty::U128, "340282366920938463463374607431768211456", false),
        (Ty::Other("S".into()), "3", false),
    ] {
        let want = ok.then(|| value.to_string());
        assert_eq!(scalar(&ty, Some(value)), want, "{value} as {ty:?}");
    }
}

#[test]
fn a_temporary_directory_is_nobody_elses_and_does_not_stay() {
    let (a, b) = (ScratchDir::new().unwrap(), ScratchDir::new().unwrap());
    assert_ne!(a.0, b.0);
    let path: PathBuf = a.0.clone();
    drop(a);
    assert!(!path.exists() && b.0.is_dir());
}
