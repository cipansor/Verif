//! Checking a crate from its own `build.rs`.

use crate::{Project, manifest, repository};
use std::process::Command;

/// The recipe in `docs/build-time.md`.
const BUILD: &str = r#"
use verif::mir::verify;

fn main() {
    println!("cargo::rerun-if-changed=src");
    let rustc = std::env::var("RUSTC").unwrap();
    let opts = verify::extern_options(&rustc, "verif").expect("a build dependency");
    let report = verify::verify_file("src/lib.rs".as_ref(), &[], &opts).unwrap();
    assert!(report.is_clean(), "the contracts do not hold\n{report}");
}
"#;

const SOURCE: &str = "use verif::spec;\nspec! {\n    requires: n <= 200,\n    ensures: ret == n + 1,\n}\n\
                      pub fn inc(n: u8) -> u8 { n + 1 }\n";

/// The build is what the contract decides, and nothing of the prover is in it.
#[test]
fn a_build_script_can_check_the_crate_it_builds() {
    let documented = std::fs::read_to_string(repository().join("docs/build-time.md")).unwrap();
    let code = |line: &&str| !line.trim().is_empty();
    for line in BUILD.lines().filter(code) {
        assert!(documented.contains(line), "docs/build-time.md does not have `{line}`");
    }

    let verif = format!("{{ path = \"{}\"", repository().display());
    let deps = format!(
        "[dependencies]\nverif = {verif} }}\n\
         [build-dependencies]\nverif = {verif}, features = [\"std\"] }}\n"
    );
    let p = Project::new(&[
        ("Cargo.toml", &manifest("demo", &deps)),
        ("build.rs", BUILD),
        ("src/lib.rs", SOURCE),
    ]);
    let build = || {
        let mut cargo = Command::new("cargo");
        cargo.args(["build", "--offline"]);
        p.run(".", cargo)
    };
    build().exits(0);
    let library = std::fs::read(p.built_library().expect("a library")).unwrap();
    let has = |name: &[u8]| library.windows(name.len()).any(|w| w == name);
    // How a path in the crate is written in a symbol, whichever way they are mangled.
    assert!(has(b"4demo") && !has(b"5verif"), "the prover is in the library");

    p.write("src/lib.rs", &SOURCE.replace("n + 1 }", "n + 2 }"));
    build().exits(101).says(&["the contracts do not hold", "inc", "postcondition"]);
    // A clause that is not an expression does not get as far.
    p.write("src/lib.rs", &SOURCE.replace("n <= 200", "n <="));
    build().exits(101);
}
