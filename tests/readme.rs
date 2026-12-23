//! What `README.md` says about the crate. Its code is compiled and run as doctests of the crate.

/// The version to depend on is this one.
#[test]
fn the_readme_installs_this_version() {
    let version = env!("CARGO_PKG_VERSION").rsplit_once('.').unwrap().0;
    let readme = include_str!("../README.md");
    let install = readme.split("## Installation").nth(1).unwrap().split("\n## ").next().unwrap();
    let wanted = [format!("verif = \"{version}\""), format!("verif = {{ version = \"{version}\"")];
    let lines: Vec<&str> = install.lines().filter(|l| l.starts_with("verif = ")).collect();
    assert!(!lines.is_empty());
    for line in lines {
        assert!(wanted.iter().any(|w| line.starts_with(w)), "{line}");
    }
}
