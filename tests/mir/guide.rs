//! The examples in the documents, which have to be what the documents say of them.

use crate::support::*;

/// The code in the blocks of a document that begin with this line.
fn blocks<'d>(document: &'d str, begin: &str) -> Vec<&'d str> {
    let begin = format!("\n{begin}\n");
    let parts = document.split(begin.as_str()).skip(1);
    parts.map(|p| p.split("\n```").next().unwrap()).collect()
}

#[test]
fn every_example_in_the_guide_is_proved() {
    if rustc().is_none() {
        return;
    }
    let guide = include_str!("../../docs/mir.md");
    let mut functions = 0;
    for example in blocks(guide, "```rust") {
        let files = Files::new(&[("f.rs", &format!("{SPEC}{example}"))]);
        let report = files.verify("f.rs", &probe_opts());
        assert!(report.is_clean(), "{example}\n{report}");
        functions += report.outcomes.len();
    }
    assert!(functions >= 11, "{functions}");
}

/// The first thing that is shown is a source and what the command says of it.
#[test]
fn the_readme_shows_the_report_that_there_is() {
    if rustc().is_none() {
        return;
    }
    let readme = include_str!("../../README.md");
    let (source, shown) = (blocks(readme, "```rust")[0], blocks(readme, "```console")[0]);
    let files = Files::new(&[("lib.rs", source)]);
    let report = files.verify("lib.rs", &probe_opts()).to_string();
    let path = files.path("lib.rs").display().to_string();
    let report = report.replace(&path, "src/lib.rs");
    assert!(shown.contains(&report), "{report}");

    // And what it says to do about it.
    let mended = source.replace(
        "/// ensures: ret == (a + b) / 2",
        "/// requires: a <= b\n/// ensures: ret as u64 == (a as u64 + b as u64) / 2",
    );
    assert_ne!(mended, source);
    let files = Files::new(&[("lib.rs", &mended)]);
    let report = files.verify("lib.rs", &probe_opts());
    assert!(report.is_clean(), "{report}");
}
