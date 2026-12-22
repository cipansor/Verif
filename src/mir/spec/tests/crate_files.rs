//! Following `mod` and `#[path]`.

use crate::mir::spec::contract::FnContract;
use crate::mir::spec::crate_files::{extract_crate, inline_external_modules};
use crate::mir::spec::extract::extract;
use crate::mir::spec::specs::Specs;

/// A multi-file crate: `mod a;` in the root is inlined from `a.rs`, so a
/// contract written in the module file is read and keyed `a::f` -- the path
/// rustc prints for it. Without this, a crate's modules verified *nothing* and
/// the report still said "all contracts held".
#[test]
fn extract_crate_reads_external_module_contracts() {
    let dir = std::env::temp_dir().join(format!(
        "verif-extract-crate-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("a.rs"),
        "spec! { requires: x <= 100, ensures: ret <= 100, }\npub fn clampish(x: u8) -> u8 { x }\n",
    )
    .unwrap();
    let root = dir.join("lib.rs");
    std::fs::write(&root, "pub mod a;\n").unwrap();
    let specs = extract_crate(&root, "pub mod a;\n");
    let keys: Vec<_> = specs.by_fn.keys().cloned().collect();
    assert!(specs.by_fn.contains_key("a::clampish"), "keys: {keys:?}");
    let c = specs.by_fn.get("a::clampish").unwrap();
    assert!(!c.ensures.is_empty(), "the module contract must be read, not just the name");
    // `extract` alone (the root text) sees nothing in the module.
    assert!(!extract("pub mod a;\n").by_fn.contains_key("a::clampish"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn extract_crate_honours_a_path_attribute() {
    // `#[path = "alt.rs"] pub mod a;` names the file directly; the contract must be
    // read from `alt.rs`, not the `a.rs` the plain convention would look for.
    let dir = std::env::temp_dir().join(format!(
        "verif-extract-path-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("alt.rs"),
        "spec! { requires: x <= 100, ensures: ret <= 100, }\npub fn clampish(x: u8) -> u8 { x }\n",
    )
    .unwrap();
    let root_text = "#[path = \"alt.rs\"]\npub mod a;\n";
    let root = dir.join("lib.rs");
    std::fs::write(&root, root_text).unwrap();
    let specs = extract_crate(&root, root_text);
    assert!(
        specs.by_fn.contains_key("a::clampish"),
        "keys: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    // The attribute is dropped: a `#[path]` above an inline `mod a { … }` is a compile
    // error, so it must not survive into the inlined snapshot.
    assert!(
        !specs.snapshot.contains("#[path"),
        "the attribute must be dropped: {}",
        specs.snapshot
    );
    let _ = std::fs::remove_dir_all(&dir);
}

fn crate_dir(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "verif-{tag}-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn extract_crate_honours_a_same_line_path_attribute() {
    // `#[path = "alt.rs"] pub mod a;` on one line: the closing `]` between the path's
    // quote and the `mod` must be stripped, or `a` is missed and its contracts land on
    // whatever bare module follows (a misassignment) or vanish.
    let dir = crate_dir("extract-oneline");
    std::fs::write(dir.join("alt.rs"), "spec! { ensures: ret <= 1, }\npub fn f() -> u8 { 1 }\n")
        .unwrap();
    let root_text = "#[path = \"alt.rs\"] pub mod a;\npub mod b;\n";
    std::fs::write(dir.join("b.rs"), "pub fn g() -> u8 { 2 }\n").unwrap();
    let root = dir.join("lib.rs");
    std::fs::write(&root, root_text).unwrap();
    let specs = extract_crate(&root, root_text);
    assert!(specs.by_fn.contains_key("a::f"), "keys: {:?}", specs.by_fn.keys().collect::<Vec<_>>());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn extract_crate_resolves_a_path_relative_to_its_source_file() {
    // A `#[path]` inside `parent.rs` resolves relative to *that file's* directory, not
    // `parent/`. `lib.rs` -> `mod parent;` -> `parent.rs` -> `#[path = "alt.rs"] mod child;`
    // must read `dir/alt.rs`, not `dir/parent/alt.rs`.
    let dir = crate_dir("extract-nested-path");
    std::fs::write(dir.join("lib.rs"), "pub mod parent;\n").unwrap();
    std::fs::write(dir.join("parent.rs"), "#[path = \"alt.rs\"] pub mod child;\n").unwrap();
    std::fs::write(dir.join("alt.rs"), "spec! { ensures: ret <= 1, }\npub fn f() -> u8 { 1 }\n")
        .unwrap();
    // A decoy at the wrong location that must NOT be read.
    let _ = std::fs::create_dir_all(dir.join("parent"));
    std::fs::write(
        dir.join("parent").join("alt.rs"),
        "spec! { ensures: ret == 99, }\npub fn f() -> u8 { 99 }\n",
    )
    .unwrap();
    let root = dir.join("lib.rs");
    let specs = extract_crate(&root, "pub mod parent;\n");
    assert!(
        specs.by_fn.contains_key("parent::child::f"),
        "keys: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    let c = specs.by_fn.get("parent::child::f").unwrap();
    assert!(
        c.ensures.iter().any(|e| e.contains("1")),
        "the real alt.rs contract (`<= 1`), not the decoy: {:?}",
        c.ensures
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn extract_crate_scans_a_file_shared_by_two_path_modules() {
    // Two `#[path]` modules that share one file are each compiled in their own scope,
    // so both must be scanned; `seen` is an active stack (popped on return), not a
    // permanent "already read" set.
    let dir = crate_dir("extract-shared");
    std::fs::write(dir.join("common.rs"), "spec! { ensures: ret <= 1, }\npub fn f() -> u8 { 1 }\n")
        .unwrap();
    let root_text = "#[path = \"common.rs\"] pub mod a;\n#[path = \"common.rs\"] pub mod b;\n";
    std::fs::write(dir.join("lib.rs"), root_text).unwrap();
    let root = dir.join("lib.rs");
    let specs = extract_crate(&root, root_text);
    assert!(specs.by_fn.contains_key("a::f"), "keys: {:?}", specs.by_fn.keys().collect::<Vec<_>>());
    assert!(
        specs.by_fn.contains_key("b::f"),
        "the second inclusion must also be scanned: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_nested_path_module_is_not_inlined_from_the_enclosing_directory() {
    // A `#[path]`/`mod` on its *own* line, indented inside an inline `mod { }` (brace
    // depth 1), resolves relative to that module's own directory in Rust, which the
    // scanner does not track. Inlining it from the enclosing directory would attach a
    // sibling file's contract (a false proof); depth 1 keeps `outer::child::f` missing.
    // (The one-line form would be vacuous -- the scanner never sees a standalone decl.)
    let dir = crate_dir("nested-inline");
    let src = "pub mod outer {\n    #[path = \"alt.rs\"]\n    pub mod child;\n}\n";
    std::fs::write(dir.join("lib.rs"), src).unwrap();
    std::fs::write(dir.join("alt.rs"), "spec! { ensures: ret == 2, }\npub fn f() -> u8 { 2 }\n")
        .unwrap();
    let root = dir.join("lib.rs");
    let specs = extract_crate(&root, src);
    assert!(
        !specs.by_fn.contains_key("outer::child::f"),
        "a nested #[path] (depth > 0) must not be inlined: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_indented_file_scope_path_attribute_is_still_honoured() {
    // An indented `#[path]` above an *unindented* `mod` is still file scope (brace
    // depth 0). It must be honoured -- read `actual.rs`, the file Rustc compiles --
    // not dropped to read the conventional `platform.rs` (which would be a wrong
    // contract). This is the shape an indentation-based gate got wrong.
    let dir = crate_dir("indented-path");
    let src = "    #[path = \"actual.rs\"]\npub mod platform;\n";
    std::fs::write(dir.join("lib.rs"), src).unwrap();
    std::fs::write(dir.join("actual.rs"), "spec! { ensures: ret == 2, }\npub fn f() -> u8 { 2 }\n")
        .unwrap();
    std::fs::write(
        dir.join("platform.rs"),
        "spec! { ensures: ret == 1, }\npub fn f() -> u8 { 1 }\n",
    )
    .unwrap();
    let root = dir.join("lib.rs");
    let specs = extract_crate(&root, src);
    let c = specs.by_fn.get("platform::f").expect("platform::f must be contracted");
    assert!(
        c.ensures.iter().any(|e| e.contains("ret == 2")),
        "an indented file-scope #[path] must be honoured (actual.rs, ret==2), got {:?}",
        c.ensures
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_bare_name_is_refused_when_an_ambiguous_key_shares_its_tail() {
    // A bare MIR `f` cannot be distinguished from a `#[cfg]`-alternative `platform::f`
    // that rustc shortened to `f`, so it must be refused even when a crate-root `f`
    // also exists. Refusing a genuinely separate root `f` is a safe lost proof; using
    // it for the shortened module body would be a false proof.
    let mut s = Specs::default();
    s.by_fn.insert("f".into(), FnContract::default());
    s.by_fn.insert("platform::f".into(), FnContract::default());
    s.ambiguous.insert("platform::f".into());
    assert_eq!(
        s.ambiguous_key("f"),
        Some("platform::f"),
        "a bare `f` sharing an ambiguous tail must be refused"
    );
    assert_eq!(s.ambiguous_key("platform::f"), Some("platform::f"));
    // With no ambiguous key, a bare name is not refused.
    let mut ok = Specs::default();
    ok.by_fn.insert("f".into(), FnContract::default());
    assert!(ok.ambiguous_key("f").is_none());
}

#[test]
fn a_multiline_string_does_not_hide_a_module_contract() {
    // A `{` on a continuation line of a multiline string must not raise the brace depth,
    // which would skip the following module and leave its contract unchecked.
    let dir = crate_dir("multiline-str");
    let src = "const BANNER: &str = \"line one\n{\nline three\";\npub mod checks;\n";
    std::fs::write(dir.join("lib.rs"), src).unwrap();
    std::fs::write(dir.join("checks.rs"), "spec! { ensures: ret == 2, }\npub fn f() -> u8 { 1 }\n")
        .unwrap();
    let root = dir.join("lib.rs");
    let specs = extract_crate(&root, src);
    assert!(
        specs.by_fn.keys().any(|k| k.ends_with("checks::f")),
        "a `{{` inside a multiline string must not hide the module: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_module_inside_a_block_comment_is_not_inlined() {
    // `mod setup; /*` opens a block comment; the `mod legacy;` inside it must not be
    // inlined (its contract would otherwise be paired with an unrelated body). Tested
    // on `inline_external_modules` directly so it does not depend on `extract`'s scope
    // walk.
    let dir = crate_dir("comment-mod2");
    std::fs::write(dir.join("setup.rs"), "pub fn s() {}\n").unwrap();
    std::fs::write(dir.join("legacy.rs"), "pub fn f() {}\n").unwrap();
    let src = "mod setup; /*\nmod legacy;\n*/\n";
    let out = inline_external_modules(src, &dir.join("lib.rs"), &dir, &dir, &mut Vec::new()).0;
    assert!(out.contains("mod setup {"), "setup must be inlined: {out}");
    assert!(!out.contains("mod legacy {"), "legacy (inside a comment) must not be inlined: {out}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_compact_path_attribute_is_honoured_without_panicking() {
    // `#[path="x"]` (no spaces around `=`) is valid Rust; it must not panic and must
    // be honoured.
    let dir = crate_dir("compact-path");
    std::fs::write(dir.join("alt.rs"), "spec! { ensures: ret == 2, }\npub fn f() -> u8 { 2 }\n")
        .unwrap();
    let src = "#[path=\"alt.rs\"]\npub mod a;\n";
    let root = dir.join("lib.rs");
    std::fs::write(&root, src).unwrap();
    let specs = extract_crate(&root, src);
    assert!(
        specs.by_fn.contains_key("a::f"),
        "compact #[path] must be honoured: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_trailing_comment_does_not_merge_module_and_root_scopes() {
    // `mod setup; /* init */` must inline `setup` and leave a later root `f` at file
    // scope -- not fold it into `setup` (which would make the two contracts collide).
    let dir = crate_dir("trailing-comment");
    std::fs::write(dir.join("setup.rs"), "spec! { ensures: ret == 1, }\npub fn f() -> u8 { 1 }\n")
        .unwrap();
    let src = "mod setup; /* init */\n/// ensures: ret == 2\npub fn f() -> u8 { 2 }\n";
    let out = inline_external_modules(src, &dir.join("lib.rs"), &dir, &dir, &mut Vec::new()).0;
    let specs = extract(&out);
    assert!(
        specs.by_fn.contains_key("setup::f"),
        "setup::f must be present: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    assert!(
        specs.by_fn.contains_key("f"),
        "the root `f` must be at file scope, not `setup::f`: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_bracketed_filename_is_not_misrouted() {
    // `]` inside a `#[path]` filename is legal; the attribute's `]` is the delimiter,
    // found in the masked code so the `]` in the filename is not mistaken for it.
    // `alt].rs` promises `ret == 1` (returns 0) and `b.rs` promises `ret == 2`
    // (returns 1) -- the exact misrouting trap: if `alt].rs` were read under `b`,
    // `b`'s body (returns 1) would be checked against `ret == 1` and wrongly pass.
    let dir = crate_dir("bracket-name");
    std::fs::write(
        dir.join("alt].rs"),
        "spec! { ensures: ret == 1, }\npub fn check() -> u8 { 0 }\n",
    )
    .unwrap();
    std::fs::write(dir.join("b.rs"), "spec! { ensures: ret == 2, }\npub fn check() -> u8 { 1 }\n")
        .unwrap();
    // WITH a following plain module: `a` from `alt].rs` (ret==1), `b` from `b.rs` (ret==2).
    let src = "#[path = \"alt].rs\"] mod a;\nmod b;\n";
    let out = inline_external_modules(src, &dir.join("lib.rs"), &dir, &dir, &mut Vec::new()).0;
    let specs = extract(&out);
    assert!(
        specs
            .by_fn
            .get("a::check")
            .is_some_and(|c| c.ensures.iter().any(|e| e.contains("ret == 1"))),
        "a::check must be alt].rs's contract (ret==1): {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    assert!(
        specs
            .by_fn
            .get("b::check")
            .is_some_and(|c| c.ensures.iter().any(|e| e.contains("ret == 2"))),
        "b::check must be b.rs's contract (ret==2): {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    // WITHOUT a following module: `a` alone is still read from `alt].rs`.
    let src2 = "#[path = \"alt].rs\"] mod a;\n";
    let out2 = inline_external_modules(src2, &dir.join("lib.rs"), &dir, &dir, &mut Vec::new()).0;
    let specs2 = extract(&out2);
    assert!(
        specs2
            .by_fn
            .get("a::check")
            .is_some_and(|c| c.ensures.iter().any(|e| e.contains("ret == 1"))),
        "without a following module, a::check must still be alt].rs's (ret==1): {:?}",
        specs2.by_fn.keys().collect::<Vec<_>>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}
