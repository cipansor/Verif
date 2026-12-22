//! A crate in more than one file.

use crate::mir::spec::extract_crate;
use crate::mir::spec::tests::contracts;
use std::path::PathBuf;

/// A directory that goes away with the test.
struct Dir(PathBuf);

impl Dir {
    fn new(name: &str, files: &[(&str, &str)]) -> Dir {
        let dir = std::env::temp_dir().join(format!("verif-files-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (file, text) in files {
            let path = dir.join(file);
            std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
            std::fs::write(path, text).expect("a file");
        }
        Dir(dir)
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A name, the files with their text, and the contracts found.
type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a [&'a str]);

/// Each `mod name;` is the file rustc reads for it. Another file of that name is another
/// program, and one that is not read has contracts nobody checks.
#[test]
fn a_module_is_in_the_file_rustc_reads() {
    let f = |n: u32| format!("/// ensures: ret == {n}\npub fn f() {{}}\n");
    let (one, two) = (f(1), f(2));
    let cases: [Case<'_>; 16] = [
        ("beside", &[("lib.rs", "mod a;"), ("a.rs", &one)], &["a::f: ; ret == 1"]),
        ("inside", &[("lib.rs", "mod a;"), ("a/mod.rs", &one)], &["a::f: ; ret == 1"]),
        (
            "deep",
            &[("lib.rs", "mod a;"), ("a.rs", "mod b;"), ("a/b.rs", &one), ("b.rs", &two)],
            &["a::b::f: ; ret == 1"],
        ),
        (
            "mod_rs",
            &[("lib.rs", "mod a;"), ("a/mod.rs", "mod b;"), ("a/b.rs", &one), ("a/mod/b.rs", &two)],
            &["a::b::f: ; ret == 1"],
        ),
        (
            "inline",
            &[("lib.rs", "mod a { mod b; }"), ("a/b.rs", &one), ("b.rs", &two)],
            &["a::b::f: ; ret == 1"],
        ),
        (
            "path",
            &[("lib.rs", "#[path = \"x.rs\"]\nmod a;"), ("x.rs", &one), ("a.rs", &two)],
            &["a::f: ; ret == 1"],
        ),
        (
            "path_tight",
            &[("lib.rs", "#[path=\"x.rs\"] pub mod a; mod b;"), ("x.rs", &one), ("b.rs", &two)],
            &["a::f: ; ret == 1", "b::f: ; ret == 2"],
        ),
        (
            "path_from",
            &[
                ("lib.rs", "mod a;"),
                ("a.rs", "#[path = \"x.rs\"] mod b;"),
                ("x.rs", &one),
                ("a/x.rs", &two),
            ],
            &["a::b::f: ; ret == 1"],
        ),
        (
            "path_inline",
            &[("lib.rs", "mod a { #[path = \"x.rs\"] mod b; }"), ("a/x.rs", &one), ("x.rs", &two)],
            &["a::b::f: ; ret == 1"],
        ),
        (
            "path_children",
            &[
                ("lib.rs", "#[path = \"d/x.rs\"] mod a;"),
                ("d/x.rs", "mod b;"),
                ("d/b.rs", &one),
                ("d/x/b.rs", &two),
            ],
            &["a::b::f: ; ret == 1"],
        ),
        (
            "path_attr",
            &[
                ("lib.rs", "#[cfg_attr(all(), path = \"x.rs\")] mod a;"),
                ("x.rs", &one),
                ("a.rs", &two),
            ],
            &["a::f: ; ret == 1"],
        ),
        (
            "shared",
            &[("lib.rs", "#[path = \"x.rs\"] mod a; #[path = \"x.rs\"] mod b;"), ("x.rs", &one)],
            &["a::f: ; ret == 1", "b::f: ; ret == 1"],
        ),
        (
            "bracket",
            &[("lib.rs", "#[path = \"x].rs\"] mod a;\nmod b;"), ("x].rs", &one), ("b.rs", &two)],
            &["a::f: ; ret == 1", "b::f: ; ret == 2"],
        ),
        ("raw", &[("lib.rs", "mod r#match;"), ("match.rs", &one)], &["match::f: ; ret == 1"]),
        (
            "comment",
            &[
                ("lib.rs", "mod a; /*\nmod b;\n*/\n/// ensures: ret == 3\nfn g() {}"),
                ("a.rs", &one),
                ("b.rs", &two),
            ],
            &["a::f: ; ret == 1", "g: ; ret == 3"],
        ),
        (
            "string",
            &[("lib.rs", "const T: &str = \"\n{\n\";\nmod a;"), ("a.rs", &one)],
            &["a::f: ; ret == 1"],
        ),
    ];
    for (name, files, want) in cases {
        let dir = Dir::new(name, files);
        let specs = extract_crate(&dir.0.join("lib.rs"), files[0].1);
        assert_eq!(contracts(&specs), want, "{name}");
        assert!(specs.krate.strays.is_empty(), "{name}: {:?}", specs.krate.strays);
    }
}

/// A module whose file is not there, or is the one that names it, is reported.
#[test]
fn a_module_that_cannot_be_read_is_reported() {
    let cases: [(&str, &[(&str, &str)]); 2] = [
        ("absent", &[("lib.rs", "mod a;")]),
        ("itself", &[("lib.rs", "#[path = \"lib.rs\"] mod a;")]),
    ];
    for (name, files) in cases {
        let dir = Dir::new(name, files);
        let specs = extract_crate(&dir.0.join("lib.rs"), files[0].1);
        assert!(!specs.krate.strays.is_empty(), "{name}");
    }
}

/// The key of a verdict covers every file the crate was read from.
#[test]
fn the_text_is_that_of_every_file() {
    let dir = Dir::new("text", &[("lib.rs", "mod a;"), ("a.rs", "// in a\n")]);
    let specs = extract_crate(&dir.0.join("lib.rs"), "mod a;");
    assert!(specs.text().contains("mod a;") && specs.text().contains("// in a"));
}
