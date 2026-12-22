//! The fields and discriminants a declaration gives.

use crate::mir::spec::tests::layout;

/// The fields of a struct in declaration order, which is how the dump numbers them. A
/// field that is missed renames every one after it.
#[test]
fn a_struct_has_the_fields_it_declares() {
    let cases = [
        ("struct S { lo: u8, hi: i16 }", "lo: u8, hi: i16"),
        ("struct S { a: u8, b: u8, }", "a: u8, b: u8"),
        ("struct S { a: u8, b: u8 } // , c: u8", "a: u8, b: u8"),
        ("struct S {\n a: u8, b: u8,\n c:\n  u8,\n}", "a: u8, b: u8, c: u8"),
        ("struct S { pub a: u8, pub(super) b: u8, pub(in crate::m) c: u8 }", "a: u8, b: u8, c: u8"),
        ("struct S { a: u8, /* b: u8, */ c: u8 }", "a: u8, c: u8"),
        ("struct S { a: u8, #[serde(rename = \"}\")] b: u8 }", "a: u8, b: u8"),
        ("struct S { r#type: u8, b: u8 }", "type: u8, b: u8"),
        ("struct S(u8, pub i8);", "u8, i8"),
        ("struct S\n(\n u8,\n u8,\n);", "u8, u8"),
        ("struct S;", ""),
        ("struct S {}", ""),
        ("struct S<T: Fn(u8, u8)>(T, u8);", "T, u8"),
        ("struct S<T>(T) where T: Fn(u8);", "T"),
        ("struct S<T> where T: Fn(u8) { f: T }", "f: T"),
        ("struct S<const N: usize = { \"//\".len() }>(u8);", "u8"),
        ("struct S { a: [u8; 4], b: [u8; 2 * 2] }", "a: [u8; 4], b: [u8; 4]"),
        ("struct S { a: (u8, u8), b: &'static [u8] }", "a: (u8, u8), b: &[u8]"),
        ("const N: usize = 3; struct S { a: [u8; N], b: [u8; N + 1] }", "a: [u8; 3], b: [u8; 4]"),
        (
            "struct S { a: std::vec::Vec<u8>, b: Option<u8> }",
            "a: std::vec::Vec<u8>, b: std::option::Option<u8>",
        ),
        ("struct Café { a: u8 }", "a: u8"),
        // With an option nothing says is on or off, which fields there are is not known.
        ("struct S { a: u8, #[cfg(undecided)] b: u8 }", "?"),
        ("struct S { #[cfg(accessible(::std::x))] a: u8, b: u8 }", "?"),
    ];
    for (src, want) in cases {
        assert_eq!(layout(src, &["feature=\"std\""]), want, "{src}");
    }
}

/// The variants of an enum with rustc's discriminants. A match is on those numbers, so a
/// wrong one sends a contract to another arm.
#[test]
fn an_enum_has_the_discriminants_rustc_gives_it() {
    let cases = [
        ("enum E { A, B, C }", "A = 0, B = 1, C = 2"),
        ("enum E {\n A, B,\n C,\n}", "A = 0, B = 1, C = 2"),
        ("enum E { A, B = 3, C }", "A = 0, B = 3, C = 4"),
        ("enum E { A = 0x10, B = 0b101, C = 0o7, D }", "A = 16, B = 5, C = 7, D = 8"),
        ("enum E { A = -2, B, C, D }", "A = -2, B = -1, C = 0, D = 1"),
        ("enum E { A, B = 1 << 4, C }", "A = 0, B = 16, C = 17"),
        ("enum E { A = b'a', B }", "A = 97, B = 98"),
        ("const K: isize = 5; enum E { A = K, B = E::A as isize + 2 }", "?"),
        ("const K: isize = 5; enum E { A = K * 2, B }", "A = 10, B = 11"),
        ("enum E { A = f(), B }", "?"),
        (
            "enum E { A(u8, i8), B { x: u8, y: (u8, u8) }, C }",
            "A = 0 (u8, i8), B = 1 (x: u8, y: (u8, u8)), C = 2",
        ),
        ("enum E { A((u8, u8)), B }", "A = 0 ((u8, u8)), B = 1"),
        ("enum E { r#A, B }", "A = 0, B = 1"),
        ("enum E { A, // first, B\n B, /* C, */ D }", "A = 0, B = 1, D = 2"),
        ("enum E { /* a /* b */ c */ A, #[doc = r#\"}\"//\"#] B, C }", "A = 0, B = 1, C = 2"),
        ("enum E { #[doc = r\"日本語\"] A, B }", "A = 0, B = 1"),
        ("enum E { A { /* } */ p: u8 }, B }", "A = 0 (p: u8), B = 1"),
        // What the build leaves out has no number.
        ("enum E { A, #[cfg(feature = \"x\")] B, C }", "A = 0, C = 1"),
        ("enum E { A, #[cfg(feature = \"x\")] B(\n u8,\n), C }", "A = 0, C = 1"),
        ("enum E { A, #[cfg(feature = \"std\")] B, C }", "A = 0, B = 1, C = 2"),
        ("enum E { A, #[cfg(feature = \"std\")] #[cfg(feature = \"x\")] B, C }", "A = 0, C = 1"),
        ("enum E { A, #[cfg(feature = \"std//x\")] B, C }", "A = 0, C = 1"),
        ("enum E { A, #[cfg(feature = \"x\" /* , \"std\" */)] B, C }", "A = 0, C = 1"),
        ("enum E { A, /* on */ #[cfg_attr(all(), cfg(any()))] B, C }", "A = 0, C = 1"),
        ("enum E { A, #[cfg(accessible(::std::x))] B, C }", "?"),
    ];
    for (src, want) in cases {
        assert_eq!(layout(src, &["feature=\"std\""]), want, "{src}");
    }
}

/// A type that is written twice for two builds is the one this build has.
#[test]
fn a_build_has_the_layout_its_options_pick() {
    let src = "#[cfg(feature = \"a\")]\nstruct S { a: u8, b: u8 }\n\
               #[cfg(not(feature = \"a\"))]\nstruct S { b: u8, a: u8 }\n";
    assert_eq!(layout(src, &["feature=\"a\""]), "a: u8, b: u8");
    assert_eq!(layout(src, &["feature=\"b\""]), "b: u8, a: u8");
}

/// Without a build's options a gated part leaves the layout unknown.
#[test]
fn an_unknown_option_leaves_a_layout_unknown() {
    for src in ["enum E { A, #[cfg(windows)] B, C }", "struct S { #[cfg(unix)] a: u8, b: u8 }"] {
        let krate = crate::mir::spec::extract(src).krate;
        let known = krate.enums.iter().any(|e| e.complete().is_some())
            || krate.structs.iter().any(|s| s.fields.is_some());
        assert!(!known, "{src}");
    }
}
