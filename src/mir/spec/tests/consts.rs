//! `const` names in a contract.

use crate::mir::spec::const_scope::{const_generic_params, crate_level_consts};

/// The crate-level `const` scanner reads items at brace depth zero and only
/// those.
///
/// The dump cannot tell a crate-level `const` from a function-local one, so the
/// source's brace depth is the second tell -- the one that catches a
/// crate-level constant a contract names but no body uses. Reading too much
/// would re-open the local-leak false proof, so the negative cases matter as
/// much as the positive one: a local item, an associated constant in an `impl`,
/// a `const` generic parameter, and a `const` inside a string or comment must
/// all be left out.
#[test]
fn crate_level_consts_reads_only_module_scope_items() {
    let src = r#"
// const COMMENTED: u8 = 1;
const LIMIT: u8 = 10;
pub const PUB_LIMIT: u8 = 11;
const TYPO: u8 = 12;

/// const DOC: u8 = 13;
pub fn f() -> u8 {
    const LOCAL: u8 = 3;
    let s = "const IN_STRING: u8 = 4";
    let _ = s;
    LOCAL
}

impl Foo {
    const ASSOC: u8 = 5;
}

fn g<const N: usize>() -> usize { N }

fn h<
    const SPLIT: usize,
>() -> usize {
    SPLIT
}
"#;
    let names = crate_level_consts(src);
    assert!(names.contains("LIMIT"), "a crate-level const is read: {names:?}");
    assert!(names.contains("PUB_LIMIT"), "a `pub const` is read: {names:?}");
    assert!(names.contains("TYPO"), "a plain crate-level const is read: {names:?}");
    assert!(!names.contains("COMMENTED"), "a commented-out item is not read: {names:?}");
    assert!(!names.contains("DOC"), "a doc-comment line is not read: {names:?}");
    assert!(!names.contains("LOCAL"), "a function-local const is not read: {names:?}");
    assert!(!names.contains("IN_STRING"), "a const inside a string is not read: {names:?}");
    assert!(!names.contains("ASSOC"), "an associated const is not read: {names:?}");
    assert!(
        !names.contains("N"),
        "a `const` generic parameter is not a module-scope item: {names:?}"
    );
    // The parameter list split across lines is the shape the scan actually
    // meets: the `const` opens a line, so only the *preceding* line's last
    // character (`<`) says it is a parameter rather than an item.
    assert!(
        !names.contains("SPLIT"),
        "a `const` generic parameter on its own line is not an item: {names:?}"
    );
}

/// `const_generic_params` reads parameters and only parameters.
///
/// A parameter is written `const NAME:` after a `<` or `,`; an item never is.
/// The tell has to survive the parameter list being split across lines, and it
/// must not fire on a `const` item, an associated constant, or a `const` in a
/// comment or string.
#[test]
fn const_generic_params_reads_only_parameters() {
    let names = const_generic_params(
        "fn f<const N: usize>() -> usize { N }\n\
             fn g<\n    const M: usize,\n>(x: usize) -> usize { x + M }\n\
             const ITEM: u8 = 1;\n\
             struct S<const K: usize>([u8; K]);\n\
             // const COMMENT: u8 = 2;\n\
             fn h() { let s = \"const STR: u8 = 3\"; let _ = s; }\n",
    );
    assert!(names.contains("N"), "an inline parameter is read: {names:?}");
    assert!(names.contains("M"), "a parameter after a line break is read: {names:?}");
    assert!(names.contains("K"), "a parameter in a type's list is read: {names:?}");
    assert!(!names.contains("ITEM"), "a `const` item is not a parameter: {names:?}");
    assert!(!names.contains("COMMENT"), "a commented-out parameter is not read: {names:?}");
    assert!(!names.contains("STR"), "a parameter inside a string is not read: {names:?}");
}

/// Whitespace and comments between `const` and the parameter name are legal
/// Rust, and the name must still be read.
///
/// The scanner once required a literal `"const "`, so `const\n    N: usize`
/// and `const/*c*/N: usize` slipped through. The parameter name then stayed
/// out of `const_generics`, and a function-local `const N` in some other
/// function kept a bare program-wide key -- which an unrelated contract
/// naming `N` resolved to, a false proof.
#[test]
fn const_generic_params_survives_whitespace_and_comments() {
    for source in [
        "fn f<const\n    N: usize>() -> usize { N }\n",
        "fn f<const\tN: usize>() -> usize { N }\n",
        "fn f<const/*c*/N: usize>() -> usize { N }\n",
        "fn f<const // c\n    N: usize>() -> usize { N }\n",
        "struct S<A, const\n    N: usize>([u8; N], A);\n",
    ] {
        let names = const_generic_params(source);
        assert!(
            names.contains("N"),
            "the parameter after the `const` keyword must be read: {source:?} -> {names:?}"
        );
    }
}

/// A source that ends inside an unclosed block comment must not panic.
///
/// The scanner runs over the raw source before rustc sees it, so malformed
/// input reaches it. An unterminated `/*` after a `const` generic parameter
/// runs the comment skip to end-of-file, and stepping two bytes past the
/// buffer made the following slice panic -- a crash on input whose only
/// correct handling is to let rustc report the syntax error.
#[test]
fn const_generic_params_tolerates_an_unclosed_block_comment() {
    for source in [
        "fn f<const /*",
        "fn f<const /*x",
        "fn f<const /* ",
        "fn f<const /*/",
        "fn f<const /*x*",
        "fn f<const /*x*/",
        "fn f<const /*\n",
    ] {
        // The property is "does not panic"; the call itself is the assertion.
        let _ = const_generic_params(source);
    }
}
