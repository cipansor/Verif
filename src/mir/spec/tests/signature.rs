//! Reading signatures.

use crate::mir::parse::Ty;
use crate::mir::spec::signature::{fn_signature, function_params};

#[test]
fn function_params_ignores_a_comment_declaration() {
    let src = "// fn bad(b: u8, a: u8)\npub fn bad(a: u8, b: u8) -> u8 { 0 }\n";
    let names: Vec<String> =
        function_params(src, "bad").expect("a free function").into_iter().map(|(n, _)| n).collect();
    assert_eq!(names, ["a", "b"], "the real declaration, not the comment above it");
}

#[test]
fn function_params_is_comment_aware_across_lines() {
    // A block comment with an unmatched `{` above the declaration must not leave
    // the scanner at depth > 0 (which would make the real `fn` look nested).
    let src = "/* match the delimiter { */\npub fn bad(a: u8, b: u8) -> u8 { 0 }\n";
    let names: Vec<String> =
        function_params(src, "bad").expect("a free function").into_iter().map(|(n, _)| n).collect();
    assert_eq!(names, ["a", "b"]);
}

#[test]
fn function_params_masks_literal_braces_and_fake_signatures() {
    // A brace and a fake `fn bad(b, a)` inside a multiline raw string must be masked,
    // so neither the depth nor the declaration search is fooled.
    let src = "const T: &str = r#\"\n/* { */\nfn bad(b: u8, a: u8) {}\n\"#;\n\n\
                   pub fn bad(a: u8, b: u8) -> u8 { 0 }\n";
    let names: Vec<String> =
        function_params(src, "bad").expect("a free function").into_iter().map(|(n, _)| n).collect();
    assert_eq!(names, ["a", "b"], "a brace/signature inside a literal must be masked");
}

#[test]
fn function_params_tolerates_a_multiline_string_with_comment_tokens() {
    // A raw string whose content has two `/*` and one `*/` must not leave the
    // scanner inside a comment when the real declaration follows.
    let src = "const S: &str = r#\"\na /* b /* c */\n\"#;\n\n\
                   pub fn bad(a: u8, b: u8) -> u8 { 0 }\n";
    let names: Vec<String> =
        function_params(src, "bad").expect("a free function").into_iter().map(|(n, _)| n).collect();
    assert_eq!(names, ["a", "b"]);
}

#[test]
fn function_params_ignores_a_nested_block_comment() {
    // Rust block comments nest; stopping at the first `*/` would expose the inner
    // `fn bad(b, a)` example as the declaration and swap the replay arguments.
    let src = "/* Example /* draft */ fn bad(b: u8, a: u8) {} */\n\
                   pub fn bad(a: u8, b: u8) -> u8 { 0 }\n";
    let names: Vec<String> =
        function_params(src, "bad").expect("a free function").into_iter().map(|(n, _)| n).collect();
    assert_eq!(names, ["a", "b"], "the nested-comment example must not be read");
}

#[test]
fn function_params_sees_past_a_lifetime_and_raw_string_to_the_root_fn() {
    // A nested helper returning `&'static str` whose body is a multiline raw string,
    // then a same-named `fn bad()` in the module and the real `pub fn bad(n)` at the
    // crate root. The lifetime's apostrophe must not be read as a char-literal
    // delimiter (which masked the helper's `{` and mis-counted the depth), so the root
    // `bad(n)` -- not the module's `bad()` -- supplies the replay signature.
    let src = "#[cfg(test)]\nmod tests {\n    \
                   fn banner() -> &'static str { r#\"first\nsecond\"# }\n    \
                   fn bad() {}\n}\n\n\
                   pub fn bad(n: u8) -> u8 { 100 / (n - 5) }\n";
    let names: Vec<String> = function_params(src, "bad")
        .expect("the root free function")
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    assert_eq!(
        names,
        ["n"],
        "the root `bad(n)` must supply the signature, not the module's `bad()`"
    );
}

#[test]
fn function_params_refuses_a_method() {
    let src = "impl S { fn m(&self, x: u8) {} }\n";
    assert!(
        function_params(src, "m").is_none(),
        "a method is not callable as a bare name, so replay must refuse it"
    );
}

/// The signature reader, which is only reached for a callee outside the dump.
///
/// A parameter list the reader cannot make sense of has to come back *empty*,
/// not partially filled: the caller binds the contract's names positionally, so
/// a list that is short by one would attach `requires: n <= 10` to the wrong
/// argument. Each case below is a shape that must produce no list at all.
#[test]
fn fn_signature_reads_names_positionally_or_not_at_all() {
    let (p, r) = fn_signature("pub fn f(n: u32, mut m: i8) -> u16 {");
    assert_eq!(p, vec![("n".to_string(), Ty::U32), ("m".to_string(), Ty::I8)]);
    assert_eq!(r, Some(Ty::U16));
    // A declaration, with no body and so no `{`.
    let (p, r) = fn_signature("    fn ext(a: u32) -> u32;");
    assert_eq!(p, vec![("a".to_string(), Ty::U32)]);
    assert_eq!(r, Some(Ty::U32));
    // No return type is not "no signature": the parameters still bind, and the
    // return is `None` so a postcondition over `ret` is refused.
    let (p, r) = fn_signature("fn g(a: u32) {");
    assert_eq!(p, vec![("a".to_string(), Ty::U32)]);
    assert_eq!(r, None);
    // A parameter list that cannot be read whole is not read in part.
    for bad in [
        "fn h(_: u32) {",
        "fn h(self) {",
        "fn h((a, b): (u32, u32)) {",
        "fn h(a u32) {",
        "fn h(a: u32",
    ] {
        let (p, _) = fn_signature(bad);
        assert!(p.is_empty(), "`{bad}` must yield no parameters, got {p:?}");
    }
    // A nested comma is not a parameter boundary.
    let (p, _) = fn_signature("fn k(a: (u8, u8), b: [u8; 2]) {");
    assert_eq!(p.len(), 2, "a nested comma must not split a parameter: {p:?}");
}
