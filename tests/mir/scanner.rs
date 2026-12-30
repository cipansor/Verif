//! The contract scanner on real files: comments, layouts, dropped contracts.

use crate::support::{assert_not_dropped, outcome, verify_realistic, verify_src};
use verif::mir::verify::FnOutcome;

/// A clause-shaped doc comment that is not a clause is refused, not dropped.
///
/// `/// ensuers: ret == 99` used to be discarded: the function then had no
/// postcondition, was checked against `true`, and came back `Verified` with zero
/// obligations -- a green report for a claim nobody read. The same held for
/// `variant:`, where the reader wrote a termination measure and the tool ignored
/// it. Both are now `Skipped` with the line named, which is the discipline an
/// unreadable `requires` already follows.
///
/// The negative twins pin the other direction: ordinary prose that happens to
/// contain a colon (`/// direction: ...`) is more than two edits from every
/// keyword and must *not* be refused, or documentation would start failing
/// builds.
#[test]
fn a_clause_shaped_doc_comment_that_is_not_a_clause_is_refused() {
    let typo = verify_src(
        "f",
        "/// requires: x == 0\n/// ensuers: ret == 99\npub fn f(x: u32) -> u32 { 5 }\n",
    );
    let Some(o) = typo else { return };
    assert!(!o.is_verified(), "a typo must not verify the function without it; got: {o}");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "a dropped clause is a refusal, not a silent pass; got: {o}"
    );
    assert!(o.to_string().contains("ensuers"), "the refusal names the line; got: {o}");
    assert!(o.to_string().contains("ensures"), "and suggests the keyword; got: {o}");

    // `variant:` is a *supported* clause, so it is no longer a near miss. A
    // measure with no invariant is still refused, because the invariant is what
    // locates the loop the measure is about.
    let orphan = verify_src(
        "g",
        "/// variant: n\n/// ensures: ret == 5\npub fn g(n: u32) -> u32 { let _ = n; 5 }\n",
    );
    let Some(o) = orphan else { return };
    assert!(!o.is_verified(), "an orphan measure must not pass silently; got: {o}");
    assert!(o.to_string().contains("variant"), "the refusal names it; got: {o}");

    // Prose is left alone. `direction:` is three edits from `decreases`, so it is
    // documentation rather than a typo, and the function verifies normally.
    let prose = verify_src(
        "h",
        "/// direction: a contract claiming the pre-write value would be proved.\n\
         /// requires: x == 0\n/// ensures: ret == 5\npub fn h(x: u32) -> u32 { 5 }\n",
    );
    let Some(o) = prose else { return };
    assert!(o.is_verified(), "prose with a colon is not a clause; got: {o}");
}

/// The line that closes a block comment can carry code, and that code can open a
/// multi-line string. Discarding the whole line lost the opener, so the string's
/// *closing* quote read as an opener and the contract below vanished -- the function
/// was omitted instead of refuted.
#[test]
fn a_literal_after_a_comment_closer_does_not_hide_a_later_contract() {
    let src = "/* Template description\n*/ const TEMPLATE: &str = \"\nhello\n\";\n\
               /// ensures: ret == 1\n\
               pub fn check() -> u8 { 0 }\n";
    let Some(t) = verify_src("check", src) else { return };
    assert!(
        matches!(&t, FnOutcome::Failed { kind, .. } if kind.contains("postcondition")),
        "the contract after the literal is read and refuted: {t}"
    );
}

/// A nested comment before a variant, and a quote inside a comment, are both
/// comment text. Each one used to hide what follows it: the first shifted the
/// enum's tags (so a contract selecting `B` was checked against rustc's `A` arm),
/// the second swallowed the contract below it (so the function was dropped from
/// the check set instead of refuted).
#[test]
fn a_nested_comment_and_a_quoted_comment_do_not_hide_what_follows() {
    let src = "pub enum E {\n    /* Default /* rationale */ option */ A,\n    B,\n    C,\n}\n\
               /// requires: m == E::B\n\
               /// ensures: ret == 1\n\
               pub fn pick(m: E) -> u8 {\n    match m { E::A => 0, E::B => 1, E::C => 2 }\n}\n";
    let Some(t) = verify_src("pick", src) else { return };
    assert!(matches!(&t, FnOutcome::Verified { .. }), "`E::B` is tag 1, so `pick` returns 1: {t}");

    let Some(t) = verify_src(
        "after_quote_comment",
        "/*\nA double quote looks like \"\n*/\n/// ensures: ret == 1\npub fn after_quote_comment() -> u8 { 0 }\n",
    ) else {
        return;
    };
    assert!(
        matches!(&t, FnOutcome::Failed { kind, .. } if kind.contains("postcondition")),
        "the contract after the comment is read and refuted: {t}"
    );
}

/// A multi-line string is not a comment: a `/*` inside it must not swallow the
/// contracts below, and a comment that shares a line with a declaration must not
/// hide the declaration (which would leave its contract to the *next* function).
#[test]
fn a_string_or_a_leading_comment_does_not_swallow_a_later_contract() {
    // A `/*` inside a multi-line string is not a comment: the contract below it must
    // still reach `after_string`, so the false postcondition is *refuted*.
    let Some(t) = verify_src(
        "after_string",
        "const OPEN: &str = r#\"\n/*\n\"#;\n\
         /// ensures: ret == 1\n\
         pub fn after_string() -> u8 { 0 }\n",
    ) else {
        return;
    };
    assert!(
        matches!(&t, FnOutcome::Failed { kind, .. } if kind.contains("postcondition")),
        "the `/*` inside the string is not a comment, got {t}"
    );

    // A comment that shares a line with a declaration hides nothing: `first` keeps
    // its contract, and `second` (no contract of its own) does not inherit it.
    let src = "/// ensures: ret == 1\n\
               /* API note */ pub fn first() -> u8 { 1 }\n\
               /// ensures: ret == 0\n\
               pub fn second() -> u8 { 0 }\n";
    let Some(first) = verify_src("first", src) else { return };
    assert!(
        matches!(&first, FnOutcome::Verified { .. }),
        "the comment shares the line with `first`, so `first` keeps its contract: {first}"
    );
    let Some(second) = verify_src("second", src) else { return };
    assert!(
        matches!(&second, FnOutcome::Verified { .. }),
        "`second` has no contract of its own: {second}"
    );

    // A comment-prefixed *non-function* item still ends the doc block, so its clause
    // is not carried to the next function.
    let Some(third) = verify_src(
        "third",
        "/// ensures: ret == 1\n\
         /* note */ pub struct NotAFn;\n\
         /// ensures: ret == 0\n\
         pub fn third() -> u8 { 0 }\n",
    ) else {
        return;
    };
    assert!(
        matches!(&third, FnOutcome::Verified { .. }),
        "a comment-prefixed struct ends the doc block: {third}"
    );
}

/// A standalone block comment between a contract and its function is not an item
/// boundary: the contract must still reach `f`. Treating the comment as a boundary
/// cleared the pending clause, so the function was checked against `true` -- a false
/// postcondition silently unchecked.
#[test]
fn a_block_comment_between_a_contract_and_its_function_keeps_the_contract() {
    let Some(t) = verify_src(
        "commented",
        "/// ensures: ret == 1\n\
         /* This return value is part of the API. */\n\
         pub fn commented() -> u8 { 0 }",
    ) else {
        return;
    };
    assert!(
        matches!(&t, FnOutcome::Failed { kind, .. } if kind.contains("postcondition")),
        "the false postcondition must be refuted, not dropped, got {t}"
    );
}

/// A line inside an enum body that starts with `/*` can *close* the comment opened
/// on an earlier line. Skipping it left the enum reader in comment mode, so it never
/// reached the enum's `}` and every function after it lost its contract -- silently
/// unchecked. This pins both the layout (the tags) and the following verdict.
#[test]
fn a_nested_comment_closer_inside_an_enum_leaves_the_next_contract_checked() {
    let Some(t) = verify_src(
        "pick_nested",
        "pub enum E {\n    #[doc = \"First\"] /* outer\n    /* inner */ */ A,\n    B,\n}\n\
         /// requires: m == E::B\n\
         /// ensures: ret == 1\n\
         pub fn pick_nested(m: E) -> u8 { match m { E::A => 0, E::B => 1, _ => 2 } }",
    ) else {
        return;
    };
    assert!(
        matches!(t, FnOutcome::Verified { .. }),
        "the function after the enum must be checked against `E::B`, got {t}"
    );
}

/// A block comment that spans lines inside an enum body used to hang the frontend
/// (a pre-pass looped on it), which reports no verdict at all. The contract also
/// pins that the comment contributes no variant: a phantom one would shift `B`.
#[test]
fn a_block_comment_spanning_lines_is_not_a_variant() {
    let Some(t) = verify_src(
        "pick_spanning",
        "pub enum Y {\n    #[doc = \"First option\"] /* note\n    continues here */\n    A,\n    B,\n    C,\n}\n\
         /// requires: m == Y::B\n\
         /// ensures: ret == 1\n\
         pub fn pick_spanning(m: Y) -> u8 { match m { Y::A => 0, Y::B => 1, _ => 2 } }",
    ) else {
        return;
    };
    assert!(matches!(t, FnOutcome::Verified { .. }), "`Y::B` must select the `B` arm, got {t}");
}

/// A trailing block comment on a variant is not part of the declaration. With it
/// mis-parsed, `B` took tag 0 -- `A`'s -- so a contract naming `B` was checked
/// against the `A` arm.
#[test]
fn a_trailing_block_comment_keeps_a_variants_tag() {
    let Some(t) = verify_src(
        "pick_b",
        "pub enum E { A, /* first option */ B, C }\n\
         /// requires: m == E::B\n\
         /// ensures: ret == 1\n\
         pub fn pick_b(m: E) -> u8 { match m { E::A => 0, E::B => 1, _ => 2 } }",
    ) else {
        return;
    };
    assert!(matches!(t, FnOutcome::Verified { .. }), "`E::B` must select the `B` arm, got {t}");
}

/// A contracted function the frontend dropped is a failure, even when the report
/// names it in `missing`.
///
/// `missing` is the drop reported from the frontend's side, and accepting it as a
/// pass reopened the hole the strict helper exists to close: a test whose function
/// the frontend drops -- for any reason, including one a future bug adds -- would
/// assert nothing. The guard must reject the `missing` case, which is what this
/// pins without needing a nightly `rustc`.
#[test]
#[should_panic(expected = "was dropped")]
fn a_dropped_contracted_function_fails_even_when_missing_names_it() {
    assert_not_dropped(
        "ghost",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: true,\n}\npub fn ghost() {}",
        false,
        &["ghost".to_string()],
    );
}

/// The guard is not a blanket refusal: a function present in the report passes,
/// and so does a source with no contract at all (which is a caller mistake, not a
/// frontend drop).
#[test]
fn a_present_function_passes_the_drop_guard() {
    assert_not_dropped(
        "f",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: true,\n}\npub fn f() {}",
        true,
        &[],
    );
    assert_not_dropped("f", "pub fn f() {}", false, &[]);
}

/// A one-line struct body must not swallow the functions that follow it.
///
/// `struct_head` accepted any line containing `{` and opened a multi-line field
/// cursor, so `pub struct B { pub lo: u8 }` left the cursor open with no closing
/// brace left to read: every following line -- including the `///` contracts and
/// the functions -- was consumed as struct fields. The functions then vanished
/// from the spec table and were silently *not checked at all*, which is worse
/// than a wrong verdict because nothing reports it. The test above used a one-line
/// struct and was therefore passing vacuously.
///
/// The struct path now mirrors the enum path: a body that closes on the head line
/// is read inline, and a cursor is opened only for a body that does not. This
/// pins the function after the struct as still present and still decided.
///
/// The `None` case is a *skip*, not a failure, like every other `rustc`-dependent
/// test in this file: `verify_src` returns `None` when no `VERIF_RUSTC` is
/// named, and there is nothing to assert about a compiler that is not there. This
/// one used to `panic!` on `None`, which made the whole suite fail on a machine
/// with no `VERIF_RUSTC` -- the one test in the file that read "no compiler"
/// as "a bug", so the suite's verdict depended on the environment rather than on
/// the code. It is a skip now, and the reason is worth keeping: the property is
/// real and worth pinning, but a missing toolchain is not evidence against it.
#[test]
fn a_one_line_struct_does_not_swallow_the_functions_after_it() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct B { pub lo: u8 }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn after_inline_struct(x: u8) -> u8 {
    0
}
"#;
    let Some(o) = verify_src("after_inline_struct", src) else { return };
    assert!(o.is_verified(), "the function must still be read and decided; got: {o}");
}

/// A contract above a struct or enum belongs to that item, not the next function.
///
/// The reader matched a `struct`/`enum` head and `continue`d without clearing the
/// pending contract, so a doc comment above a layout carried over to the next `fn`.
/// A leaked `requires` is a false proof when it is satisfiable: `requires: x == 0`
/// above a struct made `ensures: ret == 0` for a body returning `x` *verify*,
/// because the check is only made for the inputs the precondition admits.
///
/// Both entries below carry the identical function and contract; the first has a
/// struct above it with a `requires: x == 0`, the second does not. Both must be
/// refuted, and refuted the *same way*. The pair is the evidence: verifying the
/// tripwire would be the false proof, and refuting only the control would not show
/// the leak was dropped.
#[test]
fn a_contract_above_a_layout_does_not_leak_into_the_next_function() {
    let names = ["leaked_requires_tripwire", "leaked_requires_is_dropped"];
    let Some(report) = verify_realistic(&names) else { return };
    for name in names {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` proves a false contract; got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` must fail on its postcondition, got: {o}");
    }
}

/// A comment *before* a clause's colon is whitespace, and Rust's matcher allows it.
///
/// The matcher is `$($clause:ident : $body:expr,)*`, so `requires/**/: n > 0` is a
/// precondition. The separator fix turns the comment into a space -- `requires : n > 0`
/// -- and `take_clause` matched the literal `requires:`, so the clause was refused as
/// unknown and the whole function was *skipped*: a lost proof on valid syntax. The
/// contract here is true, so only reading both clauses can verify it; the second
/// function carries a false postcondition behind the same spelling, so "verified"
/// cannot be the clauses being dropped.
#[test]
fn a_comment_before_a_clause_colon_is_whitespace_not_a_dropped_clause() {
    let macros = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\n";
    let true_src = format!(
        "{macros}spec! {{\n    requires/**/: n > 0,\n    ensures/**/: ret == n,\n}}\npub fn f(n: u8) -> u8 {{ n }}\n"
    );
    let outcome = verify_src("f", &true_src).expect("the function must be reported");
    assert!(
        matches!(outcome, FnOutcome::Verified { .. }),
        "a comment before the colon must not drop the clause, got: {outcome:?}"
    );
    let false_src = format!(
        "{macros}spec! {{\n    requires/**/: n > 0,\n    ensures/**/: ret == n + 1,\n}}\npub fn g(n: u8) -> u8 {{ n }}\n"
    );
    let bad = verify_src("g", &false_src).expect("the function must be reported");
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "a false postcondition behind a comment must still be refuted, got: {bad:?}"
    );
}

/// A comment between two tokens separates them, and a non-ASCII identifier is read
/// as written -- both are false-proof shapes when the block reader gets them wrong.
///
/// `ensures: ret == n/**/as/**/u8` is the cast `n as u8`. Deleting the comment glued
/// the tokens into `nasu8`, so a body returning an *argument* of that name satisfied
/// the clause while the real postcondition (`ret == n as u8`) is false. The `µ` case
/// is the same defect through `byte as char`: `µ` decoded to `Âµ`, a different
/// identifier, and a body returning an argument named `Âµ` verified it.
///
/// Both bodies here return the *mangled* spelling, so the verdict discriminates:
/// read correctly the clause is false and must be refuted; read under the bug it is
/// true and would be proved. That is the shape the ledger calls a false proof.
#[test]
fn a_comment_and_a_non_ascii_name_cannot_smuggle_a_false_proof() {
    let comment_src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\nspec! {\n    requires: true,\n    ensures: ret == n/**/as/**/u8,\n}\npub fn f(n: u8, nasu8: u8) -> u8 { let _ = n; nasu8 }\n";
    let uni_src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n\nspec! {\n    requires: true,\n    ensures: ret == \u{b5},\n}\npub fn g(\u{b5}: u8, \u{c2}\u{b5}: u8) -> u8 { let _ = \u{b5}; \u{c2}\u{b5} }\n";

    for (name, src) in [("f", comment_src), ("g", uni_src)] {
        let outcome = verify_src(name, src).expect("the function must be reported");
        assert!(
            matches!(outcome, FnOutcome::Failed { .. }),
            "a clause naming a variable the body does not return must be refuted, got: {outcome:?}"
        );
    }
}
