//! Clause splitting, block forms, measures and bounds.

use crate::mir::spec::eval::eval_measure;
use crate::mir::spec::extract::extract;
use crate::smt;
use std::collections::{BTreeMap, BTreeSet};

/// A contract written as a `spec! { … }` block is read from the source text,
/// and it must read *exactly* like the `///` spelling.
///
/// The three cases below are the ones that cost a defect each when the block
/// reader was first written per line:
///
/// * a one-line block (`spec! { requires: …; ensures: … }`) was not seen at all,
///   so the function verified with no contract -- a green report for a claim
///   nobody made;
/// * a clause body spanning lines was truncated at the newline, and a truncated
///   `ensures` is a *weaker* postcondition, which is a false proof;
/// * a body containing a comma inside parentheses must not split, because the
///   macro's grammar is a top-level comma.
#[test]
fn a_spec_block_is_read_like_a_doc_comment() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: n <= 200,
    ensures: ret == n + 1,
}
pub fn inc(n: u8) -> u8 { n + 1 }
";
    let specs = extract(src);
    let c = specs.get("inc").expect("the block's contract must be attached");
    assert_eq!(c.requires, vec!["n <= 200".to_string()]);
    assert_eq!(c.ensures, vec!["ret == n + 1".to_string()]);
}

#[test]
fn a_one_line_spec_block_is_read() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: n <= 200, ensures: ret == n + 1 }
pub fn inc(n: u8) -> u8 { n + 1 }
";
    let specs = extract(src);
    let c = specs.get("inc").expect("a one-line block must still attach");
    assert_eq!(c.requires, vec!["n <= 200".to_string()]);
    assert_eq!(c.ensures, vec!["ret == n + 1".to_string()]);
}

/// A bare `verif! { … }` is **not** a contract block, and the function must be
/// *refused*, not silently left unverified.
///
/// `verif` is a plausible name for a user's own macro, and a macro this crate
/// did not define cannot be trusted to expand to nothing. Reading its argument
/// as clauses let an unrelated macro's token soup pin a precondition and
/// **prove** a function the user never constrained -- the false-proof direction,
/// measured before this test existed. Dropping the acceptance without a refusal
/// would be the other silent-loss shape: a function verified against `true`.
#[test]
fn a_bare_verif_block_is_refused_by_name_not_read_as_a_contract() {
    let src = "\
macro_rules! verif { ($($t:tt)*) => {}; }

verif! {
    requires: n == 0,
    ensures: ret == 0,
}
pub fn g(n: u8) -> u8 { n }
";
    let specs = extract(src);
    let c = specs.get("g").expect("the function must be recorded so it is refused");
    assert!(
        c.requires.is_empty() && c.ensures.is_empty(),
        "a `verif!` block must not attach a contract: {c:?}"
    );
    assert!(
        c.unknown.iter().any(|(_, m)| m.contains("verif!")),
        "the refusal must name `verif!` and the fix: {c:?}"
    );
}

/// A *path-qualified* `verif::spec!` names this crate's macro, so it is still
/// read. This is the spelling a crate uses when it re-exports the macro.
///
/// The source really does spell `verif::spec!`. An earlier version of this test
/// claimed the qualified spelling in its name and doc but supplied a bare
/// `spec!`, so it passed without ever exercising the qualified branch: a
/// regression that rejected `verif::spec!` would have kept it green. A test
/// named for a spelling has to *write* that spelling.
#[test]
fn a_path_qualified_spec_block_is_still_read() {
    let src = "\
verif::spec! {
    requires: n <= 200,
    ensures: ret == n + 1,
}
pub fn inc(n: u8) -> u8 { n + 1 }
";
    let specs = extract(src);
    let c = specs.get("inc").expect("a qualified `::spec!` block must attach");
    assert_eq!(c.requires, vec!["n <= 200".to_string()]);
    assert_eq!(c.ensures, vec!["ret == n + 1".to_string()]);
}

/// The edition-2018 absolute form of the same path is accepted too.
#[test]
fn an_absolute_path_qualified_spec_block_is_read() {
    let src = "\
::verif::spec! {
    requires: n <= 200,
    ensures: ret == n + 1,
}
pub fn inc(n: u8) -> u8 { n + 1 }
";
    let specs = extract(src);
    let c = specs.get("inc").expect("an absolute `::verif::spec!` block must attach");
    assert_eq!(c.requires, vec!["n <= 200".to_string()]);
    assert_eq!(c.ensures, vec!["ret == n + 1".to_string()]);
}

/// A `*::spec!` block naming a *different* path is refused, not read.
///
/// The frontend reads source text and cannot resolve a macro, so it cannot tell
/// a re-export of `verif::spec` from an unrelated macro that happens to be called
/// `spec`. Accepting any head ending in `::spec` read
/// `my_macros::spec! { requires: …, ensures: … }` as a contract -- the
/// false-proof shape the bare `verif!` refusal exists to close, one spelling
/// over. This test fails on that code: it asserted a contract *was* attached.
#[test]
fn a_foreign_spec_block_is_refused_by_name_not_read_as_a_contract() {
    for head in ["my_macros::spec!", "a::b::spec!", "other::verif::spec!"] {
        let src = format!(
            "{head} {{\n    requires: n == 0,\n    ensures: ret == 0,\n}}\n\
                 pub fn g(n: u8) -> u8 {{ n }}\n"
        );
        let specs = extract(&src);
        let c = specs
            .get("g")
            .unwrap_or_else(|| panic!("`{head}`: the function must be recorded so it is refused"));
        assert!(
            c.requires.is_empty() && c.ensures.is_empty(),
            "`{head}` must not attach a contract, got: {c:?}"
        );
        assert!(
            c.unknown.iter().any(|(_, m)| m.contains("verif::spec!")),
            "`{head}`: the refusal must name the fix, got: {c:?}"
        );
    }
}

/// The refusal is *narrow*: a local macro named `spec` written bare, and this
/// crate's own qualified path, both still read. A guard that refused every
/// `spec!` would pass the test above and fail this one.
#[test]
fn the_foreign_spec_refusal_does_not_catch_this_crates_own_spellings() {
    for head in ["spec!", "verif::spec!"] {
        let src = format!(
            "{head} {{\n    requires: n <= 200,\n    ensures: ret == n + 1,\n}}\n\
                 pub fn inc(n: u8) -> u8 {{ n + 1 }}\n"
        );
        let specs = extract(&src);
        let c = specs.get("inc").unwrap_or_else(|| panic!("`{head}` must attach a contract"));
        assert!(c.unknown.is_empty(), "`{head}` must be read without a refusal, got: {c:?}");
        assert_eq!(c.requires, vec!["n <= 200".to_string()], "`{head}`");
    }
}

/// The false-proof case. Splitting the block per line read `ensures: ret ==`
/// and dropped the continuation, so `ret == n + 1` became the predicate `ret`,
/// which is a different and weaker claim. The clause has to survive whole.
#[test]
fn a_clause_body_may_span_lines() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: n <= 200,
    ensures: ret ==
        n + 1,
}
pub fn inc(n: u8) -> u8 { n + 2 }
";
    let specs = extract(src);
    let c = specs.get("inc").expect("a wrapped clause must attach");
    let joined: String = c.ensures.join(" ");
    assert!(
        joined.replace(char::is_whitespace, "").contains("ret==n+1"),
        "the whole clause must survive, not just its first line: {joined:?}"
    );
}

/// A block that never closes is a refusal, never a partial contract. Reading
/// half of one would attach `requires` without its `ensures`, which verifies a
/// weaker claim than the author wrote.
#[test]
fn an_unterminated_spec_block_is_refused() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: n <= 200,

pub fn inc(n: u8) -> u8 { n + 2 }
";
    let specs = extract(src);
    // Either the function carries no contract (so nothing is claimed), or the
    // refusal is recorded. What must never happen is `requires` attaching with
    // no `ensures`, which would be a weaker claim.
    if let Some(c) = specs.get("inc") {
        assert!(
            c.ensures.is_empty() && !c.unknown.is_empty(),
            "an unterminated block must not attach half a contract: {c:?}"
        );
    }
}

/// A comment after a clause comma must not be carried into the next clause.
///
/// It was: the split kept the `// …` tail, so the following `ensures:` began
/// with `//`, `take_clause` saw no keyword, and the clause vanished. A dropped
/// `ensures:` is a *false proof*, not a lost one -- the function is verified
/// against a postcondition the author did not write (here, none at all).
#[test]
fn a_comment_after_a_clause_comma_is_not_carried_into_the_next_clause() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == 0, // a true clause, and a comment
    ensures: ret == 1,
}
pub fn f() -> u8 { 0 }
";
    let specs = extract(src);
    let c = specs.get("f").expect("contract");
    assert_eq!(
        c.ensures,
        vec!["ret == 0".to_string(), "ret == 1".to_string()],
        "both clauses must survive a comment: {c:?}"
    );
}

/// A `}` inside a character literal does not close the block, and one inside a
/// string does not either. The per-line `split_once('}')` truncated the clause
/// inside the literal, so the expression was malformed and the function was
/// skipped -- a valid contract refused.
#[test]
fn a_brace_inside_a_literal_does_not_close_the_block() {
    for body in ["'}'", "'\\u{7d}'", "\"}\"", "r\"}\"", "b'}'"] {
        let src = format!(
            "\
macro_rules! spec {{ ($($c:ident : $b:expr,)*) => {{}}; }}

spec! {{
    requires: true,
    ensures: ret == {body},
}}
pub fn h() -> u8 {{ 0 }}
"
        );
        let specs = extract(&src);
        let c = specs
            .get("h")
            .unwrap_or_else(|| panic!("the block must close past {body}: {:?}", specs));
        assert_eq!(
            c.ensures,
            vec![format!("ret == {body}")],
            "the whole clause must survive a brace inside {body}: {c:?}"
        );
    }
}

/// Inside a `spec!` block an unknown keyword is a clause the author wrote, not
/// prose, so it is refused. `postcondition:` is far from every real keyword, so
/// the typo heuristic did not fire and the clause was dropped silently: with
/// `requires: true` and a body returning 0, `postcondition: ret == 1` reported
/// `Verified` against a postcondition nobody read.
#[test]
fn an_unknown_clause_keyword_in_a_block_is_refused() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    postcondition: ret == 1,
}
pub fn g() -> u8 { 0 }
";
    let specs = extract(src);
    let c = specs.get("g").expect("contract");
    assert!(
        !c.unknown.is_empty(),
        "an unknown keyword in a block must be refused, not dropped: {c:?}"
    );
}

/// The doc-comment path keeps its typo heuristic and is *not* strict about
/// prose: a `///` line is documentation first, and ordinary sentences must not
/// refuse a function. This is the control for the test above.
#[test]
fn a_prose_doc_comment_is_not_refused() {
    let src = "\
/// direction: this sentence is prose, not a clause.
/// requires: n <= 200
/// ensures: ret == n
pub fn inc(n: u8) -> u8 { n }
";
    let specs = extract(src);
    let c = specs.get("inc").expect("contract");
    assert!(c.unknown.is_empty(), "prose in a doc comment must not be refused: {c:?}");
    assert_eq!(c.ensures, vec!["ret == n".to_string()]);
}

/// A comma inside a turbofish is not a clause separator either.
///
/// `max::<u8, u8>(1, 2)` holds a comma that is not a clause boundary, and the
/// splitter counted only `()[]{}`. The clause was cut at the generic comma, so
/// the postcondition became `ret == core::cmp::max::<u8` -- a truncated (and
/// malformed) expression. A truncated `ensures` is a weaker claim, which is the
/// false-proof shape this reader exists to prevent.
#[test]
fn a_comma_inside_a_turbofish_does_not_split_a_clause() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == core::cmp::max::<u8, u8>(1, 2),
}
pub fn f() -> u8 { 2 }
";
    let specs = extract(src);
    let c = specs.get("f").expect("contract");
    assert_eq!(
        c.ensures,
        vec!["ret == core::cmp::max::<u8, u8>(1, 2)".to_string()],
        "the turbofish comma must not split the clause: {c:?}"
    );
}

/// The control for the test above: a *comparison* `<` is an operator, not a
/// generic opener, so a clause containing one must still split normally at its
/// top-level comma. A fix that counted every `<` would make `a < b` demand a
/// closing `>` and swallow the following clause.
#[test]
fn a_comparison_does_not_open_a_generic_list() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: n < 200,
    ensures: ret < 200,
}
pub fn f(n: u8) -> u8 { n }
";
    let specs = extract(src);
    let c = specs.get("f").expect("contract");
    assert_eq!(c.requires, vec!["n < 200".to_string()]);
    assert_eq!(c.ensures, vec!["ret < 200".to_string()]);
}

/// A comma inside parentheses is not a clause separator: the grammar splits on
/// *top-level* commas only, so a call-shaped body stays one clause.
#[test]
fn a_comma_inside_parentheses_does_not_split_a_clause() {
    let src = "\
macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: n <= 200,
    ensures: ret == max(n, 1),
}
pub fn inc(n: u8) -> u8 { n + 1 }
";
    let specs = extract(src);
    let c = specs.get("inc").expect("the contract must attach");
    assert_eq!(c.ensures.len(), 1, "one clause, not two: {:?}", c.ensures);
    assert_eq!(c.ensures[0], "ret == max(n, 1)");
}

/// A `decreases:` line is read as a contract clause, and it is enough on its
/// own to make a function "carry a claim".
///
/// Both halves matter. If the extractor dropped `decreases:`, a recursive
/// function would silently lose its induction principle and fall back to
/// inlining, which reads as "incomplete" rather than as a parse bug. And if a
/// bare `decreases:` did not count as a claim, the function would not be in
/// `by_fn` at all, so it would neither be verified nor reported skipped.
#[test]
fn a_decreases_clause_is_read_and_counts_as_a_claim() {
    let src = "/// decreases: n\n\
                   pub fn f(n: u8) -> u8 { n }\n";
    let specs = extract(src);
    let c = specs.by_fn.get("f").expect("a `decreases:` alone is a claim");
    assert_eq!(c.decreases, vec!["n".to_string()], "the measure text must be kept");
    assert!(c.requires.is_empty() && c.ensures.is_empty());
}

/// `unwind: <n>` is read as a number and counts as a claim, so a function that
/// carries only an `unwind:` is not silently dropped.
#[test]
fn an_unwind_clause_is_read_and_counts_as_a_claim() {
    let src = "/// unwind: 40\n\
                   pub fn f(n: u8) -> u8 { n }\n";
    let specs = extract(src);
    let c = specs.by_fn.get("f").expect("an `unwind:` alone is a claim");
    assert_eq!(c.unwind, Some(40), "the bound must be read as a number");
    assert!(c.requires.is_empty() && c.ensures.is_empty());
}

/// A non-numeric, zero or negative `unwind:` is refused rather than defaulted.
///
/// A guessed bound is a guessed proof, and a bound of zero would make every
/// loop an immediate cutoff while reading as an ordinary clause. `unwind:`
/// must therefore name a positive integer or the function is `Skipped`.
#[test]
fn a_non_numeric_or_zero_unwind_is_refused() {
    for bad in ["unwind: 0", "unwind: abc", "unwind: -1", "unwind: 1.5"] {
        let src = format!("/// {bad}\npub fn f(n: u8) -> u8 {{ n }}\n");
        let specs = extract(&src);
        let c = specs.by_fn.get("f").expect("the item is still read");
        assert!(c.unwind.is_none(), "`{bad}` must not become a bound; got {:?}", c.unwind);
    }
}

/// The measure is evaluated against the arguments, and its signedness travels
/// with the value. A signed argument must give a *signed* measure, because the
/// decrease test is `slt` rather than `ult` for a signed one -- reading `i8`
/// as unsigned would prove `n - 1 < n` for a measure that actually runs
/// negative, which is exactly the well-foundedness the check exists to keep.
#[test]
fn a_measure_takes_its_sign_from_its_arguments() {
    let mut args = BTreeMap::new();
    args.insert("n".to_string(), smt::var_named(1, 8));
    let consts = BTreeMap::new();

    let unsigned = BTreeSet::new();
    let (_, u_signed) = eval_measure("n", &args, &unsigned, &consts).expect("`n` parses");
    assert!(!u_signed, "an unsigned argument gives an unsigned measure");

    let signed: BTreeSet<String> = ["n".to_string()].into_iter().collect();
    let (_, s_signed) = eval_measure("n", &args, &signed, &consts).expect("`n` parses");
    assert!(s_signed, "a signed argument gives a signed measure");

    // A compound measure keeps the argument's sign through the arithmetic.
    let (_, sum_signed) = eval_measure("n + 1", &args, &signed, &consts).expect("`n + 1` parses");
    assert!(sum_signed, "the sign must survive the addition");
}

/// A measure that does not parse is an error, not a silently absent measure.
///
/// This is the same rule the other clauses follow: an unreadable clause must
/// never become `true` (or here, `None`), because then a function would be
/// verified against a contract the reader never understood.
#[test]
fn an_unreadable_measure_is_an_error() {
    let mut args = BTreeMap::new();
    args.insert("n".to_string(), smt::var_named(1, 8));
    let consts = BTreeMap::new();
    let signed = BTreeSet::new();
    assert!(eval_measure("n +", &args, &signed, &consts).is_err(), "a dangling `+`");
    assert!(eval_measure("nope", &args, &signed, &consts).is_err(), "an unknown name");
    assert!(eval_measure("", &args, &signed, &consts).is_err(), "an empty measure");
}
