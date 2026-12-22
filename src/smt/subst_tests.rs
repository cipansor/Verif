//! Substitution.

use crate::smt::arena::with_fresh;
use crate::smt::ops::{and, eq_const, truncate, word};
use crate::smt::query::{prove, substitute};
use crate::smt::term::{var, var_named};
use crate::smt::verdict::Verdict;

#[test]
fn a_binding_target_must_be_a_variable() {
    // `word(7, 8)` is a `Const` whose `a` field is the *value* 7, not an index. Binding
    // it used to substitute variable index 7, so an assignment written with a constant
    // target silently rewrote an unrelated variable and proved things about it.
    with_fresh(|| {
        let v = var_named(7, 8);
        let p = eq_const(v, 0);
        let r = std::panic::catch_unwind(|| substitute(p, &[(word(7, 8), word(0, 8))]));
        assert!(r.is_err(), "binding a constant must be refused, not misread as index 7");
    });
    // The same for an operation term, whose `a` is a term id.
    with_fresh(|| {
        let x = var(8);
        let t = truncate(x, 4);
        let p = eq_const(x, 0);
        let r = std::panic::catch_unwind(|| substitute(p, &[(t, word(0, 8))]));
        assert!(r.is_err(), "binding a non-variable term must be refused");
    });
    // And a genuine variable binding still works, so the check is not refusing everything.
    with_fresh(|| {
        let x = var(8);
        let p = eq_const(x, 0);
        // `x == 0` with `x := 9` is `9 == 0`, which is false: `Unsat`, not `Valid`.
        let q = substitute(p, &[(x, word(9, 8))]);
        assert_eq!(prove(q), Verdict::Unsat);
    });
}

#[test]
fn a_binding_whose_width_does_not_match_is_refused() {
    // An 8-bit variable bound to a 16-bit word. The blaster reads the rebuilt
    // expression at the *comparison's* width, so binding `x := 257u16` into
    // `x == 1` would read only the low byte (`1`) and prove `Valid` -- a
    // theorem about an assignment the source language rejects. The query must
    // be refused rather than answered.
    with_fresh(|| {
        let x = var(8);
        let p = eq_const(x, 1);
        let q = substitute(p, &[(x, word(257, 16))]);
        assert_eq!(
            prove(q),
            Verdict::Unknown,
            "an 8-bit target bound to a 16-bit word must be refused, not proved"
        );
    });
    // The control: the same binding at the right width is decided, so the
    // refusal is not refusing every binding. `x == 1` with `x := 1` is true.
    with_fresh(|| {
        let x = var(8);
        let p = eq_const(x, 1);
        let q = substitute(p, &[(x, word(1, 8))]);
        assert_eq!(prove(q), Verdict::Valid);
    });
    // And the wrong *value* at the right width is still refuted, which is the
    // answer the mismatched binding was wrongly giving.
    with_fresh(|| {
        let x = var(8);
        let p = eq_const(x, 1);
        let q = substitute(p, &[(x, word(2, 8))]);
        assert_eq!(prove(q), Verdict::Unsat);
    });
}

#[test]
fn two_bindings_for_one_target_are_refused() {
    // `x := 1, x := 2` has no single meaning. Keeping the last silently proves
    // `x == 2`; keeping the first proves `x == 1`; and which one you get is the order
    // of the list, not anything the specification says. The query must refuse.
    with_fresh(|| {
        let x = var(8);
        let p = eq_const(x, 2);
        let q = substitute(p, &[(x, word(1, 8)), (x, word(2, 8))]);
        assert_eq!(prove(q), Verdict::Unknown);
    });
    with_fresh(|| {
        let x = var(8);
        let p = eq_const(x, 1);
        let q = substitute(p, &[(x, word(2, 8)), (x, word(1, 8))]);
        assert_eq!(prove(q), Verdict::Unknown);
    });
    // Two *different* targets are still fine, so the check is not refusing everything.
    with_fresh(|| {
        let x = var(8);
        let y = var(8);
        let p = and(eq_const(x, 1), eq_const(y, 2));
        let q = substitute(p, &[(x, word(1, 8)), (y, word(2, 8))]);
        assert_eq!(prove(q), Verdict::Valid);
    });
}
