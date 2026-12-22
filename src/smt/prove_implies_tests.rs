//! Implication and stale premises.

use crate::smt::arena::with_fresh;
use crate::smt::ops::{add, and, ashr, band, eq, eq_const, mul, truth, word};
use crate::smt::query::prove_implies;
use crate::smt::term::var_named;
use crate::smt::verdict::Verdict;

/// A closed goal that is true is proved without building the implication.
///
/// The assumption carries a 64-bit multiply, which is the shape that made the
/// engine refuse the whole query for the size of its diagram even though the goal
/// -- `12 / 4 == 3`, as the interpreter's divider spells it -- is a fact about
/// literals. The goal alone is what the short-circuit evaluates.
#[test]
fn a_closed_true_goal_is_proved_even_when_the_assumption_is_a_wall() {
    with_fresh(|| {
        let a = var_named(1, 64);
        let b = var_named(2, 64);
        let c = var_named(3, 64);
        let pre = and(and(eq_const(a, 5), eq(b, add(a, word(1, 64)))), eq(c, mul(b, word(2, 64))));
        let twelve = word(12, 64);
        let quotient = ashr(add(twelve, band(ashr(twelve, 63), word(3, 64))), 2);
        assert_eq!(prove_implies(pre, eq(quotient, word(3, 64))), Verdict::Valid);
    });
}

/// The short-circuit must not decide a goal that is closed but *false*, and it
/// must not decide one that is still open.
///
/// This is the negative direction of the test above, and it is the one that keeps
/// the arm from being a "prove anything" rule: a closed false goal evaluates to
/// `Some(0)` and a goal with a free variable evaluates to `None`, so both fall
/// through to the engine rather than being reported `Valid`. The engine's own
/// verdict for each is not what this test pins down -- only that neither is a
/// proof.
#[test]
fn a_closed_false_goal_and_an_open_goal_still_go_to_the_engine() {
    with_fresh(|| {
        let v = prove_implies(truth(true), eq(word(12, 8), word(13, 8)));
        assert_ne!(v, Verdict::Valid, "a closed false goal is not a theorem");
    });
    with_fresh(|| {
        let x = var_named(1, 8);
        let v = prove_implies(truth(true), eq(x, word(3, 8)));
        assert_ne!(v, Verdict::Valid, "an open goal is not decided by evaluation alone");
        assert!(matches!(v, Verdict::Counterexample(_)), "and the engine must find its witness");
    });
}
