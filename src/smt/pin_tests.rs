//! Pin extraction.

use crate::smt::arena::with_fresh;
use crate::smt::div::udiv;
use crate::smt::eval::var_width;
use crate::smt::limits::MAX_PINS;
use crate::smt::ops::{add, and, eq, eq_const, mul, or, sub, ult, word};
use crate::smt::pins::pinned_vars;
use crate::smt::query::{prove, substitute};
use crate::smt::term::{Pred, var_named};
use crate::smt::verdict::Verdict;

pub(super) fn pins(p: Pred) -> Vec<(u32, u64)> {
    let mut buf = [(0u32, 0u64); MAX_PINS];
    let n = pinned_vars(p, &mut buf);
    buf[..n].to_vec()
}

/// `v == k` pins `v` to `k`, whichever side the constant is written on.
///
/// The value is the *bit pattern*, not the signed number: `-7` at eight bits is
/// `249`. That is deliberate -- the caller masks it to the argument's width and
/// builds a literal from it, and `word(249, 8)` *is* `-7` at eight bits. A
/// signed value here would have to be re-signed at the caller's width, which is
/// exactly the width information this function does not have.
#[test]
fn an_equality_to_a_constant_pins_the_variable() {
    with_fresh(|| {
        let a = var_named(1, 8);
        assert_eq!(pins(eq_const(a, 200)), vec![(1, 200)]);
    });
    // The constant on the left is the same pin.
    with_fresh(|| {
        let a = var_named(1, 8);
        assert_eq!(pins(eq(word(200, 8), a)), vec![(1, 200)]);
    });
    // A negated literal, as the spec parser spells it: `0 - 7` at eight bits.
    with_fresh(|| {
        let a = var_named(1, 8);
        let neg7 = sub(word(0, 8), word(7, 8));
        assert_eq!(pins(eq(a, neg7)), vec![(1, 249)], "`-7` at eight bits is the bit pattern 249");
    });
}

/// A relation between two variables is *not* a pin, and a non-equality is not
/// either.
///
/// `v == w` fixes neither one on its own: seeding either with a literal would
/// discard the relation and could decide a query that the precondition does not
/// actually leave decided. The honest answer is no pin, which is what this
/// asserts -- the negative direction, without which a function that pinned every
/// `Eq` it saw would pass the test above.
#[test]
fn a_relation_between_two_variables_is_not_a_pin() {
    with_fresh(|| {
        let a = var_named(1, 8);
        let b = var_named(2, 8);
        assert!(pins(eq(a, b)).is_empty(), "`a == b` must not pin either side");
    });
    // `a < 200` constrains `a` without fixing it.
    with_fresh(|| {
        let a = var_named(1, 8);
        assert!(pins(ult(a, word(200, 8))).is_empty(), "`a < 200` must not pin `a`");
    });
}

/// The conjuncts are found under any nesting of `&&`, and a conjunct that is
/// itself a disjunction is *not* decomposed: `a == 1 || a == 2` leaves two
/// values, so it pins nothing.
#[test]
fn a_pin_is_found_through_conjunction_but_not_disjunction() {
    with_fresh(|| {
        let a = var_named(1, 8);
        let b = var_named(2, 8);
        let p = and(eq_const(a, 1), and(eq_const(b, 2), ult(a, word(9, 8))));
        let mut got = pins(p);
        got.sort_unstable();
        assert_eq!(got, vec![(1, 1), (2, 2)], "both pins must be found under a nested `&&`");
    });
    with_fresh(|| {
        let a = var_named(1, 8);
        let p = or(eq_const(a, 1), eq_const(a, 2));
        assert!(pins(p).is_empty(), "a disjunction of two values is not a pin");
    });
}

/// A variable's declared width is readable by index, and an index never declared
/// reports zero -- which is what lets a caller skip a pin it cannot rebuild.
#[test]
fn var_width_reports_the_declared_width_or_zero() {
    with_fresh(|| {
        let _ = var_named(1, 8);
        let _ = var_named(3, 64);
        assert_eq!(var_width(1), 8);
        assert_eq!(var_width(3), 64);
        assert_eq!(var_width(2), 0, "an undeclared index has no width");
    });
}

/// The pin is *sound*: the query under the precondition is unchanged by
/// specialising the variable. `a == 5 && a / 2 == 2` holds for exactly one `a`,
/// and pinning `a := 5` must keep it `Valid` rather than change the answer.
#[test]
fn pinning_a_variable_preserves_the_query_under_its_precondition() {
    with_fresh(|| {
        let a = var_named(1, 8);
        let pre = eq_const(a, 5);
        let goal = eq(udiv(a, word(2, 8)), word(2, 8));
        // Under `pre`, the goal holds. Substitute the pin and the closed formula
        // is still `Valid` -- which is the property the executor relies on.
        let pinned = substitute(goal, &[(a, word(5, 8))]);
        assert_eq!(prove(pinned), Verdict::Valid);
        // The *false* direction stays false, so the pin does not make anything true.
        let bad = eq(udiv(a, word(2, 8)), word(3, 8));
        let pinned_bad = substitute(bad, &[(a, word(5, 8))]);
        assert_eq!(prove(pinned_bad), Verdict::Unsat);
        let _ = pre;
    });
}

/// A pin whose right-hand side names an already-pinned variable is pinned too, in
/// a later round.
///
/// `a == 5 && b == a + 1` leaves `b` fixed at `6` by transitivity, so the second
/// round must find it. One pass would miss it, because `a + 1` does not evaluate
/// without `a`'s value -- and the whole point of the fixpoint is that the *first*
/// round's result is what makes the second round's right-hand side closed.
#[test]
fn a_pin_whose_rhs_names_a_pinned_variable_is_found_in_a_later_round() {
    with_fresh(|| {
        let a = var_named(1, 8);
        let b = var_named(2, 8);
        let p = and(eq_const(a, 5), eq(b, add(a, word(1, 8))));
        let mut got = pins(p);
        got.sort_unstable();
        assert_eq!(got, vec![(1, 5), (2, 6)], "`b == a + 1` must pin `b := 6`");
    });
    // The same through a multiply, and through a three-link chain, so the walk is
    // not accidentally limited to one extra round.
    with_fresh(|| {
        let a = var_named(1, 8);
        let b = var_named(2, 8);
        let p = and(eq_const(a, 6), eq(b, mul(a, word(2, 8))));
        let mut got = pins(p);
        got.sort_unstable();
        assert_eq!(got, vec![(1, 6), (2, 12)]);
    });
    with_fresh(|| {
        let a = var_named(1, 8);
        let b = var_named(2, 8);
        let c = var_named(3, 8);
        let p = and(eq_const(a, 5), and(eq(b, add(a, word(1, 8))), eq(c, mul(b, word(2, 8)))));
        let mut got = pins(p);
        got.sort_unstable();
        assert_eq!(got, vec![(1, 5), (2, 6), (3, 12)], "a three-link chain must resolve");
    });
}

/// A chain whose root is missing pins nothing, and that is the honest answer.
///
/// `b == a + 1 && c == b * 2` fixes neither `b` nor `c`: `a` is free, so every `b`
/// is possible. The fixpoint must not invent a value for `a` to make the chain
/// resolve -- the negative direction of the test above.
#[test]
fn a_chain_with_no_pinned_root_stays_unpinned() {
    with_fresh(|| {
        let a = var_named(1, 8);
        let b = var_named(2, 8);
        let c = var_named(3, 8);
        let p = and(eq(b, add(a, word(1, 8))), eq(c, mul(b, word(2, 8))));
        assert!(pins(p).is_empty(), "a free root must not be pinned to anything");
    });
}
