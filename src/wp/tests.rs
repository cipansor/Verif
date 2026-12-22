//! Unit tests; the behavioural harnesses are `tests/{wp,call,loopdiff}.rs`.

use crate::smt;
use crate::smt::var;
use crate::wp::obligation::Rule;
use crate::wp::report::{verify, verify_contract};
use crate::wp::stmt::Stmt;

#[test]
fn assignment_substitutes_into_the_postcondition() {
    smt::with_fresh(|| {
        let x = var(8);
        let y = var(8);
        // Pre: x < 10. Body: y := x + 1. Post: y <= 10.
        let body = Stmt::Assign { var: y, expr: x + 1u32 };
        let v = verify_contract(&body, x.lt_val(10), y.le_val(10));
        assert!(v.is_proved(), "got {}", v);
    });
}

#[test]
fn a_weak_postcondition_is_refuted() {
    smt::with_fresh(|| {
        let x = var(8);
        let y = var(8);
        let body = Stmt::Assign { var: y, expr: x + 1u32 };
        let v = verify_contract(&body, x.lt_val(10), y.le_val(5));
        assert!(!v.is_proved(), "should have been refuted");
    });
}

#[test]
fn substitution_swaps_simultaneously() {
    smt::with_fresh(|| {
        let x = var(8);
        let y = var(8);
        // `x, y := y, x` must exchange the two variables.
        let q = smt::eq(x, y);
        let swapped = smt::substitute(q, &[(x, y), (y, x)]);
        assert!(smt::prove(smt::iff(swapped, q)).is_proved());
        // And a genuine (non-symmetric) predicate must be affected.
        let r = smt::ult(x, y);
        let swapped_r = smt::substitute(r, &[(x, y), (y, x)]);
        assert!(smt::prove(smt::iff(swapped_r, smt::ult(y, x))).is_proved());
    });
}

#[test]
fn both_branches_are_considered() {
    smt::with_fresh(|| {
        let x = var(8);
        let y = var(8);
        // if x < 100 { y := x } else { y := 100 }  ;  post: y <= 100
        let then_ = Stmt::Assign { var: y, expr: x };
        let else_ = Stmt::Assign { var: y, expr: smt::word(100, 8) };
        let body = Stmt::If { cond: x.lt_val(100), then_: &then_, else_: &else_ };
        let v = verify_contract(&body, smt::truth(true), y.le_val(100));
        assert!(v.is_proved(), "got {}", v);
    });
}

#[test]
fn loop_invariant_is_checked_rule_by_rule() {
    smt::with_fresh(|| {
        let i = var(8);
        // while i < 10 { i := i + 1 }  invariant: i <= 10
        let step = Stmt::Assign { var: i, expr: i + 1u32 };
        let body = Stmt::While {
            cond: i.lt_val(10),
            invariant: i.le_val(10),
            variant: Some(smt::sub(smt::word(10, 8), i)),
            body: &step,
        };
        // The invariant must hold on entry, so the precondition has to
        // establish it: `pre = true` would fail for a free u8.
        let r = verify(&body, i.le_val(10), i.le_val(10));
        // A loop contributes three side obligations when a variant is
        // given: preservation, exit, and the variant decrease. Its entry
        // condition is the contract's own `pre => I`, so it is discharged as
        // part of `contract`, not as a separate rule.
        assert_eq!(r.count, 3, "expected preserve, exit and variant");
        assert!(r.obligations.iter().flatten().any(|ob| ob.rule == Rule::LoopVariant));
        assert!(r.is_verified(), "loop should verify");
    });
}

#[test]
fn a_bad_invariant_is_reported_with_its_rule() {
    smt::with_fresh(|| {
        let i = var(8);
        // Same loop, but the invariant claims i <= 5, which is not
        // preserved: from i == 5 and the guard, i + 1 is 6, breaking it.
        let step = Stmt::Assign { var: i, expr: i + 1u32 };
        let body =
            Stmt::While { cond: i.lt_val(10), invariant: i.le_val(5), variant: None, body: &step };
        let r = verify(&body, smt::truth(true), i.le_val(10));
        let (ob, _v) = r.first_failure().expect("invariant is false");
        assert_eq!(ob.rule, Rule::LoopPreserve);
    });
}

#[test]
fn sequential_composition_composes() {
    smt::with_fresh(|| {
        let x = var(8);
        let y = var(8);
        let z = var(8);
        // x := x + 1; y := x + 1; z := y + 1. Starting from x == 7 the
        // final z is 10. Note the postcondition mentions only `z`: `x` has
        // been reassigned, so a postcondition about `x` would be about the
        // *new* x, which is the classic mistake this rule prevents.
        let s1 = Stmt::Assign { var: x, expr: x + 1u32 };
        let s2 = Stmt::Assign { var: y, expr: x + 1u32 };
        let s3 = Stmt::Assign { var: z, expr: y + 1u32 };
        let body = Stmt::Seq { first: &s1, second: &Stmt::Seq { first: &s2, second: &s3 } };
        let v = verify_contract(&body, x.eq_val(7), z.eq_val(10));
        assert!(v.is_proved(), "got {}", v);
    });
}

#[test]
fn assert_generates_an_obligation() {
    smt::with_fresh(|| {
        let x = var(8);
        // assert x < 200 with no precondition must fail.
        let body = Stmt::Assert(x.lt_val(200));
        let v = verify_contract(&body, smt::truth(true), smt::truth(true));
        assert!(!v.is_proved(), "the assertion should not hold for all x");
    });
}
