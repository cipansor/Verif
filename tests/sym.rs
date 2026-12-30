//! The operators on terms, against the ones Rust has on numbers.

use verif::prelude::*;
use verif::smt;

const NUMBERS: [u8; 9] = [0, 1, 2, 7, 15, 127, 128, 200, 255];

#[test]
fn an_operator_on_terms_is_the_one_on_numbers() {
    let (x, y, k) = (0, 1, 15);
    smt::with_fresh(|| {
        let (a, b) = (var(8), var(8));
        let n = b & 7u32;
        type Rust = fn(u8, u8) -> u8;
        let words: [(Var, Rust); 15] = [
            (a + b, |a, b| a.wrapping_add(b)),
            (a - b, |a, b| a.wrapping_sub(b)),
            (a * b, |a, b| a.wrapping_mul(b)),
            (a & b, |a, b| a & b),
            (a | b, |a, b| a | b),
            (a ^ b, |a, b| a ^ b),
            (a + 15u32, |a, _| a.wrapping_add(15)),
            (a - 15u64, |a, _| a.wrapping_sub(15)),
            (a * 15u32, |a, _| a.wrapping_mul(15)),
            (a & 15u64, |a, _| a & 15),
            (a | 15u32, |a, _| a | 15),
            (a ^ 15u64, |a, _| a ^ 15),
            (a << 3u32, |a, _| a << 3),
            (a >> 3u32, |a, _| a >> 3),
            (n, |_, b| b % 8),
        ];
        type Test = fn(u8, u8) -> bool;
        let conditions: [(Pred, Test); 17] = [
            (a.eq(b), |a, b| a == b),
            (a.ne(b), |a, b| a != b),
            (a.lt(b), |a, b| a < b),
            (a.le(b), |a, b| a <= b),
            (a.gt(b), |a, b| a > b),
            (a.ge(b), |a, b| a >= b),
            (a.eq_val(k), |a, _| a == 15),
            (a.lt_val(k), |a, _| a < 15),
            (a.le_val(k), |a, _| a <= 15),
            (a.gt_val(k), |a, _| a > 15),
            (a.ge_val(k), |a, _| a >= 15),
            (!a.lt(b), |a, b| a >= b),
            (a.lt(b) & a.gt_val(k), |a, b| a < b && a > 15),
            (a.lt(b) | a.gt_val(k), |a, b| a < b || a > 15),
            (a.lt(b) ^ a.gt_val(k), |a, b| (a < b) != (a > 15)),
            (a.lt(b).implies(a.gt_val(k)), |a, b| a >= b || a > 15),
            (a.lt(b).iff(a.gt_val(k)), |a, b| (a < b) == (a > 15)),
        ];
        for m in NUMBERS {
            for n in NUMBERS {
                let input = |v| Some(u128::from(if v == a.index() { m } else { n }));
                for (i, (term, rust)) in words.iter().enumerate() {
                    let want = u128::from(rust(m, n));
                    assert_eq!(smt::evaluate(*term, input), Some(want), "word {i} of {m} and {n}");
                }
                for (i, (p, rust)) in conditions.iter().enumerate() {
                    let got = smt::evaluate_pred(*p, input);
                    assert_eq!(got, Some(rust(m, n)), "condition {i} of {m} and {n}");
                }
            }
        }
        assert_eq!((a.index(), b.index()), (x, y));
        assert_eq!((a.width(), (a + b).width()), (8, 8));
        assert!(a.eq(a).prove().is_proved());
        assert!(matches!(a.eq(b).find_model(), Verdict::Counterexample(_)));
    });
}

/// What is true whatever the premise is needs no look at the premise, but the premise has
/// to be one.
#[test]
fn a_closed_goal_does_not_bypass_a_stale_premise() {
    let gone = smt::with_fresh(|| var(8).lt_val(3));
    smt::with_fresh(|| {
        assert_eq!(prove_implies(gone, smt::truth(true)), Verdict::Unknown);
        assert!(prove_implies(var(8).lt_val(3), smt::truth(true)).is_proved());
    });
}
