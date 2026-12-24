//! Quantifiers over a range that can be counted, written out as what they stand for.
//!
//! ```text
//! forall k in 0..n { p(k) }   is   p(0) && p(1) && ... && p(n-1)
//! exists k in 0..n { p(k) }   is   p(0) || p(1) || ... || p(n-1)
//! ```
//!
//! The formula grows with the range, so a range of thousands is not practical. The ends
//! are numbers; for "every cell below `k`", where `k` is not known, see [`forall_guarded`].

use crate::smt::{self, Pred, Var};

/// `p` holds for every index in `lo..hi`. True of an empty range.
///
/// ```
/// use verif::{quant, smt};
///
/// smt::with_fresh(|| {
///     let cells = [smt::var(8), smt::var(8)];
///     let small = quant::forall_range(0, 2, |k| smt::ult_const(cells[k], 10));
///     let sum = smt::add(cells[0], cells[1]);
///     assert!(smt::prove_implies(small, smt::ult_const(sum, 20)).is_proved());
/// });
/// ```
pub fn forall_range(lo: usize, hi: usize, p: impl Fn(usize) -> Pred) -> Pred {
    (lo..hi).fold(smt::truth(true), |all, k| smt::and(all, p(k)))
}

/// `p` holds for some index in `lo..hi`. False of an empty range.
pub fn exists_range(lo: usize, hi: usize, p: impl Fn(usize) -> Pred) -> Pred {
    (lo..hi).fold(smt::truth(false), |any, k| smt::or(any, p(k)))
}

/// `k < bound`. An index too large for the width of `bound` is not below it.
fn inside(k: usize, bound: Var) -> Pred {
    let (k, w) = (k as u128, smt::bits(bound));
    match w >= 64 || k >> w == 0 {
        true => smt::ult(smt::word(k, w), bound),
        false => smt::truth(false),
    }
}

/// `p` holds for every index in `lo..hi`, where `p` is also told whether the index is
/// below `bound`:
///
/// ```
/// use verif::{quant, smt};
///
/// smt::with_fresh(|| {
///     let cells = [smt::var(8), smt::var(8)];
///     let k = smt::var(8);
///     let zeroed = quant::forall_guarded(0, 2, k, |i, below| {
///         smt::implies(below, smt::eq_const(cells[i], 0))
///     });
///     let done = smt::and(zeroed, smt::eq_const(k, 2));
///     assert!(smt::prove_implies(done, smt::eq(cells[0], cells[1])).is_proved());
/// });
/// ```
pub fn forall_guarded(lo: usize, hi: usize, bound: Var, p: impl Fn(usize, Pred) -> Pred) -> Pred {
    forall_range(lo, hi, |k| p(k, inside(k, bound)))
}

/// `p` holds for some index in `lo..hi`, where `p` is also told whether the index is
/// below `bound`.
pub fn exists_guarded(lo: usize, hi: usize, bound: Var, p: impl Fn(usize, Pred) -> Pred) -> Pred {
    exists_range(lo, hi, |k| p(k, inside(k, bound)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_quantifier_is_what_it_stands_for() {
        smt::with_fresh(|| {
            let v = [smt::var(8), smt::var(8), smt::var(8)];
            let p = |k: usize| smt::ult_const(v[k], 5 + k as u128);
            let all = smt::and(smt::and(p(0), p(1)), p(2));
            let any = smt::or(smt::or(p(0), p(1)), p(2));
            assert!(smt::prove_equiv(forall_range(0, 3, p), all).is_proved());
            assert!(smt::prove_equiv(exists_range(0, 3, p), any).is_proved());
            assert!(!smt::prove_equiv(forall_range(0, 2, p), all).is_proved());
            assert!(!smt::prove_equiv(exists_range(1, 3, p), any).is_proved());
            assert_eq!(forall_range(2, 2, p), smt::truth(true));
            assert_eq!(exists_range(3, 2, p), smt::truth(false));
        });
    }

    /// For every bound, the indices said to be below it are.
    #[test]
    fn an_index_is_below_the_bound_or_it_is_not() {
        smt::with_fresh(|| {
            for w in [1, 2, 3, 64, 128] {
                let bound = smt::var(w);
                for k in 0..10 {
                    for n in 0..8 {
                        let n = if w < 3 { n & ((1 << w) - 1) } else { n };
                        let got = smt::evaluate_pred(inside(k, bound), |_| Some(n));
                        assert_eq!(got, Some((k as u128) < n), "{k} < {n} at {w} bits");
                    }
                }
            }
        });
    }
}
