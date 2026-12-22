//! A literal is a claim about a width.

use crate::smt::arena::with_fresh;
use crate::smt::ops::{all_ones, bor, eq, eq_const, word};
use crate::smt::query::prove;
use crate::smt::term::var;
use crate::smt::verdict::Verdict;

#[test]
fn word_flags_a_constant_that_does_not_fit() {
    // In range: no clash, and the value is exact.
    with_fresh(|| {
        assert_eq!(prove(eq_const(word(255, 8), 255)), Verdict::Valid);
        assert_eq!(prove(eq_const(word(0, 8), 0)), Verdict::Valid);
    });
    // Out of range: refuse, do not wrap to `word(v & mask, w)`.
    for (v, w) in [(256u64, 8u8), (300, 8), (u64::MAX, 8), (65536, 16)] {
        with_fresh(|| {
            let c = word(v, w);
            assert_eq!(
                prove(eq_const(c, v & ((1u64 << w) - 1))),
                Verdict::Unknown,
                "word({}, {}) must not silently wrap",
                v,
                w
            );
        });
    }
}

#[test]
fn all_ones_is_the_explicit_mask() {
    for w in [1u8, 4, 8, 16, 32, 64] {
        with_fresh(|| {
            let ones = all_ones(w);
            // Every bit set: OR-ing in anything changes nothing.
            let x = var(w);
            assert_eq!(prove(eq(bor(x, ones), ones)), Verdict::Valid);
        });
    }
    // And it does not trip the out-of-range check.
    with_fresh(|| {
        assert_eq!(prove(eq_const(all_ones(8), 255)), Verdict::Valid);
    });
}
