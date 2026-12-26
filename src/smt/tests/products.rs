//! Products that a question is about, in one of a loop: what the numbers so far come to.

use crate::smt::until::{Effort, is_soon_possible};
use crate::smt::*;

/// Whether something is found to be true soon, and the same one more is not.
fn is_soon_known(facts: Pred, a: Var, b: Var) {
    let ask = |b| is_soon_possible(and(facts, not(eq(a, b))), Effort::Little, None);
    assert_eq!(ask(b), Some(false));
    assert_eq!(ask(add(b, word(1, bits(b)))), Some(true));
}

/// `1 + 2 + … + k` and `1 + 4 + … + k * k`.
fn sums(k: Var) -> [Var; 2] {
    let w = bits(k);
    let c = |n| word(n, w);
    let next = add(k, c(1));
    let both = mul(k, next);
    [udiv(both, c(2)), udiv(mul(both, add(mul(c(2), k), c(1))), c(6))]
}

/// One more of them is the sum up to the next.
#[test]
fn sums_of_powers_go_on() {
    for w in [32, 64] {
        with_fresh(|| {
            let (k, n) = (var(w), var(w));
            let next = add(k, word(1, w));
            let powers = [next, mul(next, next)];
            for ((so_far, then), power) in sums(k).into_iter().zip(sums(next)).zip(powers) {
                let s = var(w);
                let facts = and(ule(n, word(100, w)), and(ult(k, n), eq(s, so_far)));
                is_soon_known(facts, add(s, power), then);
            }
        });
    }
}

/// Behind a loop `while k <= n`, where `k <= n + 1` is known in more bits, `k` is `n + 1`.
#[test]
fn a_product_of_what_two_bounds_leave() {
    with_fresh(|| {
        let (k, n) = (var(64), var(64));
        let wide = |x| truncate(x, 128);
        let bounds = and(ult(n, k), ule(wide(k), add(wide(n), word(1, 128))));
        let facts = and(ule(n, word(1000, 64)), bounds);
        for (then, so_far) in sums(sub(k, word(1, 64))).into_iter().zip(sums(n)) {
            is_soon_known(facts, then, so_far);
        }
    });
}

/// What is left of `i..=n` behind the next number of it depends on whether there is one, and how
/// many there were is the same product either way.
#[test]
fn a_product_of_what_is_chosen() {
    with_fresh(|| {
        let (n, s, i, over) = (var(32), var(32), var(32), eq_const(var(1), 1));
        let one = word(1, 32);
        let left = |over: Pred, i: Var| {
            let wide = |x| truncate(x, 128);
            let some = add(sub(wide(n), wide(i)), word(1, 128));
            truncate(ite(and(not(over), ule(i, n)), some, word(0, 128)), 32)
        };
        let sum = |k: Var| sums(k)[0];
        let before = sub(n, left(over, i));
        let facts = and(and(ule(n, word(40_000, 32)), not(over)), and(ule(i, n), ule(one, i)));
        let facts = and(facts, eq(s, sum(before)));
        let next = ite(ult(i, n), add(i, one), i);
        let after = sub(n, left(eq(i, n), next));
        is_soon_known(facts, add(s, i), sum(after));
    });
}
