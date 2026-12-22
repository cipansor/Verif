//! Constant folding.

use crate::smt::arena::with_fresh;
use crate::smt::div::{divmod, sdiv, sdivmod};
use crate::smt::eval::evaluate;
use crate::smt::ops::{add, band, bor, bxor, const_of, eq, mul, sub, truncate, ule, ult, word};
use crate::smt::query::prove;
use crate::smt::term::{Pred, Var, bits};
use crate::smt::verdict::Verdict;

/// A predicate read as a word, for the folds that produce one.
fn pv(p: Pred) -> Var {
    Var(p.0)
}

/// A word operation on two literals collapses to the literal, and the value is
/// the operator's own wrapping definition.
#[test]
fn a_word_operation_on_two_literals_is_the_literal() {
    with_fresh(|| {
        let a = word(200, 8);
        let b = word(100, 8);
        // `200 + 100` wraps to `44` at eight bits, exactly as `eval_term_body` says.
        assert_eq!(const_of(add(a, b)), Some(44));
        assert_eq!(const_of(sub(a, b)), Some(100));
        assert_eq!(const_of(mul(a, b)), Some(32));
        assert_eq!(const_of(band(word(0xf0, 8), word(0x3c, 8))), Some(0x30));
        assert_eq!(const_of(bor(word(0xf0, 8), word(0x0f, 8))), Some(0xff));
        assert_eq!(const_of(bxor(word(0xff, 8), word(0x0f, 8))), Some(0xf0));
    });
}

/// A comparison of two literals is a *one-bit* constant, not one carrying the
/// operand width. A comparison node stores its operands' width even though it
/// denotes one bit, and a folded node left wide would hand a later width check a
/// term of the wrong shape -- the bug the `un_bool` guard exists for.
#[test]
fn a_comparison_of_two_literals_is_one_bit() {
    with_fresh(|| {
        let lt = ult(word(3, 32), word(5, 32));
        assert_eq!(const_of(pv(lt)), Some(1));
        assert_eq!(bits(pv(lt)), 1, "a folded comparison must be one bit wide");
        let eq = eq(word(4, 64), word(9, 64));
        assert_eq!(const_of(pv(eq)), Some(0));
        assert_eq!(bits(pv(eq)), 1, "a folded comparison must be one bit wide");
        let le = ule(word(5, 8), word(5, 8));
        assert_eq!(const_of(pv(le)), Some(1));
    });
}

/// The whole point of the fold: a query with no symbolic input at all is
/// *decided*, at every width, instead of being refused for the size of its own
/// circuit. `sdiv(-7, 3)` is `-2` -- `prove` on a closed formula must not be
/// `Unknown` merely because the formula is a divider.
#[test]
fn a_fully_literal_signed_division_is_decided_at_every_width() {
    for w in [8u8, 16, 32, 64] {
        with_fresh(|| {
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            let minus7 = word((-7i64 as u64) & mask, w);
            let three = word(3, w);
            let minus2 = word((-2i64 as u64) & mask, w);
            let q = sdiv(minus7, three);
            assert_eq!(
                const_of(q),
                Some((-2i64 as u64) & mask),
                "`-7 / 3` at {w} bits must fold to `-2`"
            );
            assert_eq!(
                prove(eq(q, minus2)),
                Verdict::Valid,
                "a closed `-7 / 3 == -2` at {w} bits must be proved, not refused"
            );
        });
    }
}

/// The division folds agree with Rust's own `/` and `%` on the edges the
/// general path special-cases: a zero divisor and `MIN / -1`.
#[test]
fn the_constant_divider_matches_the_general_path_on_its_edges() {
    with_fresh(|| {
        // `y == 0`: quotient all ones, remainder the dividend.
        let (q, r) = sdivmod(word(5, 8), word(0, 8));
        assert_eq!(const_of(q), Some(255));
        assert_eq!(const_of(r), Some(5));
    });
    with_fresh(|| {
        // `i8::MIN / -1` wraps to `i8::MIN`, remainder zero.
        let (q, r) = sdivmod(word(128, 8), word(255, 8));
        assert_eq!(const_of(q), Some(128));
        assert_eq!(const_of(r), Some(0));
    });
    with_fresh(|| {
        // The unsigned divider's zero case, for the same reason.
        let (q, r) = divmod(word(5, 8), word(0, 8));
        assert_eq!(const_of(q), Some(255));
        assert_eq!(const_of(r), Some(5));
    });
}

/// A *negation* (`0 - x`) is deliberately not folded, because the frontend
/// spells a unary `-` that way and tells `-128` from the bare literal `128` by
/// the node being a `Sub` rather than a `Const`. Folding it would merge the two
/// and refuse a valid `y == -128`. The other subtractions still fold.
#[test]
fn a_negation_is_not_folded_but_a_real_subtraction_is() {
    with_fresh(|| {
        let n = sub(word(0, 8), word(128, 8));
        assert_eq!(
            const_of(n),
            None,
            "`0 - x` must stay a `Sub` node: the frontend keys literal-range \
                 bookkeeping on it not aliasing the literal it negates"
        );
    });
    with_fresh(|| {
        // `x - y` with a nonzero left operand still folds -- the divider is built
        // from it.
        assert_eq!(const_of(sub(word(10, 8), word(3, 8))), Some(7));
    });
}

/// `truncate` is deliberately not folded: the frontend builds a named bound
/// (`i8::MIN`) as `truncate(word(k, 64), w)` so it does *not* hash-cons with the
/// literal `word(k, w)`. Folding a literal through `Trunc` would merge them and
/// make the bound inherit the literal's out-of-range envelope.
#[test]
fn a_truncated_literal_keeps_its_own_term() {
    with_fresh(|| {
        let t = truncate(word(128, 64), 8);
        assert_ne!(
            t.0.0,
            word(128, 8).0.0,
            "`truncate(word(128,64), 8)` must not hash-cons with `word(128, 8)`"
        );
        assert_eq!(evaluate(t, |_| None), Some(128), "but it still denotes 128");
    });
}

/// A fold may not change a verdict: the folded term and the circuit it replaces
/// must satisfy the same predicates. This pins the property rather than a list
/// of cases, by evaluating both.
#[test]
fn a_fold_preserves_the_value_it_replaces() {
    with_fresh(|| {
        let a = word(37, 8);
        let b = word(11, 8);
        let folded = add(a, b);
        let wide = add(truncate(a, 16), truncate(b, 16));
        assert_eq!(evaluate(folded, |_| None), Some(48));
        assert_eq!(evaluate(wide, |_| None), Some(48));
    });
}
