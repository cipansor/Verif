//! Building formulas.
//!
//! Every operation gives a term, also one that makes no sense: operands of different
//! widths, a number that does not fit. A query about such a term is
//! [`Unknown`](crate::smt::Verdict::Unknown). Nothing is ever cut or widened to fit.

use crate::smt::arena::mask;
use crate::smt::engine::{make, with_engine};
use crate::smt::limits::MAX_VARS;
use crate::smt::semantics::signed;
use crate::smt::term::{FIRST, Op, Pred, Var};

/// A new variable of `width` bits.
///
/// # Panics
///
/// When `width` is not 1 to 128.
pub fn var(width: u8) -> Var {
    assert!((1..=128).contains(&width), "width must be 1..=128");
    with_engine(|e| {
        let id = e.terms.variable(e.terms.n_vars, width);
        Var(e.terms.close(id))
    })
}

/// The variable with an index, so that a counterexample can be read. Asking for it again
/// gives the same one, and asking for it at another width has no meaning.
///
/// # Panics
///
/// When `width` is not 1 to 128 or the index is not below [`MAX_VARS`].
pub fn var_named(idx: u32, width: u8) -> Var {
    assert!((1..=128).contains(&width), "width must be 1..=128");
    assert!((idx as usize) < MAX_VARS, "index out of range");
    with_engine(|e| {
        let id = e.terms.variable(idx as usize, width);
        Var(e.terms.close(id))
    })
}

/// How many bits a number has.
pub fn bits(v: Var) -> u8 {
    with_engine(|e| e.terms.node_of(v.0).width)
}

/// The index of a variable, which is how a counterexample names it. Of any other term
/// this is meaningless.
pub fn index(v: Var) -> u32 {
    with_engine(|e| e.terms.node_of(v.0).a)
}

/// Whether this is a term, and not what is given instead where there is none.
pub(crate) fn has_meaning(v: Var) -> bool {
    with_engine(|e| e.terms.open(v.0) >= FIRST)
}

/// Whether a term is a variable.
pub fn is_var(v: Var) -> bool {
    with_engine(|e| e.terms.node_of(v.0).op == Op::Var)
}

/// The number of a constant.
pub(crate) fn const_of(v: Var) -> Option<u128> {
    with_engine(|e| {
        let id = e.terms.open(v.0);
        if id < FIRST { None } else { e.terms.value(id) }
    })
}

/// A number that this one is never more than, whatever the input is.
#[cfg(feature = "std")]
pub(crate) fn most(v: Var) -> u128 {
    with_engine(|e| {
        let id = e.terms.open(v.0);
        if id < FIRST { u128::MAX } else { e.terms.room(id).1 }
    })
}

/// Whether a truth value is a constant, and which.
#[cfg(feature = "std")]
pub(crate) fn truth_of(p: Pred) -> Option<bool> {
    const_of(Var(p.0)).map(|v| v == 1)
}

/// The constant `v`. One that needs more than `width` bits has no meaning.
pub fn word(v: u128, width: u8) -> Var {
    Var(make([], |t, []| t.number(v, width)))
}

/// The largest number of a width.
pub fn all_ones(width: u8) -> Var {
    word(mask(width), width)
}

/// True, or false.
pub fn truth(b: bool) -> Pred {
    Pred(make([], |t, []| t.truth(b)))
}

fn both(op: Op, a: Pred, b: Pred) -> Pred {
    Pred(make([a.0, b.0], |t, [a, b]| t.binary(op, a, b)))
}

fn words(op: Op, x: Var, y: Var) -> Var {
    Var(make([x.0, y.0], |t, [x, y]| t.binary(op, x, y)))
}

fn compare(op: Op, x: Var, y: Var) -> Pred {
    Pred(words(op, x, y).0)
}

/// `a && b`
pub fn and(a: Pred, b: Pred) -> Pred {
    both(Op::And, a, b)
}

/// `a || b`
pub fn or(a: Pred, b: Pred) -> Pred {
    both(Op::Or, a, b)
}

/// `a || b`, with what both have to have on the outside. That says what is known whichever of
/// two paths was taken, and what is not.
#[cfg(feature = "std")]
pub(crate) fn either(a: Pred, b: Pred) -> Pred {
    Pred(make([a.0, b.0], |t, [a, b]| t.either(a, b)))
}

/// `a != b`, of truth values.
pub fn xor(a: Pred, b: Pred) -> Pred {
    both(Op::Xor, a, b)
}

/// `!a`
pub fn not(a: Pred) -> Pred {
    Pred(make([a.0], |t, [a]| t.not(a)))
}

/// `!a || b`
pub fn implies(a: Pred, b: Pred) -> Pred {
    or(not(a), b)
}

/// `a == b`, of truth values.
pub fn iff(a: Pred, b: Pred) -> Pred {
    not(xor(a, b))
}

/// Whether all of them are true. True of none.
pub fn all(preds: &[Pred]) -> Pred {
    preds.iter().fold(truth(true), |acc, p| and(acc, *p))
}

/// Whether one of them is true. False of none.
pub fn any(preds: &[Pred]) -> Pred {
    preds.iter().fold(truth(false), |acc, p| or(acc, *p))
}

/// `x == y`
pub fn eq(x: Var, y: Var) -> Pred {
    compare(Op::Eq, x, y)
}

/// `x < y`, without a sign.
pub fn ult(x: Var, y: Var) -> Pred {
    compare(Op::Ult, x, y)
}

/// `x <= y`, without a sign.
pub fn ule(x: Var, y: Var) -> Pred {
    not(ult(y, x))
}

/// `x < y`, with a sign.
pub fn slt(x: Var, y: Var) -> Pred {
    compare(Op::Slt, x, y)
}

/// `x <= y`, with a sign.
pub fn sle(x: Var, y: Var) -> Pred {
    not(slt(y, x))
}

/// `x > y`, with a sign.
pub fn sgt(x: Var, y: Var) -> Pred {
    slt(y, x)
}

/// `x >= y`, with a sign.
pub fn sge(x: Var, y: Var) -> Pred {
    not(slt(x, y))
}

/// Compare with a number that may be larger than `x` can be, which decides it.
fn against(x: Var, k: u128, larger: bool, f: impl FnOnce(Var, Var) -> Pred) -> Pred {
    let w = bits(x);
    if k > mask(w) {
        // `x` may still be a term without a meaning.
        return Pred(make([x.0], |t, [x]| if x < FIRST { x } else { t.truth(larger) }));
    }
    f(x, word(k, w))
}

/// `x == k`. False when `x` has too few bits to be `k`.
pub fn eq_const(x: Var, k: u128) -> Pred {
    against(x, k, false, eq)
}

/// `x < k`, where `k` may need more bits than `x` has.
pub fn ult_const(x: Var, k: u128) -> Pred {
    against(x, k, true, ult)
}

/// `x <= k`, where `k` may need more bits than `x` has.
pub fn ule_const(x: Var, k: u128) -> Pred {
    against(x, k, true, ule)
}

/// `x > k`, where `k` may need more bits than `x` has.
pub fn ugt_const(x: Var, k: u128) -> Pred {
    against(x, k, false, |x, k| ult(k, x))
}

/// `x >= k`, where `k` may need more bits than `x` has.
pub fn uge_const(x: Var, k: u128) -> Pred {
    against(x, k, false, |x, k| ule(k, x))
}

/// Whether the highest bit is set, which is the sign of a signed number.
pub fn negative(x: Var) -> Pred {
    uge_const(x, 1 << (bits(x) - 1))
}

/// Whether bit `k` is set, counting from the lowest. A number has no bit past its width.
pub fn bit_set(x: Var, k: u32) -> Pred {
    let w = bits(x);
    if k >= u32::from(w) {
        return against(x, u128::MAX, false, |_, _| truth(false));
    }
    eq_const(truncate(lshr(x, k), 1), 1)
}

/// `x + y == z`, dropping a carry.
pub fn add_eq(x: Var, y: Var, z: Var) -> Pred {
    eq(add(x, y), z)
}

/// `x - y == z`, dropping a borrow.
pub fn sub_eq(x: Var, y: Var, z: Var) -> Pred {
    eq(sub(x, y), z)
}

/// `x * y == z`, dropping what does not fit.
pub fn mul_eq(x: Var, y: Var, z: Var) -> Pred {
    eq(mul(x, y), z)
}

/// `x + y`, dropping a carry.
pub fn add(x: Var, y: Var) -> Var {
    words(Op::Add, x, y)
}

/// `x - y`, dropping a borrow.
pub fn sub(x: Var, y: Var) -> Var {
    words(Op::Sub, x, y)
}

/// The same number, where a sum is written in the one way that every sum with the same parts is.
#[cfg(feature = "std")]
pub(crate) fn tidied(x: Var) -> Var {
    Var(make([x.0], |t, [x]| t.tidy(x)))
}

/// `x * y`, dropping what does not fit.
pub fn mul(x: Var, y: Var) -> Var {
    words(Op::Mul, x, y)
}

/// `x & y`
pub fn band(x: Var, y: Var) -> Var {
    words(Op::And, x, y)
}

/// `x | y`
pub fn bor(x: Var, y: Var) -> Var {
    words(Op::Or, x, y)
}

/// `x ^ y`
pub fn bxor(x: Var, y: Var) -> Var {
    words(Op::Xor, x, y)
}

/// `x / y` without a sign. By zero it is all ones.
pub fn udiv(x: Var, y: Var) -> Var {
    words(Op::UDiv, x, y)
}

/// `x % y` without a sign. By zero it is `x`.
pub fn urem(x: Var, y: Var) -> Var {
    words(Op::URem, x, y)
}

/// Quotient and remainder without a sign: [`udiv`] and [`urem`].
pub fn divmod(x: Var, y: Var) -> (Var, Var) {
    (udiv(x, y), urem(x, y))
}

/// Quotient and remainder with a sign, rounding to zero as Rust does.
///
/// By zero they are all ones and `x`. The least number by -1 is the least number again, and
/// 0; Rust panics there, and in the division by zero, which is for the caller to rule out.
pub fn sdivmod(x: Var, y: Var) -> (Var, Var) {
    let w = bits(x);
    if bits(y) != w {
        return divmod(x, y);
    }
    let zero = word(0, w);
    let divisor = const_of(y).map(|c| signed(c, w)).filter(|c| c.unsigned_abs().is_power_of_two());
    if let Some(c) = divisor {
        // A shift rounds down, so a negative number is first moved up by one less than the
        // divisor.
        let k = c.trailing_zeros();
        let up = lshr(ashr(x, u32::from(w) - 1), u32::from(w) - k);
        let q = ashr(add(x, up), k);
        let r = sub(x, shl(q, k));
        return (if c < 0 { sub(zero, q) } else { q }, r);
    }
    let magnitude = |v: Var| ite(negative(v), sub(zero, v), v);
    let (q, r) = divmod(magnitude(x), magnitude(y));
    // The signs decide that of the quotient, and the dividend's is that of the remainder.
    let q = ite(iff(negative(x), negative(y)), q, sub(zero, q));
    let r = ite(negative(x), sub(zero, r), r);
    (ite(eq(y, zero), all_ones(w), q), r)
}

/// `x / y` with a sign. See [`sdivmod`].
pub fn sdiv(x: Var, y: Var) -> Var {
    sdivmod(x, y).0
}

/// `x % y` with a sign. See [`sdivmod`].
pub fn srem(x: Var, y: Var) -> Var {
    sdivmod(x, y).1
}

fn shift_by(op: Op, x: Var, k: u32) -> Var {
    let w = bits(x);
    // By the width there is nothing left, and by more there is no less.
    let k = u128::from(k.min(u32::from(w)));
    Var(make([x.0], |t, [x]| {
        // One bit cannot hold a shift by one; it is the same as a shift by all there is.
        let k = t.number(k.min(mask(w)), w);
        t.binary(op, x, k)
    }))
}

/// `x << k`. By the width or more it is 0.
pub fn shl(x: Var, k: u32) -> Var {
    shift_by(Op::Shl, x, k)
}

/// `x >> k` filling with zeros. By the width or more it is 0.
pub fn lshr(x: Var, k: u32) -> Var {
    shift_by(Op::LShr, x, k)
}

/// `x >> k` filling with the sign. By the width or more only the sign is left.
pub fn ashr(x: Var, k: u32) -> Var {
    shift_by(Op::AShr, x, k)
}

/// The three shifts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shift {
    /// `x << n`
    Left,
    /// `x >> n` of an unsigned number.
    LogicalRight,
    /// `x >> n` of a signed number.
    ArithmeticRight,
}

/// Shift `x` by a number that is not known. The two may have different widths, and by the
/// width of `x` or more there is nothing left but the sign.
pub fn shift_var(op: Shift, x: Var, n: Var) -> Var {
    let op = match op {
        Shift::Left => Op::Shl,
        Shift::LogicalRight => Op::LShr,
        Shift::ArithmeticRight => Op::AShr,
    };
    let w = bits(x);
    let n = match bits(n) > w {
        // What a cut would lose is a shift by too much, so it becomes the largest.
        true => truncate(ite(ule_const(n, mask(w)), n, word(mask(w), bits(n))), w),
        false => truncate(n, w),
    };
    words(op, x, n)
}

/// The low `width` bits of `x`, or `x` with zeros above it.
///
/// # Panics
///
/// When `width` is not 1 to 128.
pub fn truncate(x: Var, width: u8) -> Var {
    assert!((1..=128).contains(&width), "width must be 1..=128");
    Var(make([x.0], |t, [x]| t.resize(x, width)))
}

/// `x` with copies of its sign above it, or its low `wide` bits when that is fewer.
///
/// # Panics
///
/// When `wide` is not 1 to 128.
pub fn sign_extend(x: Var, wide: u8) -> Var {
    assert!((1..=128).contains(&wide), "width must be 1..=128");
    Var(make([x.0], |t, [x]| t.extend(x, wide)))
}

/// `if c { t } else { e }`
pub fn ite(c: Pred, t: Var, e: Var) -> Var {
    Var(make([c.0, t.0, e.0], |terms, [c, t, e]| terms.ite(c, t, e)))
}
