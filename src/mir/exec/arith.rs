//! Binary operations and their exact overflow predicates.

use crate::mir::exec::value::{Value, constant};
use crate::mir::parse::{BinOp, Int};
use crate::smt::{self, Pred, Var};

/// Apply a binary operator the way MIR defines it: wrapping, with the panic it may
/// owe left to the `assert` beside it.
///
/// The operands carry their type, and an operator that reads a sign takes it from
/// there. Two operands of different types are not something rustc emits, so they are
/// refused rather than resized, except for a shift, whose amount has a type of its
/// own.
pub(crate) fn binary(op: BinOp, a: &Value, b: &Value) -> Value {
    let (x, y, int) = match (a, b) {
        (Value::Bool(p), Value::Bool(q)) => return binary_bool(op, *p, *q),
        (Value::Word(x, t), Value::Word(y, u))
            if t == u || matches!(op, BinOp::Shl | BinOp::Shr) =>
        {
            (*x, *y, *t)
        }
        _ => return Value::Unknown,
    };
    let signed = int.is_signed();
    let word = match op {
        BinOp::Eq => return Value::Bool(smt::eq(x, y)),
        BinOp::Ne => return Value::Bool(smt::not(smt::eq(x, y))),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            return Value::Bool(compare(op, x, y, signed));
        }
        BinOp::Add => smt::add(x, y),
        BinOp::Sub => smt::sub(x, y),
        BinOp::Mul => smt::mul(x, y),
        BinOp::BitAnd => smt::band(x, y),
        BinOp::BitOr => smt::bor(x, y),
        BinOp::BitXor => smt::bxor(x, y),
        BinOp::Div => divide(x, y, int).0,
        BinOp::Rem => divide(x, y, int).1,
        BinOp::Shl | BinOp::Shr => shift(op, x, y, int),
    };
    Value::Word(word, int)
}

fn binary_bool(op: BinOp, p: Pred, q: Pred) -> Value {
    Value::Bool(match op {
        BinOp::Eq => smt::iff(p, q),
        BinOp::Ne | BinOp::BitXor => smt::xor(p, q),
        BinOp::BitAnd => smt::and(p, q),
        BinOp::BitOr => smt::or(p, q),
        // `false < true`
        BinOp::Lt => smt::and(smt::not(p), q),
        BinOp::Le => smt::or(smt::not(p), q),
        BinOp::Gt => smt::and(p, smt::not(q)),
        BinOp::Ge => smt::or(p, smt::not(q)),
        _ => return Value::Unknown,
    })
}

pub(crate) fn compare(op: BinOp, x: Var, y: Var, signed: bool) -> Pred {
    match (op, signed) {
        (BinOp::Lt, true) => smt::slt(x, y),
        (BinOp::Le, true) => smt::sle(x, y),
        (BinOp::Gt, true) => smt::sgt(x, y),
        (BinOp::Ge, true) => smt::sge(x, y),
        (BinOp::Lt, false) => smt::ult(x, y),
        (BinOp::Le, false) => smt::ule(x, y),
        (BinOp::Gt, false) => smt::ult(y, x),
        (BinOp::Ge, false) => smt::ule(y, x),
        (BinOp::Ne, _) => smt::not(smt::eq(x, y)),
        _ => smt::eq(x, y),
    }
}

/// Quotient and remainder.
pub(crate) fn divide(x: Var, y: Var, int: Int) -> (Var, Var) {
    if int.is_signed() { smt::sdivmod(x, y) } else { smt::divmod(x, y) }
}

/// `x << n` or `x >> n`, with the amount reduced to the width, as the hardware and
/// MIR both do. A larger amount is a panic the `assert` in front of this reports.
fn shift(op: BinOp, x: Var, n: Var, int: Int) -> Var {
    let mask = u64::from(int.width() - 1);
    let kind = match (op, int.is_signed()) {
        (BinOp::Shl, _) => smt::Shift::Left,
        (_, true) => smt::Shift::ArithmeticRight,
        (_, false) => smt::Shift::LogicalRight,
    };
    match constant(n).map(|k| (k & mask) as u32) {
        Some(k) => match kind {
            smt::Shift::Left => smt::shl(x, k),
            smt::Shift::LogicalRight => smt::lshr(x, k),
            smt::Shift::ArithmeticRight => smt::ashr(x, k),
        },
        None => smt::shift_var(kind, x, smt::band(n, smt::word(mask, smt::bits(n)))),
    }
}

/// The signed range of a `w`-bit two's complement value, in `i128` so that the
/// `w == 64` case fits without a special case.
fn signed_range(w: u8) -> (i128, i128) {
    let half = 1i128 << (w - 1);
    (-half, half - 1)
}

/// Reinterpret a `w`-bit two's complement bit pattern as a signed value.
fn as_signed(raw: u64, w: u8) -> i128 {
    if w >= 64 {
        (raw as i64) as i128
    } else {
        let r = raw as i128;
        if r >= (1i128 << (w - 1)) { r - (1i128 << w) } else { r }
    }
}

/// `a / b` rounded toward negative infinity, with `b > 0`.
///
/// Rust's `/` truncates toward zero, and the two differ exactly on the negative
/// side, which is the side this whole computation lives on.
pub(super) fn floor_div(a: i128, b: i128) -> i128 {
    let q = a / b;
    if a % b != 0 && (a < 0) != (b < 0) { q - 1 } else { q }
}

/// `a / b` rounded toward positive infinity, with `b > 0`.
pub(super) fn ceil_div(a: i128, b: i128) -> i128 {
    let q = a / b;
    if a % b != 0 && (a < 0) == (b < 0) { q + 1 } else { q }
}

/// Whether a signed `v * c` wraps at width `w`, for a constant `c`.
///
/// The product grows or falls steadily with `v`, so it is in range exactly when `v` is
/// between two bounds, and each is an end of the range divided by `c`. No product is
/// built, which is what makes this work at 64 bits. Multiplying by minus one does
/// overflow, at `MIN`.
fn signed_mul_wraps_at(v: Var, c: i128, w: u8) -> Pred {
    if c == 0 || c == 1 {
        return smt::truth(false);
    }
    let (mn, mx) = signed_range(w);
    // Below zero the product falls as `v` grows, so the two ends change places.
    let (lo, hi) = if c > 0 {
        (ceil_div(mn, c), mx / c)
    } else {
        let d = -c;
        (floor_div(mn, d) + 1, (1i128 << (w - 1)) / d)
    };
    let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
    let mut wraps = smt::truth(false);
    if lo > mn {
        wraps = smt::or(wraps, smt::slt(v, smt::word((lo as u64) & mask, w)));
    }
    if hi < mx {
        wraps = smt::or(wraps, smt::sgt(v, smt::word((hi as u64) & mask, w)));
    }
    wraps
}

/// The condition under which `x op y` does not fit its type, or `None` for an
/// operator that has none.
///
/// It is exact: a compiler lowers `a + b` to the wrapped sum and an `assert` on this
/// condition, so one that missed an overflow would report a function that panics as one
/// that does not. It is the only such rule here. `checked_mul`, `pow`, `sum` and a
/// contract's own arithmetic ask it too.
pub(crate) fn overflow_pred(op: BinOp, x: Var, y: Var, signed: bool) -> Option<Pred> {
    Some(match op {
        // The operands agree in sign and the result does not.
        BinOp::Add if signed => {
            let same = smt::iff(smt::negative(x), smt::negative(y));
            smt::and(same, smt::xor(smt::negative(x), smt::negative(smt::add(x, y))))
        }
        BinOp::Add => smt::ult(smt::add(x, y), x),
        // The operands differ in sign and the result has the second one's.
        BinOp::Sub if signed => {
            let differ = smt::xor(smt::negative(x), smt::negative(y));
            smt::and(differ, smt::iff(smt::negative(y), smt::negative(smt::sub(x, y))))
        }
        BinOp::Sub => smt::ult(x, y),
        BinOp::Mul => product_overflows(x, y, smt::bits(x), signed),
        _ => return None,
    })
}

/// Whether `x * y` needs more than `w` bits.
///
/// It is asked as a division, `|x| > limit / |y|`, which is exact at every width where a
/// product of `2w` bits could not be held. It is also how a guard in a program asks it
/// (`a > MAX / b`), so the two are one term.
fn product_overflows(x: Var, y: Var, w: u8, signed: bool) -> Pred {
    let max = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
    match (constant(x), constant(y)) {
        (Some(a), Some(b)) if signed => {
            let (mn, mx) = signed_range(w);
            return smt::truth(!(mn..=mx).contains(&(as_signed(a, w) * as_signed(b, w))));
        }
        (Some(a), Some(b)) => return smt::truth(u128::from(a) * u128::from(b) > u128::from(max)),
        (Some(c), None) | (None, Some(c)) => {
            let v = if constant(x).is_some() { y } else { x };
            return match (signed, c) {
                (true, _) => signed_mul_wraps_at(v, as_signed(c, w), w),
                (false, 0 | 1) => smt::truth(false),
                (false, _) => smt::uge_const(v, max / c + 1),
            };
        }
        (None, None) => {}
    }
    let zero = smt::word(0, w);
    let nonzero = smt::not(smt::eq(y, zero));
    if !signed {
        return smt::and(nonzero, smt::ult(smt::udiv(smt::word(max, w), y), x));
    }
    // Two of one sign may reach `MAX`, two of different signs `MIN`, which is one more.
    // `MIN` negated wraps to its own bits, and those are its magnitude.
    let magnitude = |v: Var| smt::ite(smt::negative(v), smt::sub(zero, v), v);
    let same = smt::iff(smt::negative(x), smt::negative(y));
    let limit = smt::ite(same, smt::word(max >> 1, w), smt::word(1u64 << (w - 1), w));
    smt::and(nonzero, smt::ult(smt::udiv(limit, magnitude(y)), magnitude(x)))
}
