//! Binary operations and their exact overflow predicates.

use crate::mir::exec::float;
use crate::mir::exec::value::Value;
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
        // What their arithmetic leaves open takes more than the operands to say.
        (Value::Float(x), Value::Float(y)) if x.real == y.real => {
            return float::compare(op, x, y).map_or(Value::Unknown, Value::Bool);
        }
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
    let mask = u128::from(int.width() - 1);
    let kind = match (op, int.is_signed()) {
        (BinOp::Shl, _) => smt::Shift::Left,
        (_, true) => smt::Shift::ArithmeticRight,
        (_, false) => smt::Shift::LogicalRight,
    };
    match smt::const_of(n).map(|k| (k & mask) as u32) {
        Some(k) => match kind {
            smt::Shift::Left => smt::shl(x, k),
            smt::Shift::LogicalRight => smt::lshr(x, k),
            smt::Shift::ArithmeticRight => smt::ashr(x, k),
        },
        None => smt::shift_var(kind, x, smt::band(n, smt::word(mask, smt::bits(n)))),
    }
}

/// How large a number is and whether it is negative, from its bits.
fn magnitude_of(raw: u128, w: u8) -> (u128, bool) {
    let negative = raw >> (w - 1) & 1 == 1;
    (if negative { raw.wrapping_neg() & smt::mask(w) } else { raw }, negative)
}

/// Whether a signed `v * c` wraps at width `w`, for a constant `c`.
///
/// The product grows or falls steadily with `v`, so it is in range exactly when `v` is
/// between two bounds, and each is an end of the range divided by `c`. No product is
/// built, which is what makes this work at 64 bits. Multiplying by minus one does
/// overflow, at `MIN`.
fn signed_mul_wraps_at(v: Var, c: u128, w: u8) -> Pred {
    let (size, negative) = magnitude_of(c, w);
    if size == 0 {
        return smt::truth(false);
    }
    // There is one number more below zero than above it, and by a negative factor the two
    // ends change places.
    let half = 1u128 << (w - 1);
    let (below, above) = match negative {
        false => (half / size, (half - 1) / size),
        true => ((half - 1) / size, half / size),
    };
    let mut wraps = smt::truth(false);
    if below < half {
        let least = smt::word(below.wrapping_neg() & smt::mask(w), w);
        wraps = smt::or(wraps, smt::slt(v, least));
    }
    if above < half - 1 {
        wraps = smt::or(wraps, smt::sgt(v, smt::word(above, w)));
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
    let max = smt::mask(w);
    match (smt::const_of(x), smt::const_of(y)) {
        (Some(a), Some(b)) if signed => {
            let ((a, m), (b, n)) = (magnitude_of(a, w), magnitude_of(b, w));
            let most = (max >> 1) + u128::from(m != n);
            return smt::truth(a.checked_mul(b).is_none_or(|p| p > most));
        }
        (Some(a), Some(b)) => return smt::truth(a.checked_mul(b).is_none_or(|p| p > max)),
        (Some(c), None) | (None, Some(c)) => {
            let v = if smt::const_of(x).is_some() { y } else { x };
            return match (signed, c) {
                (true, _) => signed_mul_wraps_at(v, c, w),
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
    let limit = smt::ite(same, smt::word(max >> 1, w), smt::word(1 << (w - 1), w));
    smt::and(nonzero, smt::ult(smt::udiv(limit, magnitude(y)), magnitude(x)))
}
