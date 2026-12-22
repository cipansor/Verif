//! The four overflow families: one failure predicate, four ways to report it.

use crate::mir::parse::BinOp;
use crate::smt;
use crate::smt::{Pred, Var};

/// The operation with the result taken modulo `2^w`.
///
/// For `+`, `-`, `*` and the bitwise ops this is MIR's plain operator, so the
/// term is the same one a hand-written `a + b` produces. Division and remainder
/// go through the engine's restoring divider, which is exact for a non-zero
/// divisor; the zero-divisor case is defined there too, and it is the failure
/// predicate that stops that value from ever being used as a result.
pub(super) fn plain_result(op: BinOp, x: Var, y: Var, signed: bool) -> Option<Var> {
    Some(match op {
        BinOp::Add => smt::add(x, y),
        BinOp::Sub => smt::sub(x, y),
        BinOp::Mul => smt::mul(x, y),
        BinOp::BitAnd => smt::band(x, y),
        BinOp::BitOr => smt::bor(x, y),
        BinOp::BitXor => smt::bxor(x, y),
        // A signed operand needs the *signed* divider: the unsigned one returns
        // a huge positive quotient for `-7 / 2`, which is a wrong value and not
        // merely a weaker proof.
        BinOp::Div if signed => smt::sdiv(x, y),
        BinOp::Rem if signed => smt::srem(x, y),
        BinOp::Div => smt::udiv(x, y),
        BinOp::Rem => smt::urem(x, y),
        _ => return None,
    })
}

/// The condition under which the operation is not the plain result.
///
/// This is the predicate rustc's `assert` reads, which is what makes a
/// `saturating_*` and a hand-rolled overflow guard agree.
pub(super) fn failure(op: BinOp, x: Var, y: Var, w: u8, signed: bool) -> Option<Pred> {
    Some(match op {
        // Unsigned addition wraps exactly when the sum is below `x` — the carry
        // out of the top bit, which the unsigned order tracks.
        //
        // Signed addition is a different condition, and getting it wrong is
        // unsound rather than merely weak: `-1 + 1` does not overflow but its sum
        // is below `127` read unsigned, so the unsigned test fires on it. The
        // sign rule has no such cases — the result is wrong exactly when the
        // operands agree in sign and the result disagrees with them.
        BinOp::Add if signed => {
            let sum = smt::add(x, y);
            smt::and(
                smt::iff(smt::negative(x), smt::negative(y)),
                smt::xor(smt::negative(x), smt::negative(sum)),
            )
        }
        BinOp::Add => smt::ult(smt::add(x, y), x),
        // Unsigned subtraction wraps exactly when `x < y` (the borrow).
        BinOp::Sub if signed => {
            let diff = smt::sub(x, y);
            smt::and(
                smt::xor(smt::negative(x), smt::negative(y)),
                smt::iff(smt::negative(y), smt::negative(diff)),
            )
        }
        BinOp::Sub => smt::ult(x, y),
        // A product wraps exactly when the exact result needs more than `w` bits.
        // The predicate is `mul_failure`'s, shared with `pow`, so a `saturating_mul`
        // and a `pow` step cannot disagree about what a product overflow is.
        BinOp::Mul => return mul_failure(x, y, w, signed),
        // Division and remainder fail on a zero divisor. The signed forms fail
        // on `MIN / -1` as well: the quotient is not representable, and
        // `checked_div` returns `None` there rather than wrapping.
        BinOp::Div | BinOp::Rem if signed => {
            let min = min_value(w)?;
            let zero_divisor = smt::eq_const(y, 0);
            let min_by_neg_one =
                smt::and(smt::eq_const(x, min), smt::eq_const(y, all_ones_value(w)));
            smt::or(zero_divisor, min_by_neg_one)
        }
        BinOp::Div | BinOp::Rem => smt::eq_const(y, 0),
        _ => return None,
    })
}

/// When a `w`-bit product has no representable result.
///
/// This is the `Mul` arm of [`failure`], lifted out because `pow` needs it for
/// every step of its fold: the two must agree on what a product overflow is, and
/// two copies of a widened multiply could drift. It is exact rather than
/// sufficient -- a too-weak predicate would make an overflowing function look
/// panic-free.
///
/// The exact result is built by widening: `truncate` zero-extends when the target
/// is wider, so the operands are widened to `2w` and multiplied exactly there.
/// Past `2w == 64` the widened multiply is the scaling wall this crate documents,
/// so the model declines and the caller reports the path unknown. The guard is the
/// *correctness* condition on the term this function builds -- a `2w`-bit product
/// the blaster cannot hold -- so it tracks [`MUL_MAX_WIDTH`]: every width that
/// bound admits (`w <= 32`, so `2w <= 64`) builds a predicate, and a `u64` product
/// (`2w == 128`, clamped to 64 and equal to `w`) is refused here.
fn mul_failure(x: Var, y: Var, w: u8, signed: bool) -> Option<Pred> {
    let wide = w.saturating_mul(2).min(64);
    if wide <= w || wide > 64 {
        return None;
    }
    Some(if signed {
        // The `2w`-bit product of two `w`-bit signed values always fits in `2w`
        // signed bits, so this multiply cannot itself wrap. The result is right
        // exactly when it equals the `w`-bit wrapped result sign-extended back to
        // `2w`; comparing a *zero*-extended result would fire on every negative
        // product.
        let exact = smt::mul(smt::sign_extend(x, wide), smt::sign_extend(y, wide));
        let want = smt::sign_extend(smt::mul(x, y), wide);
        smt::not(smt::eq(exact, want))
    } else {
        let exact = smt::mul(smt::truncate(x, wide), smt::truncate(y, wide));
        // 2^w, as a constant in the widened width.
        let limit = 1u64 << (w - 1);
        let limit = limit.saturating_mul(2);
        smt::uge_const(exact, limit)
    })
}

/// The wrapped value of a mixed-signedness addition.
///
/// The two operands have opposite signedness, but the value does not care: rustc
/// reinterprets the operand of the opposite signedness to the method's own type
/// and adds, which is a plain `w`-bit addition. So this is the *same term* the
/// body would build for `x.wrapping_add(r as _)`, and one expression serves both
/// directions.
pub(super) fn mixed_add_result(x: Var, y: Var) -> Var {
    smt::add(x, y)
}

/// When a mixed-signedness addition has no representable result.
///
/// The model is the addition's top-bit carry adjusted by the *addend's* sign:
///
/// ```text
/// carry = overflow of x + y read at the method's own type
/// flag  = carry XOR sign_of_addend
/// ```
///
/// The carry is read at the method's own type -- the unsigned carry when that type
/// is unsigned, the signed overflow when it is signed -- which is exactly what
/// [`failure`] already computes for `Add`, so the mixed shapes reuse it rather than
/// stating a second carry rule that could drift from it. That is the `_3 = copy _2
/// as <self type>; AddWithOverflow(_1, _3)` rustc inlines: the addend is
/// reinterpreted to the self type and the addition's overflow is read there.
///
/// The adjustment is the whole subtlety, and getting it wrong is a wrong *flag*,
/// not a weaker proof. rustc inlines `flag = carry XOR (addend < 0)`, and the
/// addend's top bit is its sign in *either* reading, so the same term serves both
/// directions. Taking the bare carry as the flag is wrong in both directions. For
/// `u8::add_signed`, `250u8 + (-1i8)` is `249`, which is in range -- but the
/// addition carries, because `250 + 255` wraps to `249`, so the carry alone would
/// report an overflow that is not there. For `i8::add_unsigned`, `0i8 + 128u8` is
/// `-128`, which has run off the top -- but the addition does *not* carry, so the
/// carry alone would miss it. In each case the addend's sign is what corrects the
/// carry: a negative addend cancels a carry that is only a legitimate borrow, and
/// a top-bit-set unsigned addend (`128u8` read as `i8` is negative) is what makes
/// a carry-less addition an overflow. Both directions were walked over the whole
/// `u8`/`i8` domain (65536 pairs each) and this predicate matched `core` on every
/// one; the carry alone missed half of them.
pub(super) fn mixed_add_failure(x: Var, y: Var, w: u8, signed: bool) -> Option<Pred> {
    let carry = failure(BinOp::Add, x, y, w, signed)?;
    // `y` is the addend -- the operand whose signedness is the opposite of the
    // method's own -- and it is its top bit that the carry is adjusted by.
    Some(smt::xor(carry, smt::negative(y)))
}

/// The wrapped value and the overflow flag of `base.pow(exp)`, by squaring.
///
/// `exp` is the *exponent* operand, a `u32`; `w` is the base's width. The fold is
/// the right-to-left binary exponentiation Rust itself performs, unrolled one step
/// per exponent bit rather than run as a loop, because the model is a term and not
/// a program:
///
/// ```text
/// result = 1; base = x
/// for k in 0..32:
///     result = if bit_k(exp) { result * base } else { result }
///     base   = if any bit above k of exp is set { base * base } else { base }
/// ```
///
/// Every step is a `w`-bit multiply, and the flag is the `or` of the *product*
/// overflow of the steps that actually ran. That is the whole subtlety: a squaring
/// the fold discards must not contribute its overflow, so both the value and the
/// flag are gated on the same condition. Ungating the flag made `pow` report an
/// overflow for a `2` that never had one -- and it is the same gate, not two that
/// could drift, because the value and the flag are read from the one step.
///
/// `result` and `base` start at `1` and `x`, so `exp == 0` yields `1` and no step
/// runs -- which is `pow(x, 0) == 1` for every `x`, `0` included.
///
/// The base has the operand's sign and the exponent does not: the exponent is a
/// `u32` count, and a signed reading of its bits would make `exp == 0x8000_0000`
/// a negative number and the fold a different function.
pub(super) fn pow_fold(x: Var, exp: Var, w: u8, signed: bool) -> Option<(Var, Pred)> {
    // A constant exponent is the common case in a specification (`x.pow(3)`), and
    // it is also the case the general fold cannot carry: the 32-step fold below
    // builds a fan-out DAG whose *unrolled* size is exponential in the number of
    // steps, and the bit-blaster walks a DAG once per path to a shared node. That
    // is a hang, not a slow answer. A literal exponent is known before the fold
    // starts, so the steps that cannot run are skipped here rather than built and
    // then multiplied by a zero gate.
    //
    // The two paths must agree. The general fold computes `x^e` by binary
    // exponentiation over the exponent's bits, and the fast path is the same
    // recurrence with the bits read from a `u64` -- so a mismatch would be a bug
    // in this branch, which the differential test sweeps.
    if let Some(e) = smt::const_of(exp) {
        let e = e & 0xFFFF_FFFF;
        let mut result = smt::word(1, w);
        let mut base = x;
        let mut flag = smt::truth(false);
        let mut k = 0u32;
        while k < 32 {
            if (e >> k) & 1 == 1 {
                let (product, product_overflows) = mul_step(result, base, w, signed)?;
                result = product;
                flag = smt::or(flag, product_overflows);
            }
            k += 1;
            // Only square while a higher exponent bit remains. A squaring whose
            // result no later step reads is dead, and at the BDD wall a dead
            // subterm is not free: it is still a term in the arena and still
            // walked if anything reaches it.
            if k < 32 && (e >> k) != 0 {
                let (square, square_overflows) = mul_step(base, base, w, signed)?;
                base = square;
                flag = smt::or(flag, square_overflows);
            }
        }
        return Some((result, flag));
    }
    let one = smt::word(1, w);
    let mut result = one;
    let mut base = x;
    // The overflow of the steps that ran. `or`-ing in the overflow of a step that
    // did not run would report an overflow that never happened.
    let mut flag = smt::truth(false);
    for k in 0..32 {
        let bit = smt::bit_set(exp, k);
        let (product, product_overflows) = mul_step(result, base, w, signed)?;
        result = smt::ite(bit, product, result);
        flag = smt::or(flag, smt::and(bit, product_overflows));
        if k + 1 < 32 {
            // A squaring is only needed while a higher exponent bit remains. The
            // gate is a test on the exponent's *bits*, which are unsigned, so
            // `uge_const` is the right order here and a signed compare would be
            // wrong for a top bit set.
            let higher = smt::uge_const(exp, 1u64 << (k + 1));
            let (square, square_overflows) = mul_step(base, base, w, signed)?;
            base = smt::ite(higher, square, base);
            flag = smt::or(flag, smt::and(higher, square_overflows));
        }
    }
    Some((result, flag))
}

/// One `w`-bit multiply: its wrapped value and whether it overflowed.
///
/// The value is MIR's plain `*`, the same term a hand-written `a * b` produces, so
/// the fold's steps cannot disagree with a plain multiply about what wrapping is.
fn mul_step(a: Var, b: Var, w: u8, signed: bool) -> Option<(Var, Pred)> {
    Some((smt::mul(a, b), mul_failure(a, b, w, signed)?))
}

/// The bound `saturating_pow` takes when the result overflows.
///
/// The direction is the sign of the *true* result, and `pow` is simpler than the
/// two-operand `saturating_*` here: the magnitude only ever grows with the base, so
/// the result is negative exactly when the base is negative and the exponent is
/// odd. Every other overflowing case is above `MAX`.
pub(super) fn saturation_end(x: Var, exp: Var, w: u8, signed: bool) -> Option<Var> {
    let (lo, hi) = bounds(w, signed)?;
    if !signed {
        return Some(hi);
    }
    Some(smt::ite(smt::and(smt::negative(x), smt::bit_set(exp, 0)), lo, hi))
}

/// Whether every exponent the model can represent is covered by the fold.
///
/// The fold runs 32 steps, so it is exact for a `u32` exponent and would silently
/// truncate a wider one. The caller reads the exponent's width from the dump, so
/// this is a check rather than an assumption -- and a wider exponent is refused
/// rather than folded with its top bits dropped.
pub fn pow_exponent_fits(exp_w: u8) -> bool {
    exp_w <= 32
}

/// The value a saturating operation takes when it would overflow.
///
/// The direction is the sign of the *overflow*, not of the operator, and that
/// distinction is the whole content of the function. An unsigned `a - b` with
/// `a < b` saturates to zero, while a signed `a - b` with `a >= 0, b < 0`
/// saturates to the maximum: same operator, opposite ends.
pub(super) fn saturation_bound(op: BinOp, x: Var, y: Var, w: u8, signed: bool) -> Option<Var> {
    let (lo, hi) = bounds(w, signed)?;
    Some(match op {
        // Unsigned addition and multiplication only ever overflow upward.
        BinOp::Add | BinOp::Mul if !signed => hi,
        // Unsigned subtraction only ever borrows downward.
        BinOp::Sub if !signed => lo,
        // Signed addition overflows only when the operands agree in sign, and
        // then the true sum takes that sign -- so the operand's sign is the
        // direction.
        BinOp::Add => smt::ite(smt::negative(x), lo, hi),
        // Signed subtraction overflows only when the operands differ, and then
        // the true difference takes the sign of `x`, not of `y`.
        BinOp::Sub => smt::ite(smt::negative(x), lo, hi),
        // Signed multiplication overflows upward when the operands agree in sign
        // and downward when they differ.
        BinOp::Mul => smt::ite(smt::xor(smt::negative(x), smt::negative(y)), lo, hi),
        _ => return None,
    })
}

/// The minimum and maximum of a `w`-bit integer, as constants.
pub(super) fn bounds(w: u8, signed: bool) -> Option<(Var, Var)> {
    let max = max_value(w)?;
    if signed {
        Some((smt::word(min_value(w)?, w), smt::word(max >> 1, w)))
    } else {
        Some((smt::word(0, w), smt::word(max, w)))
    }
}

/// `2^w - 1`, the unsigned maximum.
fn max_value(w: u8) -> Option<u64> {
    if w == 0 || w > 64 {
        return None;
    }
    Some(if w == 64 { u64::MAX } else { (1u64 << w) - 1 })
}

/// `-2^(w-1)`, the signed minimum, as its two's-complement bit pattern.
pub(super) fn min_value(w: u8) -> Option<u64> {
    if w == 0 || w > 64 {
        return None;
    }
    Some(1u64 << (w - 1))
}

/// `-1` as a `w`-bit two's-complement word.
fn all_ones_value(w: u8) -> u64 {
    max_value(w).unwrap_or(0)
}
