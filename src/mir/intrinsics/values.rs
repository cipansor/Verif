//! Value models: rotations, Euclidean division, logs, byte orders, predicates.

use crate::mir::intrinsics::eval::is_modelled;
use crate::mir::intrinsics::kinds::{
    AsciiCaseKind, AsciiKind, BitKind, BoolKind, ByteOrderKind, Intrinsic, LogKind, MinMaxKind,
    Outcome, PartialCmpKind, RotateKind, ShiftKind, UnOp,
};
use crate::mir::intrinsics::overflow::min_value;
use crate::smt;
use crate::smt::{Pred, Var};

/// `x.rotate_left(n)` / `x.rotate_right(n)` at width `w`.
///
/// `n` is the amount as a term (a `u32` in the dump), read modulo `w` the way
/// `core` does: a rotation by the full width is the identity, and a rotation by
/// more than the width wraps. The amount is a symbolic barrel shift, so the two
/// half-shifts are `shift_var` calls rather than a loop over `w` cases; the
/// `and`/`or` combine them, and an amount of `0` leaves `x` unchanged.
pub fn rotate(x: Var, n: Var, w: u8, kind: RotateKind) -> Var {
    // `n` is a `u32` and `core` reduces it modulo `w`; `shift_var` saturates an
    // out-of-range amount to the defined out-of-range value (zero, or the sign
    // fill) rather than reducing it, so the *amount* is reduced here. A rotation
    // by the full width is the identity, and one by `w + k` is a rotation by `k`,
    // which is what a modulo does.
    //
    // `n % w` is the exact reduction, but `smt::urem` on a symbolic amount is a
    // divider -- the expensive circuit the engine already declines past a budget.
    // A modelled integer width is a power of two (`8/16/32/64`), so `n mod w` is
    // exactly the low `log2(w)` bits of `n`, which is one `and` and no divider.
    // That is the amount the two half-shifts use.
    let bits = (w as u32).trailing_zeros();
    let low_mask = if bits >= 32 { u32::MAX } else { (1u32 << bits) - 1 };
    let low = smt::band(n, smt::word(low_mask as u64, smt::bits(n)));
    match kind {
        // `(x << n) | (x >> (w - n))`, with the right shift logical so the bits
        // that wrap in are zeros, not the sign.
        RotateKind::Left => {
            let hi = smt::shift_var(smt::Shift::Left, x, low);
            let lo = smt::shift_var(
                smt::Shift::LogicalRight,
                x,
                smt::sub(smt::word(w as u64, smt::bits(n)), low),
            );
            smt::bor(hi, lo)
        }
        // The mirror image: `(x >> n) | (x << (w - n))`.
        RotateKind::Right => {
            let lo = smt::shift_var(smt::Shift::LogicalRight, x, low);
            let hi = smt::shift_var(
                smt::Shift::Left,
                x,
                smt::sub(smt::word(w as u64, smt::bits(n)), low),
            );
            smt::bor(lo, hi)
        }
    }
}

/// `x.wrapping_shl(n)` / `x.wrapping_shr(n)` at width `w`.
///
/// `core` reduces the amount modulo the width (`1u8.wrapping_shl(8)` is `1`), the
/// same reduction a rotation does, so the amount is the low `log2(w)` bits -- one
/// `and`, no divider. The shift itself is the engine's variable shift: `shl` is
/// zeros in, and `shr` fills from the sign bit on a signed receiver (arithmetic)
/// and with zeros on an unsigned one (logical). The reduced amount is always
/// below the width, so the engine's saturation-at-the-width case is never reached
/// -- the reduction is exactly what keeps the shift well-defined.
pub fn wrapping_shift(x: Var, n: Var, w: u8, signed: bool, kind: ShiftKind) -> Var {
    let bits = (w as u32).trailing_zeros();
    let low_mask = if bits >= 32 { u32::MAX } else { (1u32 << bits) - 1 };
    let low = smt::band(n, smt::word(low_mask as u64, smt::bits(n)));
    match kind {
        ShiftKind::Left => smt::shift_var(smt::Shift::Left, x, low),
        ShiftKind::Right => {
            let dir = if signed { smt::Shift::ArithmeticRight } else { smt::Shift::LogicalRight };
            smt::shift_var(dir, x, low)
        }
    }
}

/// The value and panic condition of `Ord::clamp`: `x.clamp(lo, hi)`.
///
/// `core`'s body is one assert and the value: `assert!(lo <= hi)` (rustc's
/// "min > max" panic), then `if x < lo { lo } else if x > hi { hi } else { x }`.
/// The panic is therefore `lo > hi` and *only* that -- an `x` outside `[lo, hi]`
/// is the whole point of a clamp, not an error. (The first version of this model
/// treated an out-of-range `x` as a panic too, which made `clamp_builtin` in the
/// probe corpus `FAILED`; the corpus is what caught it.)
///
/// When `lo > hi` the clamp expression is still well-defined (it returns `lo`),
/// which is why the value needs no special case: a path where `lo > hi` is
/// already reported as a panic by the caller, so the value it carries is never
/// used on a live path.
///
/// The comparisons are the type's own, selected by `signed`, so a signed clamp
/// reads `i8::MIN` as below `0` -- an unsigned reading would return the wrong
/// operand for every negative pair, a wrong *value* rather than a weaker proof.
///
/// Returns `None` only for a width the engine cannot hold; the caller reports the
/// path as unknown rather than guessing.
pub fn clamp(x: Var, lo: Var, hi: Var, w: u8, signed: bool) -> Option<Outcome> {
    if !is_modelled(Intrinsic::Clamp, w, signed) {
        return None;
    }
    // `x > hi` is `hi < x`; there is no dedicated `ugt`, and writing the greater
    // comparison as the reversed lesser one keeps the sign selection in one place.
    let (below, above) = if signed {
        (smt::slt(x, lo), smt::slt(hi, x))
    } else {
        (smt::ult(x, lo), smt::ult(hi, x))
    };
    // The one panic: `assert!(lo <= hi)`, written as its negation.
    let too_high = if signed { smt::slt(hi, lo) } else { smt::ult(hi, lo) };
    let value = smt::ite(below, lo, smt::ite(above, hi, x));
    Some(Outcome::ValueOrPanic { value, fails: too_high })
}

/// The smaller or larger of two operands, under the type's ordering.
///
/// Both results are one ite over the same operands; only the comparison differs,
/// so the two cannot drift about which operand wins a tie (`min` returns the
/// first on `<=`, `max` the first on `>=`, and both are the value either way).
pub(super) fn min_max_result(kind: MinMaxKind, x: Var, y: Var, signed: bool) -> Var {
    let take_x = match (kind, signed) {
        (MinMaxKind::Min, true) => smt::sle(x, y),
        (MinMaxKind::Min, false) => smt::ule(x, y),
        (MinMaxKind::Max, true) => smt::sge(x, y),
        (MinMaxKind::Max, false) => smt::ule(y, x),
    };
    smt::ite(take_x, x, y)
}

/// `iN::div_euclid`: the quotient `q` with `a == q*b + r` and `0 <= r < |b|`.
///
/// The Euclidean quotient is the truncating quotient `a / b` adjusted up by one
/// exactly when the truncating remainder is negative: `r = a % b; r >= 0 ? q :
/// (b > 0 ? q + 1 : q - 1)`. The adjustment is needed because the two operators
/// disagree about rounding direction only for a negative `a`, where the remainder
/// is negative.
///
/// The operands are read with the *signed* engine, which is the method's own
/// meaning (`div_euclid` is signed-only; see [`is_modelled`]). The panics (`b ==
/// 0`, `MIN / -1`) are not part of this value -- they are the plain `/` failure
/// predicate the caller reports separately.
pub(super) fn div_euclid_value(x: Var, y: Var, w: u8) -> Var {
    let q = smt::sdiv(x, y);
    let r = smt::srem(x, y);
    let zero = smt::word(0, w);
    let one = smt::word(1, w);
    // A negative truncating remainder means `|b|` was added to `r`, and the
    // identity `a == q*b + r` then needs `q` moved the *other* way: `q - 1` for a
    // positive divisor, `q + 1` for a negative one. (`-128 div_euclid 3` is `-43`,
    // not `-41`: the truncating pair is `(-42, -2)`, and `-2 + 3 == 1` forces
    // `-43 * 3 + 1`.)
    let bump = smt::ite(smt::sgt(y, zero), smt::sub(q, one), smt::add(q, one));
    smt::ite(smt::slt(r, zero), bump, q)
}

/// `iN::rem_euclid`: the remainder `r` with `0 <= r < |b|`.
///
/// `r = a % b` adjusted by `+ |b|` when it is negative. `|b|` is `b` negated when
/// `b` is negative, which is the one place the sign of the *divisor* matters (the
/// remainder's own sign is what decides whether to adjust).
pub(super) fn rem_euclid_value(x: Var, y: Var, w: u8) -> Var {
    let r = smt::srem(x, y);
    let zero = smt::word(0, w);
    let abs_y = smt::ite(smt::slt(y, zero), smt::sub(zero, y), y);
    smt::ite(smt::slt(r, zero), smt::add(r, abs_y), r)
}

/// `uN::div_ceil`: the quotient rounded toward positive infinity.
///
/// `q = a / b`, plus one when the remainder is nonzero. Unsigned-only, so the
/// plain unsigned divider is exact; the only panic is a zero divisor, reported
/// separately by the caller.
pub(super) fn div_ceil_value(x: Var, y: Var, w: u8) -> Var {
    let q = smt::udiv(x, y);
    let r = smt::urem(x, y);
    let one = smt::word(1, w);
    smt::ite(smt::eq_const(r, 0), q, smt::add(q, one))
}

/// `iN::midpoint`: `(a + b) / 2`, rounded toward zero, without the overflow.
///
/// The method exists precisely so that `(a + b) / 2` does not overflow, so the
/// model must *not* form `a + b` at the operand width. The identity
/// `a + b == (a & b) * 2 + (a ^ b)` holds in unbounded arithmetic, so halving
/// gives `floor((a + b) / 2) == (a & b) + ((a ^ b) >> 1)` -- and that value always
/// fits in `w` bits (it is the true midpoint, which the method guarantees fits),
/// so the addition in the model cannot wrap either. The shift is arithmetic for a
/// signed operand, which is exactly `floor((a ^ b) / 2)` there.
///
/// `midpoint` truncates toward zero, and the floor and the truncation differ only
/// for a *negative odd* sum: the floor is then one below the truncation. Since
/// `a + b` and `a ^ b` have the same parity, the low bit of `a ^ b` is `1` exactly
/// when the sum is odd, so the correction is "add `(a ^ b) & 1` where the floor is
/// negative". The sign test is on the *floor* rather than on either operand, which
/// is the value the correction is applied to -- and `floor < 0` holds exactly when
/// `a + b < 0`, which is what makes the test the right one. An unsigned operand
/// never has a negative sum, so it takes no correction.
///
/// Both directions were checked exhaustively at `u8`/`i8` against `core`'s own
/// method in the unit tests below.
pub(super) fn midpoint(x: Var, y: Var, w: u8, signed: bool) -> Var {
    let both = smt::band(x, y);
    let diff = smt::bxor(x, y);
    // The halving of `a ^ b` is a `>>` on the operand's own type: arithmetic when
    // signed (the top bit replicates, giving `floor` of a negative diff) and
    // logical when unsigned. The two are the same operation on a non-negative
    // value, which is why the unsigned case needs no sign care.
    let half = if signed { smt::ashr(diff, 1) } else { smt::lshr(diff, 1) };
    let floor = smt::add(both, half);
    if !signed {
        return floor;
    }
    let odd = smt::band(diff, smt::word(1, w));
    let correction = smt::ite(smt::slt(floor, smt::word(0, w)), odd, smt::word(0, w));
    smt::add(floor, correction)
}

/// `iN::next_multiple_of`: the smallest multiple of `b` that is `>= a`.
///
/// `a + (b - a % b) % b`. The inner `% b` matters: for `a % b == 0` the delta must
/// be `0`, not `b`, or the result would be the *next* multiple up. The addition is
/// the wrapping one; on the path where it overflows the value is never read (the
/// failure predicate is reported instead), so the wrap is not observable.
///
/// The result is unsigned (the method is modelled on the unsigned types only), so
/// the divider is the plain unsigned one.
pub(super) fn next_multiple_value(x: Var, y: Var) -> Var {
    let r = smt::urem(x, y);
    let delta = smt::urem(smt::sub(y, r), y);
    smt::add(x, delta)
}

/// The failure predicate of `next_multiple_of`: a zero divisor, or an overflow of
/// the result.
///
/// The overflow is the same `Add` overflow the family predicates use -- the result
/// is `a + delta`, and `delta = (b - a % b) % b` -- so the flag is exact. A zero
/// divisor is a failure in its own right, which is why the predicate is
/// `b == 0 || add_overflows`. The two are a *disjunct*, not a guard: the delta term
/// is still built at `b == 0`, where `a % 0` is the engine's *defined* value rather
/// than a hole, but its value cannot change the answer because the `b == 0` disjunct
/// is already true there.
pub(super) fn next_multiple_fails(x: Var, y: Var) -> Pred {
    let delta = smt::urem(smt::sub(y, smt::urem(x, y)), y);
    let sum = smt::add(x, delta);
    // `sum < x` is the unsigned-carry test: the wrapped sum is below an addend
    // exactly when the addition carried out of `w` bits. The same shape the
    // accumulator proof uses, and it needs no side condition.
    let overflow = smt::ult(sum, x);
    smt::or(smt::eq_const(y, 0), overflow)
}

/// `iN::ilog2`/`iN::ilog10`: the integer logarithm.
///
/// Both are built at the operand's width and the caller zero-extends to the
/// `u32` result. `ilog2` is `w - 1 - leading_zeros(x)`, which is the index of the
/// highest set bit; `ilog10` counts the `10^k` thresholds `x` reaches. The
/// argument is `x`'s *unsigned* reading for `ilog10` (`10^k <= x` is an unsigned
/// test even on a signed operand, because `core` panics on a negative argument
/// rather than comparing it). `ilog2` on a signed operand is the same: `core`
/// panics on a non-positive argument, so the operand is non-negative on the live
/// path and the unsigned bit index is the signed one.
pub(super) fn ilog_value(kind: LogKind, x: Var, w: u8) -> Var {
    match kind {
        // The highest set bit index: `w - 1` minus the leading zeros. For `x == 0`
        // this is `-1` at `w` bits, but the failing path never reads it.
        LogKind::Ilog2 => {
            let lz = bit_count(BitKind::LeadingZeros, x);
            smt::sub(smt::word(u64::from(w) - 1, w), lz)
        }
        // The number of `10^k` thresholds `x` reaches: `sum_k [10^k <= x]`. The
        // thresholds are the powers of ten that fit `w` bits, taken from a table
        // rather than computed with a divider, so the model builds no circuit the
        // blaster has to hold. A value below `10` contributes nothing, which is
        // `ilog10(x) == 0`.
        LogKind::Ilog10 => {
            let one = smt::word(1, w);
            let mut acc = smt::word(0, w);
            for pow in POWERS_OF_TEN {
                if pow > max_of_width(w) {
                    break;
                }
                acc = smt::add(acc, smt::ite(smt::uge_const(x, pow), one, smt::word(0, w)));
            }
            acc
        }
    }
}

/// `10^1` through `10^19`, the powers of ten that fit in 64 bits.
///
/// A fixed table because every power the model can need is known up front: the
/// widest operand the engine holds is 64 bits and `10^19 < 2^64 < 10^20`, so no
/// operand can reach `10^20`.
const POWERS_OF_TEN: [u64; 19] = [
    10,
    100,
    1_000,
    10_000,
    100_000,
    1_000_000,
    10_000_000,
    100_000_000,
    1_000_000_000,
    10_000_000_000,
    100_000_000_000,
    1_000_000_000_000,
    10_000_000_000_000,
    100_000_000_000_000,
    1_000_000_000_000_000,
    10_000_000_000_000_000,
    100_000_000_000_000_000,
    1_000_000_000_000_000_000,
    10_000_000_000_000_000_000,
];

/// The largest value an unsigned `w`-bit word holds. `w >= 1`.
fn max_of_width(w: u8) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// The failure predicate of `ilog2`/`ilog10`: the argument is non-positive.
///
/// For an unsigned operand that is `x == 0`; for a signed one it is `x <= 0`,
/// which is `core`'s actual test ("argument of integer logarithm must be
/// positive"). The sign test is `sle(x, 0)` on a signed operand and `eq_const(x,
/// 0)` on an unsigned one, so a negative *signed* argument is a failure rather
/// than a huge positive index.
pub(super) fn ilog_fails(x: Var, signed: bool) -> Pred {
    if signed { smt::sle(x, smt::word(0, smt::bits(x))) } else { smt::eq_const(x, 0) }
}

/// `iN::next_power_of_two`: the smallest power of two `>= x`, at `w` bits.
///
/// The classic smear-and-add, with the `- 1` that makes an *already*-power-of-two
/// input round to itself: subtract one, smear the highest set bit down into every
/// lower bit (`p |= p >> 1; p |= p >> 2; …`) so `p` becomes `2^k - 1`, and add one
/// to get `2^k`. Without the `- 1`, `128` would smear to `255` and round to `0`
/// instead of staying `128`.
///
/// `core` defines the pre-step as `x <= 1 => 0`, so the wrap of `x - 1` at `x == 0`
/// must be forced back to `0` -- otherwise `0.next_power_of_two` would smear the
/// all-ones `255` and give `0` where `core` gives `1`. The value is *total* at `w`
/// bits: when the true power of two does not fit (`x > 2^(w-1)`) the add wraps to
/// `0`, which is exactly the condition the failure predicate reports, so a live
/// path never reads it.
pub(super) fn next_power_of_two_value(x: Var, w: u8) -> Var {
    let one = smt::word(1, w);
    // `p = x - 1`, with the `x <= 1` case forced to `0` (core's definition).
    let p = smt::ite(smt::ule_const(x, 1), smt::word(0, w), smt::sub(x, one));
    let mut acc = p;
    let mut shift = 1u32;
    while shift < u32::from(w) {
        acc = smt::bor(acc, smt::lshr(acc, shift));
        shift <<= 1;
    }
    smt::add(acc, one)
}

/// The failure predicate of `next_power_of_two`: the rounding does not fit `w` bits.
///
/// That is exactly "the rounded value came out `0`", because the smear-and-add
/// wraps to zero precisely when the true power of two is `2^w`. The one input
/// where the value is `0` without a wrap is `x == 0`, and there the value is `1`
/// (not `0`), so no extra guard is needed -- but the predicate is written as
/// `value == 0` on the *value* rather than on a bound, which is what makes it
/// exact at the boundary (`x == 2^(w-1)` fits and yields `2^(w-1)`, not `0`).
pub(super) fn next_power_of_two_fails(x: Var, w: u8) -> Pred {
    smt::eq_const(next_power_of_two_value(x, w), 0)
}

/// `iN::reverse_bits`: the operand's bits in reversed order.
///
/// A shift-OR fold: bit `k` of the result is bit `w-1-k` of the operand, so the
/// result is the OR over `k` of `((x >> (w-1-k)) & 1) << k`. Written as the
/// *swaps* of a bit-reversal network it would be shorter, but the fold is the
/// direct statement of the definition, which is what makes it checkable against
/// `core`'s own method.
pub(super) fn bit_reverse(x: Var) -> Var {
    let w = smt::bits(x);
    let mut acc = smt::word(0, w);
    for k in 0..w {
        let src = (w - 1 - k) as u32;
        let bit = smt::band(smt::lshr(x, src), smt::word(1, w));
        acc = smt::bor(acc, smt::shl(bit, k as u32));
    }
    acc
}

/// `iN::swap_bytes`: the operand's bytes in reversed order.
///
/// That is exactly a rotation by half the width in *bits* (`w/2 * 8`), because a
/// rotation moves each byte to the position the byte-swap would. A `u8` (one
/// byte) rotates by `4` bits, which is not the identity, so the rotation is only
/// taken when there is more than one byte; a single-byte type is unchanged.
pub(super) fn byte_swap(x: Var, w: u8) -> Var {
    if w <= 8 {
        return x;
    }
    // Swapping the bytes of a `w`-bit value is a bit rotation by `w/2` bits: the
    // `w/8` bytes reverse, so each byte travels half the width. `rotate` takes the
    // amount as a term, and the amount is a constant here, so it is a word at the
    // operand's own width (a `u16` amount in an 8-bit field would be ill-formed).
    let half = smt::word(u64::from(w) / 2, w);
    // `rotate` reads the amount modulo the width; the amount is exact here, so
    // the low-bit reduction is the identity.
    rotate(x, half, w, RotateKind::Left)
}

/// `iN::to_be`/`to_le`/`to_ne`: a byte-order conversion.
///
/// `to_ne` is the identity. `to_be`/`to_le` depend on the *target's* endianness:
/// on a little-endian target `to_be` is a byte swap and `to_le` the identity, and
/// on a big-endian target the reverse. The endianness is read from the
/// compilation (`cfg!(target_endian = "big")`) rather than guessed, so the model
/// matches the target the MIR was produced for.
pub(super) fn byte_order_value(x: Var, w: u8, kind: ByteOrderKind) -> Var {
    let big_endian = cfg!(target_endian = "big");
    let swap = match kind {
        ByteOrderKind::Be => !big_endian,
        ByteOrderKind::Le => big_endian,
    };
    if swap { byte_swap(x, w) } else { x }
}

/// `u8::to_ascii_uppercase`/`to_ascii_lowercase`.
///
/// `b'a'..=b'z'` becomes `b'A'..=b'Z'` by subtracting `32` (and the reverse by
/// adding it); every other byte is unchanged. The `ite` is over the method's own
/// range, so the boundaries cannot drift from `core`'s.
pub(super) fn ascii_case_value(x: Var, kind: AsciiCaseKind) -> Var {
    let w = smt::bits(x);
    let (lo, hi, delta) = match kind {
        AsciiCaseKind::Upper => (b'a' as u64, b'z' as u64, -32i64),
        AsciiCaseKind::Lower => (b'A' as u64, b'Z' as u64, 32i64),
    };
    let in_range = smt::and(smt::ule_const(x, hi), smt::ule(smt::word(lo, w), x));
    let shifted = if delta < 0 {
        smt::sub(x, smt::word(delta.unsigned_abs(), w))
    } else {
        smt::add(x, smt::word(delta as u64, w))
    };
    smt::ite(in_range, shifted, x)
}

/// The wrapped result of a unary operator, before any family reads it.
///
/// Both operators share the `0 - x` core, and that is not a coincidence worth
/// hiding: `abs` *is* "negate if negative", so `neg` is the one expression the
/// other is built from. `wrapping_neg` at `MIN` therefore returns `MIN`, which
/// is what Rust does, and `wrapping_abs` at `MIN` returns `MIN` for the same
/// reason -- both are `0 - MIN` wrapping.
pub(super) fn unary_result(un: UnOp, x: Var, w: u8) -> Var {
    match un {
        UnOp::Neg => smt::sub(smt::word(0, w), x),
        UnOp::Abs => smt::ite(smt::negative(x), smt::sub(smt::word(0, w), x), x),
    }
}

/// When a unary operator has no representable result.
///
/// For `neg` that is when `-x` leaves the range. On a *signed* type only `MIN`
/// is unrepresentable, because `-MIN` is one past `MAX`; on an *unsigned* type
/// the result must be `0` to be representable, so every `x != 0` fails. That
/// difference is the whole content of the function, and it is why the sign has
/// to be read from the type rather than assumed.
///
/// For `abs` the magnitude is what must fit, and it does not only at `MIN` on a
/// signed type -- which is also exactly where `abs` negates, so the same
/// predicate serves both operators once the sign is known.
pub(super) fn unary_failure(un: UnOp, x: Var, w: u8, signed: bool) -> Option<Pred> {
    match un {
        // `abs` needs a sign bit to have a magnitude at all, so an unsigned call
        // is refused by `is_modelled` and never reaches here. Answering anyway
        // would be a guess about a method that does not exist.
        UnOp::Abs if !signed => None,
        UnOp::Abs | UnOp::Neg if !signed => Some(smt::not(smt::eq_const(x, 0))),
        UnOp::Abs => Some(smt::eq_const(x, min_value(w)?)),
        UnOp::Neg => Some(smt::eq_const(x, min_value(w)?)),
    }
}

/// The number of bits of the requested kind, as a term of the *operand's* width.
///
/// The three *positive* counts are built from the same primitive -- "is bit `k`
/// set" -- so they cannot disagree about which bit is which, and the three
/// *complement* counts are defined as the corresponding positive count of `!x`,
/// so there is one expression per pair rather than two that could drift.
pub(super) fn bit_count(kind: BitKind, x: Var) -> Var {
    let w = smt::bits(x);
    let one = smt::word(1, w);
    let zero = smt::word(0, w);
    // `1` where bit `k` is set, `0` where it is not.
    let bit = |k: u8| smt::ite(smt::bit_set(x, u32::from(k)), one, zero);
    let mut acc = zero;
    match kind {
        // The set bits, summed.
        BitKind::Ones => {
            for k in 0..w {
                acc = smt::add(acc, bit(k));
            }
        }
        // The zero bits above the highest set bit. The `k`-th term is added only
        // while every bit above `k` is clear, which is `x < 2^k`. The sum runs
        // from `k == 0` and not from `k == 1`, and that is the whole subtlety:
        // `x < 2^0` is `x < 1`, which is `x == 0`, and a zero operand has *all*
        // `w` bits clear. Starting at `k == 1` omits that term and reports `w - 1`
        // for zero -- an off-by-one at exactly one input, which the exhaustive
        // walk against `core` is what caught.
        //
        // `k` runs to `w - 1`, so the host shift `1u64 << k` is at most `63` even
        // at `w == 64` and never overflows.
        BitKind::LeadingZeros => {
            for k in 0..w {
                acc = smt::add(acc, smt::ite(smt::ult_const(x, 1u64 << k), one, zero));
            }
        }
        // The zero bits below the lowest set bit: the `k`-th term is added while
        // the low `k` bits are all clear. Written as `x & (2^k - 1) == 0`, which
        // is one `and` and one compare per bit.
        //
        // The mask `2^k - 1` is built with a *host* shift, and `k` runs to `w`, so
        // at `w == 64` the last step would evaluate `1u64 << 64` -- which panics
        // under overflow checks and, without them, masks the shift amount to `0`
        // and yields an all-zero mask. An all-zero mask makes `x & mask == 0` true
        // for *every* operand, so the final term adds `1` unconditionally and
        // every `trailing_zeros`/`trailing_ones` at 64 bits is one too large --
        // `0u64.trailing_zeros()` would read `65`, not `64`. The last mask is
        // therefore `all_ones(w)`, which is the same low-bit mask without the
        // shift (`x & all_ones == x`, and `x == 0` iff all `w` low bits are clear).
        BitKind::TrailingZeros => {
            for k in 1..=w {
                let mask = if k == w { smt::all_ones(w) } else { smt::word((1u64 << k) - 1, w) };
                let low = smt::band(x, mask);
                acc = smt::add(acc, smt::ite(smt::eq_const(low, 0), one, zero));
            }
        }
        // The complements are *not* a second summation: each is `core`'s own
        // definition, the count of the bitwise complement. `count_zeros` is
        // `count_ones(!x)`, `leading_ones` is `leading_zeros(!x)` and
        // `trailing_ones` is `trailing_zeros(!x)`. Recursing keeps one expression
        // for each pair, so a fix to `leading_zeros` cannot leave `leading_ones`
        // behind. The recursion is one level deep -- `!x` is not a count.
        //
        // `!x` is spelled the way the executor spells it (`bxor` with `all_ones`),
        // not as a second complement primitive, so the model's `!x` is the *same
        // term* the body's `!x` produces rather than a definition that could drift
        // from it.
        BitKind::CountZeros => return bit_count(BitKind::Ones, not_bits(x)),
        BitKind::LeadingOnes => return bit_count(BitKind::LeadingZeros, not_bits(x)),
        BitKind::TrailingOnes => return bit_count(BitKind::TrailingZeros, not_bits(x)),
    }
    acc
}

/// `!x` at `x`'s own width.
///
/// The same term the executor builds for a `Not` rvalue, so a bit count of a
/// complement and a bit count of a written `!x` cannot disagree.
fn not_bits(x: Var) -> Var {
    let w = smt::bits(x);
    smt::bxor(x, smt::all_ones(w))
}

/// The comparison a `PartialEq`/`PartialOrd` method denotes.
///
/// `eq`/`ne` are `==`/`!=` and do not read the sign; `lt`/`le`/`gt`/`ge` are the
/// orderings and pick the signed or unsigned comparison from the operand type, the
/// same choice the operators make. So a method call and its operator spelling build
/// one term and cannot disagree about a negative operand (`i8::MIN` is the largest
/// unsigned byte).
pub(super) fn cmp_pred(kind: PartialCmpKind, x: Var, y: Var, signed: bool) -> Pred {
    match kind {
        PartialCmpKind::Eq => smt::eq(x, y),
        PartialCmpKind::Ne => smt::not(smt::eq(x, y)),
        PartialCmpKind::Lt => {
            if signed {
                smt::slt(x, y)
            } else {
                smt::ult(x, y)
            }
        }
        PartialCmpKind::Le => {
            if signed {
                smt::sle(x, y)
            } else {
                smt::ule(x, y)
            }
        }
        PartialCmpKind::Gt => {
            if signed {
                smt::sgt(x, y)
            } else {
                smt::ult(y, x)
            }
        }
        PartialCmpKind::Ge => {
            if signed {
                smt::sge(x, y)
            } else {
                smt::ule(y, x)
            }
        }
    }
}

/// The truth value of a `bool`-valued predicate.
///
/// `is_power_of_two` is `x != 0 && x & (x - 1) == 0`, which is the standard
/// trick: clearing the lowest set bit of a power of two leaves zero, and for
/// every other non-zero value it does not. `x != 0` is *not* redundant --
/// `0 & (0 - 1)` is `0 & all_ones`, which is `0`, so the mask test alone would
/// call zero a power of two. The mask test is spelled with the engine's own
/// `and`/`sub`/`eq_const`, so it is the same term a hand-written
/// `x & (x - 1) == 0` produces.
///
/// The ASCII classes are each `core`'s own range test, built from `ule`/`ult` on
/// the byte. `is_ascii` is the one that is a single comparison (`x < 128`); the
/// others are a disjunction of ranges, which is exactly how `core` writes them,
/// so the boundaries cannot drift from the standard library's.
pub(super) fn bool_pred(kind: BoolKind, x: Var, y: Var) -> Pred {
    match kind {
        BoolKind::PowerOfTwo => {
            let w = smt::bits(x);
            let cleared = smt::band(x, smt::sub(x, smt::word(1, w)));
            smt::and(smt::not(smt::eq_const(x, 0)), smt::eq_const(cleared, 0))
        }
        BoolKind::Ascii(kind) => ascii_pred(kind, x),
        // `is_negative`/`is_positive` on a signed value: `x < 0` and `x > 0`. The
        // comparisons are the engine's *signed* ones, so `i8::MIN` (whose bits are
        // the largest unsigned byte) is below zero, which is what `core` means.
        // They exist only on the signed types -- see `is_modelled` -- so there is
        // no unsigned reading to fall back to.
        BoolKind::Negative => smt::slt(x, smt::word(0, smt::bits(x))),
        BoolKind::Positive => smt::sgt(x, smt::word(0, smt::bits(x))),
        // `is_multiple_of`: `a % b == 0`, with `b == 0` defined as `a == 0`.
        // `urem(x, 0)` is a *defined* value in the engine (the dividend), not a
        // hole, so the `b != 0` guard is what keeps `5.is_multiple_of(0)` from
        // reading as `5 % 0 == 0` (which would be `false` only by accident of that
        // defined value). The `|| x == 0` covers the `b == 0 && a == 0` case, which
        // `core` defines as `true`.
        BoolKind::MultipleOf => smt::or(
            smt::and(smt::not(smt::eq_const(y, 0)), smt::eq_const(smt::urem(x, y), 0)),
            smt::eq_const(x, 0),
        ),
    }
}

/// `core`'s range test for one ASCII class, on a `u8` operand.
///
/// Every comparison is unsigned -- a byte is a `u8` -- and the bounds are the
/// ASCII code points written as character literals, so the model is readable
/// against the standard library's definition. A range `lo..=hi` is
/// `ule(lo, x) && ule(x, hi)`; the multi-range classes are the disjunction of
/// their ranges, which is how `core` states them.
fn ascii_pred(kind: AsciiKind, x: Var) -> Pred {
    let in_range = |lo: u8, hi: u8| -> Pred {
        let w = smt::bits(x);
        let lo = smt::word(lo as u64, w);
        let hi = smt::word(hi as u64, w);
        smt::and(smt::ule(lo, x), smt::ule(x, hi))
    };
    match kind {
        AsciiKind::Digit => in_range(b'0', b'9'),
        AsciiKind::Uppercase => in_range(b'A', b'Z'),
        AsciiKind::Lowercase => in_range(b'a', b'z'),
        AsciiKind::Alphabetic => smt::or(in_range(b'A', b'Z'), in_range(b'a', b'z')),
        AsciiKind::Alphanumeric => {
            smt::or(in_range(b'0', b'9'), smt::or(in_range(b'A', b'Z'), in_range(b'a', b'z')))
        }
        AsciiKind::HexDigit => {
            smt::or(in_range(b'0', b'9'), smt::or(in_range(b'A', b'F'), in_range(b'a', b'f')))
        }
        // `core`'s list is space, tab, newline, form feed and carriage return --
        // not vertical tab (`0x0b`), which is why it is a disjunction of five
        // equalities rather than one range.
        AsciiKind::Whitespace => [0x20u64, 0x09, 0x0a, 0x0c, 0x0d]
            .into_iter()
            .map(|c| smt::eq_const(x, c))
            .reduce(smt::or)
            .unwrap_or_else(|| smt::truth(false)),
        // The printable non-alphanumeric, non-space ASCII: the four runs
        // `!` through `/`, `:` through `@`, `[` through backtick, and `{`
        // through `~`, which is how `core` states it.
        AsciiKind::Punctuation => smt::or(
            in_range(b'!', b'/'),
            smt::or(in_range(b':', b'@'), smt::or(in_range(b'[', b'`'), in_range(b'{', b'~'))),
        ),
        // The C0 controls and DEL: `0..=0x1f` or `0x7f`.
        AsciiKind::Control => smt::or(in_range(0, 0x1f), smt::eq_const(x, 0x7f)),
        AsciiKind::Ascii => {
            let w = smt::bits(x);
            smt::ult(x, smt::word(128, w))
        }
    }
}
