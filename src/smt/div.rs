//! Division: exact, restoring, and total (`y == 0` has a defined value).

use crate::smt::ops::{
    add, all_ones, and, ashr, band, bor, bxor, const_of, eq, eq_const, iff, ite, lshr, negative,
    not, shl, sub, ule, word,
};
use crate::smt::term::{Var, bits};

/// `x / c` and `x % c` for a constant `c` whose magnitude is a power of two.
///
/// This exists because the *signed* divider is a BDD wall at 64 bits, and it is not the
/// divider that costs -- the unsigned `divmod` blasts a constant divisor in milliseconds.
/// The cost is the sign fixup in [`sdivmod`]: it negates and selects on a 64-bit value
/// whose bits are the divider's symbolic output, which is the shape that blows the
/// diagram up. Measured on the pinned-quotient query, `udiv(x, 2)` at 64 bits is 47ms and
/// `sdiv(x, 2)` is 9.3 seconds, so a signed `a / 2` -- the shape that actually appears in
/// code -- was reported `incomplete`.
///
/// Dividing by `2^k` needs neither of those. On the positive side it is a shift. On the
/// negative side it is a shift after adding `2^k - 1`, which turns truncation toward zero
/// into a floor: `trunc(x / 2^k) == floor((x + (2^k - 1 if x < 0 else 0)) / 2^k)`, and an
/// arithmetic shift *is* that floor. The bias is `(2^k - 1)` masked by the sign, and the
/// sign mask is the sign bit replicated, which is one arithmetic shift by `w - 1`.
///
/// So the whole thing is constant shifts, a `band`, an `add`, a `sub` and (for a negative
/// `c`) a negation -- no divider, no `ite` over a symbolic value. The remainder is
/// `x - q * 2^k`, and it needs no sign fixup at all: `x % -c == x % c`, because a
/// remainder takes the dividend's sign.
///
/// `|c| >= 2` is required, and that is what makes this safe to use rather than merely
/// fast: `MIN / c` is representable for every such `c`, so this path can never disagree
/// with the overflow the signed divider reports. `|c| == 1` is left out on purpose --
/// `x / -1` overflows at `MIN` and is the one constant where the general path's explicit
/// handling is wanted -- and `c == 0` is a different obligation entirely.
pub fn sdivmod_pow2(x: Var, c: i128, w: u8) -> Option<(Var, Var)> {
    let d = c.unsigned_abs();
    if d < 2 || !d.is_power_of_two() {
        return None;
    }
    let k = d.trailing_zeros();
    if k >= u32::from(w) {
        return None;
    }
    // `d <= 2^(w-1)` for any representable `c`, so `d - 1` fits in `w` bits.
    let mask = word((d - 1) as u64, w);
    // All-ones when `x` is negative, zero otherwise: the sign bit replicated across
    // the word by one arithmetic shift.
    let sign_mask = ashr(x, u32::from(w) - 1);
    let biased = add(x, band(sign_mask, mask));
    // `trunc(x / |c|)`. The remainder is built from *this* and not from the sign-fixed
    // quotient: `x % c == x % |c|` for every `c`, since a remainder takes the dividend's
    // sign, so negating first would flip it.
    let magnitude_quotient = ashr(biased, k);
    let quotient = if c < 0 { sub(word(0, w), magnitude_quotient) } else { magnitude_quotient };
    let remainder = sub(x, shl(magnitude_quotient, k));
    Some((quotient, remainder))
}

/// `x / 2^k` and `x % 2^k`, *unsigned*, as a logical shift and a mask.
///
/// The unsigned twin of [`sdivmod_pow2`], and it is simpler for the reason the signed one
/// is expensive: there is no sign to fix up. Truncating division of an unsigned value by
/// `2^k` *is* the logical shift `x >> k`, and the remainder is the low `k` bits, `x &
/// (2^k - 1)`. No divider, no bias, no negation -- two operators.
///
/// This exists because the general [`divmod`] blasts a restoring divider whose term is
/// ~`2 * w` deep, and an obligation that reads a *symbolic* dividend through it is refused
/// for the size of the diagram: `requires: n <= 1000; n / 4` at `u64` was `incomplete` in
/// ~0.9 s, while the same body with a signed `n` was already decided by the signed fast
/// path. The shift identity costs a handful of terms.
///
/// `d >= 2` is required rather than `d >= 1`, matching [`sdivmod_pow2`]. It is a
/// convenience and not a soundness need -- `x / 1` and `x % 1` are `x` and `0` for any
/// unsigned `x`, with no overflow to worry about -- and leaving `1` to the general path
/// keeps the two functions' guards identical. `d == 0` is excluded by the power-of-two
/// test, so a division by zero never reaches here.
pub fn udivmod_pow2(x: Var, d: u64, w: u8) -> Option<(Var, Var)> {
    if d < 2 || !d.is_power_of_two() {
        return None;
    }
    let k = d.trailing_zeros();
    if k >= u32::from(w) {
        return None;
    }
    // `d <= 2^(w-1)` for any `d` that fits in `w` bits, so `d - 1` is a `w`-bit mask.
    Some((lshr(x, k), band(x, word(d - 1, w))))
}

/// `x / y` and `x % y`, unsigned, as a *restoring divider* built from the
/// operators the engine already has.
///
/// Division used to be absent from the vocabulary, which meant a frontend reading
/// real code had to refuse `a / b` -- and the MIR frontend does refuse what it
/// cannot model. But division is not actually out of reach: a restoring divider
/// is nothing but shifts by constants, a subtract, a compare and a select, all of
/// which are here. Building it costs `w` steps and `O(w)` terms, and it is exact,
/// so a proof that goes through it is a real proof about `a / b`.
///
/// Two cases, and the split is what keeps it sound. If `y` has its top bit set
/// then `x < 2^w <= 2y`, so the quotient is 0 or 1 and the remainder is `x` or
/// `x - y`. Otherwise `y < 2^(w-1)`, so a running remainder that stays below `y`
/// can be doubled without losing its top bit -- which is exactly what the
/// restoring loop needs, and exactly what would break if the wide case were run
/// through the same loop.
///
/// `y == 0` is given a defined result rather than being left as a trap: the
/// quotient is all ones and the remainder is `x`. That keeps the function total,
/// which matters because an undefined operation in a verifier is a hole. Callers
/// that want Rust's panic on division by zero must state `y != 0` -- and the MIR
/// frontend does, because `rustc` emits that assert for them.
pub fn divmod(x: Var, y: Var) -> (Var, Var) {
    let w = bits(x);
    // Two literals divide to two literals. The restoring loop below is *exact*, so
    // this is not a shortcut past the semantics -- it is the same answer the loop
    // computes, reached without building `w` stages of adder and mux. That matters
    // because the loop is what makes the query too big to *pose* when nothing about
    // it is unknown: `-7 / 3` under `requires: a == -7` is a query with no symbolic
    // input at all, and it was reported `Unknown` purely for the size of its own
    // circuit. `y == 0` keeps the same defined result as the general path.
    if let (Some(xv), Some(yv)) = (const_of(x), const_of(y)) {
        let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
        let xv = xv & mask;
        let yv = yv & mask;
        if yv == 0 {
            return (all_ones(w), word(xv, w));
        }
        return (word(xv / yv, w), word(xv % yv, w));
    }
    if w == 1 {
        // 1-bit: for a nonzero divisor the quotient is `x & y` and the remainder
        // is `x & !y`. The `y == 0` case still has to go through the same
        // definition as every other width, or this fast path would disagree with
        // the general one at exactly the input the contract calls out.
        let y_zero = eq_const(y, 0);
        let q = ite(y_zero, all_ones(1), band(x, y));
        let r = ite(y_zero, x, band(x, bxor(y, all_ones(1))));
        return (q, r);
    }
    let zero = word(0, w);
    let one = word(1, w);
    // Does `y` have its top bit set?
    let top = word(1u64 << (w - 1), w);
    let y_top_set = not(eq_const(band(y, top), 0));
    let y_zero = eq_const(y, 0);

    // Wide divisor: quotient is 0 or 1.
    let ge = ule(y, x);
    let q_wide = ite(ge, one, zero);
    let r_wide = ite(ge, sub(x, y), x);

    // Narrow divisor: the restoring loop. The remainder stays below `y`, so
    // `rem << 1` cannot lose a bit.
    let mut rem = zero;
    let mut quot = zero;
    let mut i = w;
    while i > 0 {
        i -= 1;
        let bit = band(lshr(x, i as u32), one);
        rem = bor(shl(rem, 1), bit);
        let enough = ule(y, rem);
        rem = ite(enough, sub(rem, y), rem);
        quot = ite(enough, bor(quot, word(1u64 << i, w)), quot);
    }

    let q = ite(y_zero, all_ones(w), ite(y_top_set, q_wide, quot));
    let r = ite(y_zero, x, ite(y_top_set, r_wide, rem));
    (q, r)
}

/// `x / y`, unsigned. See [`divmod`] for the semantics, including `y == 0`.
pub fn udiv(x: Var, y: Var) -> Var {
    divmod(x, y).0
}

/// `x % y`, unsigned. See [`divmod`] for the semantics, including `y == 0`.
pub fn urem(x: Var, y: Var) -> Var {
    divmod(x, y).1
}

/// Interpret the low `w` bits of `v` as a two's-complement signed value.
///
/// Used only by the constant path of [`sdivmod`]; the symbolic path never needs it
/// because the sign lives in the bit pattern and the circuits handle it.
fn signed_value(v: u64, w: u8) -> i128 {
    let masked = if w >= 64 { v } else { v & ((1u64 << w) - 1) };
    if w >= 64 {
        masked as i64 as i128
    } else if masked & (1u64 << (w - 1)) != 0 {
        masked as i128 - (1i128 << w)
    } else {
        masked as i128
    }
}

/// `x / y` and `x % y`, *signed*, two's complement, truncating toward zero.
///
/// The unsigned divider computes a non-negative quotient from non-negative
/// operands, so the signed case reduces to it once the operands are made
/// non-negative and the signs of the results are put back. Rust truncates toward
/// zero, so the remainder takes the *dividend's* sign.
///
/// The overflow case, `MIN / -1`, is given a defined value -- `MIN`, matching the
/// wrapping result Rust would produce if the operation were unchecked -- rather
/// than being left as a hole. rustc guards it with its own `assert`, so a path
/// that reaches the division with that pair is already a reported panic; defining
/// it keeps the function total, exactly as `y == 0` is handled. `-1` is a
/// nonzero divisor here, so the two holes are independent.
pub fn sdivmod(x: Var, y: Var) -> (Var, Var) {
    let w = bits(x);
    // Two literals divide to two literals, signed and truncating toward zero --
    // Rust's own `/` and `%` on `i128`, which is exact for every width the engine
    // models. The general path below is the definition; this is that definition
    // reached without building the magnitudes, the divider and the sign fixups.
    // Without it a *fully literal* query such as `-7 / 3` still builds the whole
    // circuit, and the circuit is what gets the query refused for size rather than
    // for anything being unknown. The three special cases are the general path's:
    // `y == 0` is all-ones with the dividend as remainder, and `MIN / -1` is `MIN`.
    if let (Some(xv), Some(yv)) = (const_of(x), const_of(y)) {
        let sx = signed_value(xv, w);
        let sy = signed_value(yv, w);
        if sy == 0 {
            return (all_ones(w), x);
        }
        let min = -(1i128 << (w - 1));
        if sx == min && sy == -1 {
            return (word(1u64 << (w - 1), w), word(0, w));
        }
        // Mask before `word`: a negative quotient is a full-width two's-complement
        // pattern, and `word` rejects a value that does not fit its width -- the
        // check that catches a caller's modelling mistake. The pattern is the
        // answer here, so it is narrowed to the width it denotes rather than
        // handed over un-masked.
        let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
        let q = (sx / sy) as u64 & mask;
        let r = (sx % sy) as u64 & mask;
        return (word(q, w), word(r, w));
    }
    let zero = word(0, w);
    let nx = negative(x);
    let ny = negative(y);
    // Magnitudes as unsigned values. Negating `MIN` wraps back to `MIN`, whose
    // bit pattern *is* the magnitude `2^(w-1)`, so the plain wrapping subtract
    // is already the right magnitude for every input.
    let ax = ite(nx, sub(zero, x), x);
    let ay = ite(ny, sub(zero, y), y);
    let (q, r) = divmod(ax, ay);
    // Truncation toward zero: the quotient is negative when the signs differ,
    // and the remainder takes the *dividend's* sign. Getting the remainder's
    // sign backwards is a wrong value, not a weak proof -- `-127 % 3` is `-1`,
    // and `1` is a different number.
    let q = ite(iff(nx, ny), q, sub(zero, q));
    let r = ite(nx, sub(zero, r), r);
    // `y == 0` is given the same defined value as the unsigned divider: the
    // quotient is all ones and the remainder is the dividend. The unsigned
    // `divmod` already does that, but its inputs here are *magnitudes*, so the
    // remainder would come back as `|x|` and the sign fixup above would turn it
    // into `-x`. Overriding both explicitly keeps the signed zero case equal to
    // the unsigned one rather than one sign away from it.
    let is_zero = eq(y, zero);
    let q = ite(is_zero, all_ones(w), q);
    let r = ite(is_zero, x, r);
    // `MIN / -1` wraps to `MIN` with remainder 0; select it explicitly.
    let min = word(1u64 << (w - 1), w);
    let minus_one = all_ones(w);
    let overflow = and(eq(x, min), eq(y, minus_one));
    (ite(overflow, min, q), ite(overflow, zero, r))
}

/// `x / y`, signed. See [`sdivmod`].
pub fn sdiv(x: Var, y: Var) -> Var {
    sdivmod(x, y).0
}

/// `x % y`, signed. See [`sdivmod`].
pub fn srem(x: Var, y: Var) -> Var {
    sdivmod(x, y).1
}
