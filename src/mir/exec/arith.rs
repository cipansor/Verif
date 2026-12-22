//! Binary operations and their exact overflow predicates.

use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::BinOp;
use crate::smt;
use crate::smt::{Pred, Var};

/// Which of the engine's three shifts a MIR `Shl`/`Shr` means.
///
/// The operand's signedness decides what `Shr` means, and the engine needs it
/// stated rather than guessed, so it is read from the type.
fn shift_kind(op: BinOp, signed: bool) -> smt::Shift {
    match (op, signed) {
        (BinOp::Shl, _) => smt::Shift::Left,
        (_, true) => smt::Shift::ArithmeticRight,
        (_, false) => smt::Shift::LogicalRight,
    }
}

/// Apply a binary operator, respecting the destination width.
///
/// The operand's signedness is *in* the operand -- `Val::Sym(word, sign)` -- not
/// a parameter, which is the point of the type. It used to be a bare `bool` the
/// caller looked up separately, and a caller that looked it up wrong (or not at
/// all) turned `0 < a` on an `i8` into an unsigned comparison, under which
/// `i8::MIN` is the largest value. A wrong signedness is not a missed proof but a
/// wrong branch, so the sign has to travel with the bits it describes.
pub(super) fn eval_binary(op: BinOp, a: Val, b: Val, width: Option<u8>) -> Val {
    // rustc gives both operands of a binary op the same type, so one sign serves
    // both. It is taken from the left, matching how the operand type is chosen.
    //
    // `Some(signed)` only when the sign was actually read. `None` is not
    // "unsigned": the signedness-sensitive operators below refuse it rather than
    // pick a meaning. The operators that do not read the sign (`+`, `&`, `==`)
    // proceed, because for them the sign is genuinely irrelevant.
    let signed = match a {
        Val::Sym(_, sign) => sign.known(),
        // A comparison of two `bool`s (`p == q`) has no integer sign to use, and
        // the arms below handle it before any sign is read. Anything else here
        // has no bit-vector at all and returns `Unknown` below.
        _ => Some(false),
    };
    match op {
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let (x, y) = match (a, b) {
                (Val::Sym(x, _), Val::Sym(y, _)) => (x, y),
                (Val::Bool(x), Val::Bool(y)) => {
                    return Val::Bool(match op {
                        BinOp::Eq => smt::iff(x, y),
                        BinOp::Ne => smt::xor(x, y),
                        _ => return Val::Unknown,
                    });
                }
                _ => return Val::Unknown,
            };
            // `==`/`!=` do not read the sign -- two bit patterns are equal or
            // not regardless of how they are read -- so they are answered before
            // the sign is required. The relational four do read it, and refuse
            // when it was not printed: `<` on an `i8` is not `<` on a `u8`, and
            // the unsigned form calls `-1` the largest value. A wrong choice is
            // not a missed proof but a wrong branch, which is a wrong answer.
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                return Val::Bool(match op {
                    BinOp::Eq => smt::eq(x, y),
                    _ => smt::not(smt::eq(x, y)),
                });
            }
            let Some(signed) = signed else { return Val::Unknown };
            Val::Bool(match op {
                BinOp::Lt if signed => smt::slt(x, y),
                BinOp::Le if signed => smt::sle(x, y),
                BinOp::Gt if signed => smt::sgt(x, y),
                BinOp::Ge if signed => smt::sge(x, y),
                BinOp::Lt => smt::ult(x, y),
                BinOp::Le => smt::ule(x, y),
                BinOp::Gt => smt::ult(y, x),
                BinOp::Ge => smt::ule(y, x),
                _ => unreachable!(),
            })
        }
        _ => {
            let (x, y) = match (a, b) {
                (Val::Sym(x, _), Val::Sym(y, _)) => (x, y),
                // Bitwise operators on `bool`. rustc lowers `p && q` to
                // `BitAnd(p, q)` and the OR/XOR forms likewise, so a contract
                // assert whose condition was written with `&&` arrives here as a
                // bitwise op on two booleans. Refusing it would leave the assert
                // unmodelled and the obligation open, which is a coverage hole
                // rather than a wrong answer -- but an avoidable one.
                (Val::Bool(p), Val::Bool(q)) => {
                    return Val::Bool(match op {
                        BinOp::BitAnd => smt::and(p, q),
                        BinOp::BitOr => smt::or(p, q),
                        BinOp::BitXor => smt::xor(p, q),
                        _ => return Val::Unknown,
                    });
                }
                _ => return Val::Unknown,
            };
            if width.is_none() {
                return Val::Unknown;
            }
            // Every arm below is an integer operation whose result has the
            // operand's type, so the result carries the operand's sign. The sign
            // is `Unknown` exactly when the dump did not print it; the arms that
            // do not read it still compute, and the two that do (`Div`/`Rem` and
            // the shifts) refuse below rather than guess.
            let sign = match signed {
                Some(true) => Sign::Signed,
                Some(false) => Sign::Unsigned,
                None => Sign::Unknown,
            };
            Val::Sym(
                match op {
                    BinOp::Add => smt::add(x, y),
                    BinOp::Sub => smt::sub(x, y),
                    BinOp::Mul => smt::mul(x, y),
                    BinOp::BitAnd => smt::band(x, y),
                    BinOp::BitOr => smt::bor(x, y),
                    BinOp::BitXor => smt::bxor(x, y),
                    // Division and remainder go through the engine's restoring
                    // divider, which is exact. `y == 0` has a defined value there,
                    // and rustc's own divide-by-zero assert is what turns that into
                    // a reported panic, so the pair is consistent. A signed operand
                    // needs the *signed* divider: the unsigned one would return a
                    // huge positive quotient for `-7 / 2`, which is a wrong value
                    // and not merely a weaker proof.
                    BinOp::Div | BinOp::Rem => {
                        // A signed operand needs the *signed* divider, and an
                        // unprinted sign is a refusal: the unsigned divider returns a
                        // huge positive quotient for `-7 / 2`, a wrong value rather
                        // than a weaker proof.
                        // A constant power-of-two divisor is a shift, not a division, and
                        // the difference is not a micro-optimisation: the signed divider's
                        // sign fixup is a BDD wall at 64 bits (9.3s for `sdiv(x, 2)` against
                        // 47ms for `udiv(x, 2)`), so `a / 2` on an `i64` was reported
                        // `incomplete`. The constant path is the shift identity and needs no
                        // fixup. `|c| == 1` is deliberately not taken -- `x / -1` overflows at
                        // `MIN` and the general path handles that explicitly -- and it would
                        // be a no-op shift anyway.
                        let Some(w) = width else { return Val::Unknown };
                        if signed == Some(true) {
                            if let Some((q, r)) = smt::const_of(y)
                                .map(|v| as_signed(v, w))
                                .and_then(|c| smt::sdivmod_pow2(x, c, w))
                            {
                                return Val::Sym(
                                    match op {
                                        BinOp::Div => q,
                                        _ => r,
                                    },
                                    sign,
                                );
                            }
                        }
                        // The unsigned twin: a logical shift and a mask, with no sign to
                        // fix up. The general unsigned divider is not the signed one's wall,
                        // but it is still a `2 * w`-deep term, and a *symbolic* dividend
                        // through it is refused for the diagram's size -- `n / 4` on a `u64`
                        // with `n <= 1000` was `incomplete` in ~0.9 s. `d == 1` is left to the
                        // general path so the guard matches the signed branch.
                        if signed == Some(false) {
                            if let Some((q, r)) =
                                smt::const_of(y).and_then(|d| smt::udivmod_pow2(x, d, w))
                            {
                                return Val::Sym(
                                    match op {
                                        BinOp::Div => q,
                                        _ => r,
                                    },
                                    sign,
                                );
                            }
                        }
                        match (signed, op) {
                            (Some(true), BinOp::Div) => smt::sdiv(x, y),
                            (Some(true), BinOp::Rem) => smt::srem(x, y),
                            (Some(false), BinOp::Div) => smt::udiv(x, y),
                            (Some(false), BinOp::Rem) => smt::urem(x, y),
                            // The arm is reached only for `Div`/`Rem` (the outer
                            // `match op` selects it), so `None` is the only other
                            // case and it is a refusal.
                            (None, _) => return Val::Unknown,
                            _ => return Val::Unknown,
                        }
                    }
                    // A *variable* shift amount is a barrel shifter (see
                    // `smt::shift_var`). rustc guards it with `assert(n < w)`
                    // immediately before, so the amount is in range on every path that
                    // reaches here. A constant amount keeps the cheap `Op::Shl` path,
                    // which is also what makes `x << 3` prove without any guard at all.
                    BinOp::Shl | BinOp::Shr => {
                        let Some(w) = width else { return Val::Unknown };
                        // `Shr` is arithmetic on a signed operand and logical on an
                        // unsigned one; an unprinted sign is a refusal, because the
                        // two differ for every negative value.
                        let Some(signed) = signed else { return Val::Unknown };
                        // `evaluate` with no assignment is `Some(k)` for any term that
                        // folds to a constant -- `x >> 1 + 1` reaches here as an add of
                        // two constants -- and `None` for a symbolic amount. Using the
                        // raw-literal `const_of` here classified a folded constant as
                        // symbolic, so the body built a barrel shifter for an amount
                        // rustc knows at compile time and the engine could not decide
                        // the query. A symbolic amount still takes `shift_var` below.
                        match smt::evaluate(y, |_| None) {
                            // A *constant* amount is masked the same way: `x << 8` at
                            // `u8` is `x << 0` in a release build (an out-of-range
                            // constant is a compile error only where the check is on).
                            Some(k) => {
                                let k = k & u64::from(w - 1);
                                let v = match shift_kind(op, signed) {
                                    smt::Shift::Left => smt::shl(x, k as u32),
                                    smt::Shift::LogicalRight => smt::lshr(x, k as u32),
                                    smt::Shift::ArithmeticRight => smt::ashr(x, k as u32),
                                };
                                return Val::Sym(v, sign);
                            }
                            None => {
                                // Rust masks a shift amount to the operand's bit width
                                // when the shift is compiled *without* the overflow check
                                // (`-Coverflow-checks=off`, Cargo's release profile):
                                // `x << n` is `x << (n & (w - 1))`, so `1u8 << 8` is `1`,
                                // not `0`. The check, when rustc does emit it, asserts
                                // `n < w` on every path that reaches the shift, and there
                                // `n & (w - 1) == n` -- so masking is the right model in
                                // both modes, while `shift_var`'s saturating rule (zero,
                                // or sign fill) would disagree with Rust exactly where the
                                // compiler stops checking. Measured before the fix:
                                // `ensures: n != 8 || ret == x` on `x << n` was refuted at
                                // `n == 8` in release, where the compiled function returns
                                // `x`.
                                let mask = smt::word(u64::from(w - 1), smt::bits(y));
                                let amount = smt::band(y, mask);
                                return Val::Sym(
                                    smt::shift_var(shift_kind(op, signed), x, amount),
                                    sign,
                                );
                            }
                        }
                    }
                    _ => return Val::Unknown,
                },
                sign,
            )
        }
    }
}

/// The predicate that says "this operation wraps at width `w`", or `None` when no
/// sound predicate is available.
///
/// This is the load-bearing part of the whole frontend, so it is worth being
/// precise about. rustc lowers `a + b` to `AddWithOverflow` plus an
/// `assert(!overflow)`, and it is that assert which makes the check meaningful.
/// If `overflow_pred` returned something too weak, the assert would look
/// dischargeable and an overflowing program would be reported panic-free — the
/// exact failure mode the README calls out, where an unsound engine reports a
/// *better-looking* result than the truth.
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

/// Whether a *signed* `v * c` wraps at width `w`, for a constant `c`.
///
/// `x * c` is monotone in `x` on each side of zero, so the exact product leaves the
/// `w`-bit signed range on a *prefix* `x < lo` or a *suffix* `x > hi`. Both bounds are
/// a division of the range end by `c` rounded one way or the other, computed exactly
/// in `i128`.
///
/// That is the whole point of the construction: **nothing here needs the product**,
/// only the two bounds, so it works at `w == 64` where the general path has no wider
/// width to compute the product in and refuses. The general path's comment says the
/// gap is deliberate because a weaker predicate there would be worse than a refusal;
/// this is not weaker, it is exact -- `x * c` is inside the range exactly when `x` is
/// between the bounds -- which is why it is worth having rather than a compromise.
///
/// `c == 0` is the one constant the formula cannot take: the bounds are a division by
/// `c`, and it is the only one that would divide by zero. `c == 1` is a cheap early
/// return and the formula agrees with it anyway.
///
/// `c == -1` is deliberately *not* in the set, which is the one place this construction
/// is easy to get wrong by hand. `-1 * MIN` is `2^(w-1)`, and the largest signed value is
/// `2^(w-1) - 1` -- so multiplying by minus one *does* overflow, at exactly `MIN`. (It is
/// easy to say instead that `MIN * -1` "wraps back to `MIN`", which is true of the
/// *wrapped* result and is precisely the overflow.) An earlier version of this function
/// special-cased `-1` as never wrapping, which was wrong and is caught by
/// `a_signed_constant_multiply_overflow_is_exact` at `2-bit -2 * -1`.
fn signed_mul_wraps_at(v: Var, c: i128, w: u8) -> Pred {
    if c == 0 || c == 1 {
        return smt::truth(false);
    }
    let (mn, mx) = signed_range(w);
    // For `c > 0` the product leaves low when `x * c < mn` and high when `x * c > mx`,
    // so the bounds are `mn / c` rounded up and `mx / c` rounded down.
    //
    // For `c < 0` the product is decreasing, and the two ends swap: `x` below
    // `floor(mn / |c|) + 1` gives a product *above* `mx`, and `x` above `2^(w-1) / |c|`
    // gives one *below* `mn`. Getting the swap right is the whole difficulty of the
    // negative case, and it is checked against brute force in the test below.
    let (lo, hi) = if c > 0 {
        (ceil_div(mn, c), mx / c)
    } else {
        let d = -c;
        (floor_div(mn, d) + 1, (1i128 << (w - 1)) / d)
    };
    let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
    let mut wraps = smt::truth(false);
    // A bound outside the range describes no `x` at all, so the guard is dropped
    // rather than built: `slt(x, MIN)` would be a constant `false` term, and a
    // constant term in a predicate is noise the diagram does not need.
    if lo > mn {
        wraps = smt::or(wraps, smt::slt(v, smt::word((lo as u64) & mask, w)));
    }
    if hi < mx {
        wraps = smt::or(wraps, smt::sgt(v, smt::word((hi as u64) & mask, w)));
    }
    wraps
}

pub(super) fn overflow_pred(op: BinOp, a: Val, b: Val, w: u8) -> Option<Pred> {
    // The sign is the operand's, read from the operand, for the same reason
    // `eval_binary` does: a wrong sign here is a wrong overflow predicate, and an
    // overflow predicate that is too weak is an overflow the tool calls safe.
    let (x, y, signed) = match (a, b) {
        (Val::Sym(x, sx), Val::Sym(y, _)) => (x, y, sx.known()?),
        _ => return None,
    };
    Some(match op {
        // Unsigned `x + y` wraps exactly when the sum is below `x`: that is the
        // carry out of the top bit, and the unsigned order tracks it.
        //
        // Signed addition is a *different* condition, and getting it wrong is
        // unsound rather than merely weak. The carry test is not enough: `127 + 1`
        // at `i8` carries into a result that is *below* `127` read unsigned, so
        // the unsigned test happens to fire there — but it also fires on `-1 + 1`
        // (no overflow, result `0`), and it misses `-128 + -1`, whose sum `127u8`
        // carries yet lands below `127`... in a direction that depends on which
        // operand you compare against. The sign rule is the sound one and has no
        // such cases: the result is wrong exactly when the operands agree in sign
        // and the result disagrees with them.
        BinOp::Add if signed => {
            let sum = smt::add(x, y);
            let same_sign = smt::iff(smt::negative(x), smt::negative(y));
            smt::and(same_sign, smt::xor(smt::negative(x), smt::negative(sum)))
        }
        BinOp::Add => smt::ult(smt::add(x, y), x),
        // Unsigned `x - y` wraps exactly when `x < y` (the borrow).
        //
        // Signed subtraction wraps when the operands *differ* in sign and the
        // result takes the sign of the subtrahend: `x - y` is wrong exactly when
        // `x` and `y` disagree and the result agrees with `y`.
        BinOp::Sub if signed => {
            let diff = smt::sub(x, y);
            let differ = smt::xor(smt::negative(x), smt::negative(y));
            smt::and(differ, smt::iff(smt::negative(y), smt::negative(diff)))
        }
        BinOp::Sub => smt::ult(x, y),
        // `x * y` wraps exactly when the exact product needs more than `w` bits.
        //
        // Neither sign needs a wide product. Unsigned `x * y` wraps exactly when
        // `y != 0 && x > MAX / y`; the *signed* form is `|x| > limit / |y|` with
        // `y != 0`, where `limit` is `2^(w-1) - 1` for same signs and `2^(w-1)` for
        // different ones. Both are divisions, and both are exact rather than
        // sufficient, which matters because a too-weak predicate here would make
        // the `assert` look dischargeable and report an overflowing function as
        // panic-free. The signed form used to widen to `2w` and compare with the
        // sign-extended wrapped result -- the BDD wall -- which is why it refused
        // past 16 bits; see the arms below.
        BinOp::Mul => {
            // Both operands constant: the product is a literal, so the overflow
            // is a literal too. This arm is reachable only once an argument can
            // be pinned to a constant by its precondition (`a == 3` with the body
            // `a * 2`), which makes the *other* operand constant as well; rustc
            // folds a genuinely constant body before the frontend sees it. Without
            // this arm the pair fell through to the general path below, which has
            // no sound predicate at `w == 64` and returned `None`, so a query whose
            // every input was known came back `incomplete`.
            let both = match (smt::evaluate(x, |_| None), smt::evaluate(y, |_| None)) {
                (Some(xr), Some(yr)) => Some((xr, yr)),
                _ => None,
            };
            if let Some((xr, yr)) = both {
                let wraps = if signed {
                    let p = as_signed(xr, w) * as_signed(yr, w);
                    let (mn, mx) = signed_range(w);
                    p < mn || p > mx
                } else {
                    let p = (xr as u128) * (yr as u128);
                    let max = if w >= 64 { u64::MAX as u128 } else { (1u128 << w) - 1 };
                    p > max
                };
                return Some(smt::truth(wraps));
            }
            // A *constant* operand makes the test exact and cheap: `x * c` wraps,
            // for unsigned operands, exactly when `x > MAX / c`, and `MAX / c` is a
            // compile-time constant, so the whole predicate is one comparison --
            // no divider and no `2w`-bit multiplier. `i * 4` -- an index scaled by
            // an element size -- is the common shape.
            //
            // Unsigned only. The signed case has one case per combination of the
            // three signs, and a predicate that is too weak there is a false proof
            // rather than a refusal, so it takes `signed_mul_wraps_at` rather than
            // this comparison.
            let const_side = match (smt::evaluate(x, |_| None), smt::evaluate(y, |_| None)) {
                // `(v, k)`: the non-constant operand and the constant one.
                (Some(_), None) => Some((y, x)),
                (None, Some(_)) => Some((x, y)),
                _ => None,
            };
            if let Some((v, k)) = const_side {
                let raw = smt::evaluate(k, |_| None).expect("the constant side, just matched");
                if !signed {
                    let max = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
                    // `c <= 1` is both cases where `MAX / c + 1` would not fit in
                    // `w` bits: `c == 0` never wraps, and `c == 1` cannot exceed
                    // `MAX`. The predicate is the sound one for every other `c`.
                    return Some(if raw <= 1 {
                        smt::truth(false)
                    } else {
                        smt::uge_const(v, max / raw + 1)
                    });
                }
                // Signed, and the same idea with a range that has two ends. This is
                // the case the general path below cannot reach at `w == 64`, and the
                // reason a scaled index in signed code stayed `incomplete`.
                return Some(signed_mul_wraps_at(v, as_signed(raw, w), w));
            }
            // Non-constant operands, unsigned. `x * y` wraps exactly when
            // `y != 0 && x > MAX / y`, and the division is *exact* rather than
            // sufficient: for `y != 0`, `x * y > MAX` iff `x > floor(MAX / y)`, and
            // `y == 0` can never wrap. No `2w`-bit product is built, so this costs
            // the divider the engine already has rather than the multiplier that is
            // the BDD scaling wall -- and it works at `w == 64`, where there is no
            // width left to widen to and the widened test below cannot exist at all.
            //
            // The shape is deliberately the one the guard in the saturation idiom is
            // written in (`if b != 0 && a > MAX / b`), in the same operand order, so
            // the two terms are structurally identical. That is what lets the boolean
            // fold in `smt::bin_bool` collapse `guard && !guard` to `false` without
            // ever blasting the divider: the difference between a verdict and
            // `Unknown` for a `u16` saturating multiply, whose guard is exactly this
            // predicate.
            if !signed {
                let max = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
                let nonzero = smt::not(smt::eq(y, smt::word(0, w)));
                let over = smt::ult(smt::udiv(smt::word(max, w), y), x);
                return Some(smt::and(nonzero, over));
            }
            // Signed, non-constant, and no longer widened.
            //
            // The old path widened both operands to `2w`, multiplied there and
            // compared with the sign-extension of the wrapped result. That is a
            // `2w`-bit multiplier -- the BDD scaling wall this crate documents -- so
            // it was refused past 16 bits, and every signed multiply of two
            // non-constant values in `i32`/`i64` code came back `incomplete`. The
            // refusal was justified by the comment that "there is no division form
            // that is exact for every combination of the three signs". That is
            // false, and the exact form is the one below, which is the same safe
            // interval `signed_mul_wraps_at` computes for a constant operand:
            // `|x|` against the largest magnitude the divisor permits.
            //
            // Only two signs matter, not three. Same signs multiply positive, so
            // the bound is `mx = 2^(w-1) - 1`; different signs multiply negative, so
            // it is `2^(w-1)`, the magnitude of `mn`. `|mn|` is one past `mx`, which
            // is why the two ends are not one number, and it is exactly the `-1` in
            // `MIN * -1` -- that pair is the different-signs bound reached at the
            // extreme, so it needs no special case here (unlike the round-trip
            // formulation, which cannot see it and has to name it).
            //
            // Magnitudes rather than signed operands: the division is unsigned, and
            // negating `MIN` wraps back to `MIN`, whose bit pattern *is* `2^(w-1)`,
            // so the plain wrapping subtract is the right magnitude for every input
            // -- the same reasoning the signed divider above uses. No `2w`-bit
            // product is built, so this works at `w == 64`, where the old path had
            // no predicate at all.
            let (_, mx) = signed_range(w);
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            let zero = smt::word(0, w);
            let magnitude = |v: Var| smt::ite(smt::negative(v), smt::sub(zero, v), v);
            // `y != 0`, so the division is defined. The engine gives `x / 0` a
            // defined value rather than trapping it, so without this the zero divisor
            // would contribute an answer of its own -- and `x * 0` never overflows.
            let nonzero = smt::not(smt::eq(y, zero));
            // The largest `|x|` that pairs with this `|y|` and stays in range, chosen
            // by whether the product is positive or negative.
            let same_sign = smt::iff(smt::negative(x), smt::negative(y));
            let limit = smt::ite(
                same_sign,
                smt::word((mx as u64) & mask, w),
                smt::word(1u64 << (w - 1), w),
            );
            // `|x| > floor(limit / |y|)`, unsigned. `udiv` truncates, so the
            // comparison is strict and equality is the safe boundary -- `42 * 3` is
            // `126` and `43 * 3` is `129`, and the test below probes either side.
            let over = smt::ult(smt::udiv(limit, magnitude(y)), magnitude(x));
            smt::and(nonzero, over)
        }
        _ => return None,
    })
}
