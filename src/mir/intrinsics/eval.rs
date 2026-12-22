//! From an [`Intrinsic`] and its operands to an [`Outcome`].

use crate::mir::intrinsics::kinds::{
    BoolKind, DIV_MAX_WIDTH, Family, Intrinsic, MUL_MAX_WIDTH, Outcome, POW_MAX_WIDTH, UnOp,
};
use crate::mir::intrinsics::overflow::{
    bounds, failure, mixed_add_failure, plain_result, pow_fold, saturation_bound, saturation_end,
};
use crate::mir::intrinsics::values::{
    abs_diff, ascii_case_value, bit_count, bit_reverse, bool_pred, byte_order_value, byte_swap,
    div_ceil_value, div_euclid_value, ilog_fails, ilog_value, midpoint, next_multiple_fails,
    next_multiple_value, next_power_of_two_fails, next_power_of_two_value, rem_euclid_value,
    rotate, signum, unary_failure, unary_result, wrapping_shift,
};
use crate::mir::parse::BinOp;
use crate::smt::{self, Pred, Var};

/// Whether an operation exists on a `w`-bit type of this sign and is within what the
/// model covers.
///
/// The sign conditions are the types the method exists on: `is_power_of_two` has no
/// signed form and `signum` no unsigned one. Answering for a type without the method
/// would be a definition of something that is not there.
pub fn is_modelled(op: Intrinsic, w: u8, signed: bool) -> bool {
    if w == 0 || w > 64 {
        return false;
    }
    match op {
        Intrinsic::Binary(family, op) => match op {
            // The remainder of a division never saturates, so `core` has no such method.
            BinOp::Rem if family == Family::Saturating => false,
            BinOp::Div | BinOp::Rem => family != Family::Overflowing && w <= DIV_MAX_WIDTH,
            BinOp::Mul => w <= MUL_MAX_WIDTH,
            BinOp::Add | BinOp::Sub => true,
            _ => false,
        },
        Intrinsic::Unary(family, un) => match un {
            UnOp::Abs => signed,
            UnOp::Neg => family != Family::Saturating || signed,
        },
        // The amount is reduced by masking, which is the remainder only at these widths.
        Intrinsic::Shift(family, _) => family != Family::Saturating && w.is_power_of_two(),
        Intrinsic::Rotate(_) => w.is_power_of_two(),
        Intrinsic::Pow(_) | Intrinsic::PowPanic => w <= MUL_MAX_WIDTH,
        Intrinsic::Abs | Intrinsic::UnsignedAbs | Intrinsic::Signum => signed,
        Intrinsic::Bool(BoolKind::Negative | BoolKind::Positive) => signed,
        Intrinsic::Bool(BoolKind::Ascii(_) | BoolKind::PowerOfTwo) => !signed,
        Intrinsic::Bool(BoolKind::MultipleOf) => !signed && w <= DIV_MAX_WIDTH,
        Intrinsic::DivEuclid | Intrinsic::RemEuclid => w <= DIV_MAX_WIDTH,
        Intrinsic::DivCeil | Intrinsic::NextMultipleOf | Intrinsic::CheckedNextMultipleOf => {
            !signed && w <= DIV_MAX_WIDTH
        }
        Intrinsic::NextPowerOfTwo | Intrinsic::CheckedNextPowerOfTwo => !signed,
        Intrinsic::AsciiCase(_) => !signed && w == 8,
        Intrinsic::ByteSwap | Intrinsic::ByteOrder(_) => w % 8 == 0,
        Intrinsic::MixedAdd(_)
        | Intrinsic::SignednessCast
        | Intrinsic::AbsDiff
        | Intrinsic::Bits(_)
        | Intrinsic::Ilog(_)
        | Intrinsic::CheckedIlog(_)
        | Intrinsic::Midpoint
        | Intrinsic::BitReverse => true,
    }
}

/// The meaning of `x.op(y)` for a `w`-bit receiver, or `None` past what is modelled.
///
/// `y` is ignored by a method that takes no argument. `result_w` is the width of the
/// number the method returns, which differs from `w` for the counts.
pub fn eval(op: Intrinsic, x: Var, y: Var, w: u8, signed: bool, result_w: u8) -> Option<Outcome> {
    if !is_modelled(op, w, signed) || result_w == 0 || result_w > 64 {
        return None;
    }
    let fit = |v: Var| smt::truncate(v, result_w);
    let value = |v: Var| Outcome::Value(fit(v));
    let or_panic = |v: Var, fails: Pred| Outcome::ValueOrPanic { value: fit(v), fails };
    let option = |v: Var, fails: Pred| Outcome::Option {
        tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
        payload: fit(v),
    };
    // One result and one failure predicate, reported the family's way.
    let report = |family: Family, v: Var, fails: Pred, bound: Option<Var>| {
        Some(match family {
            Family::Wrapping => value(v),
            Family::Saturating => value(smt::ite(fails, bound?, v)),
            Family::Checked => option(v, fails),
            Family::Overflowing => Outcome::Tuple { value: fit(v), overflowed: fails },
        })
    };
    Some(match op {
        Intrinsic::Binary(family, bin) => {
            let plain = plain_result(bin, x, y, signed)?;
            // The wrapped value needs no predicate, and building one for a product is
            // what makes it expensive.
            if matches!(bin, BinOp::Div | BinOp::Rem) && family != Family::Checked {
                // These panic on a zero divisor whatever the family. At `MIN / -1` the
                // divider's own result is the wrapped one.
                let zero = smt::eq_const(y, 0);
                let v = match family {
                    Family::Saturating if signed => {
                        let (lo, hi) = bounds(w, signed)?;
                        let over = smt::and(smt::eq(x, lo), smt::eq(y, smt::all_ones(w)));
                        smt::ite(over, hi, plain)
                    }
                    _ => plain,
                };
                return Some(or_panic(v, zero));
            }
            if family == Family::Wrapping {
                return Some(value(plain));
            }
            let bound = match family {
                Family::Saturating => Some(saturation_bound(bin, x, y, w, signed)?),
                _ => None,
            };
            return report(family, plain, failure(bin, x, y, w, signed)?, bound);
        }
        Intrinsic::Unary(family, un) => {
            let bound = bounds(w, signed)?.1;
            let fails = unary_failure(un, x, w, signed)?;
            return report(family, unary_result(un, x, w), fails, Some(bound));
        }
        Intrinsic::MixedAdd(family) => {
            let (lo, hi) = bounds(w, signed)?;
            // An unsigned addend can only run off the top; a signed one runs off the end
            // its sign points at.
            let bound = if signed { hi } else { smt::ite(smt::negative(y), lo, hi) };
            let fails = mixed_add_failure(x, y, w, signed)?;
            return report(family, smt::add(x, y), fails, Some(bound));
        }
        Intrinsic::Shift(family, dir) => {
            let past = smt::uge_const(y, u64::from(w));
            return report(family, wrapping_shift(x, y, w, signed, dir), past, None);
        }
        Intrinsic::Pow(_) | Intrinsic::PowPanic
            if result_w != w || (w > POW_MAX_WIDTH && smt::const_of(y).is_none()) =>
        {
            return None;
        }
        Intrinsic::Pow(family) => {
            let (v, fails) = pow_fold(x, y, w, signed)?;
            return report(family, v, fails, Some(saturation_end(x, y, w, signed)?));
        }
        Intrinsic::PowPanic => {
            let (v, fails) = pow_fold(x, y, w, signed)?;
            or_panic(v, fails)
        }
        Intrinsic::Abs => {
            or_panic(unary_result(UnOp::Abs, x, w), unary_failure(UnOp::Abs, x, w, signed)?)
        }
        // `MIN` wraps to its own bits, which read unsigned are its magnitude.
        Intrinsic::UnsignedAbs => value(unary_result(UnOp::Abs, x, w)),
        Intrinsic::SignednessCast => value(x),
        Intrinsic::Bits(kind) => value(bit_count(kind, x)),
        Intrinsic::Bool(kind) => Outcome::Bool(bool_pred(kind, x, y)),
        Intrinsic::AbsDiff => value(abs_diff(x, y, signed)),
        Intrinsic::Rotate(dir) => value(rotate(x, y, w, dir)),
        Intrinsic::Signum => value(signum(x, w)),
        Intrinsic::DivEuclid => {
            let v = if signed { div_euclid_value(x, y, w) } else { smt::udiv(x, y) };
            or_panic(v, failure(BinOp::Div, x, y, w, signed)?)
        }
        Intrinsic::RemEuclid => {
            let v = if signed { rem_euclid_value(x, y, w) } else { smt::urem(x, y) };
            or_panic(v, failure(BinOp::Rem, x, y, w, signed)?)
        }
        Intrinsic::DivCeil => or_panic(div_ceil_value(x, y, w), smt::eq_const(y, 0)),
        Intrinsic::Midpoint => value(midpoint(x, y, w, signed)),
        Intrinsic::NextMultipleOf => or_panic(next_multiple_value(x, y), next_multiple_fails(x, y)),
        Intrinsic::CheckedNextMultipleOf => {
            option(next_multiple_value(x, y), next_multiple_fails(x, y))
        }
        Intrinsic::Ilog(kind) => or_panic(ilog_value(kind, x, w), ilog_fails(x, signed)),
        Intrinsic::CheckedIlog(kind) => option(ilog_value(kind, x, w), ilog_fails(x, signed)),
        Intrinsic::NextPowerOfTwo => {
            or_panic(next_power_of_two_value(x, w), next_power_of_two_fails(x, w))
        }
        Intrinsic::CheckedNextPowerOfTwo => {
            option(next_power_of_two_value(x, w), next_power_of_two_fails(x, w))
        }
        Intrinsic::BitReverse => value(bit_reverse(x)),
        Intrinsic::ByteSwap => value(byte_swap(x, w)),
        Intrinsic::ByteOrder(kind) => value(byte_order_value(x, w, kind)),
        Intrinsic::AsciiCase(kind) => value(ascii_case_value(x, kind)),
    })
}
