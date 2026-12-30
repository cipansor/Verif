//! From a method name to the operation it denotes.

use crate::mir::intrinsics::kinds::{
    AsciiCaseKind, AsciiKind, BitKind, BoolKind, ByteOrderKind, Dir, Family, Intrinsic, LogKind,
    UnOp,
};
use crate::mir::parse::BinOp;

/// The operation a primitive's inherent method denotes.
///
/// The name is the method's alone. That the call really is `core`'s, on a primitive, is
/// the caller's to establish: it knows the receiver's type and which bodies the crate
/// has, and a name says neither.
pub fn classify(method: &str) -> Option<Intrinsic> {
    use Intrinsic as I;
    Some(match method {
        "count_ones" => I::Bits(BitKind::Ones),
        "count_zeros" => I::Bits(BitKind::CountZeros),
        "leading_zeros" => I::Bits(BitKind::LeadingZeros),
        "leading_ones" => I::Bits(BitKind::LeadingOnes),
        "trailing_zeros" => I::Bits(BitKind::TrailingZeros),
        "trailing_ones" => I::Bits(BitKind::TrailingOnes),
        "is_power_of_two" => I::Bool(BoolKind::PowerOfTwo),
        "is_negative" => I::Bool(BoolKind::Negative),
        "is_positive" => I::Bool(BoolKind::Positive),
        "is_multiple_of" => I::Bool(BoolKind::MultipleOf),
        "abs" => I::Abs,
        "unsigned_abs" => I::UnsignedAbs,
        "abs_diff" => I::AbsDiff,
        "signum" => I::Signum,
        "cast_signed" | "cast_unsigned" => I::SignednessCast,
        "rotate_left" => I::Rotate(Dir::Left),
        "rotate_right" => I::Rotate(Dir::Right),
        "div_euclid" => I::DivEuclid,
        "rem_euclid" => I::RemEuclid,
        "div_ceil" => I::DivCeil,
        "midpoint" => I::Midpoint,
        "next_multiple_of" => I::NextMultipleOf,
        "checked_next_multiple_of" => I::CheckedNextMultipleOf,
        "next_power_of_two" => I::NextPowerOfTwo,
        "checked_next_power_of_two" => I::CheckedNextPowerOfTwo,
        "ilog2" => I::Ilog(LogKind::Ilog2),
        "ilog10" => I::Ilog(LogKind::Ilog10),
        "checked_ilog2" => I::CheckedIlog(LogKind::Ilog2),
        "checked_ilog10" => I::CheckedIlog(LogKind::Ilog10),
        "pow" => I::PowPanic,
        "reverse_bits" => I::BitReverse,
        "swap_bytes" => I::ByteSwap,
        // Swapping twice is no swap, so reading an order and producing it are one thing.
        "to_be" | "from_be" => I::ByteOrder(ByteOrderKind::Be),
        "to_le" | "from_le" => I::ByteOrder(ByteOrderKind::Le),
        "to_ascii_uppercase" => I::AsciiCase(AsciiCaseKind::Upper),
        "to_ascii_lowercase" => I::AsciiCase(AsciiCaseKind::Lower),
        _ => return ascii_class(method).map(I::Bool).or_else(|| family(method)),
    })
}

fn ascii_class(method: &str) -> Option<BoolKind> {
    let kind = match method.strip_prefix("is_ascii")? {
        "" => AsciiKind::Ascii,
        "_digit" => AsciiKind::Digit,
        "_alphabetic" => AsciiKind::Alphabetic,
        "_alphanumeric" => AsciiKind::Alphanumeric,
        "_uppercase" => AsciiKind::Uppercase,
        "_lowercase" => AsciiKind::Lowercase,
        "_hexdigit" => AsciiKind::HexDigit,
        "_whitespace" => AsciiKind::Whitespace,
        "_punctuation" => AsciiKind::Punctuation,
        "_graphic" => AsciiKind::Graphic,
        "_control" => AsciiKind::Control,
        _ => return None,
    };
    Some(BoolKind::Ascii(kind))
}

/// `wrapping_`, `saturating_`, `checked_` or `overflowing_`, then an operation.
fn family(method: &str) -> Option<Intrinsic> {
    let (family, op) = method.split_once('_')?;
    let family = match family {
        "wrapping" => Family::Wrapping,
        "saturating" => Family::Saturating,
        "checked" => Family::Checked,
        "overflowing" => Family::Overflowing,
        _ => return None,
    };
    Some(match op {
        "add" => Intrinsic::Binary(family, BinOp::Add),
        "sub" => Intrinsic::Binary(family, BinOp::Sub),
        "mul" => Intrinsic::Binary(family, BinOp::Mul),
        "div" => Intrinsic::Binary(family, BinOp::Div),
        "rem" => Intrinsic::Binary(family, BinOp::Rem),
        "neg" => Intrinsic::Unary(family, UnOp::Neg),
        "abs" => Intrinsic::Unary(family, UnOp::Abs),
        "add_signed" | "add_unsigned" => Intrinsic::MixedAdd(family),
        "shl" => Intrinsic::Shift(family, Dir::Left),
        "shr" => Intrinsic::Shift(family, Dir::Right),
        "pow" => Intrinsic::Pow(family),
        _ => return None,
    })
}
