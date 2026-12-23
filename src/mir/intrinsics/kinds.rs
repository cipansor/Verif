//! The vocabulary: which operation a method name denotes, and what a model gives back.

use crate::mir::parse::{BinOp, Int};
use crate::smt::{Pred, Var};

/// The widest bit-vector the divider is asked about.
///
/// The engine's divider is exact but large, and a quotient at `u64` is past what the
/// diagram holds. Above this the model declines, which leaves the path unknown rather
/// than slow.
pub const DIV_MAX_WIDTH: u8 = 32;

/// The widest operand whose product the model widens to test for overflow.
///
/// An overflow predicate built from the exact product needs `2w` bits, and the engine
/// holds 64. At 32 bits a constant multiplier folds the predicate without blasting it,
/// and two symbolic operands are answered `Unknown` after a few seconds. The plain `*`
/// path reaches further, because it asks a division instead; that form was measured
/// here and is worse, since these calls carry no written guard for it to cancel against.
pub const MUL_MAX_WIDTH: u8 = 32;

/// The widest base a `pow` with a symbolic exponent is modelled at.
///
/// The fold is a product and a squaring per exponent bit. At 16 bits it was still
/// undecided after twelve seconds, where the refusal is immediate. A constant exponent
/// needs only the steps that run, so it reaches [`MUL_MAX_WIDTH`].
pub const POW_MAX_WIDTH: u8 = 8;

/// A method of a primitive number this module has a definition for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    /// `wrapping_add` and the rest of the four families, on two operands of one type.
    Binary(Family, BinOp),
    /// `checked_neg`, `wrapping_abs`, ...
    Unary(Family, UnOp),
    /// `wrapping_add_signed` and `wrapping_add_unsigned`: the second operand has the
    /// other signedness. Which of the two it is follows from the first.
    MixedAdd(Family),
    /// `wrapping_shl(n)`, `checked_shr(n)`, ...: the amount is always a `u32`.
    Shift(Family, Dir),
    /// `wrapping_pow` and the other three.
    Pow(Family),
    /// `pow` itself, which panics on overflow.
    PowPanic,
    /// `abs`, which panics at `MIN`.
    Abs,
    /// `unsigned_abs`, which never does.
    UnsignedAbs,
    /// `cast_signed` and `cast_unsigned`: the same bits read the other way.
    SignednessCast,
    /// `count_ones` and the five other counts, which return a `u32`.
    Bits(BitKind),
    /// `ilog2` and `ilog10`, which panic at zero.
    Ilog(LogKind),
    /// `checked_ilog2` and `checked_ilog10`.
    CheckedIlog(LogKind),
    /// `next_multiple_of`, which panics on a zero divisor and on overflow.
    NextMultipleOf,
    /// `checked_next_multiple_of`.
    CheckedNextMultipleOf,
    /// `next_power_of_two`, which panics when it does not fit.
    NextPowerOfTwo,
    /// `checked_next_power_of_two`.
    CheckedNextPowerOfTwo,
    /// A method that returns a `bool`.
    Bool(BoolKind),
    /// `abs_diff`.
    AbsDiff,
    /// `rotate_left` and `rotate_right`.
    Rotate(Dir),
    /// `signum`.
    Signum,
    /// `div_euclid`, which panics where `/` does.
    DivEuclid,
    /// `rem_euclid`, which panics where `%` does.
    RemEuclid,
    /// `div_ceil`, which panics on a zero divisor.
    DivCeil,
    /// `midpoint`, rounded toward zero.
    Midpoint,
    /// `reverse_bits`.
    BitReverse,
    /// `swap_bytes`.
    ByteSwap,
    /// `to_be`, `to_le`, `from_be` and `from_le`.
    ByteOrder(ByteOrderKind),
    /// `to_ascii_uppercase` and `to_ascii_lowercase`.
    AsciiCase(AsciiCaseKind),
}

impl Intrinsic {
    /// The type of the argument beside a receiver that is an `int`, if there is one.
    pub fn argument(self, int: Int) -> Option<Int> {
        match self {
            Intrinsic::Binary(..)
            | Intrinsic::DivEuclid
            | Intrinsic::RemEuclid
            | Intrinsic::DivCeil
            | Intrinsic::NextMultipleOf
            | Intrinsic::CheckedNextMultipleOf
            | Intrinsic::AbsDiff
            | Intrinsic::Midpoint
            | Intrinsic::Bool(BoolKind::MultipleOf) => Some(int),
            Intrinsic::MixedAdd(_) => Some(int.with_sign(!int.is_signed())),
            Intrinsic::Shift(..)
            | Intrinsic::Rotate(_)
            | Intrinsic::Pow(_)
            | Intrinsic::PowPanic => Some(Int::U32),
            _ => None,
        }
    }

    /// The type of the number it returns, on its own or inside something.
    pub fn result(self, int: Int) -> Int {
        match self {
            Intrinsic::UnsignedAbs | Intrinsic::AbsDiff => int.with_sign(false),
            Intrinsic::SignednessCast => int.with_sign(!int.is_signed()),
            Intrinsic::Bits(_) | Intrinsic::Ilog(_) | Intrinsic::CheckedIlog(_) => Int::U32,
            _ => int,
        }
    }
}

/// How a family reports a result that does not fit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// Reduced modulo `2^w`.
    Wrapping,
    /// Clamped to the end it ran off.
    Saturating,
    /// `None`.
    Checked,
    /// The wrapped value beside `true`.
    Overflowing,
}

/// The unary operators the families share.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    /// `0 - x`.
    Neg,
    /// `x` or `0 - x`, whichever is not negative.
    Abs,
}

/// Which way bits move.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dir {
    /// Toward the top bit.
    Left,
    /// Toward the bottom bit.
    Right,
}

/// A method that returns a `bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoolKind {
    /// `is_power_of_two`, on the unsigned types.
    PowerOfTwo,
    /// `is_ascii_digit` and the other classes, on `u8` and `char`.
    Ascii(AsciiKind),
    /// `is_negative`, on the signed types.
    Negative,
    /// `is_positive`, on the signed types.
    Positive,
    /// `is_multiple_of`, on the unsigned types.
    MultipleOf,
}

/// A class of ASCII characters, each as `core` defines it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // Each variant is the method's own name.
pub enum AsciiKind {
    Digit,
    Alphabetic,
    Alphanumeric,
    Uppercase,
    Lowercase,
    HexDigit,
    Whitespace,
    Punctuation,
    Graphic,
    Control,
    Ascii,
}

/// The byte order a conversion produces or reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteOrderKind {
    /// Big-endian.
    Be,
    /// Little-endian.
    Le,
}

/// The case a conversion produces.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsciiCaseKind {
    /// `to_ascii_uppercase`.
    Upper,
    /// `to_ascii_lowercase`.
    Lower,
}

/// Which bits a count counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // Each variant is the method's own name.
pub enum BitKind {
    Ones,
    LeadingZeros,
    TrailingZeros,
    CountZeros,
    LeadingOnes,
    TrailingOnes,
}

/// The base of an integer logarithm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // Each variant is the method's own name.
pub enum LogKind {
    Ilog2,
    Ilog10,
}

/// What a modelled method gives back, in the shape its return type has.
#[derive(Clone, Copy, Debug)]
pub enum Outcome {
    /// A plain number.
    Value(Var),
    /// An `Option`: `Some(payload)` exactly when `tag` is `1`.
    Option {
        /// `1` for `Some` and `0` for `None`.
        tag: Var,
        /// What `Some` holds.
        payload: Var,
    },
    /// A `(T, bool)`.
    Tuple {
        /// The wrapped value.
        value: Var,
        /// Whether it wrapped.
        overflowed: Pred,
    },
    /// A `bool`.
    Bool(Pred),
    /// A number, unless the method panics first.
    ValueOrPanic {
        /// What it returns when it returns.
        value: Var,
        /// When it does not.
        fails: Pred,
    },
}
