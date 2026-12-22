//! The `core::num` operations the frontend models instead of treating as unknown.
//!
//! A call the frontend cannot model makes the whole *path* unknown, and the
//! `checked_*`, `saturating_*` and `wrapping_*` families are how real Rust
//! writes arithmetic that must not panic. They are also the easiest calls to
//! model exactly: each is a pure function of its arguments with a definition
//! that fits in a line.
//!
//! The default everywhere else is to refuse an unmodelled call rather than
//! approximate it, and that stays true here -- a name not in the tables below is
//! not modelled, and a name that *is* listed but whose shape does not match is
//! also not modelled. What changes is that the three families below have a
//! definition, and the definition is used.
//!
//! # What is modelled, and why the result is not a guess
//!
//! * `wrapping_*` — the operation with the result taken modulo `2^w`. That is
//!   exactly what MIR's plain `Add`/`Sub`/`Mul`/`BitAnd`/… already compute, so
//!   the wrapping model is the *same term* a plain operator produces rather than
//!   a second definition that could drift from it.
//! * `saturating_*` — the operation, clamped. The clamp is `if it would overflow
//!   { bound } else { result }`, and the overflow test is the one rustc's own
//!   `assert` reads, so a function written with `saturating_add` and one written
//!   with a hand-rolled guard are decided by one rule.
//! * `checked_*` — an `Option<T>`. The tag is the *negation* of the overflow
//!   test and the payload is the result, so `Some` means exactly "defined".
//! * `overflowing_*` — a `(T, bool)`. The flag is the *same* predicate the other
//!   two families use, so the four cannot disagree about what "overflow" means.
//! * `wrapping_neg`, `checked_neg`, `saturating_neg`, `overflowing_neg` and the
//!   four `abs` spellings — the unary operators. They share the `0 - x` core,
//!   and `abs` is "negate if negative" on top of it, so there is one expression
//!   rather than four.
//! * `count_ones`, `count_zeros`, `leading_zeros`, `leading_ones`,
//!   `trailing_zeros`, `trailing_ones` — bit counts, built at the operand's width
//!   and zero-extended to the *return* type's. `u8::count_ones` returns `u32`, so
//!   this is the one shape whose result is wider than its operand; the extension is
//!   the promotion Rust performs. The three *complement* counts are `core`'s own
//!   definition — the corresponding positive count of `!x` — rather than a second
//!   summation.
//! * `is_power_of_two` — a `bool`, not a number: `x != 0 && x & (x - 1) == 0`.
//!   It is the one modelled shape whose *return type* is `bool`, so the model
//!   produces a [`Pred`] and the executor writes a `Val::Bool`, which is what the
//!   `if` that consumes it branches on. It is unsigned-only, because `core` has no
//!   such method on the signed types.
//! * `is_negative`/`is_positive` — also `bool`, and also `core`'s own definition:
//!   `x < 0` and `x > 0` read *signed*. They exist only on the signed types, and
//!   the signedness is the whole content -- `i8::MIN` (`0x80`) is the largest
//!   unsigned byte, so an unsigned reading of the top bit would call it positive.
//! * `Ord::min`/`Ord::max` — the two *trait* methods, so the dump spells a call
//!   `<u8 as Ord>::min` rather than a `core::num::<impl …>` path. The model is one
//!   `ite` whose ordering predicate the operand's sign selects (`sle`/`sge` for a
//!   signed type, `ule`/`uge` for an unsigned one), so both signednesses are exact
//!   and `i8::MIN` -- whose bits sort the other way unsigned -- is ordered
//!   correctly. Only the standard library's `Ord` path is accepted; see
//!   [`names_ord_trait`].
//! * `From::from`/`Into::into` — the two *widening conversion* trait methods,
//!   spelled `<u16 as From<u8>>::from` and `<u8 as Into<u16>>::into`. Unlike every
//!   other shape the two operand *types* differ, so the model reads both from the
//!   call's name and extends the source by its *own* signedness (`i8::MIN` widens
//!   to `i8::MIN`, `255u8` to `255u16`). Only a strict widening between modelled
//!   integers is accepted -- which is every integer `From` `core` implements, so a
//!   real call is never a guess; see [`Conversion`].
//! * `add_signed`/`add_unsigned` — an addition whose two operands have *opposite*
//!   signedness (`u8::wrapping_add_signed` adds an `i8` to a `u8`). The value is a
//!   plain addition of the two words, so it is the same term in both directions;
//!   the flag is the addition's own overflow *adjusted by the addend's sign*, which
//!   is what makes it exact rather than the ordinary signed-addition rule. See
//!   [`mixed_add_failure`] for why the adjustment is not optional.
//!
//! # What is not, and why refusing is the right answer
//!
//! * `wrapping_div`, `wrapping_rem`, `saturating_div`, `saturating_rem` **and
//!   `overflowing_div`/`overflowing_rem`** panic on a zero divisor. Modelling
//!   them as total would *hide a panic*, which is the one thing this frontend
//!   must never do. Only `checked_div`/`checked_rem` express the failure as a
//!   value -- `None` covers a zero divisor *and* `MIN / -1` -- so only they are
//!   modelled, and only up to [`DIV_MAX_WIDTH`]. The `overflowing_*` spelling is
//!   the trap here: it reports `MIN / -1` in its flag, which makes it look like a
//!   total form of division, but its flag is not the whole failure predicate and
//!   the zero divisor still panics.
//! * `wrapping_shl`/`wrapping_shr` take the amount modulo the width, so they are
//!   modelled as a shift by the low `log2(w)` bits (the same reduction a rotation
//!   does), with `shr` arithmetic on a signed receiver and logical on an unsigned
//!   one. The *other* shift spellings are refused because the families disagree:
//!   the engine's variable shift saturates to zero past the width, while
//!   `checked_shl` returns `None` and `overflowing_shl` reports a flag. Three
//!   behaviours under one name is not something to guess at.
//! * `unchecked_*` is undefined behaviour on overflow. There is no value to
//!   model, and a proof about UB is not a proof, so it is refused.
//! * `pow` is modelled as a fold over the exponent's bits (see [`POW_MAX_WIDTH`]).
//!   `div_floor` and the float ops remain absent, and an unmodelled name is
//!   refused rather than approximated.
//!
//! `abs_diff`, `rotate_left`/`rotate_right`, `wrapping_shl`/`wrapping_shr`, the
//! ten `is_ascii_*` classes and the sign predicates `is_negative`/`is_positive`
//! are modelled, and this header said otherwise for a while -- the list of what is
//! modelled has to move with the tables below it. The unit test
//! `the_documented_modelled_set_matches_classify` pins the spellings it names so a
//! later removal cannot leave the prose behind again.

mod classify;
mod eval;
mod kinds;
mod overflow;
#[cfg(test)]
mod tests;
mod values;

pub use classify::{classify, names_cmp_trait, names_ord_trait, names_result_impl};
pub use eval::{eval, int_width};
#[cfg(test)]
pub(crate) use kinds::Family;
pub use kinds::{
    BREAK_TAG, BoolKind, BoxMethod, CONTINUE_TAG, Conversion, ExtremeKind, Intrinsic, NONE_TAG,
    OK_TAG, ORDERING_EQUAL, ORDERING_GREATER, ORDERING_LESS, OptionMethod, Outcome, PartialCmpKind,
    RangeMethod, SOME_TAG, StringMethod, VecMethod, conversion_types,
};
pub use overflow::pow_exponent_fits;
pub use values::clamp;
