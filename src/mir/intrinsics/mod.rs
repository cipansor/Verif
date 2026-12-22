//! What the methods of the primitive numbers compute.
//!
//! `checked_add`, `saturating_sub`, `leading_zeros` and their neighbours are how real
//! Rust writes arithmetic that must not panic, and `rustc` prints a call to one rather
//! than its body. Each is a pure function of its operands with a definition that fits in
//! a line, so this module states the definition and every use of the method is decided
//! exactly.
//!
//! # One predicate, four families
//!
//! The `wrapping_`, `saturating_`, `checked_` and `overflowing_` forms of one operation
//! differ only in how they report a result that does not fit. So there is one term for
//! the wrapped result and one predicate for "does not fit" ([`overflow`]), and
//! [`eval()`] reports the pair the family's way. The four cannot disagree about what an
//! overflow is.
//!
//! # A panic is part of the definition
//!
//! `pow`, `abs`, `ilog2`, `div_euclid` and `next_power_of_two` panic where they have no
//! result, and `wrapping_div` still panics on a zero divisor. Their outcome carries the
//! condition, and the executor owes a proof that it cannot hold. A model that returned a
//! value there would hide the panic.
//!
//! # What is refused
//!
//! A method not named here, an operation on a type that does not have it, and an
//! operation past the widths in [`kinds`] are not modelled, and the path that calls them
//! is reported as such. `unchecked_*` is not modelled at any width: on the inputs that
//! matter it has no value to state.
//!
//! The tests walk each definition against Rust's own method over every input of an
//! 8-bit type, and over chosen boundaries at the wider ones.

mod classify;
mod eval;
mod kinds;
mod overflow;
#[cfg(test)]
mod tests;
mod values;

pub use classify::classify;
pub use eval::eval;
#[cfg(test)]
pub(crate) use kinds::Family;
pub use kinds::{Intrinsic, Outcome};
pub use overflow::pow_exponent_fits;
