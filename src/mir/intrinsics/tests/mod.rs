//! Differential tests for the intrinsic models.
//!
//! The oracle is Rust's own method, enumerated over the whole `u8`/`i8` domain where
//! the width allows, and at the separating boundaries where it does not.

mod families;
mod names;
mod pow;
mod support;
mod unary;
mod values;
