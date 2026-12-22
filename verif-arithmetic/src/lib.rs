//! Integer and fixed-point arithmetic for programs that must not panic, with its proofs.
//!
//! ```
//! use verif_arithmetic::{Bounded, Fixed, checked_add, mul_div};
//!
//! assert_eq!(checked_add(u32::MAX, 1), None);
//! // The product is too large for a `u32` and the result is not.
//! assert_eq!(mul_div(100_000, 100_000, 100_000), Some(100_000));
//!
//! type Duty = Bounded<0, 1000>;
//! assert_eq!(Duty::clamp(5000).unwrap().get(), 1000);
//! assert_eq!(Fixed::from_bits(-1).to_int(), 0);
//! ```
//!
//! | | |
//! |---|---|
//! | [`checked`] | sums, products and quotients of `u32`, as an `Option` or stopping at the largest |
//! | [`bounded`] | [`Bounded`], a number that is in its range by how it is made |
//! | [`fixed`] | [`Fixed`], 16 bits before the binary point and 16 after |
//! | [`prove`] | what they rely on, shown by trying every input |
//!
//! No dependencies, no `unsafe`, no allocation, no features. What the functions promise is
//! proved from their source, for every input, by [`verif`](https://docs.rs/verif), which
//! has this crate as `verif::arith`.

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod bounded;
pub mod checked;
pub mod fixed;
pub mod prove;

pub use bounded::Bounded;
pub use checked::{
    checked_add, checked_div, checked_mul, checked_rem, checked_sub, mul_div, saturating_add,
    saturating_sub,
};
pub use fixed::Fixed;
pub use prove::Verdict;

/// The names these had in version 0.1.
macro_rules! renamed {
    ($($old:ident => $new:ident),*) => {$(
        /// The old name of
        #[doc = concat!("[`", stringify!($new), "`].")]
        #[deprecated(since = "0.2.0", note = "it is the same as the `checked_` function")]
        pub const fn $old(a: u32, b: u32) -> Option<u32> {
            $new(a, b)
        }
    )*};
}

renamed! {
    safe_add => checked_add,
    safe_sub => checked_sub,
    safe_mul => checked_mul,
    safe_div => checked_div,
    safe_rem => checked_rem
}
