//! Hoare logic: what has to be true for a program to keep its contract, worked out from
//! the program.
//!
//! [`crate::vc`] is for stating a verification condition by hand. Here the program is
//! given as a [`Stmt`], with the precondition and the postcondition, and [`verify`] finds
//! the conditions and proves them.
//!
//! ```
//! use verif::prelude::*;
//! use verif::wp::{Established, Stmt, verify};
//!
//! verif::smt::with_fresh(|| {
//!     // while i < 10 { i := i + 1 }
//!     let i = var(8);
//!     let step = Stmt::Assign { var: i, expr: i + 1u32 };
//!     let count = Stmt::While {
//!         cond: i.lt_val(10),
//!         invariant: i.le_val(10),
//!         variant: Some(verif::smt::word(10, 8) - i),
//!         body: &step,
//!     };
//!     let report = verify(&count, i.eq_val(0), i.eq_val(10));
//!     assert_eq!(report.establishes(), Established::Total);
//! });
//! ```
//!
//! # How
//!
//! What must be true after a statement is turned into what must be true before it. An
//! assignment `x := e` puts `e` in the place of `x`, for all targets at once, so that
//! `x, y := y, x` changes the two around. A branch asks for it on each side under the side's
//! condition. A loop, which may run any number of times, and a call, of which only the
//! contract counts, forget what they may write: every such variable becomes a new one that
//! may be anything the invariant or the postcondition admits.
//!
//! Nothing is allocated. A program is a tree of [`Stmt`] on the stack, and the formulas are
//! in the arena of [`crate::smt`].

mod obligation;
mod report;
mod stmt;
#[cfg(test)]
mod tests;
mod transform;

pub use obligation::{MAX_OBLIGATIONS, Obligation, Rule, obligations};
pub use report::{Established, Report, verify, verify_proc};
pub use stmt::{Proc, Stmt};
pub use transform::{may_write, wp};
