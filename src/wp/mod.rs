//! Hoare logic: weakest preconditions, and automatic verification-condition
//! generation from a small imperative language.
//!
//! [`crate::vc`] lets you write a verification condition by hand. This module
//! *derives* it from the program, the way SPARK does: you state the precondition
//! and the postcondition, describe the body, and the engine computes what has to
//! be proved.
//!
//! The interesting rule is assignment. Hoare's axiom is
//!
//! ```text
//! wp(x := e, Q) = Q[x := e]
//! ```
//!
//! so `wp` rewrites the postcondition by substitution. That substitution must be
//! *simultaneous* and bottom-up: `x, y := y, x` has to swap, and a naive top-down
//! walk captures the wrong variable and proves a falsehood. `tests/wp.rs` checks
//! this against execution on concrete inputs.
//!
//! Everything is `no_std` and allocation-free. A program is a tree of [`Stmt`]
//! built on the stack; intermediate predicates live in the same arena as
//! everything else in [`crate::smt`].

mod collect;
mod frame;
mod obligation;
mod report;
mod search;
mod stmt;
#[cfg(test)]
mod tests;
mod transform;

pub use frame::{Frame, MAX_WRITES, unchanged, unchanged_vars, writes};
pub use obligation::{MAX_OBLIGATIONS, Obligation, Rule, obligations};
pub use report::{
    Correctness, Established, Report, verify, verify_contract, verify_modular, verify_proc,
};
pub use search::{Search, domain_of_bits, enumerate_counterexample};
pub use stmt::{MAX_CALL_ARGS, Proc, Stmt};
pub use transform::{ite_pred, termination_obligation, variant_after, wp};
