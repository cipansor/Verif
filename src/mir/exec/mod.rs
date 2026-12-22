//! Symbolic execution of MIR, one path at a time.
//!
//! The executor walks basic blocks, keeping a *path condition* and a map from
//! MIR locals to symbolic values. At each `assert` it asks the engine whether
//! the negated condition is reachable under the path condition; at each `return`
//! it asks whether the postcondition holds. Nothing here trusts the code: the
//! only way to get a `Valid` out is for the engine to prove the obligation for
//! *every* input on *every* explored path.
//!
//! # Bounded, like every bounded checker
//!
//! Two budgets keep this from running forever, and both are reported rather than
//! hidden:
//!
//! * [`DEFAULT_UNWIND`] — a back edge taken more than this many times ends the
//!   path as unknown. Loops are *not* assumed to exit.
//! * [`DEFAULT_INLINE_DEPTH`] — calls into the same dump are inlined to this
//!   depth; deeper calls make the path unknown.
//!
//! A third, implicit budget is the engine's own BDD arena. When it fills, the
//! verdict is `Unknown` and the obligation is left open. Every one of these
//! failures lands on the "I could not decide" side, never on "valid".

mod arith;
mod budget;
mod call;
mod callee;
mod drop_glue;
mod element;
mod env;
mod format;
mod loops;
mod models;
mod obligation;
mod run;
mod rvalue;
mod state;
#[cfg(test)]
mod tests;
mod types;
mod value;

pub use budget::{DEFAULT_TIME_BUDGET, TimeBudget, time_budget_from_env};
pub use callee::CalleeEnv;
pub(crate) use models::container::vec_elem_ty_loose;
pub use obligation::{MirReport, Obligation, ObligationKind};
pub use run::verify_fn;
pub use state::{LoopSpec, Recursion, Seeds};
