//! An SMT decision procedure that lives *inside* the compiled artifact.
//!
//! This is the piece that lets Rust code carry its own proof engine, the way a
//! SPARK/Ada project carries `gnatprove`: formulas are built as bit-vector
//! terms, then bit-blasted into a Reduced Ordered Binary Decision Diagram
//! (ROBDD). A BDD is a canonical form, so two formulas are equivalent exactly
//! when their diagrams are the *same node*. That single property gives us, with
//! no external solver and no `std`:
//!
//! * [`prove`]         -> the formula holds for every input (diagram is `true`)
//! * [`find_model`]    -> a concrete input satisfying the formula, or `Unsat`
//! * [`prove_implies`] -> `pre => post` holds for every input
//!
//! Everything is heap-free: nodes live in a fixed-capacity arena, so a
//! safety-critical build gets no allocator, no OOM-abort surprise, and a
//! compile-time-bounded worst-case memory ([`ARENA_BYTES`]).
//!
//! # Honesty about scale
//!
//! BDDs are canonical but not a silver bullet. Boolean *equality* of two 32-bit
//! multipliers can blow up (the classic BDD wall). We keep a deterministic node
//! budget and return [`Verdict::Unknown`] rather than lie or loop forever. For
//! the identities that actually appear in safety code (masks, bounds,
//! saturating ops, shifts, fixed-point scaling) the diagrams stay tiny; see the
//! tests and `examples/`.

mod arena;
mod bdd;
mod build;
#[cfg(test)]
mod const_fold_tests;
mod div;
mod eval;
#[cfg(test)]
mod generation_tests;
mod limits;
mod ops;
#[cfg(test)]
mod pin_tests;
#[cfg(feature = "std")]
mod pins;
#[cfg(test)]
mod prove_implies_tests;
mod query;
mod solve;
#[cfg(test)]
mod subst_tests;
mod term;
#[cfg(test)]
mod var_tests;
mod verdict;
#[cfg(test)]
mod word_tests;

pub(crate) use arena::Ctx;
#[cfg(test)]
pub(crate) use arena::with_ctx;
pub use arena::{generation, node_count, reset, term_count, with_fresh};
pub use div::{divmod, sdiv, sdivmod, sdivmod_pow2, srem, udiv, udivmod_pow2, urem};
pub use eval::{evaluate, evaluate_pred, var_width};
#[cfg(feature = "std")]
pub(crate) use limits::MAX_PINS;
pub use limits::{ARENA_BYTES, CAP, MAX_CEX, MAX_VARS};
#[cfg(feature = "std")]
pub(crate) use ops::const_of;
pub use ops::{
    Shift, add, add_eq, all, all_ones, and, any, ashr, band, bit_set, bor, bxor, eq, eq_const, iff,
    implies, index, is_var, ite, lshr, mul, mul_eq, negative, not, or, sge, sgt, shift_var, shl,
    sign_extend, sle, slt, sub, sub_eq, truncate, truth, uge_const, ugt_const, ule, ule_const, ult,
    ult_const, word, xor,
};
#[cfg(feature = "std")]
pub(crate) use pins::pinned_vars;
pub(crate) use query::pred_node;
pub use query::{
    find_model, is_ill_formed, prove, prove_equiv, prove_implies, substitute, substitute_word,
};
pub(crate) use term::{Op, Term};
pub use term::{Pred, TERM_SENTINEL, Var, bits, var, var_named};
pub use verdict::{Cex, Verdict};
