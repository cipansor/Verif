//! An SMT decision procedure that lives *inside* the compiled artifact.
//!
//! A formula is built from [`var`]s with the functions here, and then asked about:
//!
//! * [`prove`]: is it true for every input?
//! * [`find_model`]: for which input is it true?
//! * [`prove_implies`]: is it true for every input that another one admits?
//!
//! ```
//! use verif::smt::{Verdict, add, prove, ule, var, with_fresh};
//!
//! with_fresh(|| {
//!     let (x, y) = (var(8), var(8));
//!     // A sum of bytes can be less than one of them, and here is when.
//!     let Verdict::Counterexample(cex) = prove(ule(x, add(x, y))) else { panic!() };
//!     assert!(cex.value_of(0).unwrap() + cex.value_of(1).unwrap() > 255);
//! });
//! ```
//!
//! # How it answers
//!
//! Every operation first tries a few rules that need no search ([`word`]s are computed,
//! `p && !p` is false). What is left is turned into circuits, and those into a binary
//! decision diagram. One function has one diagram, so the formula is valid exactly when
//! its diagram is the constant. When the diagram grows too large, as those of products and
//! quotients do, the same circuits go to a SAT solver instead.
//!
//! An input that is found is run through the formula before it is reported.
//!
//! # What it costs
//!
//! Everything has a fixed size: the memory is known when the program is compiled
//! (`MEMORY` bytes without `std`, where nothing is allocated), and every loop has a
//! bound. When a bound is reached the answer is [`Verdict::Unknown`], and
//! [`why_unknown`] says which it was.

mod apart;
mod arena;
mod bdd;
mod blast;
mod build;
#[cfg(feature = "std")]
mod cases;
mod cone;
pub(crate) mod engine;
mod eval;
mod facts;
pub(crate) mod gates;
mod limits;
#[cfg(feature = "std")]
mod linear;
#[cfg(feature = "std")]
mod nearby;
mod ops;
#[cfg(feature = "std")]
mod pins;
mod polynomial;
mod query;
#[cfg(feature = "std")]
mod recall;
#[cfg(feature = "std")]
mod rooms;
mod semantics;
#[cfg(feature = "std")]
mod simplify;
mod solve;
mod subst;
pub(crate) mod term;
#[cfg(test)]
mod tests;
#[cfg(feature = "std")]
mod usual;
mod verdict;

pub(crate) use arena::mask;
#[cfg(not(feature = "std"))]
pub use engine::MEMORY;
pub use engine::{
    Why, generation, is_ill_formed, node_count, reset, term_count, why_unknown, with_fresh,
};
#[cfg(feature = "std")]
pub(crate) use eval::{conjuncts, needs, variables, variables_besides};
pub use eval::{depends_on, evaluate, evaluate_pred, var_width};
pub use limits::{CAP, MAX_CEX, MAX_VARS};
pub(crate) use ops::has_meaning;
pub use ops::{
    Shift, add, add_eq, all, all_ones, and, any, ashr, band, bit_set, bits, bor, bxor, divmod, eq,
    eq_const, iff, implies, index, is_var, ite, lshr, mul, mul_eq, negative, not, or, sdiv,
    sdivmod, sge, sgt, shift_var, shl, sign_extend, sle, slt, srem, sub, sub_eq, truncate, truth,
    udiv, uge_const, ugt_const, ule, ule_const, ult, ult_const, urem, var, var_named, word, xor,
};
#[cfg(feature = "std")]
pub(crate) use ops::{const_of, either, most, tidied, truth_of};
#[cfg(feature = "std")]
pub(crate) use pins::pinned_vars;
pub use query::{find_model, prove, prove_equiv, prove_implies};
#[cfg(feature = "std")]
pub(crate) use query::{found, held, until};
pub use subst::{substitute, substitute_word};
pub use term::{Pred, Var};
#[cfg(feature = "std")]
pub(crate) use usual::usually;
pub use verdict::{Cex, Verdict};
