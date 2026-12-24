#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![forbid(unsafe_op_in_unsafe_fn)]
#![deny(missing_docs)]
//! Proofs about Rust, from inside Rust: a solver for fixed-width integers, and what is
//! built on it. No dependencies; without the `std` feature, no allocator either.
//!
//! ```
//! use verif::prelude::*;
//!
//! // Whatever `x` is, its low four bits are a number below 16.
//! verif::smt::with_fresh(|| {
//!     let x = var(32);
//!     assert!((x & 0x0fu32).lt_val(16).prove().is_proved());
//!     // With one bit more they are not, and the answer says for which `x`.
//!     let Verdict::Counterexample(c) = (x & 0x1fu32).lt_val(16).prove() else { panic!() };
//!     assert!(c.value_of(0).unwrap() & 0x1f >= 16);
//! });
//! ```
//!
//! # What to prove, and with what
//!
//! | To prove something about | use |
//! |---|---|
//! | a Rust function, from its source and what `rustc` makes of it | `mir`, or `cargo verif` (both need `std`) |
//! | a formula over words of up to 128 bits | [`smt`], with operators from [`sym`] |
//! | the same with floating point numbers | [`float`] |
//! | a model of a program: assignments, loops, calls | [`wp`] |
//! | the same with an array | [`mem`] and [`quant`] |
//! | a function with few enough inputs to try them all | [`exhaustive`] |
//! | types, while compiling | [`mod@proof`] |
//!
//! Besides those: [`vc`] states contracts over formulas, [`mod@contract`] checks them on
//! numbers while a program runs, [`smtscript`] writes a formula out for another solver to
//! check, [`macros`] has the macros, and [`arith`] is the `verif-arithmetic` crate, whose
//! operations have no overflow to look out for.
//!
//! # What an answer means
//!
//! [`Verdict::Valid`](smt::Verdict::Valid) is a proof for every input. A
//! [`Verdict::Counterexample`](smt::Verdict::Counterexample) has been checked: the formula
//! was evaluated with it. [`Verdict::Unknown`](smt::Verdict::Unknown) is neither, and
//! [`smt::why_unknown`] says why: the formula makes no sense, or it took more work than
//! the engine puts in. The product of two unknown 32-bit numbers can be too much.
//!
//! The solver is one program and can be wrong. `docs/tcb.md` in the repository lists what a
//! proof relies on, and `SOUNDNESS.md` every wrong answer found so far and the test that
//! keeps it from coming back.
//!
//! # Features
//!
//! | Feature | |
//! |---|---|
//! | none | `core` only. The solver works in memory set aside once (`smt::MEMORY` bytes, 1.9 MB) and one thread can use it at a time. |
//! | `std` | The `mir` module and `cargo verif`. Each thread has a solver of its own, with more room. |

pub mod contract;
pub mod exhaustive;
pub mod float;
pub mod macros;
pub mod mem;
#[cfg(feature = "std")]
pub mod mir;
pub mod proof;
pub mod quant;
mod sat;
pub mod smt;
pub mod smtscript;
pub mod sym;
mod table;
pub mod vc;
pub mod wp;

pub use verif_arithmetic as arith;

/// What most uses of the crate need.
pub mod prelude {
    pub use crate::arith::{Bounded, Fixed};
    pub use crate::contract::{Contract, ContractError};
    pub use crate::exhaustive::{
        find_violation_u8, find_violation_u8_2, for_all_u8, for_all_u8_2, for_all_u16,
    };
    pub use crate::mem::{Mem, declare as declare_memory};
    pub use crate::proof::{Certificate, Implication};
    pub use crate::smt::{
        self, Cex, Pred, Var, Verdict, all_ones, and, bits, eq, eq_const, find_model, iff, implies,
        index, ite, mul, not, or, prove, prove_equiv, prove_implies, ule, ule_const, ult,
        ult_const, var, var_named, word,
    };
    pub use crate::smtscript::Query;
    pub use crate::vc::{ensures, requires, verify_body};
    pub use crate::wp::{Established, Proc, Rule, Stmt, verify as verify_program, verify_proc};

    pub use crate::{
        assert_proof, check, contract, proof, spec, verify, verify_exhaustive, verify_implies,
    };
}

/// The Rust in the documents is compiled and run with the tests.
#[cfg(doctest)]
mod documents {
    #[doc = include_str!("../README.md")]
    struct Readme;
    #[doc = include_str!("../docs/build-time.md")]
    struct BuildTime;
}
