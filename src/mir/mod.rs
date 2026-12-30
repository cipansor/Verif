//! A MIR frontend: verify the Rust you actually wrote.
//!
//! Every other frontend in this crate reasons about a *model* — a symbolic
//! expression you write by hand next to the function it is supposed to describe.
//! That is a real gap: the model and the code can drift, and only a human eye
//! closes it. This module closes it mechanically instead. It reads the **MIR**
//! that `rustc` itself lowers your function to, symbolically executes it, and
//! discharges the resulting obligations with the same engine (`smt`) that the
//! rest of the crate uses.
//!
//! ```text
//!   source ──► spec ─────► contracts ──► contract ─┐
//!     │                                            ▼
//!     └─ rustc, MIR as text ─► parse ──► link ──► exec ──► obligations ──► smt ──► verdict
//! ```
//!
//! * [`spec`] reads the *source*: the contracts, and the types, constants and `impl`s they
//!   and the dump refer to. MIR carries neither attributes nor comments nor layouts.
//! * `parse` turns the textual MIR dump into an IR.
//! * `link` pairs each function of the dump with the one of the source it is.
//! * `contract` gives a clause its meaning: Rust's, down to the type of a literal.
//! * `exec` runs the body on symbolic inputs, one path at a time, and collects what has to
//!   hold: no panic is reachable, `ensures` is true at each `return`, an `invariant` is
//!   true at the start of a loop and again after an iteration, a call satisfies what the
//!   callee requires.
//! * [`verify`] runs all of it on a file and answers per function.
//!
//! Only [`spec`] and [`verify`] are public. The rest is how they work.
//!
//! # What `verified` means
//!
//! That every input the precondition allows was covered, by a proof and not by sampling.
//! Two things are bounded, and reaching a bound is reported and never passed over: a loop
//! without an `invariant` is run a fixed number of times, and calls are followed to a fixed
//! depth. An operation or a call the frontend does not model leaves the function
//! *incomplete*, with the reason. It is not evidence either way.
//!
//! # Why `std`
//!
//! This module is `std`-only, and that is a deliberate split rather than a
//! retreat from the crate's `no_std` claim. A MIR frontend is host-side tooling:
//! it shells out to `rustc` and it manipulates variable-length data (functions,
//! blocks, paths). The *decision procedure* it calls is still the same
//! allocator-free, `no_std` engine. Nothing about the core changed; only the
//! front door is a host program.

mod cache;
pub(crate) mod contract;
pub(crate) mod exec;
pub(crate) mod intrinsics;
pub(crate) mod link;
#[doc(hidden)]
pub mod outline;
pub(crate) mod parse;
pub mod spec;
pub mod verify;
