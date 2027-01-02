//! Tests for the MIR frontend.
//!
//! Run with a nightly compiler available:
//!
//! ```text
//! VERIF_RUSTC=$(rustup which --toolchain nightly rustc) \
//!   cargo test --features std --test mir
//! ```
//!
//! The tests that need `rustc` resolve it from `VERIF_RUSTC`, or fall back to the
//! `rustc` on `PATH`, and skip themselves only when there is no compiler at all.
//!
//! The fallback matters because a test that returns early reports `ok` while
//! checking nothing, so the suite's verdict would otherwise depend on the
//! environment: `let Some(report) = verify_all() else { return }` passes whether
//! the MIR frontend ran or not. `--emit=mir` is a *stable* flag (only
//! `-Zunpretty=mir` needs a nightly), so the `rustc` cargo already uses is enough,
//! and the fallback makes the ~21 `else { return }` tests run on any machine that
//! can build the crate. See the `U5` item in `ROADMAP.md`.
//!
//! # The oracle
//!
//! The strongest test here is [`counterexamples_really_panic`]. It takes each
//! counterexample the verifier produced, feeds those exact inputs to the *real*
//! function, and requires it to panic. That is a differential check against Rust
//! itself rather than against another model: if the engine reported a
//! counterexample that does not actually panic, the test fails. It is the same
//! discipline as the Z3 and Kani oracles elsewhere in this crate, with `rustc`'s
//! own code generator as the reference.
//!
//! # What is covered where
//!
//! The IR-level checks live beside the code (`src/mir/{parse,exec,spec}/tests`) as unit
//! tests, because the IR is crate-internal. This suite covers the public surface: the
//! contract scanner, contract evaluation, and the end-to-end verdicts, one module per
//! theme.

// The functions under verification, compiled from the exact file the frontend
// reads. `#[path]` rather than a copy means the test and the verifier can never
// drift: the same bytes are both verified and executed.
#[path = "../../examples/mir_targets/actuator.rs"]
mod actuator;
mod adapted;
mod arrays;
mod askers;
mod borrowers;
mod brought;
mod calls;
mod casts;
mod cells;
mod chains;
mod closed;
mod closures;
mod consts;
mod contract_reader;
mod copies;
mod corpus;
mod cursors;
mod derived;
mod driver;
mod drops;
mod elsewhere;
mod enums;
mod filled;
mod floats;
mod found;
mod given;
mod guessed;
mod guide;
mod handed;
mod heaps;
mod inner;
mod intrinsics;
mod invariants;
mod iterated;
mod iterators;
mod keepers;
mod kept;
mod kinds;
mod language;
mod laps;
mod library;
mod limits;
mod long;
mod loop_contracts;
mod loops;
mod loose;
mod macros;
mod may_panic;
mod meant;
mod numbers;
mod orders;
mod owners;
mod parts;
mod places;
mod pointers;
mod printed;
mod printers;
mod products;
mod promised;
mod random;
mod rc;
mod recursion;
mod reviews;
mod rounds;
mod scanner;
mod secrets;
mod sequences;
mod several;
mod shared;
mod sharers;
mod sights;
mod sofar;
mod sorting;
mod spans;
mod steps;
mod stored;
mod support;
mod tables;
mod texts;
mod throwers;
mod tied;
mod traits;
mod trees;
mod unfollowed;
mod unsafe_code;
mod unwritten;
mod vecs;
mod vectors;
mod verdicts;
mod walkers;
mod words;
