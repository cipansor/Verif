//! A CDCL SAT solver, so the crate has a decision procedure that scales.
//!
//! # Why this module exists
//!
//! The BDD engine in [`crate::smt`] is exact and canonical, and that canonicity is why
//! `prove` can answer "equivalent" by comparing two node ids. Its weakness is measured,
//! not assumed: it gives up at **8-bit multiplication** (`examples/probe.rs` prints the
//! table). Safety-critical code is full of wider arithmetic, so a BDD-only prover is
//! honest but not enough.
//!
//! This is the second engine, reached only when the BDD arena fills. It walks the *same
//! term graph* the BDD engine reasons about -- the ripple adders, the comparators, the
//! shift networks, as nodes in [`crate::smt`]'s arena -- and re-derives the gate structure
//! for each node into CNF, then runs CDCL over it.
//!
//! **One term graph, two blasters.** There are two bit-slicing functions,
//! [`crate::smt`]'s `blast` (which writes BDD node ids) and [`crate::bitblast`]'s `blast`
//! (which writes [`Lit`]s). They are kept structurally identical node-for-node on purpose.
//! What the two engines share is the *term graph*, so each operation is named once -- its
//! operands and width are fixed when the node is built -- but each blaster writes its own
//! adder, subtractor, multiplier and comparator circuit. The arithmetic is therefore *not*
//! shared code and the two circuits could diverge. The slicing is duplicated because the two
//! gate arenas are both `&mut` and cannot be one function without either splitting an arena
//! or hiding a pointer behind a trait; the divergence that duplication risks is treated as a
//! property to *check*, not to hope away -- see the header of [`crate::bitblast`],
//! `tests/differential.rs` and `tests/sat_engine.rs`. Of those, only [`crate::bitblast`]'s own
//! `tests` module actually reaches the SAT blaster: the differential corpus and the z3 oracle
//! run at widths the BDD engine finishes, so they exercise `smt::blast` and never call
//! `bitblast::blast`. A differential test between two engines proves nothing about the engine
//! that never runs.
//!
//! This is deliberately not the stronger "one bit-slicer" claim: the CNF is rebuilt from
//! the term graph rather than consumed from a BDD-produced netlist.
//!
//! What it buys is bounded, and the bound is honest: adder equivalence now settles at
//! **64 bits**, where the BDD engine alone returns `Unknown`. Wide *multiplier*
//! equivalence stays out of reach, which is the state `examples/probe.rs` documents.
//!
//! # What is here
//!
//! * [`Cnf`] -- Tseitin encoder over `and`/`or`/`xor`/`mux`, with constant folding and
//!   structural hashing, so `a & a` is one gate and `a & !a` is a constant.
//! * [`Solver`] -- CDCL: occurrence-list propagation, 1UIP learning with non-chronological
//!   backjumping, VSIDS, phase saving, restarts, and clause-database reduction with arena
//!   compaction.
//! * [`query`] -- one call is one query: encode with `f`, solve, read the model with `g`.
//!
//! # Honesty
//!
//! Fixed-capacity and heap-free, like the rest of the crate: no allocator, no OOM abort,
//! and a statically bounded worst case ([`SOLVER_BYTES`]). When a capacity runs out, or the
//! conflict budget ([`MAX_CONFLICTS`]) expires, the solver returns [`Sat::Unknown`], never
//! [`Sat::Unsat`]. Conflating the two would turn "I could not finish" into "there is no
//! counterexample", which is the one mistake a verifier must never make.

mod cnf;
mod limits;
mod lit;
mod query;
#[cfg(all(test, feature = "std"))]
mod reduce_db_tests;
mod solver;

pub use cnf::Cnf;
pub use limits::{
    CNF_BYTES, MAX_CLAUSES, MAX_CONFLICTS, MAX_INPUT_BITS, MAX_LITS, MAX_OCC, MAX_VARS, MAX_WORDS,
    SOLVER_BYTES,
};
pub use lit::{Lit, Sat, Var};
pub use query::{Model, query};
pub use solver::Solver;
