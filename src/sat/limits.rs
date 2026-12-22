//! Fixed capacities of the encoder and the solver.

use crate::sat::cnf::Cnf;
use crate::sat::solver::Solver;

/// Maximum SAT variables. A bit-blasted 32-bit multiply needs a few thousand.
pub const MAX_VARS: usize = 1 << 13;
/// Maximum clauses, learnt clauses included. Learnt clauses share the arena, so this
/// bounds the search as well as the encoding.
pub const MAX_CLAUSES: usize = 1 << 15;
/// Maximum literals across all clauses.
pub const MAX_LITS: usize = 1 << 17;
/// Total literal occurrences across non-learnt clauses, for the occurrence lists.
pub const MAX_OCC: usize = MAX_LITS;
/// Number of bit-level inputs addressable, matching `smt`'s `MAX_VARS * 64`.
pub const MAX_INPUT_BITS: usize = 256 * 64;

/// Conflicts the solver will attempt before giving up.
///
/// The solver is exact but not fast: a query it cannot settle in this many conflicts is
/// reported [`Sat::Unknown`](crate::sat::Sat::Unknown) rather than allowed to run for minutes. A verifier that hangs
/// is worse than one that says "I could not decide this", and the caller can always raise
/// the budget by rebuilding. Bit-level adder equivalence settles well inside this; a wide
/// multiplier equivalence generally does not.
pub const MAX_CONFLICTS: u64 = 50_000;

/// Worst-case solver memory in bytes, so an integrator can budget statically.
///
/// Derived from `size_of::<Solver>()` rather than hand-summed, because a hand-summed
/// constant silently goes stale the moment a field is added -- and it did, when the
/// occurrence lists and the compaction scratch were introduced.
pub const SOLVER_BYTES: usize = core::mem::size_of::<Solver>();

/// Worst-case CNF-builder memory in bytes.
pub const CNF_BYTES: usize = core::mem::size_of::<Cnf>();

/// Number of word indices a model can report, matching `smt`'s `MAX_VARS`.
pub const MAX_WORDS: usize = 256;
/// Words of bitset needed for `MAX_WORDS * 64` input bits.
pub(super) const MODEL_WORDS: usize = MAX_WORDS;
