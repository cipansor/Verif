//! A SAT solver: conflict-driven clause learning on two watched literals.
//!
//! It takes over when the diagram of a formula grows too large, which every wide product
//! or quotient does. It is complete, so an answer is a proof, and it has a budget, so
//! there may be none.

mod gates;
mod heap;
mod search;
mod solver;
#[cfg(test)]
mod tests;
mod watch;

pub(crate) use solver::{Answer, Budget, Solver};

/// A variable, with its lowest bit saying whether it is negated. Variable 0 is the
/// constant true, so these are the bits of the circuits as they are.
pub(crate) type Lit = u32;

#[cfg(not(feature = "std"))]
pub(crate) const VARS: usize = 1 << 13;
#[cfg(feature = "std")]
pub(crate) const VARS: usize = 1 << 19;

/// The words of all clauses, the learnt ones included.
#[cfg(not(feature = "std"))]
pub(crate) const WORDS: usize = 3 << 14;
#[cfg(feature = "std")]
pub(crate) const WORDS: usize = 1 << 24;

/// How often clauses can be watched. Each is by two literals, and a list has some to spare.
#[cfg(not(feature = "std"))]
pub(crate) const PAIRS: usize = 3 << 13;
#[cfg(feature = "std")]
pub(crate) const PAIRS: usize = 1 << 23;

/// How many gates are looked for before another of the same kind is made.
#[cfg(not(feature = "std"))]
pub(crate) const GATES: usize = 1 << 12;
#[cfg(feature = "std")]
pub(crate) const GATES: usize = 1 << 18;

const fn var(l: Lit) -> usize {
    (l >> 1) as usize
}
