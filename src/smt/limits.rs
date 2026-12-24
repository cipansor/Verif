//! How much the engine holds and how long it tries.
//!
//! Every bound turns into [`Verdict::Unknown`](crate::smt::Verdict::Unknown) when it is
//! reached, never into another answer. Without `std` the tables are in a `static` and
//! sized for a device; with it they are on the heap and larger.

/// The most terms one arena holds.
#[cfg(not(feature = "std"))]
pub const CAP: usize = 1 << 13;
/// The most terms one arena holds.
#[cfg(feature = "std")]
pub const CAP: usize = 1 << 18;

/// The most symbolic variables in one arena.
#[cfg(not(feature = "std"))]
pub const MAX_VARS: usize = 256;
/// The most symbolic variables in one arena.
#[cfg(feature = "std")]
pub const MAX_VARS: usize = 4096;

/// The most assignments a counterexample carries.
pub const MAX_CEX: usize = 16;

/// The bits of all terms one query is made of.
#[cfg(not(feature = "std"))]
pub(crate) const MAX_BITS: usize = 1 << 15;
#[cfg(feature = "std")]
pub(crate) const MAX_BITS: usize = 1 << 21;

/// The nodes of the decision diagram.
#[cfg(not(feature = "std"))]
pub(crate) const MAX_NODES: usize = 1 << 13;
#[cfg(feature = "std")]
pub(crate) const MAX_NODES: usize = 1 << 16;

/// How a query is decided: how many nodes the diagram may visit, and then which part of its
/// budget the solver may use, for each round until one of the two has an answer.
///
/// A diagram that has not come together soon is most often of a function whose diagram is
/// large, such as a product, and the solver is better there. Where the solver is stuck, on
/// long chains of comparisons, a diagram that took a little longer can be small. Measured on
/// 5,200 queries of the MIR frontend, the short first try halves the time of all together.
///
/// Without `std` the solver is small, so there the diagram gets the longer try at once.
#[cfg(not(feature = "std"))]
pub(crate) const EFFORT: [(u32, u64); 1] = [(1 << 17, 1)];
#[cfg(feature = "std")]
pub(crate) const EFFORT: [(u32, u64); 2] = [(1 << 13, 50), (1 << 18, 1)];

/// The most bits of the input that are tried one after another, and how many terms may be
/// computed for that in all.
pub(crate) const MOST_TRIED: usize = 16;
#[cfg(not(feature = "std"))]
pub(crate) const MAX_TRIED: usize = 1 << 16;
#[cfg(feature = "std")]
pub(crate) const MAX_TRIED: usize = 1 << 21;

/// How many variables deep a diagram may be.
pub(crate) const MAX_DEPTH: usize = 1 << 12;

/// How many conjuncts are looked through for one that decides a new one.
pub(crate) const MAX_SPINE: usize = 16;

/// How many choices between numbers are looked through for the one that is asked for.
pub(crate) const MAX_CHOICES: usize = 4;

/// How many bits of a number may be set for a sum with it to be multiplied out.
pub(crate) const MAX_STEP_BITS: u32 = 2;
