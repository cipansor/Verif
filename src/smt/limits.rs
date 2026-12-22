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

/// The nodes a diagram may visit in one query before the query goes to the SAT solver.
///
/// A diagram that has not come together by then is of a function whose diagram is large,
/// such as a product, and going on costs time the solver makes better use of.
pub(crate) const MAX_DIAGRAM_STEPS: u32 = 1 << 17;

/// How many variables deep a diagram may be.
pub(crate) const MAX_DEPTH: usize = 1 << 12;

/// How many conjuncts are looked through for one that decides a new one.
pub(crate) const MAX_SPINE: usize = 16;
