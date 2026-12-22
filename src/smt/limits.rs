//! The compile-time budgets that bound memory, work and stack.

use crate::smt::term::Node;

/// Node budget for the arena. This is the only tuning knob.
pub const CAP: usize = 1 << 14;

/// Slots in each bit-blaster's memo, rounded to a power of two.
///
/// The blasters walk a term as a tree, but a term built by a fold (`pow`, the divider) is
/// a *DAG*: a shared subterm is re-walked once per path to it, and for a 32-step fold that
/// is 2^32 walks of the same few hundred nodes. The arena never fills, so the existing
/// overflow guard never fires, and the query simply never returns. A memo on the blasted
/// value of each term collapses those paths: the same query drops from more than 10^8
/// visits to a few hundred. 128 slots is enough for the fold terms a single query touches;
/// it is deliberately small because the table lives in the arena (see `Ctx`), which is
/// allocated once and must stay well inside a thread's stack.
pub(super) const BLAST_MEMO_N: usize = 128;

/// Step budget for one bit-blasting pass, the companion to [`BLAST_MEMO_N`].
///
/// A memo makes the fold walks cheap, but a memo is a cache, not a guarantee: a term shape
/// that evicts its own entries could still recompute. This bounds the *work* directly. When
/// it trips, the pass stops and the query degrades exactly as an arena overflow does -- the
/// BDD pass hands off to the SAT engine, the SAT pass reports `Unknown` -- so the answer
/// stays sound and the call always returns. The value is far above every query in the test
/// corpus (the largest measured pass is a few thousand steps) and far below the 10^8-step
/// blow-up it exists to stop.
pub(crate) const MAX_BLAST_STEPS: u32 = 1 << 22;

/// Step budget for the BDD *apply* during one query, the third of the engine's bounds.
///
/// `MAX_BLAST_STEPS` counts visits to the term DAG, which is where a fold (`pow`, the
/// divider) blows up when it is walked as a tree. But the DAG walk is not the only place
/// that can run away: the BDD `apply2` recurses over the *diagram*, and a boolean function
/// whose BDD is exponentially larger than its formula -- a wide division by a
/// non-power-of-two constant is the shape here -- makes that recursion, not the DAG walk,
/// the unbounded work. Measured on `udiv(x, 15)`: the DAG walk is ~330 steps while `apply2`
/// passes 4 000 000, and with no budget of its own the query never returns.
///
/// The bound is chosen from measurement, not taste. Over both corpus files the largest
/// legitimate query takes **57 191** apply steps (a u64 comparison); the pathological one
/// exceeds 4 000 000. 1 << 19 = 524 288 sits an order of magnitude above every decided
/// query and an order of magnitude below the blow-up, so it never changes a verdict in the
/// corpus while turning a hang into an answer. Because it is *charged per apply* it also
/// bounds the latency: the pathological query returned in about six seconds instead of
/// never (4 194 304 steps, the old pass's implied ceiling, took ~50s).
pub(crate) const MAX_APPLY_STEPS: u32 = 1 << 19;

/// Depth budget for the recursive term walk, the fourth of the engine's bounds.
///
/// The other three budgets count *steps*, and steps are not what a stack overflow is made
/// of. A term walk that is 262 levels deep takes only a few hundred steps, so it passes
/// every step budget and then aborts the process on the recursion -- which is worse than a
/// slow answer, because the crate's whole contract is that an undecidable query is
/// *reported*, never a crash. The shape that reaches this depth is a fold-built term: a
/// wide division by a non-power-of-two constant builds a chain of adders and muxes whose
/// length is proportional to the width, and the walk has no memo for the *stack*, only for
/// the visits.
///
/// The bound is chosen from measurement. Over both corpus files the deepest legitimate walk
/// is **138** levels; `udiv(x, 3)` at 64 bits reaches **262** and is the query that
/// overflowed a 2 MiB stack in release (a `blast` frame is ~2.3 KiB, so the walk wanted
/// ~600 KiB and then some). 128 would refuse a query the corpus already decides, so the
/// bound sits at **192**: above every decided query with margin, below the observed blow-up.
/// A trip sets `overflow`, so the query routes to the SAT fallback and from there to
/// `Unknown` -- sound, and it *returns*.
pub(crate) const MAX_WALK_DEPTH: u32 = 192;

/// How many leaves of an `And`/`Or` spine the structural cancellation in
/// [`Ctx::cancel_through_spine`] inspects.
///
/// A path condition is a left-nested chain, so the conjunct that cancels a later term
/// can sit deeper than the root; walking the spine is what reaches it. The cap keeps the
/// check O(1) per connective -- it is on the construction path of every `and`/`or`, so it
/// has to be cheap -- and truncating it only *misses* cancellations, never invents one.
pub(crate) const MAX_CONJ: usize = 16;

/// Worst-case arena memory in bytes, so an integrator can budget statically.
pub const ARENA_BYTES: usize =
    CAP * (core::mem::size_of::<Node>() + 2 * core::mem::size_of::<u32>());

/// Maximum number of symbolic variables per thread.
pub const MAX_VARS: usize = 256;

/// Maximum number of assignments reported in a counterexample.
pub const MAX_CEX: usize = 16;

/// The most variables one precondition may pin to a constant.
///
/// `std`-only for the same reason as [`pinned_vars`]: its only caller is the MIR
/// frontend, which is behind the feature.
#[cfg(feature = "std")]
pub(crate) const MAX_PINS: usize = 16;
