//! The arena: storage, resets, and the one place it is borrowed.

use crate::smt::limits::{BLAST_MEMO_N, CAP, MAX_VARS};
use crate::smt::term::Node;
#[cfg(feature = "std")]
use core::cell::RefCell;

pub(crate) struct Ctx {
    pub(super) terms: [Node; CAP],
    pub(super) n_terms: usize,
    pub(super) term_key: [u64; CAP],
    pub(super) term_val: [u32; CAP],
    pub(super) term_mask: u32,

    pub(super) var: [u32; CAP],
    pub(super) lo: [u32; CAP],
    pub(super) hi: [u32; CAP],
    pub(super) n_nodes: usize,

    pub(super) uniq_key: [u64; CAP],
    pub(super) uniq_val: [u32; CAP],
    pub(super) uniq_mask: u32,

    pub(super) and_key: [u64; CAP],
    pub(super) and_val: [u32; CAP],
    pub(super) or_key: [u64; CAP],
    pub(super) or_val: [u32; CAP],
    pub(super) xor_key: [u64; CAP],
    pub(super) xor_val: [u32; CAP],
    pub(super) not_key: [u64; CAP],
    pub(super) not_val: [u32; CAP],

    pub(super) var_width: [u8; MAX_VARS],
    pub(super) n_vars: usize,
    pub(super) overflow: bool,
    /// Memo for the BDD blaster: the blasted bits of a term, keyed by term id.
    ///
    /// Validity is scoped by the arena [`Ctx::generation`]: the key stores the term id
    /// *including* its generation bits, and a reset recycles slots under a new generation,
    /// so a stale entry can never be read as a current term's value. Cleared with the arena.
    pub(super) blast_memo_key: [u32; BLAST_MEMO_N],
    pub(super) blast_memo_bits: [[u32; 64]; BLAST_MEMO_N],
    /// Steps taken by the BDD blaster in the current query, against [`MAX_BLAST_STEPS`].
    pub(super) blast_steps: u32,
    /// Steps taken by the BDD *apply* in the current query, against [`MAX_APPLY_STEPS`].
    ///
    /// A separate counter from `blast_steps`: the two bound different work (the term-DAG
    /// walk and the diagram recursion), and a query can blow up in either while staying
    /// small in the other. Both reset per query and both trip `overflow`.
    pub(super) apply_steps: u32,
    /// Steps taken by the SAT blaster in the current query, against [`MAX_BLAST_STEPS`].
    pub(super) sat_blast_steps: u32,
    /// Current recursion depth of the term walk, against [`MAX_WALK_DEPTH`].
    ///
    /// A field rather than a parameter so the recursive walkers do not have to thread it,
    /// and reset per query alongside the step counters.
    pub(super) walk_depth: u32,
    /// Set when a variable index past `MAX_VARS` was requested.
    ///
    /// `overflow` alone is not enough to decide whether to fall back to the SAT engine.
    /// Every place that sets `overflow` is either a BDD arena that filled -- a scale
    /// problem the SAT engine can solve -- or this one, a modelling mistake (asking for
    /// variable #257). In the latter case `var_term` returns the term sentinel, and blasting
    /// the sentinel is *stale*, so a fallback would report `Unsat` for a query that is
    /// really malformed. This flag lets the fallback refuse instead.
    pub(super) var_overflow: bool,
    pub(super) ready: bool,

    // ---- substitution support (weakest-precondition generation) ----
    // `subst_val[i]` is the replacement term for variable `i`, or `NO_SUBST`.
    pub(super) subst_val: [u32; MAX_VARS],
    // Memo for `subst`, stamped with the current epoch so it never needs
    // clearing when a new substitution begins.
    pub(super) subst_memo: [u32; CAP],
    pub(super) subst_epoch: [u32; CAP],
    pub(super) epoch: u32,

    /// Bumped by every [`Ctx::reset`]. Term ids are recycled by a reset, so a handle from
    /// one arena can name a different term in the next. `epoch` cannot serve here: it is
    /// about the substitution memo, and it is also bumped by `clear_subst` within a single
    /// arena. This counter changes only when the arena is wiped.
    ///
    /// It is stored *inside each handle* (see [`Term`]) rather than in a per-slot table,
    /// because a per-slot table is rewritten by the very reset that recycles the slot and
    /// so cannot detect a stale handle. Always kept non-zero so the sentinel's generation
    /// bits never match a live arena.
    pub(super) generation: u32,
    /// Set when a stale handle is touched. Sticky until the next reset, and treated exactly
    /// like `overflow`: the query refuses to answer rather than answer about the wrong term.
    pub(super) stale: bool,
    /// Set when the query is ill-formed: a binary operation over operands of different
    /// widths, a constant that does not fit its width, or two bindings for the same
    /// substitution target. Sticky until the next reset, and treated like `overflow` and
    /// `stale`: the query returns `Unknown` rather than a verdict about a term that was
    /// never written. Each of those is a *refusal*; the alternative in every case is to
    /// pick one of several meanings silently, which is the failure this crate exists to
    /// prevent.
    pub(super) ill_formed: bool,

    /// Makes `Ctx` `!Send` and `!Sync`, so the claim in the `no_std` `with_ctx` SAFETY
    /// comment is enforced by the type system rather than merely asserted. Every field
    /// above is a plain array or integer, so without this marker `Ctx` is auto-`Send` and
    /// auto-`Sync` -- and a type that is `Sync` can be shared across threads, which is
    /// exactly the sharing the single global `static mut CTX` cannot survive. The marker
    /// is a `*mut` because it is the one pointer type with no `Send`/`Sync` impl; it is
    /// never dereferenced, and it costs nothing at runtime.
    pub(super) _not_shared: core::marker::PhantomData<*mut ()>,
}

/// Sentinel: variable `i` has no replacement.
pub(super) const NO_SUBST: u32 = u32::MAX;

/// A compile-time gate that [`Ctx`] is `!Send` and `!Sync`.
///
/// The bare-metal [`with_ctx`] hands out `&'static mut Ctx` from a single global
/// `static mut CTX`, which is sound only while nothing else can reach that
/// context -- no second thread, and no re-entrant call. The `_not_shared` marker
/// is what makes that true, and until now only a comment said so: delete the
/// marker and `Ctx` is auto-`Send` and auto-`Sync` (every remaining field is a
/// plain array or integer), the crate still builds, and the safety argument is
/// quietly false. This turns "the marker is load-bearing" into something the
/// compiler checks on every build.
///
/// The mechanism is inference ambiguity, not a reading of the impls. The trait is
/// implemented for *every* type at `AmbiguousIfImpl<()>`, and again at
/// `AmbiguousIfImpl<InvalidSend>` for every `Send` type. If `Ctx` is `!Send` only
/// the first applies, so the `_` below infers to `()` and this compiles. If `Ctx`
/// *were* `Send`, both would apply and `_` would have no unique value -- an
/// inference error, which is the gate firing. `Sync` is checked the same way, so
/// the fact that this file compiles *is* the proof.
const _: fn() = || {
    trait AmbiguousIfImpl<A> {
        fn some_item() {}
    }
    impl<T: ?Sized> AmbiguousIfImpl<()> for T {}

    #[allow(dead_code)]
    enum InvalidSend {}
    impl<T: ?Sized + Send> AmbiguousIfImpl<InvalidSend> for T {}

    #[allow(dead_code)]
    enum InvalidSync {}
    impl<T: ?Sized + Sync> AmbiguousIfImpl<InvalidSync> for T {}

    let _ = <Ctx as AmbiguousIfImpl<_>>::some_item;
};

// The proof engine needs a small amount of mutable global state. On `std` we
// use a thread-local so parallel tests do not interfere. On bare metal there is
// no `thread_local!`, so we fall back to a single static instance guarded by the
// caller's execution model (single-threaded interrupt context or an outer lock).
#[cfg(feature = "std")]
thread_local! {
    static CTX: RefCell<Ctx> = const { RefCell::new(Ctx::new()) };
}

#[cfg(feature = "std")]
pub(crate) fn with_ctx<R>(f: impl FnOnce(&mut Ctx) -> R) -> R {
    CTX.with(|c| {
        let mut c = c.borrow_mut();
        c.ensure_ready();
        f(&mut c)
    })
}

#[cfg(not(feature = "std"))]
static mut CTX: Ctx = Ctx::new();

#[cfg(not(feature = "std"))]
pub(crate) fn with_ctx<R>(f: impl FnOnce(&mut Ctx) -> R) -> R {
    // SAFETY: `CTX` is a `static mut`, so taking `&mut` to it is a promise that no other
    // reference to it exists. Two things carry that promise. First, `Ctx` is `!Send` and
    // `!Sync` (the `_not_shared` marker), so the arena cannot be shared across threads by
    // any safe code. Second, a bare-metal `no_std` build of this crate is single-threaded:
    // there is no second thread to race. What is left is re-entrancy from an interrupt on
    // the same core, which the type system cannot see -- a handler that runs a query while
    // main is inside one would alias `CTX`. That is the caller's obligation, and it is why
    // the crate documents wrapping queries in a critical section.
    unsafe {
        let ctx = &mut *core::ptr::addr_of_mut!(CTX);
        ctx.ensure_ready();
        f(ctx)
    }
}

/// Run `f` with a clean arena. Handy for tests and deterministic pipelines.
pub fn with_fresh<R>(f: impl FnOnce() -> R) -> R {
    with_ctx(|c| c.reset());
    f()
}

// NOTE: `with_fresh` must not be nested. The inner call wipes the arena, which
// invalidates every `Var` and `Pred` the enclosing scope is still holding. One
// `with_fresh` per proof.
//
// This used to be a warning only, and the warning was accurate about the symptom:
// reusing a stale handle was "use-after-free in the term arena, typically unbounded
// recursion rather than a clean panic". It is now enforced. Every term id *packs* the
// generation that created it into its high bits (see `Term`), the term accessors note a
// mismatch, and `blast`/`subst`/`eval_term` refuse to traverse a stale handle. A query
// that touches one returns `Unknown`, so nesting `with_fresh` degrades to "no answer"
// rather than "an answer about the wrong term" or a stack overflow.
//
// The generation lives *in the handle*, not in a side table keyed by slot. A side table
// cannot detect a recycled slot: the reset that recycles the slot is the same event that
// rewrites the stamp, so a stale handle would read a *current* stamp and be discharged as
// if it named its own term. Packing makes the comparison against the handle's own bits,
// which no later allocation can rewrite.
//
// The check lives in the arena rather than in each handle type on purpose: `Var`,
// `Pred`, `Mem`, `Query` and the rest all carry term ids, and a per-type stamp is one
// that a future type will forget. `proof::Certificate` and `proof::Implication` also
// stamp the generation, so they can refuse without touching the arena at all.

/// Reset the global arena.
pub fn reset() {
    with_ctx(|c| c.reset());
}

/// The current arena generation, bumped by every reset.
///
/// Term ids are recycled when the arena is reset, so a handle from one arena can name a
/// different term in the next. A [`Pred`](crate::smt::Pred) carries no generation of its own (it is a plain
/// handle, kept `Copy` and cheap), so anything that *stores* a handle for later use must
/// record this alongside it and re-check it before use. [`crate::proof::Certificate`] does
/// exactly that: a certificate is valid only in the arena that produced it.
pub fn generation() -> u32 {
    with_ctx(|c| c.generation)
}

/// Number of BDD nodes currently allocated, for diagnostics.
pub fn node_count() -> usize {
    with_ctx(|c| c.n_nodes)
}

/// Number of bit-vector terms currently allocated, for diagnostics.
pub fn term_count() -> usize {
    with_ctx(|c| c.n_terms)
}
