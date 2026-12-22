//! Execution state: the inlining stack, a path under exploration, and what seeds it.

use crate::mir::exec::env::Env;
use crate::mir::parse::{Const, Place};
use crate::smt::{Pred, Var};
use std::collections::{BTreeMap, BTreeSet};

/// A frame on the inlining stack.
#[derive(Clone, Debug)]
pub(super) struct Frame {
    /// Index into `MirProgram::fns` of the function being executed.
    pub(super) func: usize,
    /// Where the caller resumes once this frame returns.
    pub(super) ret_target: usize,
    /// The caller place that receives the return value, if any.
    pub(super) ret_dest: Option<Place>,
    /// The caller's environment, saved when the call was entered.
    ///
    /// Each function numbers its MIR locals from `_0`, so a local index means
    /// something only inside the function that declared it. Entering a call
    /// therefore has to build a fresh `Env` for the callee, and the caller's own
    /// must be put aside: without this, resuming the caller would use the
    /// callee's locals, so a caller that saved `a` in `_3`, called `g(b)`, and
    /// returned `_3` would read `g`'s `_3` instead. That made a false
    /// postcondition provable, which is the failure mode this crate exists to
    /// avoid.
    pub(super) saved_env: Option<Env>,
    /// The loop cut that was active in the *caller* when this frame made the
    /// call, put aside for the same reason `saved_env` is.
    ///
    /// A loop cut belongs to the function whose loop it describes, so entering a
    /// callee must clear it -- the caller's loop invariant says nothing about the
    /// callee's locals. But the cut has to come back on return: the resumed
    /// caller is still inside its loop, and the next edge into its header must be
    /// checked against the invariant rather than unwound. Clearing `cut` for the
    /// callee and never restoring it left the caller unwinding a loop it had
    /// already cut, so a loop whose step is a same-dump call was reported as a
    /// cutoff once it exceeded `DEFAULT_UNWIND`, even though its invariant was
    /// sufficient. That is an incompleteness, not an unsoundness -- the report is
    /// `Incomplete`, never a false proof -- but it silently discards a valid
    /// proof, which is the failure this crate treats as a defect.
    pub(super) saved_cut: Option<Cut>,
    /// The loop measure that was live in the *caller* when this frame made the
    /// call, put aside for the same reason `saved_cut` is.
    ///
    /// The measure and the cut travel together: the cut says which loop the path
    /// is inside, and the measure is the value at that loop's head. Entering a
    /// callee clears both -- they describe the caller's loop -- but the resumed
    /// caller is still inside it, and its back edge has to compare against the
    /// measure. Restoring the cut without the measure left the caller with a cut
    /// and no head value, so the back edge had nothing to compare and the loop was
    /// reported incomplete ("the loop head was never entered") even when its
    /// measure was sufficient. A proof silently discarded, which this crate treats
    /// as a defect.
    pub(super) saved_variant: Option<(Var, bool)>,
    /// `(caller storage, callee local)` for each argument the caller handed over
    /// through a reference (`&T`, `&mut T`, `&[T]`, `&mut [T]`). The caller side
    /// is the *place* the reference names -- `_2` for `set5(&mut x)` -- not the
    /// reference local, which is a temp.
    ///
    /// The frontend models `&T` as its referent, so these two locals denote the
    /// same storage and the callee's post-state is copied back to the caller's
    /// local on return. A by-value argument is deliberately *not* in this list:
    /// its writes must stay in the callee's frame, or `let b = f(a)` would
    /// mutate `a` and a caller contract about `a` would be checked against the
    /// wrong value.
    ///
    /// This used to hold only the *indexed* references, so a helper that wrote a
    /// field or a scalar through a `&mut` had its write die with the frame: the
    /// caller read its own seed, and `requires: c.lo == 0; ensures: ret == 0` on
    /// `set_lo(c); c.lo` was **proved** against a body that returns 5.
    pub(super) by_ref: Vec<(Place, u32)>,
    /// The caller's frame, or `None` for the root.
    pub(super) caller: Option<Box<Frame>>,
}

/// One state on the worklist.
#[derive(Clone, Debug)]
pub(super) struct State {
    /// The current function, plus the chain of callers to resume into.
    pub(super) frame: Frame,
    pub(super) block: usize,
    pub(super) path: Pred,
    pub(super) env: Env,
    /// Back-edge counts per (function index, block), for the unwind bound.
    pub(super) visits: BTreeMap<(usize, usize), u32>,
    /// How many calls deep this path currently is.
    pub(super) depth: u32,
    /// The loop this path is currently inside, when it was cut by an invariant.
    ///
    /// `None` for every path in a function with no invariant. When set, the
    /// header is assumed to satisfy the invariant on entry and the back edge is
    /// checked against it instead of being unwound.
    pub(super) cut: Option<Cut>,
    /// The `variant:` measure as evaluated at the loop head, with its signedness.
    ///
    /// Set when the entry edge havocs the written locals and assumes the
    /// invariant, so it is the measure over *any* header state satisfying `I` --
    /// the same state the body then runs from. The back edge compares the measure
    /// there against the value here, and the two are related by the body's own
    /// symbolic execution, which is what makes the decrease an induction step
    /// rather than a restatement. `None` when the loop has no measure, or on a
    /// path that has not yet passed the header.
    pub(super) variant_entry: Option<(Var, bool)>,
}

/// A loop that is proved by its invariant rather than by unwinding.
///
/// The shape is the standard one for a CFG. The invariant is *asserted* on every
/// edge into the header -- that single obligation covers both induction cases,
/// because it is `path => I` and the path condition already carries the guard:
///
/// * From outside the loop, `path => I` is *initialisation*: the invariant holds
///   the first time the header is reached.
/// * From a back edge, it is *preservation*: assuming `I` at the head, one more
///   iteration leaves it true.
///
/// The two differ only in what happens next. After a back edge the edge is *not*
/// followed: the assertion has closed the induction, and re-entering would be
/// the unwinding this exists to avoid. After an entry edge the header continues
/// with `I` conjoined onto the path, so the exit edge inherits `I && !guard` --
/// which is what a postcondition is entitled to assume after a loop.
#[derive(Clone, Debug)]
pub(super) struct Cut {
    /// Index of the function the loop belongs to. An inlined callee numbers its
    /// own blocks from `bb0`, so without this a callee's `bb1` could be mistaken
    /// for the caller's loop header and checked against the caller's invariant.
    pub(super) func: usize,
    /// The loop header. An edge into it asserts the invariant.
    pub(super) header: usize,
    /// Blocks with an edge back to `header`. An edge from one of these asserts
    /// the invariant and then stops, rather than re-entering the header.
    pub(super) back_edges: Vec<usize>,
    /// The locals the loop can write, over-approximated.
    ///
    /// At the header these are replaced by fresh values before the invariant is
    /// assumed. This is not an optimisation, it is what makes the proof sound:
    /// without it the exit edge would only ever be taken from the state of the
    /// *first* iteration, so a loop that corrupts the return value on a later
    /// iteration would still verify. An invariant that is true on entry but too
    /// weak to imply the postcondition would then pass -- measured, and it did.
    ///
    /// Over-approximating is safe in the one direction that matters: havocing a
    /// local the loop does not actually write only discards information, so it
    /// can turn a proof into an open obligation but never an open obligation
    /// into a proof.
    pub(super) havoc: Vec<u32>,
    /// The invariant's text, re-evaluated in the post-state of each incoming
    /// edge, because only the executor knows what the locals hold there.
    pub(super) text: String,
    /// The `variant:` measure's text, when the loop carries one.
    ///
    /// `None` means partial correctness only. With a measure, the back edge also
    /// proves `I && guard => V' < V` and `I && guard => V' >= 0`, which is what
    /// turns "the loop is safe if it stops" into "it stops".
    pub(super) variant: Option<String>,
}

/// The loop clauses a function carries: its invariant, and its optional measure.
///
/// Bundled rather than passed as two arguments because they always travel
/// together and are meaningful only together: the invariant locates the loop head,
/// and the measure is evaluated at that head. Two bare `Option<&str>` parameters
/// would let a caller swap them, and a swapped pair would evaluate the invariant
/// as a measure -- a type error at best, and at worst a well-typed expression that
/// silently proves the wrong thing.
#[derive(Clone, Copy, Debug, Default)]
pub struct LoopSpec<'a> {
    /// The `invariant:` text, or `None` when the function has no loop contract.
    pub invariant: Option<&'a str>,
    /// The `variant:` text, or `None` for partial correctness only.
    pub variant: Option<&'a str>,
    /// The `unwind:` bound, or `None` to use [`DEFAULT_UNWIND`].
    ///
    /// A loop with no `invariant:` is unwound; this is how far. Raising it lets a
    /// loop too long for the default be decided, and a bound that is still too
    /// small is *reported* (the path becomes unknown), never silently cut.
    pub unwind: Option<u32>,
}

/// Symbolic inputs a contract names, handed to the executor so that the
/// contract and the body read the *same* variables.
///
/// One struct rather than three parallel slices: the three kinds are always
/// passed together, and bundling them keeps the executor's entry point from
/// growing an argument per projection shape as more are modelled.
#[derive(Default, Clone)]
pub struct Seeds {
    /// `(local, field index, variable, signed)` for each struct field a contract
    /// names. The sign travels with the seed so the executor builds a
    /// `Val::Sym` that knows it, rather than one it has to guess at.
    pub fields: Vec<(u32, u32, Var, bool)>,
    /// `(local, projection chain, variable, signed)` for each *nested* path a
    /// contract names, so the executor's nested store holds the same variable the
    /// contract's `o.i.v` was rewritten to.
    pub nested: Vec<(u32, Vec<u32>, Var, bool)>,
    /// `(local, length variable, element width, element signed)` for each slice
    /// or array argument.
    pub lens: Vec<(u32, Var, u8, bool)>,
    /// `(local, field chain, length variable)` for each slice- or `str`-typed field
    /// of a struct argument, so `self.slice.len()` reads the same variable the
    /// contract's `self.slice.len()` would.
    pub field_lens: Vec<(u32, Vec<u32>, Var)>,
    /// The fixed length for each array argument, so a symbolic subscript knows
    /// the domain to enumerate. A slice has no entry, and its `xs[i]` stays
    /// refused.
    pub array_lens: Vec<(u32, u64)>,
    /// The enumeration length for each *slice* whose contract subscripted it
    /// symbolically *and* established `len <= MAX_INDEX_CHAIN`. Without an entry
    /// the executor builds no chain, so a slice subscript stays refused; the entry
    /// exists only because the caller proved the length is bounded, which is what
    /// makes a finite chain an honest model of the whole slice.
    pub slice_steps: Vec<(u32, u64)>,
    /// `(local, index, variable, signed)` for each element a contract names.
    pub elems: Vec<(u32, u64, Var, bool)>,
    /// `(local, field chain, index, variable, signed)` for each element of an array reached
    /// through a field path (`o.a[0]`) that a contract names. Keyed by the whole path, so
    /// `o.a[0]` and `o.b[0]` cannot collide.
    pub path_elems: Vec<(u32, Vec<u32>, u64, Var, bool)>,
    /// `(local, tag variable, tag width, discriminants)` for each enum-typed
    /// argument a contract names a variant of.
    ///
    /// The tag is a symbolic input whose domain is the set of variant
    /// discriminants, because a value of the enum always has one of them — a
    /// property of the type, not an assumption about the caller. The run assumes
    /// that domain on the initial path, which is what makes the `otherwise` arm of
    /// an exhaustive `match` (which rustc lowers to `unreachable`) genuinely
    /// unreachable instead of a spurious panic.
    pub tags: Vec<(u32, Var, u8, Vec<u64>)>,
    /// `(local, variant, variable, width, signed)` for each variant payload a
    /// contract names, so `m.Data` in a contract and `((_1 as Data).0)` in the
    /// body name one variable rather than two that look alike.
    pub payload_seeds: Vec<(u32, u64, Var, u8, bool)>,
    /// `(local, field index, tag variable, tag width, discriminants)` for each
    /// *enum-typed field* of a struct argument. Seeded so a `match` on the field
    /// decides, with the tag's domain assumed on the initial path -- the same rule
    /// [`tags`](Self::tags) follows for an enum argument.
    pub field_tags: Vec<(u32, u32, Var, u8, Vec<u64>)>,
    /// `(variable index, value)` for each variable the precondition pins to a
    /// constant.
    ///
    /// The variable is seeded with the literal instead of a fresh symbolic input.
    /// Sound -- every model of the precondition has it equal to that -- and it is
    /// what lets a body whose only operand is pinned build its operations on a
    /// literal, where the constant folds collapse them. Keyed by the variable's own
    /// index, so a pin applies wherever that variable is seeded: an argument (whose
    /// index is its local), a struct field, a nested path, or an element. See
    /// [`crate::smt::pinned_vars`].
    pub pins: Vec<(u32, u64)>,
}

/// The contract of the function under verification, in *text* form, so a
/// recursive call can be checked and assumed at the call site.
///
/// A self-call is not inlined: inlining it is what made a recursive function
/// fail at the depth bound. Instead the call becomes the induction step of a
/// well-founded recursion -- the precondition is *proved* of the call's
/// arguments, the `decreases:` measure is *proved* to shrink, and the
/// postcondition is then *assumed* for the result. The measure is what makes the
/// assumption an induction hypothesis rather than a restatement of the goal, so
/// it is required: without one the call falls back to the old inlining.
///
/// The text is carried rather than a pre-built predicate because only the
/// executor knows what the arguments hold at the call site, and the same text has
/// to be evaluated there rather than at entry.
#[derive(Clone, Debug)]
pub struct Recursion {
    /// Raw `requires:` texts.
    pub requires: Vec<String>,
    /// Raw `ensures:` texts. At least one is needed: with no postcondition there
    /// is nothing to assume, so the call falls back to inlining.
    pub ensures: Vec<String>,
    /// The `decreases:` measure.
    pub decreases: String,
    /// The argument names whose types are signed, for the measure's relation.
    pub signed: BTreeSet<String>,
    /// The program's `const` table, so a measure or contract naming a constant
    /// resolves the way the body's use site does.
    pub consts: BTreeMap<String, Const>,
    /// Whether the return type is signed, for a postcondition comparison.
    pub ret_signed: bool,
}

/// The recursion context threaded through the walk: the contract text plus the
/// measure's value at *entry*, which the decrease test compares against.
pub(super) struct RecCtx {
    pub(super) rec: Recursion,
    /// The measure evaluated in the entry state, with its signedness.
    pub(super) measure_entry: Option<(Var, bool)>,
}
