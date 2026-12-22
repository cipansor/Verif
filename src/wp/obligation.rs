//! What a program must establish, and which rule demanded it.

use crate::smt;
use crate::smt::{Pred, Verdict};
use crate::wp::collect::collect;
use crate::wp::stmt::Stmt;

/// Which rule generated an obligation. A failure is reported with its rule, so
/// you know whether the precondition, the body, a loop invariant, or an
/// assertion is at fault.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rule {
    /// `pre => wp(body, post)`: the contract as a whole.
    ///
    /// A loop's *entry* condition is discharged here, as part of the enclosing
    /// context, which is how a backward calculus naturally accounts for it.
    Body,
    /// The invariant is preserved by one iteration, under the guard:
    /// `I && c => wp(body, I)`.
    LoopPreserve,
    /// The invariant together with the negated guard implies what the rest of
    /// the program needs: `I && !c => Q`.
    LoopExit,
    /// The variant strictly decreases on every iteration: `I && c => V' < V`.
    ///
    /// For an unsigned measure this is the whole rule: a strictly decreasing
    /// sequence in a well-founded order cannot be infinite. Because the measure
    /// is a bit-vector expression evaluated with wrapping, a measure that wraps
    /// around is caught here rather than silently accepted.
    LoopVariant,
    /// An in-body assertion holds whenever control reaches it:
    /// `pre => wp(prefix, c)`, where `prefix` is the code before the assertion.
    Assertion,
    /// A call site establishes the callee's precondition:
    /// `wp(rest, post) => requires[actuals]`.
    ///
    /// Failing this means the caller is asking the callee to work in a state the
    /// callee does not accept. It is *not* a fault in the callee.
    CallRequires,
    /// A call could not be modelled at all: the callee may write a variable the
    /// caller did not name, so the caller's state after the call is unknown.
    ///
    /// This is not a proof failure but a modelling one, and it is reported rather
    /// than asserted so that a whole program can be checked in one run.
    CallFrame,
    /// The program has more side obligations than the report can hold, so some were
    /// not checked.
    ///
    /// This exists because silently dropping them is unsound. The cap is
    /// [`MAX_OBLIGATIONS`], and a dropped obligation is one nobody looked at — so a
    /// program could report `Total` while a failing `LoopExit` sat in the part that did
    /// not fit. Reporting the overflow as a *failure* is the only honest answer: the
    /// claim has to shrink to what was actually checked. See `obligations` for where the
    /// flag is raised, and `too_many_obligations_is_reported_not_swallowed` in
    /// `tests/wp.rs`.
    ObligationOverflow,
    /// The precondition cannot hold, so the contract is *vacuously* true.
    ///
    /// `pre => wp(body, post)` is a theorem when `pre` is unsatisfiable, whatever the
    /// body and postcondition say. Every obligation discharges, so `is_verified()` would
    /// return `true` and `establishes()` would say `Total` — for a specification that
    /// constrains nothing, because no run can reach it. This is the vacuity twin of the
    /// truncation defects: the first five let a summary outrun its evidence; this one
    /// gives a proof with no evidence at all.
    ///
    /// Reported as a *failure*, for the same reason [`Rule::ObligationOverflow`] is: the
    /// honest reading is "nothing was proved", not "the contract holds". Reachable
    /// preconditions are a precondition of the verification, not an assumption about it,
    /// and nothing else in the tool checks it. `verify_proc` rarely needs the check, since
    /// a callee's `requires` is normally reachable — but the obligation is generated
    /// whether or not the caller can reach it, so `CallRequires` still reports a real
    /// problem on an unreachable path. The gap is `verify` with a hand-written
    /// precondition, which is the case the probe hit. See
    /// `an_unreachable_precondition_is_not_a_proof` in `tests/wp.rs`.
    VacuousPrecondition,
    /// An [`Stmt::Assume`] cannot hold, so everything after it is unreachable and every
    /// obligation that follows is vacuously true.
    ///
    /// The same failure as [`Rule::VacuousPrecondition`], one level down: the precondition
    /// is reachable, but a *statement inside the body* cuts the path off. `Assume(false);
    /// y := 0` with postcondition `y == 99` used to come back `verified` / `Total`, because
    /// `false => wp(y := 0, y == 99)` is a theorem. The proof constrains nothing, because
    /// no run reaches the code it is supposed to be about.
    ///
    /// A reachable `Assume` is fine and common -- it is how a callee guard or a
    /// case-analysis split is written -- so this is not "Assume is suspicious", it is
    /// "this Assume is unsatisfiable". Reported as a *failure*, like the other vacuity
    /// findings: the honest reading is "nothing was proved", not "the contract holds".
    /// See `an_unreachable_assume_is_not_a_proof` in `tests/wp.rs`.
    ///
    /// The check is *local*: it asks whether the condition can hold at all, not whether it
    /// can hold on the path that reaches it. `Assume(y < 10)` under a precondition that
    /// already forces `y >= 10` cuts the path but is individually satisfiable, so it is not
    /// flagged. That is a limit, not an unsoundness -- the report is still sound, just less
    /// informative in that case. A per-path check would need the path predicate threaded
    /// into `collect`, which is the natural next step if this proves too weak in practice.
    VacuousAssume,
    /// A call is made to a procedure whose postcondition cannot hold, so the callee never
    /// returns.
    ///
    /// A `Call` is modelled as "assume `ensures`; continue". When `ensures` is
    /// unsatisfiable that assumption is `false`, so the *continuation* becomes vacuous --
    /// `false => Q` is a theorem -- and every claim after the call discharges for free.
    /// A report that also had no loops would then say `verified` / `Total` about a program
    /// that cannot reach its postcondition, because it never gets past the call. This is
    /// the call analogue of [`Rule::VacuousAssume`]: a statement inside the body cuts the
    /// path off, and everything downstream is vacuously true.
    ///
    /// Reported as a *failure*, like the other vacuity findings: the honest reading is
    /// "nothing was proved", not "the contract holds". The callee itself is separately
    /// unverified -- `verify_proc` on a body of `skip` with `ensures false` fails its own
    /// contract -- so this finding is about the *caller*, which was trusting a contract
    /// that no run can satisfy. See `a_call_to_a_never_returning_proc_is_not_total` in
    /// `tests/call.rs`.
    DivergentCall,
}

/// A verification condition, attributed to the rule that produced it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Obligation {
    /// The rule this obligation comes from.
    pub rule: Rule,
    /// The predicate that must hold for every input.
    pub goal: Pred,
    /// The arena generation this obligation was built in. `goal` is a term id, and a
    /// reset recycles ids, so a report that outlived its arena would otherwise discharge
    /// an id that now names a different formula — a failing report could read as
    /// verified. Private: callers should not construct one by hand.
    generation: u32,
}

impl Obligation {
    pub(super) fn new(rule: Rule, goal: Pred) -> Obligation {
        Obligation { rule, goal, generation: smt::generation() }
    }

    /// True if this obligation still refers to the arena that produced it.
    pub fn is_current(&self) -> bool {
        self.generation == smt::generation()
    }

    /// Discharge this obligation with the embedded decision procedure.
    ///
    /// Returns [`Verdict::Unknown`] if the arena has been reset since the obligation was
    /// recorded: the goal is a recycled id and no longer names the formula that was
    /// generated, so nothing can be concluded. `Unknown` rather than a verdict is the
    /// honest answer, and it is also the safe one — a stale report reports failure rather
    /// than success.
    pub fn discharge(&self) -> Verdict {
        if !self.is_current() {
            return Verdict::Unknown;
        }
        smt::prove(self.goal)
    }
}

/// Collect the side obligations of `s` — loop rules and assertions — and return
/// the predicate that must hold before `s`, given that `post` must hold after it.
///
/// Nothing is discharged here, so the caller can inspect each obligation with the
/// rule that produced it. The returned predicate is the weakest precondition.
///
/// # A subtlety worth stating
///
/// The cursor — the predicate required after a statement — is rewritten by the
/// assignments that dominate it, because it describes the *actual* state. The
/// obligations recorded along the way are mostly left alone, and that asymmetry
/// is deliberate:
///
/// * An assertion `assert c` is checked in the context of the state that reaches
///   it, so the dominating assignments *do* apply, and the walk applies them.
/// * A loop's preservation and exit conditions are universally quantified over
///   the loop-head state: `I && c => wp(body, I)` has to hold for *every* state
///   satisfying the invariant, not merely for the states the program can reach.
///   Rewriting them with the dominating assignments would make them vacuously
///   true whenever the initialisation pins the variables, which is exactly the
///   bug that turns a broken invariant into a green check. They are therefore
///   recorded in loop-head terms and left alone.
/// * The loop's *entry* condition is not a separate obligation: it is the
///   contract's own `pre => apply(dominators, I)`, which the cursor produces for
///   free once the walk continues past the initialisation.
///
/// # The returned count can be a prefix, so completeness is returned too
///
/// `out` is a fixed-size buffer. A program with more side obligations than `out` holds
/// gets a *prefix* of them, and a bare count of `MAX_OBLIGATIONS` then means either
/// "there were exactly that many" or "there were more and some were dropped" — two
/// different facts with one number. That is the same defect [`writes`](crate::wp::writes) had, and it is
/// the same fix: the third element of the result is `true` only when every side
/// obligation of `s` is in `out`. [`verify`](crate::wp::verify) is the safe entry point and turns a `false`
/// here into a failing [`Rule::ObligationOverflow`]; this function is for a caller who
/// wants the obligations themselves, and it now says when it could not hand them all over.
pub fn obligations<'a>(
    s: &'a Stmt<'a>,
    post: Pred,
    out: &mut [Option<Obligation>],
) -> (Pred, usize, bool) {
    let (goal, n, overflow, _, _) = obligations_checked(s, post, out);
    (goal, n, !overflow)
}

/// [`obligations`], plus whether *any* side obligation had to be dropped.
///
/// The flag is the whole point: [`MAX_OBLIGATIONS`] is a fixed-size buffer, and a
/// program larger than it must not be reported as verified on the strength of the part
/// that fit. [`verify`] turns a raised flag into a failing [`Rule::ObligationOverflow`]
/// obligation. Assertions count: a dropped one is still caught by the contract
/// obligation, but the caller's view of the obligation set is truncated, and a
/// truncated set must not read as a complete one.
pub(super) fn obligations_checked<'a>(
    s: &'a Stmt<'a>,
    post: Pred,
    out: &mut [Option<Obligation>],
) -> (Pred, usize, bool, bool, bool) {
    let mut n = 0;
    let mut overflow = false;
    let mut vacuous = false;
    let mut divergent = false;
    let mut cursor = post;
    collect(s, &mut cursor, out, 0, &mut n, &mut overflow, &mut vacuous, &mut divergent);
    (cursor, n, overflow, vacuous, divergent)
}

/// How many obligations [`verify`](crate::wp::verify) can report at once.
///
/// A [`Report`](crate::wp::Report) actually carries one more slot than this, so that a report-level finding
/// such as [`Rule::ObligationOverflow`] always has somewhere to go. Without that extra
/// slot the overflow notice would itself be dropped by the full buffer — which is exactly
/// how this was missed the first time.
pub const MAX_OBLIGATIONS: usize = 16;
