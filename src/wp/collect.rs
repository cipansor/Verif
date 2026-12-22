//! The backward walk that records every side obligation.

use crate::smt;
use crate::smt::Pred;
use crate::wp::obligation::{Obligation, Rule};
use crate::wp::stmt::{Stmt, havoc_writes};
use crate::wp::transform::{distinct_targets, ite_pred, variant_after, wp, wp_of};

/// Walk `s` backwards, appending loop and assertion obligations to `out`.
///
/// `cursor` is the predicate required at the current program point *after* the
/// statement, so the walk starts from the postcondition and ends with the weakest
/// precondition. This is the direction Hoare logic runs in, and getting it
/// backwards is the classic way to generate a vacuous verification condition.
///
/// `start` is the first slot of `out` that belongs to this statement. An
/// assignment rewrites only the slots in `start..*n`, which keeps a branch's
/// assignments from reaching into the sibling branch's obligations while still
/// letting the enclosing assignments rewrite both.
#[allow(clippy::too_many_arguments)]
pub(super) fn collect<'a>(
    s: &'a Stmt<'a>,
    cursor: &mut Pred,
    out: &mut [Option<Obligation>],
    start: usize,
    n: &mut usize,
    overflow: &mut bool,
    vacuous: &mut bool,
    divergent: &mut bool,
) {
    match s {
        Stmt::Seq { first, second } => {
            // Backwards: handle the second statement first, then the first.
            collect(second, cursor, out, start, n, overflow, vacuous, divergent);
            collect(first, cursor, out, start, n, overflow, vacuous, divergent);
        }
        Stmt::Assign { var, expr } => {
            *cursor = smt::substitute(*cursor, &[(*var, *expr)]);
            // Assertions recorded to the right are reached only after this
            // assignment, so it dominates them and must be substituted in. Bounded by
            // `program_limit` so the reserved notice slot is never rewritten here.
            let stop = (*n).min(program_limit(out));
            for slot in out[start..stop].iter_mut() {
                if let Some(ob) = slot {
                    if ob.rule == Rule::Assertion || ob.rule == Rule::CallRequires {
                        *slot = Some(Obligation::new(
                            ob.rule,
                            smt::substitute(ob.goal, &[(*var, *expr)]),
                        ));
                    }
                }
            }
        }
        Stmt::AssignMany { binds } => {
            debug_assert!(distinct_targets(binds), "AssignMany targets must be distinct");
            *cursor = smt::substitute(*cursor, binds);
            for slot in out[start..*n].iter_mut() {
                if let Some(ob) = slot {
                    if ob.rule == Rule::Assertion || ob.rule == Rule::CallRequires {
                        *slot = Some(Obligation::new(ob.rule, smt::substitute(ob.goal, binds)));
                    }
                }
            }
        }
        Stmt::Call { proc_, actuals, writes } => {
            // Claims already recorded to the right of this call are dominated by it; they
            // are rewritten at the end of this arm.
            let entry_n = *n;
            if !Stmt::frame(proc_, actuals, writes) {
                // Unmodelled, not merely unproved. Report it as an obligation that
                // can never hold, rather than asserting and aborting: a verifier
                // that panics on a bad input is a verifier you cannot run on a
                // program you do not yet trust.
                push_checked(out, n, overflow, Rule::CallFrame, smt::truth(false));
                *cursor = smt::truth(false);
                return;
            }
            // `requires[actuals]` is what the caller must establish *at this
            // point*, so it is recorded like an assertion: the assignments that
            // dominate it rewrite it, and `verify` wraps it with the precondition.
            // The rename is simultaneous, so `requires` and `ensures` are
            // substituted independently.
            push_checked(
                out,
                n,
                overflow,
                Rule::CallRequires,
                smt::substitute(proc_.requires, actuals),
            );
            // After the call, `ensures[actuals]` may be *assumed*. Assumption in a
            // backward calculus is implication: `ensures => Q`, not `ensures && Q`.
            // Conjoining would demand that the callee's result satisfy the caller's
            // postcondition on its own, which is not the rule and makes every
            // interesting call unprovable.
            //
            // The written variables are *havoced* first: each caller-side target is
            // renamed to a fresh variable, in both the assumption and the
            // continuation. Without this the two sides share a name, and then the
            // value the variable held *before* the call is mistaken for the value it
            // holds after — so `c := 99; c := bump(a)` would "prove" `c == 99`. The
            // fresh name is universally quantified by the prover, which is exactly
            // the right reading: the caller must be correct for *every* result the
            // contract permits.
            let renamed_ensures = smt::substitute(proc_.ensures, actuals);
            let (havoc, n_havoc) = havoc_writes(actuals, writes);
            let renamed_ensures = smt::substitute(renamed_ensures, &havoc[..n_havoc]);
            let continuation = smt::substitute(*cursor, &havoc[..n_havoc]);
            // A postcondition that cannot hold means the callee never returns, so the
            // `implies(renamed_ensures, ...)` below is `false => ...` -- a theorem. Every
            // claim after the call discharges for free and, with no loops in the program,
            // the report says `verified` / `Total` about a program that cannot get past the
            // call. Record it here, where the cut is, exactly as an unsatisfiable `Assume`
            // is recorded. `prove(not ensures)` is a definite answer, and an `Unknown`
            // leaves the report alone -- the same conservative choice the `Assume` arm
            // makes.
            if smt::prove(smt::not(renamed_ensures)).is_proved() {
                *divergent = true;
            }
            // A claim to the *right* of the call is only made for the states the call can
            // produce, so it must be checked under the assumption the call makes:
            // `ensures[actuals] => goal`, with the written targets havoced so the pre-call
            // values are not confused with the post-call ones. Without this the claim was
            // checked in the pre-call state, and `a := 5; c := double(a); assert c == 10`
            // was refuted with `c = 1` even though the callee's own contract guarantees
            // `c == 10`. This is the call analogue of the `if` and `while` rewrites above,
            // and the third construct to need it.
            //
            // Both halves of the transformation are required, unlike the `if` and `while`
            // cases: those describe the entry state in the *same* variables, but the call
            // renames every written target, so the goal must be havoced too. Wrapping the
            // goal without substituting would leave `implies(v == a + a, c == 10)` --
            // `c` free, hence still refuted -- and the fix would look right while changing
            // nothing. `guard_range` cannot do this, so the loop is written out.
            if entry_n > start {
                for slot in out[start..entry_n].iter_mut() {
                    if let Some(ob) = slot {
                        if ob.rule == Rule::Assertion || ob.rule == Rule::CallRequires {
                            let goal = smt::substitute(ob.goal, &havoc[..n_havoc]);
                            *slot =
                                Some(Obligation::new(ob.rule, smt::implies(renamed_ensures, goal)));
                        }
                    }
                }
            }
            *cursor = smt::implies(renamed_ensures, continuation);
        }
        Stmt::Assume(c) => {
            // An `Assume` that cannot hold makes every obligation after it vacuous, and
            // `is_verified` cannot see that: `false => Q` is a theorem for any `Q`. Record
            // the finding at the Assume itself, where the cut is, rather than letting the
            // report claim a proof of unreachable code. `prove(not c)` is a definite
            // answer; an `Unknown` here leaves the report alone.
            if smt::prove(smt::not(*c)).is_proved() {
                *vacuous = true;
            }
            // A dominating `assume` is part of the context for every claim to its right:
            // `assume k; assert c` is the obligation `k => c`, not `c`. The backward walk
            // reaches the `assume` *after* the claims it dominates, so they are all in
            // `start..*n` by now.
            guard_range(out, start, *n, *c);
            *cursor = smt::implies(*c, *cursor);
        }
        Stmt::Assert(c) => {
            // The claim is `c`, in the state that reaches the assertion. That state is
            // fixed by the assignments that dominate it (applied later, as substitutions)
            // and by the guards, invariants and assumes that dominate it (applied here, as
            // context, by `guard_range` at the enclosing construct). Recording
            // `implies(*cursor, *c)` instead would ask only that `c` hold whenever the
            // *continuation* is satisfiable, which is a weaker claim and not the one an
            // assertion makes.
            //
            // Recorded through `push_checked`, not `push`. An assertion dropped by a full
            // buffer used to be silent, on the argument that the backward walk still
            // conjoins `c` into the weakest precondition, so the contract obligation
            // catches it. That is true of *`verify`*, but it left `obligations` lying: its
            // `complete` flag is documented to be `false` when an obligation was dropped,
            // and it stayed `true` for a program with more assertions than the buffer
            // holds. Two answers to one question again, which is the defect this whole
            // family of flags exists to remove. Raising the flag here makes `verify`
            // refuse a report whose obligation list is truncated -- the honest reading of
            // `Rule::ObligationOverflow` -- and makes the flag true to its contract.
            push_checked(out, n, overflow, Rule::Assertion, *c);
            *cursor = smt::and(*c, *cursor);
        }
        Stmt::If { cond, then_, else_ } => {
            let after = *cursor;
            // The claims already recorded to the *right* of this `if` are dominated by it,
            // so its effect has to reach them: a claim `g` after `if c then A else B` is
            // only made for the states the `if` can produce, i.e. `wp(if, g)`. Without
            // this, `if x == 1 { x := 1 } else { x := 2 }; assert x == 1 || x == 2` was
            // reported as a failure even though the contract obligation proved it -- the
            // assertion was checked as if the `if` were not there.
            let entry_n = *n;
            // Each branch is walked in its own slot range so its assignments do
            // not rewrite the sibling's obligations.
            let then_start = *n;
            let mut then_cursor = after;
            collect(then_, &mut then_cursor, out, *n, n, overflow, vacuous, divergent);
            let then_end = *n;
            let else_start = *n;
            let mut else_cursor = after;
            collect(else_, &mut else_cursor, out, *n, n, overflow, vacuous, divergent);
            let else_end = *n;
            // A claim in a branch is only made for the states that reach it, so each
            // branch's claims are checked under its guard. The guard is in the state at
            // the `if`, and the branch's own assignments have already been applied to the
            // claims, so wrapping here (rather than substituting the guard in) is what
            // keeps the guard about the *entry* state.
            guard_range(out, then_start, then_end, *cond);
            guard_range(out, else_start, else_end, smt::not(*cond));
            // Now the dominated claims, using the same branch-conditional shape the cursor
            // gets. `wp_of` is the pure calculus, so this records nothing new.
            for slot in out[start..entry_n].iter_mut() {
                if let Some(ob) = slot {
                    if ob.rule == Rule::Assertion || ob.rule == Rule::CallRequires {
                        let goal = ite_pred(*cond, wp_of(then_, ob.goal), wp_of(else_, ob.goal));
                        *slot = Some(Obligation::new(ob.rule, goal));
                    }
                }
            }
            *cursor = ite_pred(*cond, then_cursor, else_cursor);
        }
        Stmt::While { cond, invariant, variant, body } => {
            let inv = *invariant;
            let q = *cursor;
            // Slots recorded before this arm ran are claims to the *right* of the loop, and
            // they are dominated by it; see the rewrite at the end of this arm.
            let entry_n = *n;
            // Preservation, universally quantified over the loop-head state.
            push_checked(
                out,
                n,
                overflow,
                Rule::LoopPreserve,
                smt::implies(smt::and(inv, *cond), wp(inv, body)),
            );
            // Termination, when a variant was supplied. The measure after one
            // iteration is computed by symbolic evaluation of the body, so the
            // obligation is `I && c => V' < V` with `V'` derived, not restated.
            if let Some(v) = variant {
                let after = variant_after(body, *v);
                push_checked(
                    out,
                    n,
                    overflow,
                    Rule::LoopVariant,
                    smt::implies(smt::and(inv, *cond), smt::ult(after, *v)),
                );
            }
            // Exit: the invariant and the failed guard must satisfy whatever the
            // rest of the program needs.
            push_checked(
                out,
                n,
                overflow,
                Rule::LoopExit,
                smt::implies(smt::and(inv, smt::not(*cond)), q),
            );
            // Obligations inside the body are checked under the invariant and the
            // guard, which is the context every iteration begins from. The invariant and
            // guard describe the loop-head state, so they are attached as context after
            // the body's assignments have been applied, never substituted through them.
            let body_start = *n;
            let mut body_cursor = inv;
            collect(body, &mut body_cursor, out, *n, n, overflow, vacuous, divergent);
            let body_end = *n;
            guard_range(out, body_start, body_end, smt::and(inv, *cond));
            // A claim *after* the loop is only made for the states the loop can produce, so
            // it is checked under the loop's exit condition, `invariant && !guard`. This is
            // the loop analogue of the `if` rewrite above, and it was missing for the same
            // reason: the claim was checked in the *pre-loop* state. `while x < 3 inv x <= 3
            // { x := x + 1 }; assert x >= 3` was reported as a failure even though the
            // loop's own `LoopExit` obligation proves the claim at every state the loop can
            // leave. `LoopExit` is deliberately not touched here: it is `inv && !cond => q`
            // and already carries its own context, so wrapping it again would only weaken it.
            if entry_n > start {
                let exit = smt::and(inv, smt::not(*cond));
                guard_range(out, start, entry_n, exit);
            }
            // All a caller may assume after the loop is the invariant.
            *cursor = inv;
        }
        Stmt::Skip => {}
    }
}

/// The last slot of a report's buffer is reserved for a report-level finding, so the
/// program's own obligations never fill it. See [`push_notice`].
fn program_limit(out: &[Option<Obligation>]) -> usize {
    out.len().saturating_sub(1)
}

/// Record an obligation about the program, if there is room below the reserved slot.
///
/// Used for assertions, where dropping one is not a soundness problem: a dropped
/// assertion still poisons the weakest precondition, so the contract obligation catches
/// it. Claim-carrying obligations use [`push_checked`], which reports the drop.
/// Strengthen the state claims in `out[start..end]` with the context that reaches them.
///
/// An assertion and a call's precondition are claims about the state at a point, and that
/// state is reached only under the guards, invariants and assumes that dominate the point.
/// Attaching the context turns `c` into `context => c`. Without it a correct program such
/// as `if x == 1 { assert x == 1 }` was reported as a failure, because the assertion was
/// checked against every `x` rather than the `x` the guard admits. Loop obligations are
/// deliberately not touched: they are universally quantified over the loop-head state and
/// carry their own context.
fn guard_range(out: &mut [Option<Obligation>], start: usize, end: usize, context: Pred) {
    for slot in out[start..end].iter_mut() {
        if let Some(ob) = slot {
            if ob.rule == Rule::Assertion || ob.rule == Rule::CallRequires {
                *slot = Some(Obligation::new(ob.rule, smt::implies(context, ob.goal)));
            }
        }
    }
}

/// Record a report-level finding in the reserved trailing slot.
///
/// The distinction matters: an overflow notice that is itself dropped by the full buffer
/// is worse than useless, because the report then looks clean. A finding is therefore never
/// dropped -- if the reserved slot is already taken, the newer finding replaces it.
///
/// There is exactly one reserved slot and up to three findings, so the calls are ordered
/// from least to most severe: the slot is overwritten by each later call, and the most
/// severe finding survives. `Rule::VacuousPrecondition` is last and therefore wins, which
/// is the documented precedence -- a contract that was never about anything is the stronger
/// statement than "some obligations did not fit".
pub(super) fn push_notice(out: &mut [Option<Obligation>], n: &mut usize, rule: Rule, goal: Pred) {
    if *n < out.len() {
        out[*n] = Some(Obligation::new(rule, goal));
        *n += 1;
    } else {
        let last = out.len() - 1;
        out[last] = Some(Obligation::new(rule, goal));
    }
}

/// Like [`push`], but records that an obligation was dropped when the buffer is full.
///
/// Used for the obligations that carry a *claim*: a dropped loop rule or call rule is a
/// missing proof, and the report has to say so. Dropping one silently would let
/// `verified` mean "the obligations that fit were fine", which is not what a reader
/// takes it to mean.
fn push_checked(
    out: &mut [Option<Obligation>],
    n: &mut usize,
    overflow: &mut bool,
    rule: Rule,
    goal: Pred,
) {
    if *n < program_limit(out) {
        out[*n] = Some(Obligation::new(rule, goal));
        *n += 1;
    } else {
        *overflow = true;
    }
}
