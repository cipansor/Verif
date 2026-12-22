//! Weakest preconditions, and the symbolic step a loop measure is checked by.

use crate::smt;
use crate::smt::{Pred, Var};
use crate::wp::frame::{MAX_WRITES, writes};
use crate::wp::obligation::{Obligation, Rule};
use crate::wp::stmt::{Stmt, havoc_writes};

/// The weakest precondition of `post` under `s`.
///
/// This is the textbook definition, written as recursion on the syntax:
///
/// ```text
/// wp(skip, Q)          = Q
/// wp(x := e, Q)        = Q[x := e]
/// wp(assume c, Q)      = c => Q
/// wp(assert c, Q)      = c && Q
/// wp(s1; s2, Q)        = wp(s1, wp(s2, Q))
/// wp(if c then A else B, Q) = (c && wp(A,Q)) || (!c && wp(B,Q))
/// wp(while c inv I { B }, Q) = I        (with the three loop conditions
///                                        checked separately, see `obligations`)
/// wp(call p(a), Q)     = ensures[a]' => Q'   (with the written targets havoced;
///                                        `false` if the frame is not modelled)
/// ```
///
/// For `while` the returned predicate is the invariant, because that is all the
/// weakest-precondition calculus can conclude without a variant to show
/// termination. The obligations that make the invariant sound — preservation and
/// exit — are produced by [`obligations`](crate::wp::obligations), and by [`verify`](crate::wp::verify), which runs them.
///
/// A call applies the *same* rule as [`obligations`](crate::wp::obligations), including the frame check
/// [`Stmt::frame`]. There is no report here to carry a failure, so an unmodelled call
/// returns `false`: nothing is guaranteed about the state after a call whose writes the
/// caller did not name. Skipping the check would make `wp` assume that every variable the
/// callee writes kept its old value, which is how `wp(call, g == 7)` once proved that a
/// callee which zeroes `g` had not.
pub fn wp(post: Pred, s: &Stmt<'_>) -> Pred {
    wp_of(s, post)
}

pub(super) fn wp_of(s: &Stmt<'_>, post: Pred) -> Pred {
    match s {
        Stmt::Skip => post,
        Stmt::Assign { var, expr } => smt::substitute(post, &[(*var, *expr)]),
        Stmt::AssignMany { binds } => smt::substitute(post, binds),
        Stmt::Call { proc_, actuals, writes } => {
            // Same rule as `collect`, including the havoc *and the frame check*; see the
            // comment there. The frame check is not optional: without it this rule
            // silently assumes the caller's variables that the callee writes keep their
            // old values, and `wp(call, Q)` comes out true for a `Q` the call cannot
            // establish. `collect` reports the bad frame as an obligation; here there is
            // no report to report to, so the honest weakest precondition of an unmodelled
            // call is `false` -- nothing is guaranteed about the state after it.
            if !Stmt::frame(proc_, actuals, writes) {
                return smt::truth(false);
            }
            let renamed = smt::substitute(proc_.ensures, actuals);
            let (havoc, n_havoc) = havoc_writes(actuals, writes);
            let renamed = smt::substitute(renamed, &havoc[..n_havoc]);
            let post = smt::substitute(post, &havoc[..n_havoc]);
            smt::implies(renamed, post)
        }
        Stmt::Assume(cond) => smt::implies(*cond, post),
        Stmt::Assert(cond) => smt::and(*cond, post),
        Stmt::Seq { first, second } => {
            let after_second = wp_of(second, post);
            wp_of(first, after_second)
        }
        Stmt::If { cond, then_, else_ } => {
            let t = wp_of(then_, post);
            let e = wp_of(else_, post);
            ite_pred(*cond, t, e)
        }
        Stmt::While { invariant, .. } => *invariant,
    }
}

/// `c ? t : e` as a predicate.
pub fn ite_pred(c: Pred, t: Pred, e: Pred) -> Pred {
    smt::or(smt::and(c, t), smt::and(smt::not(c), e))
}

/// Whether every target in a simultaneous assignment is distinct.
///
/// A repeated target would make the result depend on evaluation order, which is
/// the one thing a simultaneous assignment is supposed to rule out. This is
/// quadratic, but only runs under `debug_assertions` and the lists are short.
pub(super) fn distinct_targets(binds: &[(Var, Var)]) -> bool {
    for (i, (target, _)) in binds.iter().enumerate() {
        for (other, _) in binds.iter().skip(i + 1) {
            if target == other {
                return false;
            }
        }
    }
    true
}

/// The value of the expression `e` after executing `s`, as a symbolic word.
///
/// This is symbolic evaluation, not the weakest-precondition calculus: it builds
/// an expression rather than a predicate, so a conditional yields `ite` instead
/// of a conjunction. It is what lets a loop variant be written once and have its
/// next-iteration value derived.
///
/// * `Assign { var, expr }` substitutes, so `e` is read in the new state.
/// * `If` produces `ite(cond, then_value, else_value)`.
/// * `Seq` composes in the order the statements run.
/// * `Assume` and `Assert` do not change the state, so the value passes through.
pub fn variant_after(s: &Stmt<'_>, e: Var) -> Var {
    match s {
        Stmt::Skip | Stmt::Assume(_) | Stmt::Assert(_) => e,
        // A measure over a variable the call does not write survives it, because the
        // derived frame is complete. A measure over one the call *does* write has an
        // unknown value afterwards, so it is havoced: the resulting obligation then
        // mentions a fresh variable and cannot be discharged, which is the honest
        // answer — a call that writes the measure makes termination unprovable.
        Stmt::Call { actuals, writes, .. } => {
            let (havoc, n_havoc) = havoc_writes(actuals, writes);
            smt::substitute_word(e, &havoc[..n_havoc])
        }
        Stmt::Assign { var, expr } => smt::substitute_word(e, &[(*var, *expr)]),
        Stmt::AssignMany { binds } => smt::substitute_word(e, binds),
        Stmt::Seq { first, second } => variant_after(first, variant_after(second, e)),
        Stmt::If { cond, then_, else_ } => {
            let t = variant_after(then_, e);
            let el = variant_after(else_, e);
            smt::ite(*cond, t, el)
        }
        // A nested loop's effect on the measure is *not* a no-op, and treating it as one
        // was a soundness hole in the termination claim. `while i < 100 { i := i + 1;
        // while i != 0 { i := 0 } }` diverges -- the inner loop resets the counter every
        // iteration -- but with the inner loop read as "leaves `i` alone", the outer
        // obligation `100 - i' < 100 - i` came back `Valid` and the report claimed `Total`
        // for a program that never halts.
        //
        // The honest reading is that after a nested loop, every variable its body can
        // write has an *unknown* value: the loop runs an unknown number of times, so the
        // value is the result of applying the body some non-negative number of times. So
        // havoc exactly those variables. A measure that does not mention them survives
        // untouched, which is what makes the common shape (an inner scan over `j`, an
        // outer measure over `i`) still provable. A measure that *does* mention them
        // becomes an obligation about a fresh variable, which cannot be discharged --
        // the caller must then supply a measure that accounts for the inner loop, which
        // is the real obligation when nesting loops.
        Stmt::While { body, .. } => {
            let frame = writes(body);
            if !frame.complete {
                // The write set is not the truth, so the effect is unknown outright.
                return smt::var(smt::bits(e));
            }
            let mut binds = [(Var::SENTINEL, Var::SENTINEL); MAX_WRITES];
            let mut n = 0;
            for v in frame.vars[..frame.n].iter() {
                binds[n] = (*v, smt::var(smt::bits(*v)));
                n += 1;
            }
            smt::substitute_word(e, &binds[..n])
        }
    }
}

/// Check a loop for termination by an explicit variant, returning the obligation.
///
/// `variant` is the measure in loop-head terms; `body` is the loop body. The
/// obligation is `invariant && guard => variant_after(body) < variant`, which for
/// an unsigned measure is both necessary and sufficient for the loop to make
/// progress.
pub fn termination_obligation(
    guard: Pred,
    invariant: Pred,
    variant: Var,
    body: &Stmt<'_>,
) -> Obligation {
    Obligation::new(
        Rule::LoopVariant,
        smt::implies(smt::and(invariant, guard), smt::ult(variant_after(body, variant), variant)),
    )
}
