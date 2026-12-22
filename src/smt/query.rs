//! The questions: validity, implication, equivalence, satisfiability, and substitution.

use crate::smt::arena::{Ctx, with_ctx};
use crate::smt::eval::{EvalMemo, eval_term};
use crate::smt::term::{Node, Op, Pred, Term, Var};
use crate::smt::verdict::Verdict;

// --- queries ---------------------------------------------------------------
/// Prove `p` holds for every input.
pub fn prove(p: Pred) -> Verdict {
    with_ctx(|c| c.query_valid(p.0))
}

/// Whether the arena currently holds an *ill-formed* term: a binary operation over
/// operands of different widths, a constant that does not fit its width, or two bindings
/// for the same substitution target.
///
/// Such a query answers [`Verdict::Unknown`], never a wrong verdict. This accessor exists
/// for the *exporter*: a term the engine refuses still has a tree, and printing that tree
/// produces SMT-LIB2 that no solver accepts -- `(bvadd x0_12 x1_8)` is ill-sorted, and z3
/// rejects the file outright. So the export has to check the same flag the engine does, or
/// it would hand a reviewer an artifact that cannot be checked and looks like a failed
/// proof rather than a refused term.
pub fn is_ill_formed() -> bool {
    with_ctx(|c| c.ill_formed)
}

/// Whether `p` is a closed predicate that evaluates to true.
///
/// The [`EvalMemo`] is a 12 KiB local, so it lives here rather than in
/// [`prove_implies`]: `#[inline(never)]` keeps that temporary inside this frame and
/// alive only for the walk, the same reason [`evaluate`] is marked so. `prove_implies`
/// is not itself recursive, but it is called from the executor and from the macro
/// expansion, and a 12 KiB frame that the optimiser is free to hoist into a caller is
/// exactly the stack cost the crate budgets for elsewhere.
///
/// `false` means "not this arm", never "false theorem": an open term, a closed false
/// term, an ill-formed arena and a stale handle all return `false` and send the caller
/// to the engine. So a wrong `false` can only lose a proof, never invent one.
#[inline(never)]
fn goal_is_closed_true(ctx: &mut Ctx, p: Term) -> bool {
    if ctx.ill_formed || ctx.var_overflow {
        return false;
    }
    let mut memo = EvalMemo::new();
    eval_term(ctx, p, &|_| None, &mut memo) == Some(1)
}

/// Prove that `pre` implies `post` for every input.
///
/// A goal that is closed and true is decided without building the implication's
/// diagram. That case is worth its own arm because the *goal* can be tiny while the
/// assumption is not: an obligation whose postcondition is a closed arithmetic fact
/// (`12 / 4 == 3`, once the body's operands folded to literals) follows from any
/// precondition at all, yet the ordinary route first builds `!pre || post` -- and when
/// `pre` carries a 64-bit multiply the diagram is refused for its own size before the
/// trivial goal is ever examined. Evaluating the goal alone is a walk over the goal's
/// own DAG, which is small, and it is exactly the check that says "nothing to prove".
///
/// Soundness does not depend on the assumption: a closed term has one value for every
/// input, so a `true` from `eval_term` is a proof that the goal holds
/// unconditionally. A goal with a free variable, or a closed false one, falls through
/// to the engine.
pub fn prove_implies(pre: Pred, post: Pred) -> Verdict {
    with_ctx(|c| {
        if goal_is_closed_true(c, post.0) {
            // A closed true goal is decided from the goal alone, but the premise
            // is still half of the claim, and the shortcut never reads it. A
            // `pre` saved from an earlier arena names a different term now --
            // `is_current_term` reports that and sets `stale` -- so returning
            // `Valid` here would certify `pre implies true` for a `pre` that is
            // not the one the caller passed. The ordinary route catches this
            // because `un_bool(pre)` funnels through the stale check; this route
            // has to ask. `c.stale` afterwards also covers a goal that was itself
            // stale, which `goal_is_closed_true` does not check.
            if !c.is_current_term(pre.0) || c.stale {
                return Verdict::Unknown;
            }
            return Verdict::Valid;
        }
        let np = c.un_bool(Op::Not, pre.0);
        let goal = c.bin_bool(Op::Or, np, post.0);
        c.query_valid(goal)
    })
}

/// Prove that `a` and `b` are equivalent for every input.
pub fn prove_equiv(a: Pred, b: Pred) -> Verdict {
    with_ctx(|c| {
        let x = c.bin_bool(Op::Xor, a.0, b.0);
        let nx = c.un_bool(Op::Not, x);
        c.query_valid(nx)
    })
}

/// Find an input satisfying `p`; `Valid` means "always satisfiable".
pub fn find_model(p: Pred) -> Verdict {
    with_ctx(|c| c.query_model(p.0))
}

// --- substitution (the engine behind weakest-precondition generation) -------

/// Apply `bindings` to a word, returning the rewritten word.
///
/// Bindings are simultaneous: `[(x, y), (y, x)]` swaps the two variables rather
/// than assigning `x := y` and then clobbering `y` with the already-updated `x`.
/// This is what makes assignment semantics in [`crate::wp`] correct.
pub fn substitute_word(w: Var, bindings: &[(Var, Var)]) -> Var {
    with_ctx(|c| {
        c.clear_subst();
        for (from, to) in bindings {
            c.bind_subst(from.0, to.0);
        }
        Var(c.subst(w.0))
    })
}

/// The internal shape of `p`, for tools that need to walk the formula.
///
/// This is the crate's escape hatch for the SMT-LIB exporter in
/// [`crate::smtscript`]. It is deliberately `pub(crate)`: the representation is
/// not a stable interface.
pub(crate) fn pred_node(p: Pred) -> Node {
    with_ctx(|c| c.node_pub(p.0))
}

/// Apply `bindings` to a predicate, returning the rewritten predicate.
pub fn substitute(p: Pred, bindings: &[(Var, Var)]) -> Pred {
    with_ctx(|c| {
        c.clear_subst();
        for (from, to) in bindings {
            c.bind_subst(from.0, to.0);
        }
        Pred(c.subst(p.0))
    })
}
