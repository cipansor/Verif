//! Variables a precondition fixes to a literal, so a body over them folds.

use crate::smt::arena::with_ctx;
use crate::smt::eval::{EvalMemo, eval_term};
use crate::smt::limits::{MAX_CONJ, MAX_PINS};
use crate::smt::term::{Op, Pred, Term};

/// `(variable index, value)` for each conjunct of `p` that pins a variable to a
/// constant: `v == k` or `k == v`, under any nesting of `&&`.
///
/// The caller seeds a pinned argument with its literal instead of a fresh symbolic
/// input. That is *sound* -- every model of `p` has `v == k`, so evaluating the body
/// at `v == k` leaves the obligation under `p` unchanged -- and it is what makes a
/// query whose precondition pins a variable decidable. The body then builds its
/// operations on a literal, and the constant folds collapse them; a symbolic operand
/// instead builds the whole circuit and the query is refused for the size of its own
/// diagram. `requires: a == -7` with the body `a / 3` is the motivating shape: the
/// 64-bit restoring divider is a documented scaling wall, and the precondition says
/// there is only one `a` to divide.
///
/// The extraction runs to a *fixpoint*, not one pass, because a pin's right-hand side
/// may name a variable another conjunct pins. `a == 5 && b == a + 1` pins `a := 5` in
/// the first pass and `b := 6` in the second, and the same chain reaches any depth the
/// pin list has room for. Each round is justified by the rounds before it: `b := 6`
/// follows from `b == a + 1` *and* `a == 5`, and both are conjuncts, so `b := 6` is a
/// consequence of `p` by the same transitivity that makes `a := 5` one. Nothing here
/// is an assumption beside `p`; a value the conjuncts do not force stays unpinned and
/// the body keeps its symbolic operand.
///
/// Only a *closed* right-hand side pins -- closed meaning "the pins so far evaluate it
/// to a value", not "it contains no variable". `v == w` between two variables whose
/// values the pins do not fix is not a pin -- it is a relation, and folding it would
/// fix both -- so it is left alone.
#[cfg(feature = "std")]
pub(crate) fn pinned_vars(p: Pred, out: &mut [(u32, u64); MAX_PINS]) -> usize {
    with_ctx(|c| {
        let mut leaves = [Term(0); MAX_CONJ];
        let n = c.op_leaves(Op::And, p.0, &mut leaves);
        let mut pins = [(0u32, 0u64); MAX_PINS];
        let mut count = 0usize;
        // Each round re-scans every conjunct with the pins found so far in scope, so a
        // right-hand side that names an already-pinned variable evaluates. A round that
        // adds nothing ends the walk: `count` only grows, so it terminates in at most
        // `MAX_PINS` rounds, and a chain longer than the list simply stops being pinned
        // rather than looping.
        loop {
            let before = count;
            for leaf in leaves[..n].iter() {
                if count >= MAX_PINS {
                    break;
                }
                let node = c.node_of(*leaf);
                if node.op != Op::Eq {
                    continue;
                }
                let (a, b) = (Term(node.a), Term(node.b));
                let (na, nb) = (c.node_of(a), c.node_of(b));
                // One side a variable, the other a term the pins evaluate. A variable on
                // *both* sides is a relation rather than a pin.
                let (idx, other) = match (na.op, nb.op) {
                    (Op::Var, Op::Var) => continue,
                    (Op::Var, _) => (na.a, b),
                    (_, Op::Var) => (nb.a, a),
                    _ => continue,
                };
                // The first pin of a variable is the one to keep: a second conjunct
                // naming it restates what the first already fixed (or contradicts it, in
                // which case the precondition is unsatisfiable and no pin is needed).
                if pins[..count].iter().any(|&(i, _)| i == idx) {
                    continue;
                }
                // A fresh memo per round: the closure changed, so a term that evaluated
                // to `None` last round (and so was not cached) must be asked again.
                let mut memo = EvalMemo::new();
                let lookup = |i: u32| pins[..count].iter().find(|&&(j, _)| j == i).map(|&(_, k)| k);
                let Some(k) = eval_term(c, other, &lookup, &mut memo) else { continue };
                pins[count] = (idx, k);
                count += 1;
            }
            if count == before {
                break;
            }
        }
        out[..count].copy_from_slice(&pins[..count]);
        count
    })
}
