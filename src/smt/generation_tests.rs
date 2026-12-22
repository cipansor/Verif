//! Handles across a reset.

use crate::smt::arena::with_fresh;
use crate::smt::div::udiv;
use crate::smt::ops::{and, eq, implies, not, or, truth, ult, word};
use crate::smt::query::{find_model, is_ill_formed, prove, prove_equiv};
use crate::smt::term::{Pred, var, var_named};
use crate::smt::verdict::Verdict;

/// A handle from one arena must never be validated by a *recycled slot*.
///
/// The staleness check used to be a per-slot table, `term_gen[slot]`, written by
/// `mk_term` and compared against the current generation. A reset restarts slot
/// numbering at 1 and the next `mk_term` rewrites that slot's stamp, so a predicate
/// saved from an earlier arena found a *current* stamp on whatever term now occupied
/// its slot and was discharged as if it were itself. A predicate that is false for
/// every input (`x == 1 && x == 2`) came back `Valid` once enough terms were built to
/// land a true term on its slot -- a proof of a false statement.
///
/// The generation is now packed into the handle, so the comparison is against bits
/// nothing later can rewrite. This sweeps the filler count that reproduced it.
#[test]
fn a_recycled_slot_does_not_validate_a_stale_handle() {
    let saved: Pred = with_fresh(|| {
        let x = var(8);
        and(x.eq_val(1), x.eq_val(2))
    });
    for filler in 0..48u64 {
        let out = with_fresh(|| {
            for j in 0..filler {
                let _ = word(j, 8);
            }
            saved.prove()
        });
        assert_ne!(
            out,
            Verdict::Valid,
            "a false predicate from an earlier arena was proved (filler = {filler})"
        );
    }
}

/// And the fix must not refuse everything: a handle in its own arena still proves.
#[test]
fn a_current_handle_still_discharges() {
    with_fresh(|| {
        let x = var(8);
        assert_eq!(implies(x.lt_val(16), x.lt_val(32)).prove(), Verdict::Valid);
    });
}

/// A width the blaster cannot represent must be refused, not panicked on.
///
/// `word` bounds its width, but a term reached another way (or built by a future
/// constructor that forgets) still has to be refused at blast time: the blaster's
/// buffers are `[u32; 64]`, so a 65-bit term indexed `out[64]` and panicked inside the
/// solver, turning a malformed specification into an unwind rather than an `Unknown`.
#[test]
fn an_unrepresentable_width_is_refused_not_panicked_on() {
    // `word` refuses the width up front.
    for w in [0u8, 65, 100, 255] {
        with_fresh(|| {
            let c = word(1, w);
            assert_eq!(prove(eq(c, c)), Verdict::Unknown, "word(1, {w}) must be refused");
        });
    }
    // In-range widths are unaffected.
    for w in [1u8, 8, 16, 64] {
        with_fresh(|| {
            let c = word(1, w);
            assert_eq!(prove(eq(c, c)), Verdict::Valid, "word(1, {w}) must hold");
        });
    }
}

/// The boolean identities are folded at construction, and the two that matter most
/// are the ones a *path condition* needs.
///
/// A contradiction has to become a literal `false` before the bit-blaster runs. If it
/// does not, both copies of the operand are expanded first, and when the operand
/// contains a wide divider the diagram blows up before any solver sees the false
/// literal -- which is how the `u16` saturating multiply stayed undecided.
#[test]
fn boolean_identities_fold_at_construction() {
    with_fresh(|| {
        let p = ult(var(8), word(5, 8));
        // `p && !p` is `false`, and `p || !p` is `true`, at the root.
        assert_eq!(prove(and(p, not(p))), Verdict::Unsat);
        assert_eq!(prove(or(p, not(p))), Verdict::Valid);
        // The same with the two operands built independently: hash-consing returns the
        // same handle, so this is the same term, and the fold must not be matching a
        // handle by accident.
        let q = || ult(var_named(0, 8), word(5, 8));
        assert_eq!(prove(and(q(), not(q()))), Verdict::Unsat);
        // `!!p == p`, and the fold must not turn a predicate into a wide term: a
        // comparison node carries the operand width, so the width check is what keeps
        // the arena well-formed.
        assert_eq!(prove_equiv(p, not(not(p))), Verdict::Valid);
        assert!(!is_ill_formed(), "the double-negation fold must not change a width");
        // Constants.
        assert_eq!(prove_equiv(and(truth(true), p), p), Verdict::Valid);
        assert_eq!(prove(not(truth(true))), Verdict::Unsat);
    });
}

/// Cancellation through the `&&`/`||` spine, which is what a path condition needs.
///
/// The `sat_mul` shape: the path into the multiply is the conjunction
/// `b == 0 && a <= MAX / b` and the overflow test is `b != 0 && a > MAX / b`. The
/// conjuncts cancel pairwise, but across two `&&` spines rather than at either root --
/// so a top-level identity check misses it, and the divider inside both terms is
/// blasted before any solver sees the contradiction.
#[test]
fn a_path_contradiction_cancels_through_the_spine() {
    with_fresh(|| {
        let w = 16u8;
        let a = var(w);
        let b = var(w);
        let max = word((1u64 << w) - 1, w);
        let zero = word(0, w);
        // The exact unsigned multiply-overflow predicate, as `exec::overflow_pred`
        // builds it: `b != 0 && a > MAX / b`.
        let over = and(not(eq(b, zero)), ult(udiv(max, b), a));
        // The path that reaches the multiply when the guard does not fire. This is the
        // conjunction rustc's two `switchInt`s leave on the path: `b == 0` from the
        // first, `!(a > MAX / b)` from the second.
        let path = and(eq(b, zero), not(ult(udiv(max, b), a)));
        // `path && over` is unsatisfiable, and it has to be decided without the
        // 16-bit divider ever being blasted -- which is exactly what the spine
        // cancellation buys. If the fold were missing this would come back `Unknown`
        // after expanding both dividers, not `Unsat`.
        assert_eq!(
            find_model(and(path, over)),
            Verdict::Unsat,
            "the guard and its negation must cancel across the spine"
        );
    });
}
