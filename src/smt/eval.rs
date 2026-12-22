//! Concrete evaluation: the semantics the engine is checked against.

use crate::smt::arena::{Ctx, with_ctx};
use crate::smt::term::{Op, Pred, Term, Var};

/// The declared width of variable `idx`, or 0 when it was never declared.
///
/// A pin (`pinned_vars`) is keyed by variable index and carries a bit pattern rather
/// than a width, so a caller that rebuilds the pinned variable as a literal needs the width
/// it was declared at. Zero means "no such variable", which lets a caller skip a pin whose
/// variable is not part of the query.
pub fn var_width(idx: u32) -> u8 {
    with_ctx(|c| c.var_width_at(idx))
}

/// Evaluate a term under a concrete assignment, if every input is known.
///
/// This is the concrete semantics of the symbolic language, and it exists so that a
/// proof can be compared against what the terms actually *mean*. Two uses:
///
/// * [`crate::wp::verify`] decides the same terms with the bit-level engine. Any
///   disagreement between the two is a bug in one of them, and this makes that
///   disagreement observable.
/// * A counterexample reports values only for the variables the engine happened to
///   fix. Re-evaluating a term under that partial assignment turns a model into a
///   *checkable* claim: if the term is supposed to be false at the counterexample,
///   this says so without trusting the engine.
///
/// `value` answers with the value of a variable index, or `None` when it is unknown.
/// A term is evaluated only when every input it needs is known; otherwise the answer
/// is `None` rather than a guess.
///
/// Widths are honoured: results are masked to the term's own width, shifts are by the
/// constant amount stored in the node, and `Shr` is arithmetic (the sign bit
/// replicates), matching the bit-blaster exactly.
///
/// # Why this must not be inlined into a recursive caller
///
/// The `EvalMemo` is a local, and it is 12 KiB: `1024 * (4 + 8)` bytes. When the
/// optimiser inlines this function into a caller that *recurses*, that 12 KiB
/// temporary is allocated in the caller's frame and stays live for the whole
/// recursive descent, so one level of recursion costs 12 KiB of stack instead of a
/// few hundred bytes. The contract reader is exactly that caller -- `const_value`
/// is `evaluate`, and the parser calls it at every operator level -- and in a debug
/// build the frame grows to ~12.7 KiB per level, so `x >> ((2 << 7) + 1)` reached
/// past the 2 MiB a test thread gets and *aborted*. An abort is a crash in the
/// caller's process, not a refusal, which is the one thing the front end is not
/// allowed to do.
///
/// `#[inline(never)]` keeps the memo inside this frame, alive only for the walk.
/// Measured on the nested-amount contract, the parse depth falls from 254 KiB to
/// 15 KiB. It is deliberately not a `Box`: `no_std` without an allocator cannot
/// heap-allocate, so the memo has to be a stack local -- and being a stack local is
/// only safe once the function that owns it is not inlined into a recursion.
#[inline(never)]
pub fn evaluate(t: Var, value: impl Fn(u32) -> Option<u64>) -> Option<u64> {
    // The memo is local to this call, so it needs no invalidation: it cannot
    // outlive the assignment it was computed under, and a later call starts from
    // an empty table. It is bounded and small so that `Ctx` -- whose size the
    // crate budgets statically -- does not grow by an arena's worth of memo.
    let mut memo = EvalMemo::new();
    with_ctx(|c| eval_term(c, t.0, &value, &mut memo))
}

/// A bounded memo for one [`evaluate`] walk.
///
/// `eval_term` walks a term's DAG, and a term built by a fold (`pow`, the
/// divider) shares subterms heavily: without a memo the walk visits a shared
/// subterm once per path to it, which is exponential in the number of steps. It
/// is the same blow-up the BDD `neg` cache exists for, one layer up.
///
/// The table is direct-indexed by term slot with linear probing. A collision
/// evicts the older entry rather than failing, which is sound because a miss only
/// costs a recomputation -- the value is a pure function of the term and the
/// assignment. The size is a working-set estimate: a `pow` fold is a few hundred
/// terms, and the probe bound stops a pathological case from turning a memo miss
/// into a linear scan.
pub(super) struct EvalMemo {
    /// Term slot, or [`EVAL_MEMO_EMPTY`] when the entry is free.
    pub(super) slot: [u32; EVAL_MEMO_SLOTS],
    pub(super) val: [u64; EVAL_MEMO_SLOTS],
}

const EVAL_MEMO_SLOTS: usize = 1024;
const EVAL_MEMO_EMPTY: u32 = u32::MAX;
/// How far a lookup probes before giving up. A miss recomputes; it never fails.
const EVAL_MEMO_PROBES: usize = 8;

impl EvalMemo {
    pub(super) fn new() -> Self {
        EvalMemo { slot: [EVAL_MEMO_EMPTY; EVAL_MEMO_SLOTS], val: [0; EVAL_MEMO_SLOTS] }
    }

    fn get(&self, slot: u32) -> Option<u64> {
        let mut i = (slot as usize) & (EVAL_MEMO_SLOTS - 1);
        for _ in 0..EVAL_MEMO_PROBES {
            let k = self.slot[i];
            if k == EVAL_MEMO_EMPTY {
                return None;
            }
            if k == slot {
                return Some(self.val[i]);
            }
            i = (i + 1) & (EVAL_MEMO_SLOTS - 1);
        }
        None
    }

    fn put(&mut self, slot: u32, val: u64) {
        let mut i = (slot as usize) & (EVAL_MEMO_SLOTS - 1);
        for _ in 0..EVAL_MEMO_PROBES {
            if self.slot[i] == EVAL_MEMO_EMPTY || self.slot[i] == slot {
                self.slot[i] = slot;
                self.val[i] = val;
                return;
            }
            i = (i + 1) & (EVAL_MEMO_SLOTS - 1);
        }
        // Every probe in the window is taken by another slot; drop the entry.
        // Losing a memo costs time, never an answer.
    }
}

/// [`evaluate`] for a predicate. `None` when some input is unknown.
pub fn evaluate_pred(p: Pred, value: impl Fn(u32) -> Option<u64>) -> Option<bool> {
    evaluate(Var(p.0), value).map(|v| v != 0)
}

pub(super) fn eval_term(
    ctx: &mut Ctx,
    t: Term,
    value: &impl Fn(u32) -> Option<u64>,
    memo: &mut EvalMemo,
) -> Option<u64> {
    if !ctx.is_current_term(t) {
        // A stale handle has no meaning to evaluate; `None` is "cannot say", which is
        // what `evaluate` already means by it.
        return None;
    }
    // This walk is the other recursion over a fold-built term, and it has the same failure
    // mode as the blasters: a chain of `2 * width` terms is a few hundred levels, which no
    // step budget sees and the stack cannot hold. See `MAX_WALK_DEPTH`. `None` is "cannot
    // say", which is sound here -- an unknown value can weaken a proof but never create
    // one.
    if ctx.charge_walk_depth() {
        ctx.release_walk_depth();
        return None;
    }
    let r = eval_term_inner(ctx, t, value, memo);
    ctx.release_walk_depth();
    r
}

fn eval_term_inner(
    ctx: &mut Ctx,
    t: Term,
    value: &impl Fn(u32) -> Option<u64>,
    memo: &mut EvalMemo,
) -> Option<u64> {
    let slot = t.slot() as u32;
    if let Some(v) = memo.get(slot) {
        return Some(v);
    }
    let v = eval_term_body(ctx, t, value, memo)?;
    memo.put(slot, v);
    Some(v)
}

fn eval_term_body(
    ctx: &mut Ctx,
    t: Term,
    value: &impl Fn(u32) -> Option<u64>,
    memo: &mut EvalMemo,
) -> Option<u64> {
    let n = ctx.node_of(t);
    let w = n.width;
    let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
    let v = match n.op {
        Op::Var => return value(n.a).map(|x| x & mask),
        Op::Const => (n.a as u64) | ((n.hi as u64) << 32),
        Op::Not => !eval_term(ctx, Term(n.a), value, memo)? & mask,
        Op::And => {
            eval_term(ctx, Term(n.a), value, memo)? & eval_term(ctx, Term(n.b), value, memo)? & mask
        }
        Op::Or => {
            eval_term(ctx, Term(n.a), value, memo)? | eval_term(ctx, Term(n.b), value, memo)? & mask
        }
        Op::Xor => {
            eval_term(ctx, Term(n.a), value, memo)? ^ eval_term(ctx, Term(n.b), value, memo)? & mask
        }
        // The shift amount lives in the node, not in a term; see `shift`.
        Op::Shl => {
            let a = eval_term(ctx, Term(n.a), value, memo)?;
            let sh = n.b;
            if sh >= 64 { 0 } else { (a << sh) & mask }
        }
        Op::LShr => {
            let a = eval_term(ctx, Term(n.a), value, memo)?;
            let sh = n.b;
            if sh >= 64 { 0 } else { (a & mask) >> sh }
        }
        Op::Shr => {
            // Arithmetic: replicate the sign bit, matching the bit-blaster.
            let a = eval_term(ctx, Term(n.a), value, memo)? & mask;
            let sh = n.b;
            if sh >= w as u32 {
                if a >> (w - 1) & 1 == 1 { mask } else { 0 }
            } else {
                let sign_fill = if a >> (w - 1) & 1 == 1 { mask } else { 0 };
                (a >> sh) | (sign_fill & !(mask >> sh))
            }
        }
        Op::Add => {
            eval_term(ctx, Term(n.a), value, memo)?.wrapping_add(eval_term(
                ctx,
                Term(n.b),
                value,
                memo,
            )?) & mask
        }
        Op::Sub => {
            eval_term(ctx, Term(n.a), value, memo)?.wrapping_sub(eval_term(
                ctx,
                Term(n.b),
                value,
                memo,
            )?) & mask
        }
        Op::Mul => {
            eval_term(ctx, Term(n.a), value, memo)?.wrapping_mul(eval_term(
                ctx,
                Term(n.b),
                value,
                memo,
            )?) & mask
        }
        Op::Eq => u64::from(
            eval_term(ctx, Term(n.a), value, memo)? == eval_term(ctx, Term(n.b), value, memo)?,
        ),
        Op::Ult => u64::from(
            eval_term(ctx, Term(n.a), value, memo)? < eval_term(ctx, Term(n.b), value, memo)?,
        ),
        Op::Ule => u64::from(
            eval_term(ctx, Term(n.a), value, memo)? <= eval_term(ctx, Term(n.b), value, memo)?,
        ),
        Op::Ite => {
            let c = eval_term(ctx, Term(n.a), value, memo)?;
            if c != 0 {
                eval_term(ctx, Term(n.b), value, memo)?
            } else {
                eval_term(ctx, Term(n.c), value, memo)?
            }
        }
        Op::Trunc => {
            // Keep the low bits, zero-fill the rest.
            let a = eval_term(ctx, Term(n.a), value, memo)?;
            let src = n.b;
            if src >= 64 { a & mask } else { a & ((1u64 << src) - 1) & mask }
        }
    };
    Some(v & mask)
}
