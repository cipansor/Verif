//! The imperative language: statements, procedures and call frames.

use crate::smt;
use crate::smt::{Pred, Var};
use crate::wp::frame::writes;

/// A procedure: a body together with the contract it must satisfy.
///
/// The body and the contract live in one value because a call is only sound when
/// both are known: the *contract* is what the caller may assume, and the *body* is
/// what has to be verified once. Keeping them together makes it impossible to
/// assume a postcondition nobody ever proved — the mistake that turns modular
/// verification into a way of proving anything you like.
#[derive(Debug, Clone, Copy)]
pub struct Proc<'a> {
    /// The name, used in diagnostics.
    pub name: &'static str,
    /// The callee's precondition. A call discharges an obligation to establish it.
    pub requires: Pred,
    /// The callee's postcondition. A call may assume it, and the body must
    /// establish it.
    pub ensures: Pred,
    /// The body. Verified by [`verify_proc`](crate::wp::verify_proc).
    pub body: &'a Stmt<'a>,
}

/// One statement of the imperative fragment.
///
/// Branches and loops are references, not indices, so nesting is expressed
/// directly and `wp` can recurse without any bookkeeping about token ranges.
/// A [`Stmt::Call`] refers to a [`Proc`], which carries its own contract, so a
/// program is a tree of statements plus the procedures they call.
#[derive(Debug, Clone, Copy)]
pub enum Stmt<'a> {
    /// `var := expr`
    Assign {
        /// The variable written.
        var: Var,
        /// The expression assigned to it.
        expr: Var,
    },
    /// A simultaneous multi-assignment, `v1, v2, ... := e1, e2, ...`.
    ///
    /// Every right-hand side is read in the *old* state, so this is a parallel
    /// assignment, not a sequence of single ones. It exists so that a memory write
    /// composes with verification-condition generation: [`crate::mem::Mem::store_binds`]
    /// produces the binding list for a store, and handing it here makes the write
    /// part of the program the engine reasons about.
    AssignMany {
        /// The `(target, expression)` pairs. Targets must be distinct; a repeated
        /// target would make the semantics depend on evaluation order, which is
        /// exactly what a simultaneous assignment is meant to rule out.
        binds: &'a [(Var, Var)],
    },
    /// Assume `cond`: only states satisfying it continue. This is how a
    /// precondition or a successful earlier check enters the reasoning.
    Assume(Pred),
    /// `assert cond`: an obligation at this point, and an assumption after it.
    Assert(Pred),
    /// `if cond { then_ } else { else_ }`
    If {
        /// The branch condition.
        cond: Pred,
        /// The then-branch.
        then_: &'a Stmt<'a>,
        /// The else-branch.
        else_: &'a Stmt<'a>,
    },
    /// `while cond { body }` annotated with a loop invariant, and optionally
    /// with a variant to prove termination.
    ///
    /// The invariant is not optional and not inferred: an unannotated loop
    /// cannot be verified, which is the same deal SPARK offers. The variant is
    /// optional, and its absence is exactly the difference between partial and
    /// total correctness.
    While {
        /// The loop guard.
        cond: Pred,
        /// The claimed invariant.
        invariant: Pred,
        /// An expression, in loop-head terms, that must strictly decrease on
        /// every iteration. Supplying one turns partial correctness into
        /// termination as well.
        ///
        /// The value after one iteration is computed symbolically by the engine,
        /// so you write the measure once, not twice.
        variant: Option<Var>,
        /// The loop body.
        body: &'a Stmt<'a>,
    },
    /// A call to a procedure, reasoned about through its contract.
    ///
    /// The body is *not* re-verified here. Instead the call is sound only if the
    /// caller has proved the callee's precondition at the point of the call, and
    /// after the call the caller may assume the callee's postcondition. That is
    /// what makes verification modular: a procedure is checked once against its
    /// contract, and every call site costs only the two implications.
    ///
    /// [`Stmt::frame`] must hold for the call to be sound at all; the constructor
    /// checks it.
    Call {
        /// The procedure being called.
        proc_: &'a Proc<'a>,
        /// `(global, local)` pairs. The callee's `requires` is evaluated over
        /// `local`, so a call *renames* the procedure's variables to the caller's
        /// arguments.
        ///
        /// The caller's variables that are *not* listed are treated as unchanged
        /// by the call, which is sound only when the callee cannot touch them. See
        /// [`Stmt::frame`] for the discipline that makes that true.
        actuals: &'a [(Var, Var)],
        /// Variables the callee may modify, in the callee's own names.
        ///
        /// `Stmt::frame` is derived from this list, so it does not have to be
        /// written out by hand and cannot drift from it.
        writes: &'a [Var],
    },
    /// `s1; s2`
    Seq {
        /// The first statement.
        first: &'a Stmt<'a>,
        /// The second statement.
        second: &'a Stmt<'a>,
    },
    /// `skip`
    Skip,
}

/// Fresh variables standing for the caller-side targets a call may write.
///
/// Returns a `(target, fresh)` substitution. Applying it to both the assumed
/// postcondition and the continuation keeps the pre-call and post-call values of a
/// written variable apart, which is what makes the call rule sound; see the comment
/// in [`collect`].
pub(super) fn havoc_writes(
    actuals: &[(Var, Var)],
    writes: &[Var],
) -> ([(Var, Var); MAX_CALL_ARGS], usize) {
    let mut out = [(Var::SENTINEL, Var::SENTINEL); MAX_CALL_ARGS];
    let mut n = 0;
    for w in writes.iter() {
        let Some((_, local)) = actuals.iter().find(|(g, _)| g == w) else {
            continue;
        };
        if out[..n].iter().any(|(t, _)| t == local) {
            continue;
        }
        if n < MAX_CALL_ARGS {
            out[n] = (*local, smt::var(smt::bits(*local)));
            n += 1;
        }
    }
    (out, n)
}

impl<'a> Stmt<'a> {
    /// Whether a call can be justified: every variable the callee may write must
    /// appear in the caller's `actuals`, so that the write has somewhere to land.
    ///
    /// This is the frame condition of a call, and it is the whole reason a call is
    /// sound to reason about locally. If the callee could write a variable the
    /// caller did not name, the caller would go on believing that variable's value
    /// — and no amount of proof about the callee's own contract would catch it.
    ///
    /// Returning `false` means the call is unmodelled, not merely unproved, so
    /// [`verify`](crate::wp::verify) reports it as a failure rather than silently assuming the frame.
    ///
    /// # What the check rules out, and why each one is needed
    ///
    /// 0. **`writes` must be complete.** This is the one that matters most, and it
    ///    was missing at first. The declared frame is compared against the frame
    ///    *derived from the body* by [`writes`], and every derived write must be
    ///    declared. Without this, a caller could declare an empty frame for a callee
    ///    that clobbers a variable, and the engine would happily prove that the
    ///    variable survived — a proof about a program that does not exist. See
    ///    `under_declaring_the_frame_is_rejected` in `tests/call.rs`.
    ///
    /// 1. **Every write must have a target.** Otherwise the callee writes a
    ///    variable the caller does not name, the caller's state after the call is
    ///    unknown, and any proof built on it is unsound.
    /// 2. **The rename must be a function.** A repeated global would make the
    ///    substitution depend on which pair the engine happened to see last.
    /// 3. **No two writes may land on the same variable.** That is an
    ///    order-dependent simultaneous assignment, which is exactly what a
    ///    simultaneous rename is supposed to exclude.
    /// 4. **A write may not land on a variable the call also reads.** This one is
    ///    not obvious, and it is a genuine soundness hole rather than tidiness.
    ///    `ensures` is *assumed* after the call, so with `x -> a, r -> a` the
    ///    assumption becomes `a == a + a`, which silently forces `a == 0` on the
    ///    caller. The engine then proves anything at all about `a`. In-place
    ///    update is not expressible by a rename: the caller must capture the old
    ///    value into a temporary first, exactly as it must for a memory swap
    ///    (`oi := m[i]`). `tests/call.rs` pins this.
    ///
    /// # What is still trusted
    ///
    /// The *rename* is not checked for meaning. A caller who maps the callee's
    /// result onto the wrong variable passes every check here and still proves
    /// nonsense about the variable it actually reads. Likewise a contract whose body
    /// never established it will be believed by every caller. Neither is fixable by
    /// a smarter check: the remedy is [`verify_proc`](crate::wp::verify_proc) on every body, and the
    /// limitation is stated here rather than left to be discovered.
    pub fn frame(proc_: &Proc<'_>, actuals: &[(Var, Var)], declared: &[Var]) -> bool {
        // 0. The derived frame must be *complete*, and the declared frame must cover
        //    it. Both halves are soundness requirements rather than tidiness ones. An
        //    under-declared frame lets the caller assume a variable survived a call that
        //    overwrote it; an *incomplete* derived frame is worse, because it makes that
        //    first check pass when it should not. A body writing more than `MAX_WRITES`
        //    variables is therefore unmodelled, not partially modelled.
        let derived = writes(proc_.body);
        if !derived.complete() {
            return false;
        }
        if !derived.vars().iter().all(|w| declared.contains(w)) {
            return false;
        }
        // Everything below is about the *shape* of the rename, which the derived
        // frame above already relies on to be meaningful.
        let writes = declared;
        // 1. Every write has a target in the caller.
        if !writes.iter().all(|w| actuals.iter().any(|(global, _)| *global == *w)) {
            return false;
        }
        // 2. The rename is a function.
        if !actuals
            .iter()
            .enumerate()
            .all(|(i, (g, _))| !actuals[..i].iter().any(|(earlier, _)| earlier == g))
        {
            return false;
        }
        // Split the images: written variables against read-only ones.
        let image = |g: &Var| actuals.iter().find(|(global, _)| global == g).map(|(_, l)| *l);
        let mut written: [Option<Var>; MAX_CALL_ARGS] = [None; MAX_CALL_ARGS];
        let mut n_written = 0;
        for w in writes {
            let Some(l) = image(w) else { return false };
            // 3. No two writes land on the same variable.
            if written[..n_written].iter().flatten().any(|prev| *prev == l) {
                return false;
            }
            if n_written < MAX_CALL_ARGS {
                written[n_written] = Some(l);
                n_written += 1;
            } else {
                return false;
            }
        }
        // 4. No write lands on a variable the call also reads.
        for (global, local) in actuals {
            if writes.contains(global) {
                continue;
            }
            if written[..n_written].iter().flatten().any(|prev| prev == local) {
                return false;
            }
        }
        true
    }
}

/// The most arguments a call may pass, so the frame check needs no allocator.
pub const MAX_CALL_ARGS: usize = 16;
