//! Which variables a statement can write -- all of them, or an explicit "too many".

use crate::smt::Var;
use crate::wp::stmt::{MAX_CALL_ARGS, Proc, Stmt};

/// The most variables one procedure may write.
///
/// Deliberately equal to [`MAX_CALL_ARGS`]: `unchanged_vars` maps a complete derived
/// frame into a `changed` buffer sized by `MAX_CALL_ARGS`, and the mapping is only total
/// when every write has room. A complete frame has at most `MAX_WRITES` entries and
/// `frame` admits at most `MAX_CALL_ARGS` writes, so equality is what makes the two fit.
/// The relation is checked at compile time rather than left to whoever changes one of the
/// constants.
pub const MAX_WRITES: usize = 16;

/// `MAX_WRITES <= MAX_CALL_ARGS`, enforced by the compiler.
///
/// Not a style preference: if `MAX_WRITES` grew past `MAX_CALL_ARGS`, a complete frame
/// would have more writes than `unchanged_vars` can record as changed, and a variable the
/// call *does* write could be reported as unchanged — the very hole the frame rule exists
/// to close. `frame` currently refuses any call with more than `MAX_CALL_ARGS` writes, so
/// the invariant holds today; this makes breaking it a build error instead of a quiet
/// soundness bug.
const _: () = assert!(MAX_WRITES <= MAX_CALL_ARGS);

/// The caller's variables a call is guaranteed to leave unchanged.
///
/// This is the two-state story, and it turns out to need no `old` operator. A
/// variable the callee cannot write has the same value before and after the call, so
/// `old(v)` and `v` are the same thing — *provided* the frame is honest, which
/// [`Stmt::frame`] now checks. What was missing was not a way to write `old(v)` but a
/// way to **ask** whether `v` survives, because the engine was already assuming it
/// silently.
///
/// So this is a query, not an assumption. For a variable the callee does write, no
/// query can help: the caller must capture the entry value into a temporary before
/// the call, exactly as for a memory swap. `two_state_specs_via_a_caller_snapshot`
/// in `tests/call.rs` runs that pattern end to end.
///
/// The answer is computed from the *derived* frame, not the declared one, so a caller
/// cannot talk this query into a wrong answer.
///
/// The result is in the **caller's** names, which is what a caller can act on: the
/// arguments the call names but does not write. A caller variable the call never names
/// is also unchanged, by completeness of the derived frame; the query cannot enumerate
/// those, because it has never seen the caller's variable set.
pub fn unchanged_vars<'a>(
    proc_: &Proc<'_>,
    actuals: &[(Var, Var)],
    out: &'a mut [Var; MAX_CALL_ARGS],
) -> &'a [Var] {
    // The caller-side images of everything the body may write.
    let derived = writes(proc_.body);
    // An incomplete frame means the body writes more than the buffer holds, so "this
    // variable is not written" cannot be concluded for any variable. Returning nothing
    // is the honest answer: no caller variable is known to survive.
    if !derived.complete() {
        return &out[..0];
    }
    let mut n_changed = 0;
    let mut changed = [Var::SENTINEL; MAX_CALL_ARGS];
    for g in derived.vars().iter() {
        if let Some((_, l)) = actuals.iter().find(|(global, _)| global == g) {
            if !changed[..n_changed].contains(l) {
                // `frame` admits at most `MAX_CALL_ARGS` writes, so this cannot fill up
                // on a modelled call; the compile-time check `MAX_WRITES_FITS_CALL_ARGS`
                // keeps it that way. Bail out rather than truncate if it ever does, since
                // a dropped image would make a written variable look unchanged.
                if n_changed == MAX_CALL_ARGS {
                    return &out[..0];
                }
                changed[n_changed] = *l;
                n_changed += 1;
            }
        }
    }
    let mut k = 0;
    for (_, local) in actuals {
        // A variable the call names is unchanged exactly when its image is not
        // written. A caller variable the call does not name is unchanged because the
        // derived frame is complete, and `frame` refuses to model a call whose
        // declared frame disagrees with its body.
        if !changed[..n_changed].contains(local) && k < MAX_CALL_ARGS {
            out[k] = *local;
            k += 1;
        }
    }
    &out[..k]
}

/// Whether a call is guaranteed to leave the caller's variable `g` unchanged.
///
/// `g` is a **caller** variable, and it may be named by the call or not; both cases
/// are answered from the derived frame. See [`unchanged_vars`] for why this needs no
/// `old` operator.
///
/// The declared frame is deliberately *not* an argument. The answer comes from the
/// body, so a caller cannot talk the query into a wrong answer — and
/// [`Stmt::frame`] has already refused to model a call whose declared frame disagrees
/// with its body.
pub fn unchanged(proc_: &Proc<'_>, actuals: &[(Var, Var)], g: Var) -> bool {
    let derived = writes(proc_.body);
    // An incomplete frame cannot support this conclusion; see `unchanged_vars`.
    if !derived.complete() {
        return false;
    }
    !derived.vars().iter().any(|w| actuals.iter().any(|(global, local)| global == w && *local == g))
}

/// The variables a statement may write, derived from its syntax.
///
/// This is the *real* frame of a statement, as opposed to the frame its author
/// claims. The distinction is the whole point: a caller that under-declares what a
/// callee writes can make the engine believe a variable survived a call that
/// clobbered it, which is unsound. [`Stmt::frame`] therefore compares the two.
///
/// A write inside a branch or a loop still counts. The frame rule is conservative
/// by construction — "may write" is what matters, not "does write on this path" —
/// because a caller cannot know which path was taken.
///
/// A nested call contributes the caller-side images of its callee's writes, mapped
/// through that call's `actuals`.
///
/// # Completeness is part of the answer
///
/// The set is capped at [`MAX_WRITES`], and truncating it is a soundness hole rather than
/// an inconvenience: an under-complete "real" frame is exactly the condition the frame
/// rule exists to reject. So the result is not a bare slice and count. If a body writes
/// more than [`MAX_WRITES`] variables, [`Frame::complete`] is `false` and every consumer
/// must treat the program as unmodelled. In particular [`Stmt::frame`] returns `false`,
/// so a truncated frame cannot slip past the check.
///
/// Returning `(array, count)` hid this: a count that stops at the cap is
/// indistinguishable from a body that writes exactly that many, so the completeness check
/// passed on a frame that was only a prefix. `MAX_WRITES` is not merely small — the probe
/// that found this had a callee writing 17 variables, and the caller then "proved" that
/// the 17th survived the call.
#[derive(Debug, Clone, Copy)]
pub struct Frame {
    pub(super) vars: [Var; MAX_WRITES],
    pub(super) n: usize,
    /// `false` when the body writes more than [`MAX_WRITES`] variables, so `vars` is a
    /// prefix of the truth rather than all of it.
    pub(super) complete: bool,
}

impl Frame {
    /// The written variables. A *prefix* of the truth when [`Frame::complete`] is false.
    pub fn vars(&self) -> &[Var] {
        &self.vars[..self.n]
    }

    /// How many were recorded. Stops at [`MAX_WRITES`].
    pub fn len(&self) -> usize {
        self.n
    }

    /// True when nothing is written.
    pub fn is_empty(&self) -> bool {
        self.n == 0
    }

    /// Whether this set is the whole truth. `false` means the body writes more than
    /// [`MAX_WRITES`] variables, so this must not be trusted as a frame.
    pub fn complete(&self) -> bool {
        self.complete
    }

    /// Whether the recorded set contains `v`.
    pub fn contains(&self, v: &Var) -> bool {
        self.vars[..self.n].contains(v)
    }
}

/// The variables `s` may write, as a [`Frame`] that also says whether the set is
/// complete. See [`Frame`] for why completeness has to be part of the result.
pub fn writes(s: &Stmt<'_>) -> Frame {
    let mut frame = Frame {
        // Zero-initialised with the sentinel. The reads below are `[..n]`-counted, so the
        // filler is never *read*, but it is what `[Var::SENTINEL; MAX_WRITES]` means, and
        // `Var::SENTINEL` is a reserved term id that no real variable can equal (see
        // `smt::TERM_SENTINEL`). This comment used to claim slot 0 "is never a real
        // variable" while the sentinel was in fact `Term(0)`, the first real term.
        vars: [Var::SENTINEL; MAX_WRITES],
        n: 0,
        complete: true,
    };
    collect_written(s, &mut frame);
    frame
}

fn note_written(frame: &mut Frame, v: Var) {
    if frame.vars[..frame.n].contains(&v) {
        return;
    }
    if frame.n < MAX_WRITES {
        frame.vars[frame.n] = v;
        frame.n += 1;
    } else {
        // Past the cap the set is no longer the truth, and saying so is the only safe
        // answer. Dropping the write silently is what made this a soundness hole.
        frame.complete = false;
    }
}

fn collect_written(s: &Stmt<'_>, frame: &mut Frame) {
    match s {
        Stmt::Assign { var, .. } => note_written(frame, *var),
        Stmt::AssignMany { binds } => {
            for (v, _) in binds.iter() {
                note_written(frame, *v);
            }
        }
        Stmt::Seq { first, second } => {
            collect_written(first, frame);
            collect_written(second, frame);
        }
        Stmt::If { then_, else_, .. } => {
            collect_written(then_, frame);
            collect_written(else_, frame);
        }
        Stmt::While { body, .. } => collect_written(body, frame),
        Stmt::Call { proc_, actuals, .. } => {
            // The callee's writes land on whichever caller variables its `actuals`
            // name. A callee write with no image in the caller is dropped here, and
            // the *enclosing* frame check is what rejects that situation.
            let inner = writes(proc_.body);
            if !inner.complete() {
                // The nested frame is already only a prefix, so this one is too.
                frame.complete = false;
            }
            for g in inner.vars() {
                if let Some((_, l)) = actuals.iter().find(|(global, _)| global == g) {
                    note_written(frame, *l);
                }
            }
        }
        Stmt::Assume(_) | Stmt::Assert(_) | Stmt::Skip => {}
    }
}
