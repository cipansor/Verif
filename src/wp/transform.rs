//! From what must be true after a statement to what must be true before it.

use crate::smt::{self, Pred, Var};
use crate::wp::stmt::{Proc, Stmt};

/// What must be true before `s` for `s` to do everything it promises and for `post` to be
/// true when it ends, if it does.
///
/// ```text
/// wp(Q, skip)                     = Q
/// wp(Q, x := e)                   = Q[x := e]
/// wp(Q, assume c)                 = c => Q
/// wp(Q, assert c)                 = c && Q
/// wp(Q, s; t)                     = wp(wp(Q, t), s)
/// wp(Q, if c then s else t)       = (c => wp(Q, s)) && (!c => wp(Q, t))
/// wp(Q, while c invariant I do s) = I && (I && c => wp(I, s))' && (I && !c => Q)'
/// wp(Q, call)                     = requires && (ensures => Q)'
/// ```
///
/// In `(..)'` each variable that the loop or the call may write is a new one, so what is
/// inside has to be true whatever they leave in it. Of a call that has no meaning, and so
/// may do anything, it is `false`.
pub fn wp(post: Pred, s: &Stmt<'_>) -> Pred {
    before(s, post, true)
}

/// [`wp`], or without what `s` itself promises, which is then taken to be true. That is
/// what a claim made after `s` depends on when the promises of `s` are claims of their own.
pub(super) fn before(s: &Stmt<'_>, q: Pred, promised: bool) -> Pred {
    let given = |promise: Pred, q: Pred| match promised {
        true => smt::and(promise, q),
        false => smt::implies(promise, q),
    };
    match s {
        Stmt::Skip => q,
        Stmt::Assign { var, expr } => smt::substitute(q, &[(*var, *expr)]),
        Stmt::AssignMany { binds } => smt::substitute(q, binds),
        Stmt::Assume(c) => smt::implies(*c, q),
        Stmt::Assert(c) => given(*c, q),
        Stmt::Seq { first, second } => before(first, before(second, q, promised), promised),
        Stmt::If { cond, then_, else_ } => smt::and(
            smt::implies(*cond, before(then_, q, promised)),
            smt::or(*cond, before(else_, q, promised)),
        ),
        Stmt::While { cond, invariant, body, .. } => {
            let ended = smt::implies(smt::and(*invariant, smt::not(*cond)), q);
            let ended = forget(body, ended);
            if !promised {
                return ended;
            }
            let again = smt::implies(smt::and(*invariant, *cond), before(body, *invariant, true));
            smt::and(*invariant, smt::and(forget(body, again), ended))
        }
        Stmt::Call { proc_, actuals } => match has_meaning(proc_, actuals) {
            true => given(smt::substitute(proc_.requires, actuals), returned(proc_, actuals, q)),
            false => smt::truth(false),
        },
    }
}

/// Whether `q` is true after any return the contract of a procedure admits.
fn returned(proc_: &Proc<'_>, actuals: &[(Var, Var)], q: Pred) -> Pred {
    let (mut ensures, mut q) = (proc_.ensures, q);
    // What it writes is new, under its name there and under its name here. After that
    // `ensures` has no variable left of those it writes, and the rest are as they were.
    each_written(proc_.body, &mut |v| {
        let here = image(actuals, v);
        if smt::depends_on(ensures, v) || smt::depends_on(q, here) {
            let new = smt::var(smt::bits(v));
            ensures = smt::substitute(ensures, &[(v, new)]);
            q = smt::substitute(q, &[(here, new)]);
        }
    });
    smt::implies(smt::substitute(ensures, actuals), q)
}

/// `p` with a new variable for each that `s` may write.
pub(super) fn forget(s: &Stmt<'_>, mut p: Pred) -> Pred {
    each_written(s, &mut |v| {
        if smt::is_var(v) && smt::depends_on(p, v) {
            p = smt::substitute(p, &[(v, smt::var(smt::bits(v)))]);
        }
    });
    p
}

/// What a variable of a procedure stands for in a call.
fn image(actuals: &[(Var, Var)], v: Var) -> Var {
    actuals.iter().find(|(there, _)| *there == v).map_or(v, |(_, here)| *here)
}

/// Every variable `s` may write, on any path and through any call. Some come more than
/// once.
fn each_written(s: &Stmt<'_>, f: &mut dyn FnMut(Var)) {
    match s {
        Stmt::Assign { var, .. } => f(*var),
        Stmt::AssignMany { binds } => binds.iter().for_each(|(v, _)| f(*v)),
        Stmt::Seq { first, second } => {
            each_written(first, f);
            each_written(second, f);
        }
        Stmt::If { then_, else_, .. } => {
            each_written(then_, f);
            each_written(else_, f);
        }
        Stmt::While { body, .. } => each_written(body, f),
        Stmt::Call { proc_, actuals } => {
            each_written(proc_.body, &mut |v| f(image(actuals, v)));
        }
        Stmt::Assume(_) | Stmt::Assert(_) | Stmt::Skip => {}
    }
}

/// Whether `s` may write `v`, on any path and through any call.
///
/// When it may not, `v` has the same value after `s` as before, and a claim about it needs
/// no invariant and no postcondition to carry it over.
pub fn may_write(s: &Stmt<'_>, v: Var) -> bool {
    let mut found = false;
    each_written(s, &mut |w| found |= w == v);
    found
}

/// Whether a call says what it does: each name once, and what is written goes to a variable
/// of its own.
pub(super) fn has_meaning(proc_: &Proc<'_>, actuals: &[(Var, Var)]) -> bool {
    let named = |i: usize| {
        let (v, _) = actuals[i];
        smt::is_var(v) && actuals[..i].iter().all(|(w, _)| *w != v)
    };
    let mut kept = (0..actuals.len()).all(named);
    each_written(proc_.body, &mut |v| {
        let here = image(actuals, v);
        kept &= smt::is_var(here);
        each_written(proc_.body, &mut |w| kept &= w == v || image(actuals, w) != here);
    });
    kept && calls_have_meaning(proc_.body)
}

fn calls_have_meaning(s: &Stmt<'_>) -> bool {
    match s {
        Stmt::Call { proc_, actuals } => has_meaning(proc_, actuals),
        Stmt::Seq { first, second } => calls_have_meaning(first) && calls_have_meaning(second),
        Stmt::If { then_, else_, .. } => calls_have_meaning(then_) && calls_have_meaning(else_),
        Stmt::While { body, .. } => calls_have_meaning(body),
        _ => true,
    }
}

/// Whether every loop in `s`, and in what it calls, has a number that is to get smaller.
pub(super) fn is_measured(s: &Stmt<'_>) -> bool {
    match s {
        Stmt::Seq { first, second } => is_measured(first) && is_measured(second),
        Stmt::If { then_, else_, .. } => is_measured(then_) && is_measured(else_),
        Stmt::While { variant, body, .. } => variant.is_some() && is_measured(body),
        Stmt::Call { proc_, .. } => is_measured(proc_.body),
        _ => true,
    }
}
