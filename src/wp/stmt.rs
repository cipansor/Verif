//! The language programs are given in.

use crate::smt::{Pred, Var};

/// A procedure: a body and the contract it keeps.
///
/// Whoever calls it relies on the contract and never looks at the body, so the body has to
/// be shown to keep it, once, with [`verify_proc`](crate::wp::verify_proc).
#[derive(Debug, Clone, Copy)]
pub struct Proc<'a> {
    /// What it is called, for a report.
    pub name: &'static str,
    /// What a caller has to make sure of.
    pub requires: Pred,
    /// What a caller may count on after the call. A variable the body writes stands for its
    /// value at the end, and any other for the one value it has.
    pub ensures: Pred,
    /// What it does.
    pub body: &'a Stmt<'a>,
}

/// A statement.
#[derive(Debug, Clone, Copy)]
pub enum Stmt<'a> {
    /// `var := expr`
    Assign {
        /// The variable that is written.
        var: Var,
        /// What it becomes.
        expr: Var,
    },
    /// `v1, v2, ... := e1, e2, ...`, all at once: each `e` is read before any `v` is
    /// written. [`Mem::store_binds`](crate::mem::Mem::store_binds) gives the list for a
    /// write to memory.
    AssignMany {
        /// Each variable with what it becomes. No variable may be there twice; a program
        /// with one that is has no meaning, and nothing about it is proved.
        binds: &'a [(Var, Var)],
    },
    /// Only go on where this is true. Nothing checks it: it is for what is known from
    /// elsewhere.
    Assume(Pred),
    /// This has to be true here, and what follows may rely on it.
    Assert(Pred),
    /// `if cond { then_ } else { else_ }`
    If {
        /// The condition.
        cond: Pred,
        /// What is done where it is true.
        then_: &'a Stmt<'a>,
        /// What is done where it is not.
        else_: &'a Stmt<'a>,
    },
    /// `while cond { body }`
    While {
        /// The condition.
        cond: Pred,
        /// What is true each time the condition is about to be looked at. It has to be
        /// given, and it is all that is known of what the loop writes once it has ended.
        invariant: Pred,
        /// A number that gets smaller each time round, which shows that the loop ends.
        /// Without one the program is only shown to be right if it does.
        variant: Option<Var>,
        /// What is done each time.
        body: &'a Stmt<'a>,
    },
    /// Call a procedure, by its contract.
    ///
    /// Each argument is copied in and what the procedure writes is copied back at the end.
    /// So a variable may be both read through one parameter and written through another:
    /// `a := next(a)` is a call with `(x, a)` and `(result, a)`.
    Call {
        /// The procedure.
        proc_: &'a Proc<'a>,
        /// For each variable of the procedure, the one of the caller it stands for, or, if
        /// the procedure does not write it, an expression. A variable that is not listed
        /// is the same one on both sides.
        ///
        /// No variable of the procedure may be listed twice, and no two it writes may
        /// stand for one variable. Such a call is reported as
        /// [`Rule::CallFrame`](crate::wp::Rule::CallFrame).
        actuals: &'a [(Var, Var)],
    },
    /// `first; second`
    Seq {
        /// What is done first.
        first: &'a Stmt<'a>,
        /// What is done then.
        second: &'a Stmt<'a>,
    },
    /// Do nothing.
    Skip,
}
