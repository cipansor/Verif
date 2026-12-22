//! A function's contract, as written.

use crate::mir::parse::Ty;

/// A contract attached to a function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FnContract {
    /// Raw text of each `#[requires(...)]`, in source order.
    pub requires: Vec<String>,
    /// Raw text of each `#[ensures(...)]`, in source order.
    pub ensures: Vec<String>,
    /// Raw text of each loop `invariant:`, in source order.
    ///
    /// A loop invariant is not inferred. `wp` already made that call for its own
    /// frontend (`Stmt::While::invariant` is not optional), and for the same
    /// reason: the invariant is the induction hypothesis, and guessing it means
    /// guessing the proof. A loop with no invariant is unwound and reported
    /// incomplete, which is what happened here before this field existed.
    ///
    /// The text is not tied to a loop in the source. A function with one loop has
    /// one invariant; a function with several loops and several `invariant:`
    /// lines is refused rather than guessed at, because attaching the wrong
    /// invariant to the wrong loop would be unsound.
    pub invariants: Vec<String>,
    /// Raw text of each `decreases:` clause, in source order.
    ///
    /// A recursive function needs a measure that strictly decreases at each
    /// recursive call, or the induction has no well-founded basis and assuming the
    /// callee's contract at the recursive call would assume the conclusion. The
    /// clause is what licenses that assumption: the call is sound only when the
    /// measure is smaller at the call than at entry *and* stays non-negative.
    ///
    /// It is not inferred. A guessed measure is a guessed proof, which is the same
    /// reason a loop invariant is supplied rather than synthesised. A function with
    /// no `decreases` that calls itself is refused at the call rather than assumed.
    ///
    /// More than one is refused, like more than one `invariant:`, because two
    /// measures could disagree and picking either would be guessing which proof the
    /// source asked for.
    pub decreases: Vec<String>,
    /// The loop termination measure, from `/// variant: <expr>`.
    ///
    /// Without one, a loop is proved for *partial* correctness only: a divergent
    /// loop can verify, because nothing says the header is ever left. The measure
    /// is the well-founded quantity the loop counts down, and it is supplied
    /// rather than inferred for the same reason an invariant is -- a guessed
    /// measure is a guessed proof.
    ///
    /// The measure is checked against the loop the `invariant:` attaches to, so a
    /// `variant:` without an `invariant:` is refused rather than silently ignored
    /// (there would be no loop head to evaluate it at, and no invariant to carry
    /// it). Like `decreases:`, at most one is taken: two measures could disagree,
    /// and picking either would be guessing which proof the source asked for.
    pub variant: Option<String>,
    /// The loop-unwinding bound, from `/// unwind: <n>`.
    ///
    /// A function with a loop and no `invariant:` is *unwound*: the header is
    /// re-entered up to `DEFAULT_UNWIND` times and the path is then reported
    /// unknown. The default is deliberately small, and a loop that needs more
    /// iterations than it allows is a *reported* refusal, not a silent cut. This
    /// clause is how a caller says "unwind further": `unwind: 40` raises the bound
    /// for this function so a loop too long for the default is decided rather than
    /// refused. It is a bound on the number of times the *back edge* may be taken,
    /// so it has to be at least the loop's trip count.
    ///
    /// It is supplied rather than inferred for the same reason an invariant is:
    /// guessing a bound means guessing a proof. A non-numeric or zero value is
    /// refused rather than defaulted.
    ///
    /// A *declared* bound is a claim ("this loop finishes within `n` iterations"),
    /// so a path that runs off the end of it is Kani's **unwinding assertion**: a
    /// `Failed` obligation naming the bound, not an incompleteness. That is what
    /// keeps the clause sound -- a `verified` under `unwind: 3` would otherwise be
    /// a statement about the first three iterations only. A loop with *no* bound
    /// still cuts off at `DEFAULT_UNWIND`, but that default is not a claim the
    /// caller made, so it is reported as incompleteness rather than refuted.
    ///
    /// Raising the bound is only useful because the walk *prunes* unsatisfiable
    /// paths: once a guard folds to a constant the impossible edge is dropped, so a
    /// loop reaches its exit edge at its real trip count instead of at the bound.
    /// Without that pruning a raised bound is honoured but the loop still cannot
    /// decide, because the infeasible exit edges are explored too.
    pub unwind: Option<u32>,
    /// Clause-shaped doc-comment lines that are *not* clauses this frontend
    /// understands, as `(line number, the line as written)`.
    ///
    /// A line that looks like a clause (`word: ...`) but is not one of the four
    /// keywords is the dangerous shape, because the reader cannot tell a typo
    /// from prose. `/// ensuers: ret == 99` used to be dropped on the floor: the
    /// function then had *no* postcondition, was checked against `true`, and was
    /// reported `Verified` with zero obligations -- a green report for a claim
    /// nobody read. The same held for `variant:` (a loop measure this frontend
    /// does not yet take), which a reader would reasonably expect to be
    /// *honoured* rather than ignored. Both are recorded here and the function is
    /// *skipped* rather than silently verified without them, which is the same
    /// discipline the unreadable-contract path already follows.
    ///
    /// Only a line whose leading word is close to a real keyword is recorded, so
    /// ordinary prose that happens to use a colon (`/// direction: ...`) is left
    /// alone. A near miss is the typo case; a distant word is a sentence.
    pub unknown: Vec<(usize, String)>,
    /// Line number of the `fn` item, for diagnostics.
    pub line: usize,
    /// The parameter names and types from the signature, in declaration order.
    ///
    /// A callee whose body is in the dump gets its parameter *names* from the
    /// dump's `debug` bindings, which is where the executor reads them. A callee
    /// whose body is *not* in the dump has no `debug` bindings at all, so the
    /// source signature is the only place its names exist -- and a call answered
    /// from that callee's contract has to bind the contract's `requires: n <= 10`
    /// to the right argument, which needs the name. Positional binding is the only
    /// thing tying the two together, so a signature this scanner could not read
    /// leaves the list empty and the call is refused rather than bound by guess.
    pub params: Vec<(String, Ty)>,
    /// The declared return type, for a postcondition over `ret`. `None` when the
    /// scanner could not read the signature, which refuses the call rather than
    /// defaulting the type -- a `ret` of the wrong width would make a postcondition
    /// comparison meaningless.
    pub ret: Option<Ty>,
    /// This signature's parameter slots, by position, *including* a receiver.
    ///
    /// [`Self::params`] drops a receiver because a call's argument list has none,
    /// which is what the call route needs. The *body* route needs the opposite: a
    /// trait declaration's contract names the declaration's parameters, and an
    /// implementation may name them differently, so the two signatures have to be
    /// lined up slot by slot -- and a receiver occupies a slot. `None` when the
    /// signature could not be read whole, which refuses an inherited contract
    /// rather than binding a name to the wrong argument. See
    /// [`Specs::contract_for_fn`](crate::mir::spec::Specs::contract_for_fn).
    pub slots: Option<Vec<ParamSlot>>,
}

/// One parameter slot of a source signature, by position.
///
/// A contract on a trait *declaration* names the declaration's parameters, and an
/// implementation is free to name them differently -- `fn f(&self, a: u8, b: u8)`
/// and `fn f(&self, b: u8, a: u8)` are the same method. Aligning the two is a
/// matter of *position*, so a reader that has to do it must keep the positions,
/// and the receiver is position 0 of every method.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamSlot {
    /// `self`, `&self`, `&mut self` or `mut self`. It holds a position but names
    /// no value a contract can compare, so nothing is rewritten for it.
    Receiver,
    /// A `name: Type` parameter.
    Named(String),
}
