//! Proof obligations, how each kind is discharged, and the report that collects them.

use crate::mir::exec::callee::path_tail;
use crate::smt;
use crate::smt::{Pred, Var, Verdict};

/// What an obligation is about, for the report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObligationKind {
    /// A rustc-emitted panic condition (overflow, divide by zero, shift, bounds).
    Panic {
        /// The message `rustc` attached to the `assert`, which names the
        /// operation that would fail.
        message: String,
    },
    /// The declared postcondition at a `return`.
    Postcondition,
    /// An `unreachable` that the path condition can reach.
    Unreachable,
    /// The precondition is unsatisfiable, so the contract proves nothing.
    VacuousPrecondition,
    /// The declared loop invariant holds the first time the loop head is
    /// reached. This is the base case of the induction.
    LoopInvariantInit,
    /// The declared loop invariant is left true by one iteration. This is the
    /// step of the induction.
    LoopInvariantPreserve,
    /// The `variant:` measure strictly decreases across one iteration. This is
    /// the well-founded basis for *total* correctness: without it the invariant
    /// only shows the loop is safe if it terminates, which a divergent loop
    /// satisfies vacuously.
    LoopVariant,
    /// A recursive call's arguments satisfy the function's own precondition. The
    /// call is not inlined, so the contract is *assumed* -- and the precondition is
    /// what makes that assumption an induction hypothesis rather than a
    /// restatement of the goal.
    RecursivePrecondition,
    /// The `decreases:` measure is strictly smaller at a recursive call than at
    /// entry. This is the well-founded basis the induction needs; without it the
    /// assumption would be circular.
    RecursiveDecreases,
    /// A call to a *contracted* function outside the dump satisfies that
    /// function's precondition. The callee's contract is assumed for the result,
    /// so the precondition is what makes the assumption sound rather than a
    /// restatement of the goal -- the same argument as
    /// [`ObligationKind::RecursivePrecondition`], one step out.
    CalleePrecondition,
    /// The callee's postcondition cannot hold for any input (`ensures false`, or a
    /// set of conjuncts with no model), so the call never returns and every claim
    /// after it is vacuous. The MIR twin of [`crate::wp::Rule::DivergentCall`]:
    /// refusing is what keeps "the program cannot get past this call" from being
    /// read as a proof of what follows it.
    CalleeDiverges,
    /// A call that never returns, reached on this path.
    ///
    /// `panic!`, `assert!`, `unwrap`, the bounds checks rustc inserts, and any
    /// user function returning `!` all lower to a call with no `[return: bbN]`
    /// arm: the path ends there. It is a *reachable failure*, so the obligation is
    /// "is this call reachable", discharged by `Unsat`. Treating it as a dropped
    /// line instead lost the whole path -- an `assert!` was never checked, and a
    /// function whose safety rested on one came back `Incomplete`.
    DivergingCall {
        /// What kind of divergence it is, so the report does not call a clean
        /// `std::process::exit` a panic. See the `Divergence` enum.
        kind: Divergence,
        /// The message, when the dump passed one as a string literal; the
        /// callee's name otherwise. It is what names the failure in the report.
        message: String,
    },
    /// A loop the caller bounded with `unwind:` was unwound that many times and its
    /// exit edge was never reached, so the path after the loop cannot be explored.
    ///
    /// This is Kani's *unwinding assertion*: when the bound is explicit it is a
    /// claim ("this loop finishes within N iterations"), and a path that runs off
    /// the end of the bound *falsifies* it. Making it an obligation rather than a
    /// silent cutoff is what stops a too-small bound from turning into a weaker
    /// proof -- a `verified` under `unwind: 3` would be a statement about the first
    /// three iterations only, which is exactly the soundness hole the clause exists
    /// to avoid.
    ///
    /// It is a failure, not an incompleteness. Its verdict is the reachability of
    /// the cutoff (the same query shape as a diverging call), so a reachable cutoff
    /// comes back as a `Counterexample` naming an input that runs off the bound. A
    /// loop with *no* `unwind:` still cuts off at `DEFAULT_UNWIND` as a plain
    /// `unknown_paths` entry: the default is not a claim the caller made, so it is
    /// reported as incompleteness rather than refuted.
    UnwindBound {
        /// The bound the caller declared.
        bound: u32,
    },
}

/// What a diverging call does, for the report's label.
///
/// A call that never returns is a reachable end of the path whatever it does, so
/// all three kinds carry the same obligation. They differ in what the label should
/// *say*: reporting `std::process::exit(0)` as `panic: exit` tells a reader the
/// program crashed when it exited cleanly. The kind is read from the callee's
/// name -- the dump prints `exit(…)`, `std::process::abort()` and
/// `core::panicking::panic(…)` distinctly -- and an unrecognised `!`-returning
/// function falls to [`Divergence::Never`], which is honest about not knowing
/// which it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Divergence {
    /// A panic or an assert: `core::panicking::panic(…)`, `std::rt::panic_fmt`,
    /// `core::panicking::panic_nounwind`, `assert`, `unwrap`, a bounds check.
    Panic,
    /// A clean process exit: `std::process::exit` (printed `exit(…)`).
    Exit,
    /// An abnormal termination: `std::process::abort`.
    Abort,
    /// A user function that returns `!`, or any divergence the name does not
    /// classify. It still ends the path; only the label is unspecified.
    Never,
}

impl Divergence {
    /// Classify a diverging call from the callee's printed name.
    pub fn of(name: &str) -> Divergence {
        let tail = path_tail(name);
        if tail == "exit" || name.ends_with("process::exit") {
            Divergence::Exit
        } else if tail == "abort" || name.ends_with("process::abort") {
            Divergence::Abort
        } else if name.contains("panic") || name.contains("assert") {
            Divergence::Panic
        } else {
            Divergence::Never
        }
    }

    /// The word the report uses before the message.
    pub fn label(self) -> &'static str {
        match self {
            Divergence::Panic => "panic",
            Divergence::Exit => "exit",
            Divergence::Abort => "abort",
            Divergence::Never => "diverges",
        }
    }
}

impl std::fmt::Display for ObligationKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ObligationKind::Panic { message } => write!(f, "panic: {message}"),
            ObligationKind::Postcondition => write!(f, "postcondition"),
            ObligationKind::Unreachable => write!(f, "reachable `unreachable`"),
            ObligationKind::VacuousPrecondition => write!(f, "vacuous precondition"),
            ObligationKind::LoopInvariantInit => write!(f, "loop invariant holds on entry"),
            ObligationKind::LoopInvariantPreserve => write!(f, "loop invariant preserved"),
            ObligationKind::LoopVariant => write!(f, "loop variant decreases"),
            ObligationKind::RecursivePrecondition => {
                write!(f, "recursive call satisfies the precondition")
            }
            ObligationKind::RecursiveDecreases => {
                write!(f, "recursive call decreases the measure")
            }
            ObligationKind::CalleePrecondition => {
                write!(f, "call satisfies the callee's precondition")
            }
            ObligationKind::CalleeDiverges => {
                write!(f, "the callee's postcondition is unsatisfiable")
            }
            ObligationKind::UnwindBound { bound } => {
                write!(f, "loop exceeded the declared `unwind: {bound}` bound")
            }
            ObligationKind::DivergingCall { kind, message } => {
                // `exit`/`abort` carry the callee's tail as their message, which
                // is the label already; printing `exit: exit` reads as a stutter,
                // so the label stands alone when there is no real message.
                let label = kind.label();
                if message == label {
                    write!(f, "{label}")
                } else {
                    write!(f, "{label}: {message}")
                }
            }
        }
    }
}

/// One obligation found while walking a path.
#[derive(Clone, Debug)]
pub struct Obligation {
    /// What the obligation is about.
    pub kind: ObligationKind,
    /// The engine's answer. `Valid` means proved; `Counterexample` carries the
    /// failing input.
    pub verdict: Verdict,
}

impl Obligation {
    /// Whether this obligation was discharged.
    ///
    /// The polarity is *not* the same for every kind, and reading it as one is a
    /// soundness hole in either direction:
    ///
    /// * A [`ObligationKind::Postcondition`] is discharged when it is `Valid`:
    ///   the predicate holds for every input. `Unsat` here is the strongest
    ///   possible failure — the postcondition is false for every input.
    /// * A [`ObligationKind::Panic`] is discharged only when it is `Unsat`: the
    ///   query asks "can this panic happen", so `Unsat` means it cannot.
    ///   `Counterexample` means it can, on the inputs it names; `Valid` means it
    ///   happens for every input — the worst case, and the one that has no
    ///   counterexample to show.
    /// * An [`ObligationKind::Unreachable`] is the same query shape as a panic:
    ///   `Unsat` proves the `unreachable` is never reached.
    /// * A [`ObligationKind::VacuousPrecondition`] is discharged when it is
    ///   *refuted*: some input satisfies the precondition. Its `Unsat` verdict is
    ///   the finding, not a proof.
    /// * Both [`ObligationKind::LoopInvariantInit`] and
    ///   [`ObligationKind::LoopInvariantPreserve`] are discharged when they are
    ///   `Valid`: the query asks "does the invariant hold here, for every input
    ///   that reaches this point", so `Valid` is the proof and a `Counterexample`
    ///   is a real input that breaks the invariant. Reading them as a panic query
    ///   (discharged on `Unsat`) would invert the answer, which is exactly the
    ///   mistake the per-kind polarity exists to prevent.
    ///
    /// `Unknown` is never discharged. A caller that tests only
    /// [`Verdict::is_proved`] gets the postcondition case right and every other
    /// case backwards, which is why this method exists.
    pub fn is_discharged(&self) -> bool {
        match self.kind {
            ObligationKind::Postcondition
            | ObligationKind::LoopInvariantInit
            | ObligationKind::LoopInvariantPreserve
            | ObligationKind::LoopVariant
            | ObligationKind::RecursivePrecondition
            | ObligationKind::RecursiveDecreases
            | ObligationKind::CalleePrecondition
            | ObligationKind::CalleeDiverges => self.verdict.is_proved(),
            ObligationKind::Panic { .. }
            | ObligationKind::Unreachable
            | ObligationKind::DivergingCall { .. } => matches!(self.verdict, Verdict::Unsat),
            // The unwinding assertion asks "is the cutoff reachable"; like a panic
            // query it is discharged by `Unsat`. It is only *created* on a path that
            // has reached the cutoff, so it is a failure in practice -- but the
            // polarity still has to be right, or a future caller that checks an
            // un-reached bound would read the wrong way round.
            ObligationKind::UnwindBound { .. } => matches!(self.verdict, Verdict::Unsat),
            ObligationKind::VacuousPrecondition => {
                !matches!(self.verdict, Verdict::Unsat | Verdict::Unknown)
            }
        }
    }

    /// A concrete input that falsifies the intent, when one exists.
    ///
    /// For a postcondition, a `Counterexample` is a real failing input. For a
    /// panic or an `unreachable`, the failing case is a `Counterexample` too —
    /// the inputs on which the panic or the `unreachable` is reached. The two
    /// failures with no witness are the *opposite* verdicts of each other, and
    /// [`Obligation::failure_detail`] is what tells them apart.
    pub fn failure_witness(&self) -> Option<&crate::smt::Cex> {
        match &self.verdict {
            Verdict::Counterexample(c) => Some(c),
            _ => None,
        }
    }

    /// A one-line diagnosis of why this obligation was not discharged.
    ///
    /// The witness alone is not enough, because the two kinds fail on *opposite*
    /// verdicts and both leave no counterexample:
    ///
    /// * An `Unsat` postcondition holds for **no** input — the strongest failure.
    /// * A `Valid` panic holds for **every** input — the panic always fires.
    ///
    /// Rendering both as "holds for every input" reverses the first: it describes
    /// an impossible postcondition as a universal truth, which is the opposite of
    /// the finding. So the string is built per kind and per verdict, and the
    /// `Unsat` postcondition says what actually happened.
    ///
    /// A counterexample is rendered with the source names the MIR `debug` bindings
    /// recorded (`x = 224` rather than `v1:u8 = 224`); see [`Self::failure_detail_named`].
    pub fn failure_detail(&self) -> String {
        self.failure_detail_named(&[])
    }

    /// [`Self::failure_detail`], but a counterexample is rendered with `names`.
    ///
    /// `names` is `(source name, variable index)`, the frontend's `debug` bindings.
    /// A variable with no name keeps its `v{index}:u{width}` spelling, so naming is
    /// a readability improvement and never a loss: the fallback is exactly what the
    /// unnamed rendering prints.
    pub fn failure_detail_named(&self, names: &[(&str, u32)]) -> String {
        match &self.verdict {
            Verdict::Counterexample(c) => c.render_named(names),
            Verdict::Valid => match self.kind {
                // A panic query is `path => can_happen`; `Valid` means it always
                // happens, and there is no single witness to name.
                ObligationKind::Panic { .. }
                | ObligationKind::Unreachable
                | ObligationKind::DivergingCall { .. }
                | ObligationKind::UnwindBound { .. } => {
                    "holds for every input (the failure fires on all of them)".to_string()
                }
                // A postcondition or invariant query is `path => P`; `Valid` is
                // the *pass* case, so reaching here with a non-discharged
                // obligation would be a classifier bug. Say so rather than guess.
                ObligationKind::Postcondition
                | ObligationKind::VacuousPrecondition
                | ObligationKind::LoopInvariantInit
                | ObligationKind::LoopInvariantPreserve
                | ObligationKind::LoopVariant
                | ObligationKind::RecursivePrecondition
                | ObligationKind::RecursiveDecreases
                | ObligationKind::CalleePrecondition
                | ObligationKind::CalleeDiverges => {
                    "invalid: a `Valid` verdict is a discharge for this kind".to_string()
                }
            },
            Verdict::Unsat => match self.kind {
                // `path => post` false on every input: the postcondition holds for
                // none of them. This is the case the old shared string got wrong.
                ObligationKind::Postcondition => {
                    "the postcondition holds for no input (false on every input)".to_string()
                }
                // `path => I` false on every input: the invariant can never be
                // established (or re-established), so the loop proves nothing.
                ObligationKind::LoopInvariantInit
                | ObligationKind::LoopInvariantPreserve
                | ObligationKind::LoopVariant
                | ObligationKind::RecursivePrecondition
                | ObligationKind::RecursiveDecreases
                | ObligationKind::CalleePrecondition => {
                    "the property holds for no input (false on every input)".to_string()
                }
                // `find_model` on the callee's postcondition: `Unsat` means no
                // input can satisfy it, so the call never returns.
                ObligationKind::CalleeDiverges => {
                    "the callee's postcondition holds for no input, so the call never returns"
                        .to_string()
                }
                // The good answer for a reachability query, so this is a discharge.
                ObligationKind::Panic { .. }
                | ObligationKind::Unreachable
                | ObligationKind::DivergingCall { .. } => {
                    "invalid: an `Unsat` verdict is a discharge for this kind".to_string()
                }
                // The unwinding assertion is discharged by `Unsat` too, so an
                // `Unsat` here would be the pass case; reaching this arm means the
                // obligation was recorded without a discharge, which is a bug.
                ObligationKind::UnwindBound { .. } => {
                    "invalid: an `Unsat` verdict is a discharge for this kind".to_string()
                }
                // The precondition describes no input, so the contract is vacuous.
                ObligationKind::VacuousPrecondition => {
                    "no input satisfies the precondition (the contract is vacuous)".to_string()
                }
            },
            Verdict::Unknown => "the engine could not decide this obligation".to_string(),
        }
    }
}

/// The result of verifying one function.
#[derive(Clone, Debug, Default)]
pub struct MirReport {
    /// The function these obligations belong to.
    pub function: String,
    /// Every obligation found, with the engine's answer for each.
    pub obligations: Vec<Obligation>,
    /// Paths that ended in a budget cutoff or an unmodelled operation. Non-empty
    /// means the verification is *incomplete*, whatever the obligations say.
    pub unknown_paths: Vec<String>,
    /// Paths explored to a `return`.
    pub returned_paths: usize,
}

impl MirReport {
    /// True when every obligation was discharged and no path was left unknown.
    ///
    /// "Discharged" is per-kind — see [`Obligation::is_discharged`]. A panic is
    /// discharged by an `Unsat` query, a postcondition by a `Valid` one, and a
    /// vacuous-precondition check by a refutation. Testing `is_proved` on every
    /// obligation instead would count a panic that happens for *every* input as a
    /// proof, and a postcondition that holds for *no* input as one too.
    pub fn is_proved(&self) -> bool {
        self.unknown_paths.is_empty() && self.obligations.iter().all(|o| o.is_discharged())
    }

    /// The first obligation that was not discharged and that the engine could
    /// decide, i.e. a definite failure rather than an open one.
    ///
    /// Returns the obligation itself so the caller can ask it for the kind, the
    /// witness, and the diagnosis without re-deriving which obligation it was.
    /// A failure outranks incompleteness, so this is the first thing a caller
    /// should look at.
    pub fn first_failure(&self) -> Option<&Obligation> {
        self.obligations
            .iter()
            .find(|o| !o.is_discharged() && !matches!(o.verdict, Verdict::Unknown))
    }

    /// The first counterexample found, if any obligation has one to show.
    pub fn counterexample(&self) -> Option<(&ObligationKind, &crate::smt::Cex)> {
        self.obligations.iter().find_map(|o| o.failure_witness().map(|c| (&o.kind, c)))
    }

    /// Panics that were proved impossible: an `Unsat` "can this panic" query.
    pub fn panics_ruled_out(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| matches!(o.kind, ObligationKind::Panic { .. }) && o.is_discharged())
            .count()
    }

    /// Obligations the engine could not decide.
    pub fn undecided(&self) -> usize {
        self.obligations.iter().filter(|o| matches!(o.verdict, Verdict::Unknown)).count()
    }
}

impl std::fmt::Display for MirReport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(
            f,
            "{}: {} obligation(s), {} path(s) returned",
            self.function,
            self.obligations.len(),
            self.returned_paths
        )?;
        for o in &self.obligations {
            writeln!(f, "  [{}] {}", o.verdict, o.kind)?;
        }
        for u in &self.unknown_paths {
            writeln!(f, "  [unknown] {u}")?;
        }
        Ok(())
    }
}

/// The `(variable, literal)` bindings for the pins, masked to each variable's width.
///
/// A pin records a *bit pattern*, not a signed number: `-7` at eight bits is `249`. The
/// width comes from the variable's own declaration ([`smt::var_width`]), so the literal is
/// the same term the seeding uses. A pin whose variable is not declared in this context is
/// skipped: there is no width to mask to, and a wrong width would substitute a term of the
/// wrong size.
fn pin_bindings(pins: &[(u32, u64)]) -> Vec<(Var, Var)> {
    pins.iter()
        .filter_map(|&(idx, k)| {
            let w = smt::var_width(idx);
            if w == 0 {
                return None;
            }
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            Some((smt::var_named(idx, w), smt::word(k & mask, w)))
        })
        .collect()
}

/// Apply the precondition's pins to a path and the goal built over it, at one obligation.
///
/// A pin is a *forced* value: the precondition entails `v == k`, so rewriting `v` to `k`
/// throughout `(P => Q)` gives `(P[v:=k] => Q[v:=k])`, which has the same truth value --
/// a model of `!P` restricts, and a model of `!P[v:=k]` extends by `v := k`. The rewrite is
/// therefore an equivalence: it can turn a refusal into a proof or a refutation, and it can
/// never manufacture a verdict.
///
/// It is applied to the *whole path* and not to the precondition alone, and that is the
/// load-bearing part. The executor's path is not just the precondition: a `match` on an enum
/// tag, an `assert`, a branch each conjoin their own constraint. Rewriting only the
/// precondition would drop the relation between the tag and the value the pin gives it --
/// `m == Mode::Run` pins the tag to `2`, and a path that then splits on `tag == 0` is
/// infeasible *because* the pin says `2`. Rewriting the path keeps every split and every
/// pin, and takes the deep term (`c == b * 2`) out of the assumption the diagram is built
/// over. See [`crate::smt::pinned_vars`].
fn pinned_pair(path: Pred, goal: Pred, pins: &[(u32, u64)]) -> (Pred, Pred) {
    if pins.is_empty() {
        return (path, goal);
    }
    let bindings = pin_bindings(pins);
    if bindings.is_empty() {
        return (path, goal);
    }
    (smt::substitute(path, &bindings), smt::substitute(goal, &bindings))
}

/// Decide `path => goal`, retrying with the pins rewritten in only if the engine refuses.
///
/// The unrewritten query is tried first and its answer is kept whenever it is decided. That
/// ordering is what preserves the *witness*: the rewrite removes the pinned variables, so a
/// counterexample found under it cannot name the input, and the counterexample is the more
/// useful answer. The fallback exists for the one case the rewrite is for -- an `Unknown`
/// the pins can lift -- and [`pinned_pair`] is an equivalence, so a decided answer from the
/// retry is the same answer the first attempt would have given had it been able to decide.
pub(super) fn prove_obligation(path: Pred, goal: Pred, pins: &[(u32, u64)]) -> Verdict {
    let v = smt::prove_implies(path, goal);
    if !matches!(v, Verdict::Unknown) || pins.is_empty() {
        return v;
    }
    let (path, goal) = pinned_pair(path, goal, pins);
    let v2 = smt::prove_implies(path, goal);
    if matches!(v2, Verdict::Unknown) { v } else { v2 }
}

/// [`smt::find_model`] with the same pins fallback as [`prove_obligation`].
pub(super) fn find_obligation(path: Pred, pins: &[(u32, u64)]) -> Verdict {
    let v = smt::find_model(path);
    if !matches!(v, Verdict::Unknown) || pins.is_empty() {
        return v;
    }
    let (path, _) = pinned_pair(path, smt::truth(true), pins);
    let v2 = smt::find_model(path);
    if matches!(v2, Verdict::Unknown) { v } else { v2 }
}
