//! Proof obligations, how each kind is discharged, and the report that collects them.

use crate::mir::exec::callee::tail;
use crate::mir::exec::layout::type_head;
use crate::mir::exec::symbols::Witness;
use crate::smt;
use crate::smt::{Pred, Var, Verdict};

/// What an obligation is about, for the report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObligationKind {
    /// A panic: one rustc guards with an `assert` (overflow, a zero divisor, an index
    /// out of bounds), or one inside a method of `core` that is modelled here.
    Panic {
        /// The message it would print.
        message: String,
    },
    /// The declared postcondition, at a `return`.
    Postcondition,
    /// An `unreachable` the compiler put where it knows nothing arrives.
    Unreachable,
    /// The precondition describes no input, so the contract proves nothing.
    VacuousPrecondition,
    /// The loop invariant holds the first time the loop is reached.
    LoopInvariantInit,
    /// One iteration leaves the loop invariant true.
    LoopInvariantPreserve,
    /// The `variant:` measure gets smaller across one iteration. Without it an invariant
    /// shows only that the loop is right if it ends.
    LoopVariant,
    /// A recursive call satisfies the function's own precondition. The contract is
    /// assumed of that call, and this is what it is assumed under.
    RecursivePrecondition,
    /// The `decreases:` measure is smaller at a recursive call than it was at entry.
    /// Without that, assuming the contract of the call would be circular.
    RecursiveDecreases,
    /// A call to a function whose body is not in the dump satisfies its precondition.
    CalleePrecondition,
    /// Such a callee's postcondition cannot hold, so the call never returns and anything
    /// claimed after it would be true for want of a way to get there. The MIR twin of
    /// [`crate::wp::Rule::DivergentCall`].
    CalleeDiverges,
    /// A call that never returns: `panic!`, a failed `assert!`, `exit`, or a function of
    /// the crate that returns `!`.
    DivergingCall {
        /// What the call does instead of returning.
        kind: Divergence,
        /// The message it is given, or the callee's name.
        message: String,
    },
    /// A loop went round more often than its declared `unwind:` bound.
    ///
    /// Declaring a bound claims the loop stays within it, so an input that takes it
    /// further refutes the claim. Stopping quietly instead would turn a proof into one
    /// about the first few iterations.
    UnwindBound {
        /// The declared bound.
        bound: u32,
    },
}

/// What has to be true of an obligation's query for the obligation to be met.
///
/// The queries do not all ask for the same thing. A postcondition that holds of no
/// input is the worst that can happen to it, and a panic that happens on no input is the
/// best, and the engine answers both with [`Verdict::Unsat`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wanted {
    /// It holds of every input.
    Always,
    /// It happens on none.
    Never,
    /// It is possible.
    Sometimes,
}

impl ObligationKind {
    fn wanted(&self) -> Wanted {
        match self {
            ObligationKind::Postcondition
            | ObligationKind::LoopInvariantInit
            | ObligationKind::LoopInvariantPreserve
            | ObligationKind::LoopVariant
            | ObligationKind::RecursivePrecondition
            | ObligationKind::RecursiveDecreases
            | ObligationKind::CalleePrecondition => Wanted::Always,
            ObligationKind::Panic { .. }
            | ObligationKind::Unreachable
            | ObligationKind::DivergingCall { .. }
            | ObligationKind::UnwindBound { .. } => Wanted::Never,
            ObligationKind::VacuousPrecondition | ObligationKind::CalleeDiverges => {
                Wanted::Sometimes
            }
        }
    }
}

/// What a call that never returns does. Only the report's label depends on it: calling a
/// clean `exit(0)` a panic would describe a crash that does not happen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Divergence {
    /// It panics.
    Panic,
    /// It ends the process: `std::process::exit`.
    Exit,
    /// It ends the process abnormally: `std::process::abort`.
    Abort,
    /// It returns `!` and its name does not say how.
    Never,
}

impl Divergence {
    /// Classify a diverging call from the callee's printed name.
    pub fn of(name: &str) -> Divergence {
        let tail = tail(type_head(name));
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
    /// Whether this obligation is met. An undecided one never is.
    pub fn is_discharged(&self) -> bool {
        match (self.kind.wanted(), &self.verdict) {
            (_, Verdict::Unknown) => false,
            (Wanted::Always, v) => v.is_proved(),
            (Wanted::Never, v) => *v == Verdict::Unsat,
            (Wanted::Sometimes, v) => *v != Verdict::Unsat,
        }
    }

    /// Why this obligation is not met, with the inputs that show it where there are any.
    ///
    /// Failing on every input leaves no single one to show, and what that means is
    /// opposite for a promise and for a panic, so the two read differently.
    pub fn failure_detail(&self, witness: &Witness) -> String {
        match (&self.verdict, self.kind.wanted()) {
            _ if self.is_discharged() => "nothing: it is met".into(),
            (Verdict::Counterexample(c), _) => witness.render(c),
            (Verdict::Unknown, _) => "the engine could not decide it".into(),
            (_, Wanted::Always) => {
                let what = match self.kind {
                    ObligationKind::Postcondition => "the postcondition",
                    _ => "it",
                };
                format!("{what} holds for no input (false on every input)")
            }
            (_, Wanted::Never) => "holds for every input (the failure fires on all of them)".into(),
            (_, Wanted::Sometimes) => match self.kind {
                ObligationKind::CalleeDiverges => {
                    "nothing satisfies the callee's postcondition, so the call never returns".into()
                }
                _ => "no input satisfies the precondition (the contract is vacuous)".into(),
            },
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
    /// True when every obligation is met and no path was left unknown.
    pub fn is_proved(&self) -> bool {
        self.unknown_paths.is_empty() && self.obligations.iter().all(|o| o.is_discharged())
    }

    /// The first obligation the engine decided against. One of these is a result whatever
    /// was left undecided beside it.
    pub fn first_failure(&self) -> Option<&Obligation> {
        self.obligations.iter().find(|o| !o.is_discharged() && o.verdict != Verdict::Unknown)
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
        self.obligations.iter().filter(|o| o.verdict == Verdict::Unknown).count()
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

/// Put the value the precondition gives a variable in the variable's place, in the path
/// and in the goal.
///
/// The precondition is part of the path and entails `v == k`, so the rewritten query has
/// the same answer. The whole path is rewritten and not only the precondition: a branch on
/// `v` that the pin rules out is ruled out by substituting there too.
fn pinned_pair(path: Pred, goal: Pred, pins: &[(u32, u64)]) -> (Pred, Pred) {
    let bindings: Vec<(Var, Var)> = pins
        .iter()
        .filter_map(|&(idx, k)| match smt::var_width(idx) {
            0 => None,
            w => {
                // A pin is written signed, and the word is its bit pattern.
                let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
                Some((smt::var_named(idx, w), smt::word(k & mask, w)))
            }
        })
        .collect();
    match bindings.is_empty() {
        true => (path, goal),
        false => (smt::substitute(path, &bindings), smt::substitute(goal, &bindings)),
    }
}

/// Decide `path => goal`.
///
/// The pins are put in only when the engine could not answer without: a counterexample
/// found with them cannot name the variables they replaced.
pub(super) fn prove_obligation(path: Pred, goal: Pred, pins: &[(u32, u64)]) -> Verdict {
    retry_pinned(path, goal, pins, smt::prove_implies)
}

/// Find an input that satisfies `path`.
pub(super) fn find_obligation(path: Pred, pins: &[(u32, u64)]) -> Verdict {
    retry_pinned(path, smt::truth(true), pins, |path, _| smt::find_model(path))
}

fn retry_pinned(
    path: Pred,
    goal: Pred,
    pins: &[(u32, u64)],
    ask: impl Fn(Pred, Pred) -> Verdict,
) -> Verdict {
    let first = ask(path, goal);
    if first != Verdict::Unknown || pins.is_empty() {
        return first;
    }
    let (path, goal) = pinned_pair(path, goal, pins);
    ask(path, goal)
}
