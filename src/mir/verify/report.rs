//! The result vocabulary: one outcome per function, one report per file.

use crate::mir::exec::MirReport;
use crate::mir::verify::edition::Edition;
use std::path::PathBuf;

/// What happened to one function.
#[derive(Clone, Debug)]
pub enum FnOutcome {
    /// Every obligation proved and every path explored.
    Verified {
        /// How many obligations were discharged.
        obligations: usize,
        /// How many of those were rustc-emitted panic conditions.
        panics_ruled_out: usize,
    },
    /// A definite failure, with the obligation that failed.
    Failed {
        /// Which obligation failed, e.g. `panic: attempt to compute ...`.
        kind: String,
        /// The counterexample, as variable assignments.
        detail: String,
    },
    /// Not decided: a budget, an unmodelled construct, or an open obligation.
    /// This is *not* a pass.
    Incomplete {
        /// The obligations that were discharged before the path was cut short.
        report: Box<MirReport>,
        /// Why the verification is incomplete: budgets, unmodelled constructs,
        /// or obligations the engine could not decide.
        reasons: Vec<String>,
    },
    /// The function was skipped, with the reason.
    Skipped {
        /// Why the function was not verified at all.
        reason: String,
    },
}

impl FnOutcome {
    /// True only for [`FnOutcome::Verified`]. `Incomplete` is not a pass.
    pub fn is_verified(&self) -> bool {
        matches!(self, FnOutcome::Verified { .. })
    }
}

impl std::fmt::Display for FnOutcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FnOutcome::Verified { obligations, panics_ruled_out } => write!(
                f,
                "verified ({obligations} obligation(s), {panics_ruled_out} panic(s) ruled out)"
            ),
            FnOutcome::Failed { kind, detail } => write!(f, "FAILED: {kind} — {detail}"),
            FnOutcome::Incomplete { reasons, .. } => {
                write!(f, "incomplete ({} reason(s))", reasons.len())?;
                for r in reasons.iter().take(3) {
                    write!(f, "\n      - {r}")?;
                }
                Ok(())
            }
            FnOutcome::Skipped { reason } => write!(f, "skipped: {reason}"),
        }
    }
}

/// The result for a whole file.
#[derive(Clone, Debug, Default)]
pub struct FileReport {
    /// The file these results are about.
    pub source: PathBuf,
    /// The edition the file was compiled under.
    ///
    /// A `verified` that does not say which edition it holds under is only half a
    /// claim: the edition changes the lowering, so the verdict is about *this*
    /// edition's program. It is `None` only for a run whose MIR text was supplied
    /// directly (tests), where no edition was involved.
    pub edition: Option<Edition>,
    /// One outcome per verified function, in contract order.
    pub outcomes: Vec<(String, FnOutcome)>,
    /// The source `(file, line)` of each reported function, keyed by the report key.
    /// A diagnostic convenience -- a report that says `v1:u8 = 224` names the variable
    /// but not where the function is, and `cargo verif` puts the file and line in its
    /// SARIF `artifactLocation`/`region`. The file is `Some` for a multi-file crate
    /// (the module a method lives in, via the line map) and `None` for a single-file
    /// source, where the root file is implied. The line is `0` when the scanner could
    /// not place the function, never a guessed line.
    pub lines: std::collections::BTreeMap<String, (Option<PathBuf>, usize)>,
    /// Contracts that were checked on nothing. A non-empty list means the run covered
    /// less than the source asked for.
    pub missing: Vec<Unchecked>,
    /// Functions with a contract that a `#[cfg]` leaves out of the build that was
    /// checked. Another build has them, and this report says nothing about it.
    pub left_out: Vec<Unchecked>,
}

/// A contract no body was checked against.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unchecked {
    /// The path of the function, or what stands there instead of one.
    pub name: String,
    /// Why it was not checked. Empty when the name says it all.
    pub why: String,
    /// The file it is in, when the crate has more than one.
    pub file: Option<PathBuf>,
    /// The line it is on.
    pub line: usize,
}

impl std::fmt::Display for Unchecked {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.why.as_str() {
            "" => write!(f, "{}", self.name),
            why => write!(f, "{}: {why}", self.name),
        }
    }
}

impl FileReport {
    /// How many functions were fully verified.
    pub fn verified(&self) -> usize {
        self.outcomes.iter().filter(|(_, o)| o.is_verified()).count()
    }

    /// How many functions had a definite counterexample.
    pub fn failed(&self) -> usize {
        self.outcomes.iter().filter(|(_, o)| matches!(o, FnOutcome::Failed { .. })).count()
    }

    /// How many functions were left undecided.
    pub fn incomplete(&self) -> usize {
        self.outcomes.iter().filter(|(_, o)| matches!(o, FnOutcome::Incomplete { .. })).count()
    }

    /// How many functions were skipped outright.
    pub fn skipped(&self) -> usize {
        self.outcomes.iter().filter(|(_, o)| matches!(o, FnOutcome::Skipped { .. })).count()
    }

    /// True only when nothing failed, nothing was incomplete, nothing was
    /// skipped, and every contracted function was found. A skipped function is
    /// *not* a pass: it means a contract could not be read, so the function was
    /// never checked, and counting it as clean would turn an unreadable contract
    /// into a green report.
    pub fn is_clean(&self) -> bool {
        self.failed() == 0
            && self.incomplete() == 0
            && self.skipped() == 0
            && self.missing.is_empty()
    }
}
