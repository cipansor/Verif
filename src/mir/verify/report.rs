//! The result vocabulary: one outcome per function, one report per crate.

use crate::mir::exec::MirReport;
use crate::mir::verify::edition::Edition;
use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;

/// What happened to one function.
#[derive(Clone, Debug)]
pub enum FnOutcome {
    /// Every obligation proved and every path explored.
    Verified {
        /// How many obligations were discharged.
        obligations: usize,
        /// How many of those were panics `rustc` or the standard library put there.
        panics_ruled_out: usize,
    },
    /// A definite failure, with the obligation that failed.
    Failed {
        /// Which obligation failed, e.g. `panic: attempt to compute ...`.
        kind: String,
        /// The counterexample, as variable assignments.
        detail: String,
    },
    /// Not decided: a budget, an unmodelled construct, or an open obligation. This is
    /// *not* a pass.
    Incomplete {
        /// What was found out before the run was cut short.
        report: Box<MirReport>,
        /// Why there is no verdict.
        reasons: Vec<String>,
    },
    /// Not checked at all.
    Skipped {
        /// Why not.
        reason: String,
    },
}

impl FnOutcome {
    /// True only for [`FnOutcome::Verified`]. `Incomplete` is not a pass.
    pub fn is_verified(&self) -> bool {
        matches!(self, FnOutcome::Verified { .. })
    }
}

impl fmt::Display for FnOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FnOutcome::Verified { obligations, panics_ruled_out } => write!(
                f,
                "verified ({obligations} obligation(s), {panics_ruled_out} panic(s) ruled out)"
            ),
            FnOutcome::Failed { kind, detail } => write!(f, "FAILED: {kind} — {detail}"),
            FnOutcome::Incomplete { reasons, .. } => {
                write!(f, "incomplete ({} reason(s))", reasons.len())?;
                reasons.iter().take(3).try_for_each(|r| write!(f, "\n      - {r}"))
            }
            FnOutcome::Skipped { reason } => write!(f, "skipped: {reason}"),
        }
    }
}

/// The result for a whole crate.
#[derive(Clone, Debug, Default)]
pub struct FileReport {
    /// The crate's root file.
    pub source: PathBuf,
    /// The edition it was compiled under. `None` when only the text of a dump was given.
    pub edition: Option<Edition>,
    /// One outcome per function checked, in the order of the source.
    pub outcomes: Vec<(String, FnOutcome)>,
    /// Where each of them is: the file, unless only a text was given, and the line.
    pub lines: BTreeMap<String, (Option<PathBuf>, usize)>,
    /// Contracts that were checked on nothing. A non-empty list means the run covered
    /// less than the source asked for.
    pub missing: Vec<Unchecked>,
    /// Functions with a contract that a `#[cfg]` leaves out of the build that was
    /// checked. Another build has them, and this report says nothing about it.
    pub left_out: Vec<Unchecked>,
    /// Names that were asked for and that no function here has.
    pub unknown: Vec<String>,
}

/// A contract no body was checked against.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unchecked {
    /// The path of the function, or what stands there instead of one.
    pub name: String,
    /// Why it was not checked. Empty when the name says it all.
    pub why: String,
    /// The file it is in, unless only a text was given.
    pub file: Option<PathBuf>,
    /// The line it is on.
    pub line: usize,
}

impl fmt::Display for Unchecked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.why.as_str() {
            "" => write!(f, "{}", self.name),
            why => write!(f, "{}: {why}", self.name),
        }
    }
}

impl FileReport {
    fn count(&self, which: fn(&FnOutcome) -> bool) -> usize {
        self.outcomes.iter().filter(|(_, o)| which(o)).count()
    }

    /// How many functions were fully verified.
    pub fn verified(&self) -> usize {
        self.count(FnOutcome::is_verified)
    }

    /// How many functions had a definite counterexample.
    pub fn failed(&self) -> usize {
        self.count(|o| matches!(o, FnOutcome::Failed { .. }))
    }

    /// How many functions were left undecided.
    pub fn incomplete(&self) -> usize {
        self.count(|o| matches!(o, FnOutcome::Incomplete { .. }))
    }

    /// How many functions were skipped outright.
    pub fn skipped(&self) -> usize {
        self.count(|o| matches!(o, FnOutcome::Skipped { .. }))
    }

    /// True when every function that was to be checked is verified and every contract was
    /// checked. A contract that could not be read, or found no body, is not a pass.
    pub fn is_clean(&self) -> bool {
        self.verified() == self.outcomes.len() && self.missing.is_empty() && self.unknown.is_empty()
    }
}

/// One entry per function, and where to look for each that is not verified.
impl fmt::Display for FileReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let at = |f: &mut fmt::Formatter<'_>, file: Option<&PathBuf>, line: usize| {
            let file = file.unwrap_or(&self.source).display();
            if line > 0 { writeln!(f, "      at {file}:{line}") } else { Ok(()) }
        };
        for (name, outcome) in &self.outcomes {
            writeln!(f, "  {name:<28} {outcome}")?;
            if let Some((file, line)) = self.lines.get(name).filter(|_| !outcome.is_verified()) {
                at(f, file.as_ref(), *line)?;
            }
        }
        for m in &self.missing {
            let why = if m.why.is_empty() { "" } else { ": " };
            writeln!(f, "  {:<28} NOT CHECKED{why}{}", m.name, m.why)?;
            at(f, m.file.as_ref(), m.line)?;
        }
        for m in &self.left_out {
            writeln!(f, "  {:<28} not in this build", m.name)?;
        }
        self.unknown.iter().try_for_each(|n| writeln!(f, "  {n:<28} no such function"))
    }
}
