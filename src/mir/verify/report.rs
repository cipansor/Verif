//! The result vocabulary: one outcome per function, one report per crate.

use crate::mir::verify::edition::Edition;
use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;

/// A place in the source.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Site {
    /// The file, unless only a text was given.
    pub file: Option<PathBuf>,
    /// From 1. 0 when it is not known.
    pub line: usize,
    /// In characters, from 1.
    pub col: usize,
}

/// Why something was not decided.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reason {
    /// What stood in the way.
    pub why: String,
    /// Where, and then the calls that led there, innermost first. Empty when it is about
    /// the function as a whole.
    pub at: Vec<Site>,
}

/// What happened to one function.
#[derive(Clone, Debug)]
pub enum FnOutcome {
    /// Every obligation proved and every path explored.
    Verified {
        /// How many obligations were discharged.
        obligations: usize,
        /// How many of those were panics `rustc` or the standard library put there.
        panics_ruled_out: usize,
        /// What was called that came with a type parameter or an argument, so that it is not
        /// here, such as `<T as Add>::add`. The proof is for whatever it does, but that it does
        /// not panic is for whoever brings it to see to.
        as_long_as: Vec<String>,
        /// That of it of which each call was counted as one step, whatever it does, where the
        /// contract says how many `steps` there are.
        one_step_each: Vec<String>,
        /// The structs, by their paths, of which something was found to be always true that the
        /// proof rests on. What that is says [`FileReport::found`].
        given: Vec<String>,
        /// The features that the processor has to have, such as `avx2`, where it runs what is
        /// undefined on one that has not, and neither the build, nor the function's own
        /// `#[target_feature]`, nor a test when it runs says that it has.
        processor: Vec<String>,
        /// Where the loops are of which it is not shown that they end. The contract is true of
        /// what the function returns, and it need not return.
        may_not_end: Vec<Site>,
    },
    /// A definite failure, with the obligation that failed.
    Failed {
        /// Which obligation failed, e.g. `panic: attempt to compute ...`.
        kind: String,
        /// The counterexample, as variable assignments.
        detail: String,
        /// The clause of the contract that failed, for a failure that is about one.
        clause: Option<String>,
        /// Where it happens, and then the calls that led there, innermost first. Empty
        /// for a promise of the function as a whole.
        at: Vec<Site>,
    },
    /// Not decided: a budget, an unmodelled construct, or an open obligation. This is
    /// *not* a pass.
    Incomplete {
        /// Why there is no verdict.
        reasons: Vec<Reason>,
    },
    /// Not checked at all.
    Skipped {
        /// Why not.
        reason: String,
    },
}

/// How much of the code that a proof hangs on is named in a line. The JSON has all of it.
const MAX_NAMED: usize = 4;

/// Some names in a sentence, the first few of them.
fn listed(names: &[String]) -> String {
    let some = &names[..names.len().min(MAX_NAMED)];
    match (some, names.len() - some.len()) {
        ([], _) => String::new(),
        ([one], _) => one.clone(),
        ([some @ .., last], 0) => format!("{} and {last}", some.join(", ")),
        (some, more) => format!("{} and {more} more", some.join(", ")),
    }
}

/// What the steps say that were counted: such code can do anything.
fn each_is_one(f: &mut fmt::Formatter<'_>, names: &[String]) -> fmt::Result {
    match names {
        [] => Ok(()),
        names => write!(f, ", where each call of {} is one step", listed(names)),
    }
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
            FnOutcome::Verified {
                obligations,
                panics_ruled_out,
                as_long_as,
                one_step_each,
                processor,
                may_not_end,
                ..
            } => {
                write!(
                    f,
                    "verified ({obligations} obligation(s), {panics_ruled_out} panic(s) ruled out)"
                )?;
                for (i, name) in processor.iter().enumerate() {
                    let before = if i == 0 { ", on a processor with" } else { " and" };
                    write!(f, "{before} `{name}`")?;
                }
                let loops: Vec<String> = may_not_end.iter().map(Site::to_string).collect();
                match loops.as_slice() {
                    [] => {}
                    [one] => write!(f, ", if the loop at {one} ends")?,
                    all => write!(f, ", if the loops at {} end", listed(all))?,
                }
                let does = if as_long_as.len() == 1 { "does" } else { "do" };
                if !as_long_as.is_empty() {
                    write!(f, ", as long as {} {does} not panic", listed(as_long_as))?;
                }
                each_is_one(f, one_step_each)
            }
            FnOutcome::Failed { kind, detail, clause, .. } => {
                write!(f, "FAILED: {kind}")?;
                if let Some(clause) = clause {
                    write!(f, " `{clause}`")?;
                }
                write!(f, " — {detail}")
            }
            FnOutcome::Incomplete { reasons, .. } => {
                write!(f, "incomplete ({} reason(s))", reasons.len())?;
                reasons.iter().take(3).try_for_each(|r| {
                    write!(f, "\n      - {}", r.why)?;
                    r.at.iter().enumerate().try_for_each(|(i, at)| {
                        write!(f, "\n        {} {at}", if i == 0 { "at" } else { "called from" })
                    })
                })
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
    /// Where each of them is.
    pub places: BTreeMap<String, Site>,
    /// The most steps that some of them take, as a clause says it, where a bound was looked
    /// for and is proved.
    pub bounds: BTreeMap<String, Bound>,
    /// Contracts that were checked on nothing. A non-empty list means the run covered
    /// less than the source asked for.
    pub missing: Vec<Unchecked>,
    /// Functions with a contract that a `#[cfg]` leaves out of the build that was
    /// checked. Another build has them, and this report says nothing about it.
    pub left_out: Vec<Unchecked>,
    /// Names that were asked for and that no function here has.
    pub unknown: Vec<String>,
    /// Functions that can break the `invariant:` of a struct, where only some functions were
    /// asked for and these are not among them. What is verified holds if they keep it.
    pub not_run: Vec<String>,
    /// The crates whose `invariant:`s and trait promises were taken at their word. They are
    /// checked where those crates are.
    pub relies_on: Vec<String>,
    /// The crates of the workspace that this one is built with and whose code was not looked at,
    /// each with the reason.
    pub apart: Vec<String>,
    /// What was found to be true of every value of some structs, where a proof rests on it.
    pub found: Vec<Found>,
}

/// A bound that was found on the steps of a function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bound {
    /// The most steps that it takes, as a clause says it.
    pub most: String,
    /// The code that is not here of which each call was counted as one step, whatever it does.
    pub one_step_each: Vec<String>,
}

impl fmt::Display for Bound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.most)?;
        each_is_one(f, &self.one_step_each)
    }
}

/// What was found to be true of every value of a struct that nobody wrote an `invariant:` for.
///
/// Every function that can make or change such a value was found to keep it, whether it was
/// asked for or not.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Found {
    /// The path of the struct.
    pub of: String,
    /// The clauses, as an `invariant:` would have them.
    pub says: Vec<String>,
    /// The `unsafe` functions that others can call and that do not keep it for whatever they are
    /// given: whoever calls one has to see to it.
    pub as_long_as: Vec<String>,
    /// These, and the functions that only the crate itself calls in the middle of others, by the
    /// paths in the source.
    pub(crate) but_for: Vec<String>,
}

/// A contract no body was checked against.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unchecked {
    /// The path of the function, or what stands there instead of one.
    pub name: String,
    /// Why it was not checked. Empty when the name says it all.
    pub why: String,
    /// Where it is.
    pub at: Site,
}

impl fmt::Display for Site {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(file) = &self.file {
            let here = std::env::current_dir().ok();
            let short = here.and_then(|d| Some(file.strip_prefix(d).ok()?.to_path_buf()));
            write!(f, "{}:", short.as_deref().unwrap_or(file).display())?;
        }
        write!(f, "{}:{}", self.line, self.col)
    }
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
        let at = |f: &mut fmt::Formatter<'_>, word: &str, site: &Site| {
            let file = site.file.clone().unwrap_or_else(|| self.source.clone());
            match site.line {
                0 => Ok(()),
                _ => writeln!(f, "      {word} {}", Site { file: Some(file), ..*site }),
            }
        };
        for (name, outcome) in &self.outcomes {
            write!(f, "  {name:<28} {outcome}")?;
            if let Some(bound) = self.bounds.get(name) {
                write!(f, ", steps() <= {bound}")?;
            }
            writeln!(f)?;
            let own = self.places.get(name);
            match outcome {
                FnOutcome::Failed { at: sites, .. } if !sites.is_empty() => {
                    at(f, "at", &sites[0])?;
                    sites[1..].iter().try_for_each(|s| at(f, "called from", s))?;
                }
                FnOutcome::Verified { .. } => {}
                FnOutcome::Incomplete { reasons } if reasons.iter().any(|r| !r.at.is_empty()) => {}
                _ => own.into_iter().try_for_each(|s| at(f, "at", s))?,
            }
        }
        for m in &self.missing {
            let why = if m.why.is_empty() { "" } else { ": " };
            writeln!(f, "  {:<28} NOT CHECKED{why}{}", m.name, m.why)?;
            at(f, "at", &m.at)?;
        }
        for m in &self.left_out {
            writeln!(f, "  {:<28} not in this build", m.name)?;
        }
        for s in &self.found {
            let what = s.says.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ");
            write!(f, "  every `{}` has {what}: all that can change one keeps it", s.of)?;
            match s.as_long_as.as_slice() {
                [] => writeln!(f)?,
                all => {
                    let all: Vec<String> = all.iter().map(|n| format!("`{n}`")).collect();
                    let all = all.join(" and ");
                    writeln!(f, ", as long as whoever calls {all}, `unsafe` as it is, sees to it")?;
                }
            }
        }
        self.unknown.iter().try_for_each(|n| writeln!(f, "  {n:<28} no such function"))?;
        self.apart.iter().try_for_each(|why| writeln!(f, "  not read with this crate: {why}"))?;
        if !self.relies_on.is_empty() && !self.outcomes.is_empty() {
            let all: Vec<String> = self.relies_on.iter().map(|n| format!("`{n}`")).collect();
            writeln!(f, "  what {} says of its own is checked there, not here", all.join(", "))?;
        }
        if !self.not_run.is_empty() && !self.outcomes.is_empty() {
            let some: Vec<String> = self.not_run.iter().take(3).map(|n| format!("`{n}`")).collect();
            let more = match self.not_run.len() - some.len() {
                0 => String::new(),
                n => format!(" and {n} more"),
            };
            let some = some.join(", ");
            writeln!(
                f,
                "  what holds here relies on an `invariant:` that others can break, and they were \
                 not checked in this run: {some}{more}"
            )?;
        }
        Ok(())
    }
}
