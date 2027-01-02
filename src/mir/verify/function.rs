//! One function against its contract.

use crate::mir::exec::{self, Subject};
use crate::mir::link::Linked;
use crate::mir::link::nested::shown;
use crate::mir::parse::At;
use crate::mir::verify::report::{FnOutcome, Reason, Site};
#[cfg(test)]
use crate::mir::{parse, spec::Specs};
use crate::smt::Verdict;
use std::collections::BTreeSet;

/// Verify one function of a parsed dump.
#[cfg(test)]
pub(crate) fn verify_function(
    prog: &parse::MirProgram,
    f: &parse::MirFn,
    specs: &Specs,
) -> FnOutcome {
    let env = Linked::new(prog, specs);
    match env.number(f) {
        Some(body) => check(&env, Check { body, time_budget: None, overflow_checks: true }),
        None => FnOutcome::Skipped { reason: format!("`{}` is not in this dump", f.name) },
    }
}

/// One body of a dump, and how to look at it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Check {
    pub(super) body: usize,
    pub(super) time_budget: Option<std::time::Duration>,
    /// False for a build with its overflow checks off.
    pub(super) overflow_checks: bool,
}

impl Check {
    /// The same for a run that starts now.
    pub(super) fn options(self) -> exec::RunOptions {
        let clock = self.time_budget.map(exec::TimeBudget::new);
        exec::RunOptions { clock, overflow_checks: self.overflow_checks }
    }
}

/// Verify one body of a dump.
pub(super) fn check(env: &Linked<'_>, of: Check) -> FnOutcome {
    // One clock for the function, started before the contract is read: reading it asks
    // the engine questions too.
    let options = of.options();
    let skip = |reason: String| FnOutcome::Skipped { reason };
    if let Some(reason) = env.unreadable() {
        return skip(reason);
    }
    let claim = match env.claim(of.body) {
        Ok(claim) => claim,
        Err(reason) => return skip(reason),
    };
    if let Some((line, text)) = claim.as_ref().and_then(|c| c.contract.unknown.first()) {
        // Dropping it would check the function without a claim its author wrote.
        return skip(format!("line {line}: {text}"));
    }
    let run = |subject: &Subject<'_>, options| match exec::verify_fn(
        env,
        subject,
        claim.as_ref(),
        options,
    ) {
        Ok(report) => outcome(env, &report),
        Err(reason) => skip(reason),
    };
    let subject = Subject::of(env, of.body);
    // It is run in many calls of its own otherwise.
    let by_induction = exec::is_open(env, of.body, claim.as_ref())
        .then(|| exec::find_measure(env, &subject, of.body, claim.as_ref(), options))
        .flatten();
    let whole = match by_induction {
        Some(found) => outcome(env, &found.report),
        None => run(&subject, of.options()),
    };
    let hangs = matches!(&whole, FnOutcome::Verified { as_long_as, .. } if !as_long_as.is_empty());
    if matches!(whole, FnOutcome::Verified { .. } | FnOutcome::Failed { .. }) && !hangs {
        return whole;
    }
    // What was not decided for whatever its types are can be for each that there is, and what
    // their methods do is known then.
    let choices = match env.choices(&exec::Layouts::of(env), of.body) {
        Ok(choices) => choices,
        Err(_) if hangs => return whole,
        Err(why) => return also(whole, why),
    };
    let options = of.options();
    let (mut proved, mut names, mut left) = ((0, 0), BTreeSet::new(), None);
    let (mut has, mut rests, mut ones) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let mut loops = Vec::new();
    for c in &choices {
        match run(&Subject::with(env, of.body, c), options) {
            FnOutcome::Verified {
                obligations,
                panics_ruled_out,
                as_long_as,
                one_step_each,
                given,
                processor,
                may_not_end,
            } => {
                let is_new = |at: &Site| !loops.contains(at);
                let new: Vec<Site> = may_not_end.into_iter().filter(is_new).collect();
                loops.extend(new);
                ones.extend(one_step_each);
                rests.extend(given);
                names.extend(as_long_as);
                has.extend(processor);
                proved = (proved.0 + obligations, proved.1 + panics_ruled_out);
            }
            FnOutcome::Failed { kind, detail, clause, at } if c.sure => {
                let detail = format!("with {}: {detail}", c.label);
                return FnOutcome::Failed { kind, detail, clause, at };
            }
            FnOutcome::Failed { kind, detail, .. } => {
                let why = format!(
                    "with {}, which may not be types that it asks for, there is this: {kind}, \
                     {detail}",
                    c.label
                );
                left.get_or_insert(FnOutcome::Incomplete {
                    reasons: vec![Reason { why, at: Vec::new() }],
                });
            }
            FnOutcome::Incomplete { mut reasons } => {
                for r in &mut reasons {
                    r.why = format!("with {}: {}", c.label, r.why);
                }
                left.get_or_insert(FnOutcome::Incomplete { reasons });
            }
            FnOutcome::Skipped { reason } => {
                left.get_or_insert(skip(format!("with {}: {reason}", c.label)));
            }
        }
    }
    match (choices.is_empty(), left) {
        (true, _) => whole,
        (_, Some(_)) if hangs => whole,
        (_, Some(left)) => left,
        (_, None) => FnOutcome::Verified {
            obligations: proved.0,
            panics_ruled_out: proved.1,
            as_long_as: names.into_iter().collect(),
            one_step_each: ones.into_iter().collect(),
            given: rests.into_iter().collect(),
            processor: has.into_iter().collect(),
            may_not_end: loops,
        },
    }
}

/// An outcome with one more reason, where it has some.
fn also(outcome: FnOutcome, why: String) -> FnOutcome {
    match outcome {
        FnOutcome::Incomplete { mut reasons } => {
            reasons.push(Reason { why, at: Vec::new() });
            FnOutcome::Incomplete { reasons }
        }
        outcome => outcome,
    }
}

/// What a report comes to.
fn outcome(env: &Linked<'_>, report: &exec::MirReport) -> FnOutcome {
    // A definite failure outranks what was left undecided: a counterexample is a
    // result.
    if let Some(ob) = report.first_failure() {
        return FnOutcome::Failed {
            kind: shown(&ob.kind.to_string(), &env.specs.krate),
            detail: ob.failure_detail(),
            clause: ob.clause.clone(),
            at: sites(env, &ob.at),
        };
    }
    let reasons = reasons(env, report);
    if !reasons.is_empty() {
        return FnOutcome::Incomplete { reasons };
    }
    FnOutcome::Verified {
        obligations: report.obligations.len(),
        panics_ruled_out: report.panics_ruled_out(),
        as_long_as: all_shown(env, &report.brought.union(&report.may_panic).cloned().collect()),
        one_step_each: all_shown(env, &report.one_step_each),
        given: report.relied.iter().filter(|s| env.specs.krate.is_found(s)).cloned().collect(),
        processor: report.processor.iter().cloned().collect(),
        may_not_end: report.may_not_end.iter().map(|at| env.specs.locate(*at)).collect(),
    }
}

/// Some names as a report has them.
pub(super) fn all_shown(env: &Linked<'_>, names: &BTreeSet<String>) -> Vec<String> {
    names.iter().map(|name| shown(name, &env.specs.krate)).collect()
}

fn sites(env: &Linked<'_>, at: &[At]) -> Vec<Site> {
    at.iter().filter_map(|at| Some(env.specs.locate(env.place(*at)?))).collect()
}

/// What was left undecided, and why.
pub(super) fn reasons(env: &Linked<'_>, report: &exec::MirReport) -> Vec<Reason> {
    let mut reasons: Vec<Reason> = Vec::new();
    let undecided = report.obligations.iter().filter(|o| o.verdict == Verdict::Unknown);
    let undecided = undecided.flat_map(|o| {
        let clause = o.clause.as_ref().map_or(String::new(), |c| format!(" `{c}`"));
        let this = format!("the engine could not decide this: {}{clause}", o.kind);
        o.open.iter().cloned().chain([this]).map(|why| (why, &o.at))
    });
    let unexplored = report.unknown_paths.iter().map(|u| (u.why.clone(), &u.at));
    for (why, at) in unexplored.chain(undecided) {
        let reason = Reason { why: shown(&why, &env.specs.krate), at: sites(env, at) };
        // Paths that part and stop at one place have one reason.
        if !reasons.contains(&reason) {
            reasons.push(reason);
        }
    }
    reasons
}
