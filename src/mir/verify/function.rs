//! One function against its contract.

use crate::mir::exec;
use crate::mir::link::Linked;
use crate::mir::parse::At;
use crate::mir::parse::path::readable;
use crate::mir::verify::report::{FnOutcome, Reason, Site};
#[cfg(test)]
use crate::mir::{parse, spec::Specs};
use crate::smt::Verdict;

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
    let f = &env.prog.fns[of.body];
    if let Some(reason) = env.specs.unreadable() {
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
    let report = match exec::verify_fn(env, f, claim.as_ref(), options) {
        Ok(report) => report,
        Err(reason) => return skip(reason),
    };
    // A definite failure outranks what was left undecided: a counterexample is a
    // result.
    if let Some(ob) = report.first_failure() {
        return FnOutcome::Failed {
            kind: readable(&ob.kind.to_string()),
            detail: ob.failure_detail(),
            clause: ob.clause.clone(),
            at: sites(env, &ob.at),
        };
    }
    let reasons = reasons(env, &report);
    if !reasons.is_empty() {
        return FnOutcome::Incomplete { reasons };
    }
    FnOutcome::Verified {
        obligations: report.obligations.len(),
        panics_ruled_out: report.panics_ruled_out(),
    }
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
        let reason = Reason { why: readable(&why), at: sites(env, at) };
        // Paths that part and stop at one place have one reason.
        if !reasons.contains(&reason) {
            reasons.push(reason);
        }
    }
    reasons
}
