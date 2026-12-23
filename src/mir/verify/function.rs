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
        Some(body) => check(&env, body, None, true),
        None => FnOutcome::Skipped { reason: format!("`{}` is not in this dump", f.name) },
    }
}

/// Verify one body of a dump, for a build with its overflow checks on or off.
pub(super) fn check(
    env: &Linked<'_>,
    body: usize,
    time_budget: Option<std::time::Duration>,
    overflow_checks: bool,
) -> FnOutcome {
    // One clock for the function, started before the contract is read: reading it asks
    // the engine questions too.
    let clock = time_budget.map(exec::TimeBudget::new);
    let skip = |reason: String| FnOutcome::Skipped { reason };
    let sites = |at: &[At]| -> Vec<Site> {
        at.iter().filter_map(|at| Some(env.specs.locate(env.place(*at)?))).collect()
    };
    let f = &env.prog.fns[body];
    if let Some(reason) = env.specs.unreadable() {
        return skip(reason);
    }
    // The engine's words hold 64 bits. Refused here, before anything asks for one.
    if let Some(ty) = f.first_unrepresentable_type() {
        return skip(format!(
            "`{}` is wider than the engine's 64-bit words, so the function is not modelled",
            ty.label()
        ));
    }
    let claim = match env.claim(body) {
        Ok(claim) => claim,
        Err(reason) => return skip(reason),
    };
    if let Some((line, text)) = claim.as_ref().and_then(|c| c.contract.unknown.first()) {
        // Dropping it would check the function without a claim its author wrote.
        return skip(format!("line {line}: {text}"));
    }
    let options = exec::RunOptions { clock, overflow_checks };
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
            at: sites(&ob.at),
        };
    }
    let mut reasons: Vec<Reason> = Vec::new();
    let undecided = report.obligations.iter().filter(|o| o.verdict == Verdict::Unknown);
    let undecided = undecided.map(|o| {
        let clause = o.clause.as_ref().map_or(String::new(), |c| format!(" `{c}`"));
        (format!("the engine could not decide this: {}{clause}", o.kind), &o.at)
    });
    let unexplored = report.unknown_paths.iter().map(|u| (u.why.clone(), &u.at));
    for (why, at) in unexplored.chain(undecided) {
        let reason = Reason { why: readable(&why), at: sites(at) };
        // Paths that part and stop at one place have one reason.
        if !reasons.contains(&reason) {
            reasons.push(reason);
        }
    }
    if !reasons.is_empty() {
        return FnOutcome::Incomplete { reasons };
    }
    FnOutcome::Verified {
        obligations: report.obligations.len(),
        panics_ruled_out: report.panics_ruled_out(),
    }
}
