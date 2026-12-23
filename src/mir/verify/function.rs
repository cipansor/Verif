//! One function against its contract.

use crate::mir::exec;
use crate::mir::link::Linked;
use crate::mir::verify::report::FnOutcome;
#[cfg(test)]
use crate::mir::{parse, spec::Specs};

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
        return FnOutcome::Failed { kind: ob.kind.to_string(), detail: ob.failure_detail() };
    }
    let mut reasons = report.unknown_paths.clone();
    if report.undecided() > 0 {
        reasons.push(format!("{} obligation(s) the engine could not decide", report.undecided()));
    }
    if !reasons.is_empty() {
        return FnOutcome::Incomplete { report: Box::new(report), reasons };
    }
    FnOutcome::Verified {
        obligations: report.obligations.len(),
        panics_ruled_out: report.panics_ruled_out(),
    }
}
