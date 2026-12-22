//! One function against its contract.

use crate::mir::link::Linked;
use crate::mir::parse::{MirFn, MirProgram};
use crate::mir::spec::Specs;
use crate::mir::verify::report::FnOutcome;
use crate::mir::{exec, parse};
use crate::smt;
use crate::smt::Verdict;
use std::collections::BTreeMap;

/// Verify one function from a parsed program plus its source contracts.
///
/// There is no clock on it: a verdict must not depend on how fast the machine is. The
/// tools that go over a whole crate use [`verify_function_budgeted`].
pub fn verify_function(prog: &MirProgram, f: &MirFn, specs: &Specs) -> FnOutcome {
    verify_function_budgeted(prog, f, specs, None)
}

/// [`verify_function`] with a limit on the time it may take.
///
/// The limit only ever turns a would-be verdict into `Incomplete`; it cannot produce
/// one. See [`DEFAULT_TIME_BUDGET`](crate::mir::exec::DEFAULT_TIME_BUDGET).
pub fn verify_function_budgeted(
    prog: &MirProgram,
    f: &MirFn,
    specs: &Specs,
    time_budget: Option<std::time::Duration>,
) -> FnOutcome {
    let env = Linked::new(prog, specs);
    match env.number(f) {
        Some(body) => check(&env, body, time_budget, true),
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
    let run = match exec::verify_fn(env, f, claim.as_ref(), options) {
        Ok(run) => run,
        Err(reason) => return skip(reason),
    };
    let report = run.report;
    // A definite failure outranks what was left undecided: a counterexample is a
    // result.
    if let Some(ob) = report.first_failure() {
        return FnOutcome::Failed {
            kind: ob.kind.to_string(),
            detail: ob.failure_detail(&run.witness),
        };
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

/// Map from name to parsed function, for callers that want to inspect the IR.
pub fn functions(mir: &str) -> BTreeMap<String, MirFn> {
    parse::parse_program(mir).fns.into_iter().map(|f| (f.name.clone(), f)).collect()
}

/// The `Verdict` for a predicate, as a convenience for callers that want to ask
/// a one-off question of the engine under the same arena discipline.
pub fn decide(p: crate::smt::Pred) -> Verdict {
    smt::with_fresh(|| smt::prove(p))
}
