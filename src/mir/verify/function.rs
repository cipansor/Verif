//! One function against its contract.

use crate::mir::parse::{MirFn, MirProgram};
use crate::mir::spec::Specs;
use crate::mir::verify::report::FnOutcome;
use crate::mir::{exec, parse};
use crate::smt;
use crate::smt::Verdict;
use std::collections::BTreeMap;

/// Verify one function from a parsed program plus its source contracts.
pub fn verify_function(prog: &MirProgram, f: &MirFn, specs: &Specs) -> FnOutcome {
    // No wall-clock budget: a verdict must not depend on how fast the machine is.
    // The whole-crate tools pass one through `MirOptions::time_budget`.
    verify_function_budgeted(prog, f, specs, None)
}

/// [`verify_function`] with an explicit exploration budget (`None` = none).
///
/// The budget only ever turns a would-be verdict into `Incomplete`; it cannot
/// produce one. See [`DEFAULT_TIME_BUDGET`](crate::mir::exec::DEFAULT_TIME_BUDGET).
pub fn verify_function_budgeted(
    prog: &MirProgram,
    f: &MirFn,
    specs: &Specs,
    time_budget: Option<std::time::Duration>,
) -> FnOutcome {
    verify_function_in_build(prog, f, specs, time_budget, true)
}

/// [`verify_function_budgeted`], for a build with its overflow checks on or off.
pub(super) fn verify_function_in_build(
    prog: &MirProgram,
    f: &MirFn,
    specs: &Specs,
    time_budget: Option<std::time::Duration>,
    overflow_checks: bool,
) -> FnOutcome {
    // One clock for the function, started before the contract is read: reading it asks
    // the engine questions too.
    let clock = time_budget.map(exec::TimeBudget::new);
    let skip = |reason: String| FnOutcome::Skipped { reason };
    // The engine's words hold 64 bits. Refused here, before anything asks for one.
    if let Some(ty) = f.first_unrepresentable_type() {
        return skip(format!(
            "`{ty:?}` is wider than the engine's 64-bit words, so the function is not modelled"
        ));
    }
    let (contract, rename) = match specs.contract_for_fn(f) {
        Ok(x) => x,
        Err(reason) => return skip(reason),
    };
    if let Some((line, text)) = contract.and_then(|c| c.unknown.first()) {
        // Dropping it would check the function without a claim its author wrote.
        return skip(format!(
            "line {line}: `{text}` is not a clause this frontend takes; refusing rather than \
             verifying the function without it"
        ));
    }
    if let Some(reason) = specs.contract_conflict(&f.name) {
        return skip(reason);
    }
    let callees = exec::CalleeEnv::new(prog, specs);
    let options = exec::RunOptions { clock, overflow_checks };
    let run = match exec::verify_fn(&callees, f, contract, rename.as_ref(), options) {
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
