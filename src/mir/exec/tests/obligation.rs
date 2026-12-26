//! Which verdict discharges which obligation, and how a report adds them up.
//!
//! An `Unsat` answer rules a panic out ("it cannot happen") and refutes a postcondition
//! ("it holds for no input"). Reading both with one polarity is wrong in both
//! directions, so the whole table is written out here rather than sampled.

use crate::mir::exec::budget::TimeBudget;
use crate::mir::exec::obligation::{MirReport, Obligation, ObligationKind, Unexplored};
use crate::smt::{self, Verdict};

/// A real counterexample. Only the engine can build one, so this asks for a query that
/// has models and is not valid.
fn counterexample() -> Verdict {
    smt::with_fresh(|| {
        let x = smt::var(8);
        smt::find_model(smt::ult_const(x, 3))
    })
}

/// A budget refusal must never *replace* a failure the run already found.
///
/// `verify_mir_text` asks `first_failure` before it looks at `unknown_paths`,
/// which is what makes a timeout lose a proof rather than a refutation. The
/// ordering is the whole property, so it is pinned here instead of only being
/// asserted end to end (a timing-dependent test could not reach it reliably).
#[test]
fn a_definite_failure_outranks_a_budget_refusal() {
    let mut report = MirReport { function: "f".into(), ..Default::default() };
    // An `Unsat` postcondition is a failure with no witness, so this needs no
    // arena and no solver: the polarity alone is enough for `first_failure`.
    report.obligations.push(ob(ObligationKind::Postcondition, Verdict::Unsat));
    let why = TimeBudget::new(std::time::Duration::ZERO).reason(3);
    report.unknown_paths.push(Unexplored { why, at: Vec::new() });
    let failure = report.first_failure().expect("the failure must survive the timeout");
    assert_eq!(failure.kind, ObligationKind::Postcondition);
}

fn panic_kind() -> ObligationKind {
    ObligationKind::Panic { message: "attempt to compute overflow".into() }
}

fn ob(kind: ObligationKind, verdict: Verdict) -> Obligation {
    Obligation {
        kind,
        verdict,
        input: None,
        clause: None,
        valueless: false,
        open: Vec::new(),
        at: Vec::new(),
    }
}

/// The truth table for `is_discharged`, written out rather than derived from
/// the implementation, so the test states the intended semantics instead of
/// echoing the code.
///
/// The interesting rows are the ones that differ by kind at a fixed verdict:
/// `Unsat` discharges a panic and refutes a postcondition; `Counterexample`
/// refutes a postcondition and discharges a vacuity check.
#[test]
fn discharge_polarity_is_per_kind_not_per_verdict() {
    let cex = counterexample();
    assert!(
        matches!(cex, Verdict::Counterexample(_)),
        "the fixture needs a real counterexample, got {cex}"
    );

    // (kind, verdict, discharged)
    let table = [
        // A postcondition is discharged only by `Valid`: it must hold for all
        // inputs. `Unsat` is the strongest failure, not a pass.
        (ObligationKind::Postcondition, Verdict::Valid, true),
        (ObligationKind::Postcondition, Verdict::Unsat, false),
        (ObligationKind::Postcondition, cex, false),
        (ObligationKind::Postcondition, Verdict::Unknown, false),
        // A panic is discharged only by `Unsat`: the query is "can it happen",
        // so `Unsat` is the good answer and `Valid` is the worst case.
        (panic_kind(), Verdict::Valid, false),
        (panic_kind(), Verdict::Unsat, true),
        (panic_kind(), cex, false),
        (panic_kind(), Verdict::Unknown, false),
        // An `unreachable` is the same query shape as a panic.
        (ObligationKind::Unreachable, Verdict::Valid, false),
        (ObligationKind::Unreachable, Verdict::Unsat, true),
        (ObligationKind::Unreachable, cex, false),
        (ObligationKind::Unreachable, Verdict::Unknown, false),
        // The unwinding assertion is a reachability query too: it asks "is the
        // cutoff reachable", so `Unsat` discharges it. The engine records it
        // with `Valid` on a path that *did* reach the cutoff, which is the
        // failure case -- the row a too-small `unwind:` lands on.
        (ObligationKind::UnwindBound { bound: 3 }, Verdict::Valid, false),
        (ObligationKind::UnwindBound { bound: 3 }, Verdict::Unsat, true),
        (ObligationKind::UnwindBound { bound: 3 }, cex, false),
        (ObligationKind::UnwindBound { bound: 3 }, Verdict::Unknown, false),
        // A vacuity check is discharged when it is *refuted*: some input
        // satisfies the precondition. `Unsat` here is the finding.
        (ObligationKind::VacuousPrecondition, Verdict::Valid, true),
        (ObligationKind::VacuousPrecondition, Verdict::Unsat, false),
        (ObligationKind::VacuousPrecondition, cex, true),
        (ObligationKind::VacuousPrecondition, Verdict::Unknown, false),
        // So is whether a callee can return.
        (ObligationKind::CalleeDiverges, cex, true),
        (ObligationKind::CalleeDiverges, Verdict::Unsat, false),
        (ObligationKind::CalleeDiverges, Verdict::Unknown, false),
    ];

    for (kind, verdict, expected) in table {
        let o = ob(kind.clone(), verdict);
        assert_eq!(
            o.is_discharged(),
            expected,
            "{} with verdict `{verdict}`: expected discharged={expected}",
            kind
        );
    }
}

/// The asymmetry the truth table rests on, stated on its own so a regression
/// names the exact confusion rather than one row of a table.
#[test]
fn the_same_verdict_is_opposite_for_a_panic_and_a_postcondition() {
    let panic = ob(panic_kind(), Verdict::Unsat);
    let post = ob(ObligationKind::Postcondition, Verdict::Unsat);

    assert!(
        panic.is_discharged(),
        "an `Unsat` panic query means the panic cannot happen: a discharge"
    );
    assert!(
        !post.is_discharged(),
        "an `Unsat` postcondition holds for no input: the strongest failure"
    );
}

/// `Unknown` is never a discharge, for any kind. This is the one rule that is
/// shared, and it is the reason the engine may decline to answer safely.
#[test]
fn an_undecided_obligation_is_never_discharged() {
    for kind in [
        ObligationKind::Postcondition,
        panic_kind(),
        ObligationKind::Unreachable,
        ObligationKind::VacuousPrecondition,
    ] {
        let o = ob(kind.clone(), Verdict::Unknown);
        assert!(!o.is_discharged(), "{kind} must not be discharged on `Unknown`");
    }
}

/// The two failures that leave no witness are opposite findings, and both
/// render with no counterexample. The detail string has to tell them apart:
/// a shared "holds for every input" describes an impossible postcondition as
/// a universal truth, which is the reverse of what happened.
#[test]
fn the_two_witnessless_failures_are_told_apart() {
    let post = ob(ObligationKind::Postcondition, Verdict::Unsat);
    let panic = ob(panic_kind(), Verdict::Valid);

    let post_detail = post.failure_detail();
    let panic_detail = panic.failure_detail();

    assert!(
        post_detail.contains("no input"),
        "an `Unsat` postcondition holds for NO input; detail was: {post_detail}"
    );
    assert!(
        panic_detail.contains("every input"),
        "a `Valid` panic fires on EVERY input; detail was: {panic_detail}"
    );
    assert_ne!(post_detail, panic_detail, "opposite findings must not share a diagnosis");
    assert!(
        !post_detail.contains("every input") || post_detail.contains("no input"),
        "the postcondition detail must not read as a universal truth: {post_detail}"
    );
}

/// A cutoff is not a proof, however many obligations passed.
#[test]
fn a_report_with_an_unknown_path_is_never_proved() {
    let report = MirReport {
        went_round: false,
        stored: Vec::new(),
        function: "f".into(),
        obligations: vec![ob(ObligationKind::Postcondition, Verdict::Valid)],
        unknown_paths: vec![Unexplored { why: "loop budget exhausted".into(), at: Vec::new() }],
        returned_paths: 1,
        brought: Default::default(),
        processor: Default::default(),
        broken: Default::default(),
        relied: Default::default(),
        misgiven: Default::default(),
        asks_about: None,
    };
    assert!(!report.is_proved(), "an unexplored path means the verification is incomplete");
}

/// A decided failure outranks an undecided obligation, and the undecided one
/// is counted separately rather than folded into the failure.
#[test]
fn a_decided_failure_outranks_an_undecided_obligation() {
    let cex = counterexample();
    let report = MirReport {
        went_round: false,
        stored: Vec::new(),
        function: "f".into(),
        obligations: vec![
            ob(ObligationKind::Postcondition, Verdict::Unknown),
            ob(panic_kind(), cex),
        ],
        unknown_paths: vec![],
        returned_paths: 1,
        brought: Default::default(),
        processor: Default::default(),
        broken: Default::default(),
        relied: Default::default(),
        misgiven: Default::default(),
        asks_about: None,
    };

    let failure = report
        .first_failure()
        .expect("a decided failure must be reported even when an earlier obligation is undecided");
    assert!(
        matches!(failure.kind, ObligationKind::Panic { .. }),
        "the panic is the decided failure, not the undecided postcondition"
    );

    assert!(!report.is_proved(), "a failure means the function is not proved");
}

/// `panics_ruled_out` counts discharged panic obligations only: not other
/// kinds, and not panics that were refuted.
#[test]
fn panics_ruled_out_counts_only_discharged_panics() {
    let cex = counterexample();
    let report = MirReport {
        went_round: false,
        stored: Vec::new(),
        function: "f".into(),
        obligations: vec![
            ob(panic_kind(), Verdict::Unsat),
            ob(panic_kind(), cex),
            ob(ObligationKind::Postcondition, Verdict::Valid),
        ],
        unknown_paths: vec![],
        returned_paths: 1,
        brought: Default::default(),
        processor: Default::default(),
        broken: Default::default(),
        relied: Default::default(),
        misgiven: Default::default(),
        asks_about: None,
    };
    assert_eq!(report.panics_ruled_out(), 1);
}

/// A vacuous precondition is a finding, and it must not read as a clean
/// report: the obligation is not discharged, so the function is not proved.
#[test]
fn a_vacuous_precondition_is_a_finding_not_a_pass() {
    let report = MirReport {
        went_round: false,
        stored: Vec::new(),
        function: "f".into(),
        obligations: vec![ob(ObligationKind::VacuousPrecondition, Verdict::Unsat)],
        unknown_paths: vec![],
        returned_paths: 1,
        brought: Default::default(),
        processor: Default::default(),
        broken: Default::default(),
        relied: Default::default(),
        misgiven: Default::default(),
        asks_about: None,
    };
    assert!(!report.is_proved(), "an unsatisfiable precondition proves nothing");
    let failure = report.first_failure().expect("the vacuity is a decided failure");
    assert_eq!(failure.kind, ObligationKind::VacuousPrecondition);
    assert!(
        failure.failure_detail().contains("vacuous"),
        "the detail must name the vacuity, got: {}",
        failure.failure_detail()
    );
}
