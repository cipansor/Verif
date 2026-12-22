//! Unit tests for the executor; the end-to-end suite is `tests/mir/`.
//!
//! The oracle for the per-kind discharge polarity, and for the report
//! aggregation built on it.
//!
//! Every other check on this logic lives in `tests/mir.rs`, which needs
//! `VERIF_RUSTC` pointing at a nightly compiler and *skips itself* without
//! one. A skipped test still reports `ok`, so the suite count is the same
//! whether the polarity is exercised or not: 325 with the nightly, 325
//! without. On a stable-only machine the rule below had no teeth at all.
//!
//! The rule is also the kind of thing a single-polarity reading gets wrong in
//! both directions. An `Unsat` answer *discharges* a panic query ("it cannot
//! happen") and *refutes* a postcondition ("it holds for no input"). Collapsing
//! the match into `verdict.is_proved()` -- which is what a caller reaching for
//! `Verdict::is_proved` would write -- left the whole nightly suite green until
//! `tests/mir.rs` was run with the compiler present, and it is exactly the
//! soundness hole this method exists to close.
//!
//! So the oracle enumerates the whole truth table rather than sampling it, and
//! asserts the cross-kind asymmetry that no single-polarity reading can satisfy.

use crate::mir::exec::arith::{ceil_div, eval_binary, floor_div, overflow_pred};
use crate::mir::exec::budget::TimeBudget;
use crate::mir::exec::callee::{base_type, call_type, generic_arg, path_tail};
use crate::mir::exec::drop_glue::drop_is_noop;
use crate::mir::exec::element::LAST_INDEX;
use crate::mir::exec::env::{Env, Indexed};
use crate::mir::exec::format::lookup_promoted;
use crate::mir::exec::loops::loop_writes;
use crate::mir::exec::models::iter::iterator_const_len;
use crate::mir::exec::obligation::{Divergence, MirReport, Obligation, ObligationKind};
use crate::mir::exec::rvalue::operand;
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{
    BinOp, Block, Callee, Const, MirFn, MirProgram, Operand, Place, Stmt, Term, Ty, USIZE_WIDTH,
};
use crate::smt::Verdict;
use std::collections::BTreeMap;

use crate::smt;

/// A real counterexample. A `Cex` has private fields and only the engine can
/// build one, so this asks for a satisfiable-but-not-valid query rather than
/// fabricating a witness.
fn counterexample() -> Verdict {
    smt::with_fresh(|| {
        let x = smt::var(8);
        // `x < 3` has models (0, 1, 2) and is not valid, so `find_model`
        // refutes it and hands back one of them.
        smt::find_model(smt::ult_const(x, 3))
    })
}

/// `iterator_const_len` reads a *folded* length as its value, not as a pin index.
/// A one-element `Vec` (whose length folds to the literal `1`) must be length 1 --
/// the old code looked a pin up by `smt::index(1) == 1`, so it borrowed arg-1's pin
/// of 0 and modeled the vec as empty (a false proof).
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
    report
        .obligations
        .push(Obligation { kind: ObligationKind::Postcondition, verdict: Verdict::Unsat });
    report.unknown_paths.push(TimeBudget::new(std::time::Duration::ZERO).reason(3));
    let failure = report.first_failure().expect("the failure must survive the timeout");
    assert_eq!(failure.kind, ObligationKind::Postcondition);
}
#[test]
fn iterator_const_len_reads_a_folded_length_not_a_pin() {
    let ix = Indexed {
        len: smt::word(1, USIZE_WIDTH),
        len_mutable: true,
        elem_w: 8,
        elem_signed: false,
        elems: std::collections::BTreeMap::new(),
        fixed_len: None,
        slice_steps: None,
        poisoned: false,
    };
    assert_eq!(
        iterator_const_len(&ix, &[(1, 0)]),
        Some(1u64),
        "a folded length of 1 must not borrow arg-1's pin"
    );
    let sym = Indexed { len: smt::var_named(7, USIZE_WIDTH), ..ix.clone() };
    assert_eq!(iterator_const_len(&sym, &[(7, 3)]), Some(3u64), "a symbolic length reads its pin");
    assert_eq!(
        iterator_const_len(&sym, &[(1, 0)]),
        None,
        "a symbolic length ignores an unrelated pin"
    );
}

/// The signedness a `Val` is *built* with comes from the operand's own type.
///
/// This is the invariant the whole refactor exists for. The sign used to be a
/// `bool` threaded alongside the value, and the two false proofs both came
/// from a site that dropped it: `const 0_i8` read as unsigned made `0 < a` an
/// unsigned test (so `i8::MIN` read as positive), and a signed source cast
/// without its sign zero-filled `-1i8 as i16` to `255`. Here the sign is a
/// field of `Val::Sym`, and this test pins that the *only* place a `Val` is
/// made from an `Operand` -- `operand` -- reads it from the operand's type:
/// a constant's suffix, a place's declared type, and a projection's element
/// type rather than its container's.
#[test]
fn a_vals_sign_comes_from_the_operands_type() {
    let mut env = Env::new();
    // A constant's suffix is its type: `const 0_i8` is signed, `const 0_u8`
    // is not.
    let sign_of = |env: &mut Env, o: &Operand| match operand(env, o) {
        Val::Sym(_, s) => s,
        other => panic!("expected a bit-vector, got {other:?}"),
    };
    assert_eq!(sign_of(&mut env, &Operand::Const(Const::UInt(0, Some(Ty::I8)))), Sign::Signed);
    assert_eq!(sign_of(&mut env, &Operand::Const(Const::UInt(0, Some(Ty::U8)))), Sign::Unsigned);
    // A suffix-less constant carries no width *and* no sign, so it is
    // `Val::Unknown` outright -- there is nothing to read a signedness from,
    // which is what keeps the false-proof default from coming back.
    assert!(matches!(operand(&mut env, &Operand::Const(Const::UInt(0, None))), Val::Unknown));
    // A place read returns the value that was *stored* for the local, so the
    // sign is the one the seeding site gave it. This is the path an argument
    // or an array element takes, and it is where a missing sign would have
    // been invisible before: `env.locals` held a bare `Var`.
    env.locals.insert(0, Val::Sym(smt::var(8), Sign::Unsigned));
    env.locals.insert(1, Val::Sym(smt::var(8), Sign::Signed));
    assert_eq!(sign_of(&mut env, &Operand::Copy(Place::new(0))), Sign::Unsigned);
    assert_eq!(sign_of(&mut env, &Operand::Copy(Place::new(1))), Sign::Signed);
}

/// A relational test on a value whose sign the dump did not print is
/// *refused*, not read as unsigned.
///
/// This is the regression guard for the `0 < a` false proof. `Lt` on two
/// `Sign::Unknown` operands must be `Val::Unknown`, which the caller reports
/// as an unmodelled path, rather than `smt::ult`, which would call
/// `i8::MIN` the largest value and prove the wrong branch.
#[test]
fn a_comparison_on_an_unprinted_sign_is_refused() {
    let unknown = Val::Sym(smt::var(8), Sign::Unknown);
    let v = eval_binary(BinOp::Lt, unknown, unknown, Some(8));
    assert!(matches!(v, Val::Unknown), "expected a refusal, got {v:?}");
    // The equality forms do not read the sign, so they still answer.
    assert!(matches!(eval_binary(BinOp::Eq, unknown, unknown, Some(8)), Val::Bool(_)));
    // Division and shifts read it too, and refuse the same way.
    assert!(matches!(eval_binary(BinOp::Div, unknown, unknown, Some(8)), Val::Unknown));
    assert!(matches!(eval_binary(BinOp::Shr, unknown, unknown, Some(8)), Val::Unknown));
    // An *unsigned* pair is answered, so the refusal is specific to the
    // missing sign rather than to the operator.
    let unsigned = Val::Sym(smt::var(8), Sign::Unsigned);
    assert!(matches!(eval_binary(BinOp::Lt, unsigned, unsigned, Some(8)), Val::Bool(_)));
}

fn panic_kind() -> ObligationKind {
    ObligationKind::Panic { message: "attempt to compute overflow".into() }
}

fn ob(kind: ObligationKind, verdict: Verdict) -> Obligation {
    Obligation { kind, verdict }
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

    assert!(post.failure_witness().is_none(), "an `Unsat` postcondition has no witness");
    assert!(panic.failure_witness().is_none(), "an always-firing panic has no witness");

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

/// The classifier sentinels: a non-discharged obligation whose verdict is the
/// discharge case for its kind would be a bug in `is_discharged`, so the
/// detail says so instead of inventing a diagnosis.
#[test]
fn a_non_discharged_obligation_in_its_discharge_case_says_it_is_invalid() {
    // `Valid` is the pass case for a postcondition, so reaching the failure
    // path with it means the classifier disagreed with itself.
    let post = ob(ObligationKind::Postcondition, Verdict::Valid);
    assert!(
        post.failure_detail().contains("invalid"),
        "expected the invalid-classifier sentinel, got: {}",
        post.failure_detail()
    );

    // `Unsat` is the discharge case for a panic query, likewise.
    let panic = ob(panic_kind(), Verdict::Unsat);
    assert!(
        panic.failure_detail().contains("invalid"),
        "expected the invalid-classifier sentinel, got: {}",
        panic.failure_detail()
    );
}

/// A cutoff is not a proof, however many obligations passed.
#[test]
fn a_report_with_an_unknown_path_is_never_proved() {
    let report = MirReport {
        function: "f".into(),
        obligations: vec![ob(ObligationKind::Postcondition, Verdict::Valid)],
        unknown_paths: vec!["loop budget exhausted".into()],
        returned_paths: 1,
    };
    assert!(!report.is_proved(), "an unexplored path means the verification is incomplete");
}

/// A decided failure outranks an undecided obligation, and the undecided one
/// is counted separately rather than folded into the failure.
#[test]
fn a_decided_failure_outranks_an_undecided_obligation() {
    let cex = counterexample();
    let report = MirReport {
        function: "f".into(),
        obligations: vec![
            ob(ObligationKind::Postcondition, Verdict::Unknown),
            ob(panic_kind(), cex),
        ],
        unknown_paths: vec![],
        returned_paths: 1,
    };

    let failure = report
        .first_failure()
        .expect("a decided failure must be reported even when an earlier obligation is undecided");
    assert!(
        matches!(failure.kind, ObligationKind::Panic { .. }),
        "the panic is the decided failure, not the undecided postcondition"
    );
    assert_eq!(report.undecided(), 1, "the `Unknown` obligation is still counted");
    assert!(!report.is_proved(), "a failure means the function is not proved");
}

/// `panics_ruled_out` counts discharged panic obligations only: not other
/// kinds, and not panics that were refuted.
#[test]
fn panics_ruled_out_counts_only_discharged_panics() {
    let cex = counterexample();
    let report = MirReport {
        function: "f".into(),
        obligations: vec![
            ob(panic_kind(), Verdict::Unsat),
            ob(panic_kind(), cex),
            ob(ObligationKind::Postcondition, Verdict::Valid),
        ],
        unknown_paths: vec![],
        returned_paths: 1,
    };
    assert_eq!(report.panics_ruled_out(), 1);
}

/// A vacuous precondition is a finding, and it must not read as a clean
/// report: the obligation is not discharged, so the function is not proved.
#[test]
fn a_vacuous_precondition_is_a_finding_not_a_pass() {
    let report = MirReport {
        function: "f".into(),
        obligations: vec![ob(ObligationKind::VacuousPrecondition, Verdict::Unsat)],
        unknown_paths: vec![],
        returned_paths: 1,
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

/// A branch inside an unwound loop multiplies paths without any single loop
/// exceeding `DEFAULT_UNWIND`, so the loop bound alone does not make the
/// search terminate.
///
/// This is the regression for a real hang: `count_evens` below -- the exact
/// MIR `rustc -O` emits for `while i < n { if i % 2 == 0 { c += 1; } i += 1; }`
/// -- ran for minutes without returning, and the tool therefore reported
/// *nothing* about it. The frontend's contract is that a cutoff is named as a
/// cutoff; a search that never returns cannot name anything, so this test
/// pins the property that matters: the call returns, and the incompleteness
/// is reported rather than hidden.
///
/// The cutoff *named* may be the path budget or the loop-unwind bound
/// depending on how far dead-path pruning gets before either fires; the test
/// accepts either, because both are honest cutoffs and the property under
/// test is that *a* cutoff is reported and the call returns.
///
/// The MIR is embedded so the test runs on stable. `tests/mir.rs` covers the
/// same function end-to-end but skips itself without `VERIF_RUSTC`.
#[test]
fn a_branching_loop_reports_a_cutoff_rather_than_running_forever() {
    const COUNT_EVENS_MIR: &str = r#"
fn count_evens(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: u8;
    let mut _3: bool;
    let mut _4: u8;
    let mut _5: u8;
    let mut _6: u8;

    bb0: {
        _0 = const 0_u8;
        _2 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _4 = copy _2;
        _3 = Lt(move _4, copy _1);
        switchInt(move _3) -> [0: bb6, otherwise: bb2];
    }

    bb2: {
        _6 = copy _2;
        _5 = Rem(move _6, const 2_u8);
        switchInt(copy _5) -> [0: bb3, otherwise: bb4];
    }

    bb3: {
        _0 = Add(copy _0, const 1_u8);
        goto -> bb5;
    }

    bb4: {
        goto -> bb5;
    }

    bb5: {
        _2 = Add(copy _2, const 1_u8);
        goto -> bb1;
    }

    bb6: {
        return;
    }
}
"#;
    // Go through the real entry point, not `verify_fn` directly. The hang
    // needs the corpus's postcondition closure as well as its precondition:
    // the postcondition is evaluated on every path and its BDD grows with
    // the path condition, which is what makes each successive path cost more
    // than the last. A hand-built `verify_fn` call without it settles
    // quickly, so it would not reproduce the defect.
    // A *symbolic* bound, so the loop cannot be pruned to a small trip count.
    // With `n <= 8` the guard folds and the loop now decides (the pruning in
    // `run_state` drops the unsatisfiable exit edge); this regression needs the
    // unbounded shape to keep exercising the path budget.
    let src = "/// requires: true\n/// ensures: true\npub fn count_evens(n: u8) -> u8 { n }\n";
    let specs = crate::mir::spec::extract(src);
    // Run on a thread with a large stack. The engine recurses through the
    // BDD and the frontend recurses through the term graph, so this workload
    // needs more stack than the test harness's default thread gives; the
    // real driver (`examples/mir_coverage.rs`) runs on the main thread and
    // never sees this. The stack size is not the property under test -- the
    // reported cutoff is -- so giving it room keeps the test about the fix.
    let outcome = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let prog = crate::mir::parse::parse_program(COUNT_EVENS_MIR);
            let f = prog.get("count_evens").expect("the dump must parse");
            crate::smt::with_fresh(|| crate::mir::verify::verify_function(&prog, f, &specs))
        })
        .expect("the test thread must spawn")
        .join()
        .expect("the verification must return rather than hang or overflow");
    let reasons = match &outcome {
        crate::mir::verify::FnOutcome::Incomplete { reasons, .. } => reasons.clone(),
        other => panic!("expected an incomplete outcome, got {other:?}"),
    };
    assert!(
        reasons.iter().any(|r| r.contains("path budget exhausted") || r.contains("unwound past")),
        "the cutoff must be named; reasons were {reasons:?}"
    );
}

/// `count_up`: the exact MIR `rustc -O` emits for
/// `let mut i = 0u8; while i < n { i += 1; } i`.
///
/// Here the loop *is* the return value (`i` is `_0`), so a proof needs the
/// invariant to carry the exit condition: after the loop `i >= n` and
/// `i <= n`, hence `i == n`.
const COUNT_UP_MIR: &str = r#"
fn count_up(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: bool;
    let mut _3: u8;
    scope 1 {
        debug i => _0;
    }

    bb0: {
        _0 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _3 = copy _0;
        _2 = Lt(move _3, copy _1);
        switchInt(move _2) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _0 = Add(copy _0, const 1_u8);
        goto -> bb1;
    }

    bb3: {
        return;
    }
}
"#;

/// Verify an embedded MIR dump against a contract written as doc lines.
fn verify_with(mir: &str, name: &str, contract: &str) -> crate::mir::verify::FnOutcome {
    let src = format!("{contract}pub fn {name}() {{}}\n");
    let specs = crate::mir::spec::extract(&src);
    let prog = crate::mir::parse::parse_program(mir);
    let name = name.to_string();
    // A large stack: the engine recurses through the BDD and the frontend
    // through the term graph, and the harness's default thread stack is
    // smaller than the main thread's.
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let f = prog.get(&name).expect("the dump must parse");
            crate::smt::with_fresh(|| crate::mir::verify::verify_function(&prog, f, &specs))
        })
        .expect("the test thread must spawn")
        .join()
        .expect("verification must return")
}

#[test]
fn an_invariant_decides_a_loop_that_unwinding_could_not() {
    let out = verify_with(
        COUNT_UP_MIR,
        "count_up",
        "/// requires: n <= 4\n/// invariant: i <= n\n/// ensures: ret == n\n",
    );
    assert!(
        matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "the loop should be decided by its invariant, got {out:?}"
    );
}

/// The soundness test, and the reason the header havocs the locals it can
/// write.
///
/// `i <= n` is a *true* invariant of `count_up` -- it holds on entry and is
/// preserved by every iteration -- so the induction itself succeeds. But it
/// says nothing that implies `ret == 0`, and for `n = 1` the loop returns
/// `1`, so the postcondition is false.
///
/// The discriminating detail is *which* state the exit edge is checked in.
/// The guard forces `n == 0` on the very first pass, and there `i == 0` too,
/// so a verifier that assumed the invariant at the header and then walked the
/// exit edge from that first-iteration state would see `ret == 0` and report
/// a proof of a false postcondition. That is the version this test was first
/// written against, and it *passed* -- which is how the hole was found.
///
/// With the havoc the exit state is any `i` with `i <= n` and `i >= n`, and
/// `i == n == 1` refutes the postcondition. So this must not verify. The
/// assertion is the weak form -- "not verified" -- because the engine may
/// report a counterexample or leave the obligation open; what it must never
/// do is claim a proof.
#[test]
fn an_invariant_too_weak_for_the_postcondition_is_not_a_proof() {
    let out = verify_with(
        COUNT_UP_MIR,
        "count_up",
        "/// requires: n <= 4\n/// invariant: i <= n\n/// ensures: ret == 0\n",
    );
    assert!(
        !matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "a false postcondition must not verify, got {out:?}"
    );
}

/// The same loop, but the counter is advanced by a *call* rather than by an
/// `Add` statement.
///
/// This is the shape `rustc` emits for `i = i.wrapping_add(1)`: the write to
/// `i` is the `Call` terminator's destination, not a `Stmt::Assign`. The
/// havoc set is built from the loop body's writes, and reading only
/// `Stmt::Assign` missed the call destination -- so `i` kept the value it had
/// on the first entry, the induction step was checked against that one value,
/// and the same false postcondition as above came back `Verified`.
///
/// The fixture keeps the counter on `_2` (not `_0`) so the call destination is
/// the only write to it inside the loop, which is what isolates the hole: with
/// `Add` instead of the call, `an_invariant_too_weak_for_the_postcondition_is_not_a_proof`
/// already covers the statement form.
const COUNT_VIA_CALL_MIR: &str = r#"
fn count_via_call(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: u8;
    let mut _3: bool;
    let mut _4: u8;
    scope 1 {
        debug i => _2;
    }

    bb0: {
        _2 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _4 = copy _2;
        _3 = Lt(move _4, copy _1);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _2 = core::num::<impl u8>::wrapping_add(move _2, const 1_u8) -> [return: bb4, unwind continue];
    }

    bb4: {
        goto -> bb1;
    }

    bb3: {
        _0 = copy _2;
        return;
    }
}
"#;

/// A counter written only by a call must still be havoced at the loop header.
#[test]
fn a_call_written_counter_is_havoced_like_an_assigned_one() {
    let out = verify_with(
        COUNT_VIA_CALL_MIR,
        "count_via_call",
        "/// requires: n <= 4\n/// invariant: i <= n\n/// ensures: ret == 0\n",
    );
    assert!(
        !matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "a call-written counter must not escape the havoc, got {out:?}"
    );
}

/// And the sound direction: the same loop with the invariant that actually
/// decides it must still verify, so the fix to the havoc set did not simply
/// make every call-carrying loop unknown.
#[test]
fn a_call_written_counter_is_still_decidable() {
    let out = verify_with(
        COUNT_VIA_CALL_MIR,
        "count_via_call",
        "/// requires: n <= 4\n/// invariant: i <= n\n/// ensures: ret == n\n",
    );
    assert!(
        matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "the call-written loop should still be decided by its invariant, got {out:?}"
    );
}

/// A user function that happens to be named `wrapping_add` must be *inlined*,
/// not modelled as the `core` intrinsic.
///
/// `intrinsics::classify` matches the method name after the last `::`, so a
/// plain `wrapping_add` classified as the intrinsic. Dispatching on the
/// intrinsic *before* the same-dump lookup then ignored the user's body
/// entirely: this `wrapping_add` returns `0` whatever it is given, but the
/// caller's `ret == 3` for `a == 1, b == 2` came back `Verified` -- a proof of
/// a false statement, which is the one failure this crate exists to prevent.
const SHADOWED_INTRINSIC_MIR: &str = r#"
fn wrapping_add(_1: u8, _2: u8) -> u8 {
    let mut _0: u8;
    bb0: {
        _0 = const 0_u8;
        return;
    }
}

fn caller(_1: u8, _2: u8) -> u8 {
    debug a => _1;
    debug b => _2;
    let mut _0: u8;
    bb0: {
        _0 = wrapping_add(copy _1, copy _2) -> [return: bb1, unwind continue];
    }
    bb1: {
        return;
    }
}
"#;

#[test]
fn a_user_function_named_like_an_intrinsic_is_inlined_not_modelled() {
    let out = verify_with(
        SHADOWED_INTRINSIC_MIR,
        "caller",
        "/// requires: a == 1 && b == 2\n/// ensures: ret == 3\n",
    );
    assert!(
        !matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "a user `wrapping_add` returning 0 must not be modelled as `a + b`, got {out:?}"
    );
}

/// An invariant that is false on entry proves nothing, and must be reported
/// as a definite failure rather than quietly ignored.
#[test]
fn an_invariant_false_on_entry_is_a_failure() {
    let out = verify_with(
        COUNT_UP_MIR,
        "count_up",
        "/// requires: n <= 4\n/// invariant: i == n + 1\n/// ensures: ret == n\n",
    );
    assert!(
        matches!(out, crate::mir::verify::FnOutcome::Failed { .. }),
        "a false invariant must fail, got {out:?}"
    );
}

/// An invariant that is preserved but *wrong* must not verify either. This
/// is the case a naive "assert at the back edge" gets right only if the
/// assertion really is made; a version that skipped preservation would accept
/// this.
#[test]
fn an_invariant_not_preserved_is_not_a_proof() {
    let out = verify_with(
        COUNT_UP_MIR,
        "count_up",
        "/// requires: n <= 4\n/// invariant: i == 0\n/// ensures: ret == n\n",
    );
    assert!(
        !matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "an invariant that is not preserved must not verify, got {out:?}"
    );
}

/// The same-dump helper the loop below calls, so the *inliner* is selected
/// rather than the `core` intrinsic. Its body is `a + b`, the wrapped sum for
/// a `u8`, but the point is only that the call is inlined.
const HELPER_CALL_MIR: &str = r#"
fn wrapping_add(_1: u8, _2: u8) -> u8 {
    debug a => _1;
    debug b => _2;
    let mut _0: u8;
    bb0: {
        _0 = Add(copy _1, copy _2);
        return;
    }
}

fn count_via_helper(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: u8;
    let mut _3: bool;
    let mut _4: u8;
    scope 1 {
        debug i => _2;
    }

    bb0: {
        _2 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _4 = copy _2;
        _3 = Lt(move _4, copy _1);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _2 = wrapping_add(move _2, const 1_u8) -> [return: bb4, unwind continue];
    }

    bb4: {
        goto -> bb1;
    }

    bb3: {
        _0 = copy _2;
        return;
    }
}
"#;

/// A loop whose step is a same-dump call must keep its invariant across the
/// inlined call, so it is decided by the invariant rather than unwound.
///
/// Entering a callee clears `cut` -- the caller's loop invariant says nothing
/// about the callee's locals -- but the return path used to copy the callee's
/// (empty) cut into the resumed caller instead of restoring the caller's. The
/// resumed caller was then inside a loop it had no cut for, so the next edge
/// into its header was unwound. `n <= 10` needs more iterations than
/// [`DEFAULT_UNWIND`], so the loop was reported as a cutoff even though its
/// invariant decides it exactly.
///
/// This is the shape the exact-name lookup now sends a user-defined
/// `wrapping_add` through, which is why a loop that previously modelled the
/// call as an intrinsic (and so kept its cut) began to lose it.
#[test]
fn an_invariant_survives_an_inlined_call_on_the_loop_edge() {
    let out = verify_with(
        HELPER_CALL_MIR,
        "count_via_helper",
        "/// requires: n <= 10\n/// invariant: i <= n\n/// ensures: ret == n\n",
    );
    assert!(
        matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "the loop should be decided by its invariant across the inlined call, got {out:?}"
    );
}

/// And the fix must not *weaken* the check: the same call-carrying loop with
/// an invariant too weak for the postcondition must still be refuted, so
/// restoring the cut did not restore a proof that was never there.
#[test]
fn an_inlined_call_does_not_rescue_a_weak_invariant() {
    let out = verify_with(
        HELPER_CALL_MIR,
        "count_via_helper",
        "/// requires: n <= 10\n/// invariant: i <= n\n/// ensures: ret == 0\n",
    );
    assert!(
        !matches!(out, crate::mir::verify::FnOutcome::Verified { .. }),
        "a weak invariant must not be rescued by the restored cut, got {out:?}"
    );
}

/// The *signed* constant multiply's predicate is exact, two-sided, at every width.
///
/// This is the predicate that closes the `i64` gap, so it is the one that most needs
/// the two-sided check: a predicate that is too *weak* here does not merely refuse a
/// proof, it lets an overflowing `assert` discharge and reports an overflowing
/// function as panic-free. A predicate that is too *strong* refuses safe code, which
/// is the failure the old `wide > 16` bound was avoiding by refusing everything.
///
/// So the whole domain is enumerated at widths where that is possible, against Rust's
/// own `checked_mul` -- the oracle is the standard library's idea of overflow, not
/// this file's. The negative constants are the interesting half: `x * c` is monotone
/// but *decreasing* for `c < 0`, so the low and high bounds swap ends, and that swap
/// is where a hand-derived bound goes wrong.
#[test]
fn a_signed_constant_multiply_overflow_is_exact() {
    // `true` when the engine's predicate says the multiply wraps. The oracle is
    // `i128`, which holds the exact product of any two values this test uses.
    let wraps = |w: u8, c: i128, v: i128| -> bool {
        smt::with_fresh(|| {
            // The constant has to be built as a `w`-bit bit pattern: `smt::word`
            // rejects a value that does not fit, and a negative constant does not fit
            // as written. Two's complement is the same pattern the frontend produces.
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            let x = smt::var(w);
            let y = smt::word((c as u64) & mask, w);
            let p =
                overflow_pred(BinOp::Mul, Val::Sym(x, Sign::Signed), Val::Sym(y, Sign::Signed), w)
                    .expect("a constant multiply must produce a predicate");
            // The predicate is over the fresh variable, so asking whether it holds at
            // this point means substituting the point and evaluating. `v` is negative
            // for some cases, so it goes in as its own `w`-bit pattern too.
            smt::evaluate_pred(p, |_| Some((v as u64) & mask)).expect("predicate is over `x`")
        })
    };

    // Exhaustive where the domain is small enough to enumerate. Both signs of `c`
    // and every value of `x`, so the monotone-decreasing half is covered too.
    for w in [2u8, 3, 4, 5] {
        let half = 1i128 << (w - 1);
        let (mn, mx) = (-half, half - 1);
        for c in mn..=mx {
            for v in mn..=mx {
                let want = v.checked_mul(c).is_none_or(|p| p < mn || p > mx);
                assert_eq!(
                    wraps(w, c, v),
                    want,
                    "{w}-bit {v} * {c}: predicate said {} but wrapping is {want}",
                    wraps(w, c, v)
                );
            }
        }
    }

    // `i64`, the width this predicate exists for and the one that cannot be
    // enumerated. The constants are chosen at the ends of the range and at powers of
    // two, where the bounds land on the edge of the domain; `x` is swept across each
    // constant's own boundary from `i64::MIN` to `i64::MAX`, which is the whole span
    // that matters for that constant.
    for c in [
        2i128,
        3,
        -2,
        -3,
        1 << 31,
        -(1 << 31),
        1 << 62,
        -(1 << 62),
        (1 << 62) - 1,
        i64::MAX as i128,
        i64::MIN as i128,
    ] {
        let (mn, mx) = (i64::MIN as i128, i64::MAX as i128);
        // The *safe* interval `[lo, hi]` -- the `x` whose product with `c` stays in
        // range -- derived here from the true interval, not from the implementation.
        // `x * c` is monotone but decreasing for `c < 0`, so the two ends of the
        // range swap: the low bound comes from `mx` and the high from `mn`. Deriving
        // both from `mn` (as an earlier version did) put the probes on the *negative*
        // side for every negative `c` and never straddled the positive transition at
        // `2^63 / |c|`, which is the boundary the negative arm is most likely to get
        // wrong. The probes below now bracket `lo` and `hi` on both signs.
        let (lo, hi) = if c > 0 {
            (ceil_div(mn, c), floor_div(mx, c))
        } else {
            (ceil_div(mx, c), floor_div(mn, c))
        };
        let probes = [mn, mn + 1, lo - 1, lo, lo + 1, -1, 0, 1, hi - 1, hi, hi + 1, mx - 1, mx];
        for v in probes {
            let want = v.checked_mul(c).is_none_or(|p| p < mn || p > mx);
            assert_eq!(
                wraps(64, c, v),
                want,
                "64-bit {v} * {c}: predicate said {} but wrapping is {want}",
                wraps(64, c, v)
            );
        }
    }
}

/// The *two-symbolic-operand* signed multiply is exact, and it exists at every
/// width.
///
/// This is the predicate that used to be refused outright. The old path widened
/// both operands to `2w` and multiplied there, which is the BDD scaling wall, so
/// it returned `None` past 16 bits and every signed multiply of two non-constant
/// values in `i32`/`i64` code came back `incomplete`. The refusal was written down
/// as "there is no division form that is exact for every combination of the three
/// signs". That is false: the form below divides, with no widening at all.
///
/// Two things are checked, and they are separate claims:
///
/// * the predicate *exists* at every width, which is the refusal this replaces;
/// * where it exists it agrees with Rust's own `checked_mul`, which is the part
///   that keeps it sound.
///
/// The oracle is `i128`, which holds the exact product of any two `i64`s, so the
/// comparison is against the standard library's idea of overflow rather than this
/// file's.
#[test]
fn a_signed_multiply_of_two_symbols_is_exact() {
    // `Some(wraps)` when the engine's predicate says the multiply wraps, `None`
    // when the engine produced no predicate at all.
    let wraps = |w: u8, a: i128, b: i128| -> Option<bool> {
        smt::with_fresh(|| {
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            let x = smt::var(w);
            let y = smt::var(w);
            let (xi, yi) = (smt::index(x), smt::index(y));
            let p =
                overflow_pred(BinOp::Mul, Val::Sym(x, Sign::Signed), Val::Sym(y, Sign::Signed), w)?;
            // The predicate is over the two fresh variables, so a point is an
            // answer for each index. Negative values go in as their own `w`-bit
            // pattern, as in the tests above.
            smt::evaluate_pred(p, |i| {
                if i == xi {
                    Some((a as u64) & mask)
                } else if i == yi {
                    Some((b as u64) & mask)
                } else {
                    None
                }
            })
        })
    };
    let want = |w: u8, a: i128, b: i128| -> bool {
        let half = 1i128 << (w - 1);
        let (mn, mx) = (-half, half - 1);
        a.checked_mul(b).is_none_or(|p| p < mn || p > mx)
    };

    // The refusal this test exists for: a predicate at every width, including
    // `i64`, where the old widened path had none and returned `incomplete`.
    for w in 2..=64u8 {
        assert!(
            smt::with_fresh(|| overflow_pred(
                BinOp::Mul,
                Val::Sym(smt::var(w), Sign::Signed),
                Val::Sym(smt::var(w), Sign::Signed),
                w,
            ))
            .is_some(),
            "{w}-bit signed multiply of two symbols must produce a predicate"
        );
    }

    // Exhaustive where the domain is small enough: every pair of values at both
    // signs, against the standard library. `-2 * -1`, `MIN * -1` and `MIN * 1`
    // are all in here, and the whole truth table is covered rather than sampled.
    for w in [2u8, 3, 4, 5] {
        let half = 1i128 << (w - 1);
        let (mn, mx) = (-half, half - 1);
        for a in mn..=mx {
            for b in mn..=mx {
                assert_eq!(
                    wraps(w, a, b),
                    Some(want(w, a, b)),
                    "{w}-bit {a} * {b}: predicate said {:?} but wrapping is {}",
                    wraps(w, a, b),
                    want(w, a, b)
                );
            }
        }
    }

    // The boundary pairs at the wide end, one width at a time. `evaluate` walks a
    // term DAG under a fixed depth budget, and the divider's term chain for a wide
    // width is deeper than that budget, so the widest widths answer `None` from
    // *evaluation* even though the predicate exists. The bounds are checked by
    // construction -- `|x|` against the divisor's own limit -- so the pairs that
    // matter are the ones straddling that limit at each width.
    for w in [8u8, 12, 16, 24, 32] {
        let half = 1i128 << (w - 1);
        let (mn, mx) = (-half, half - 1);
        let mut probes: Vec<i128> = vec![mn, mn + 1, -2, -1, 0, 1, 2, mx - 1, mx];
        // The largest `|x|` that pairs with `|y| = 3`, `|y| = 5` and `|y| = 2^(w/2)`,
        // either side of the fencepost the division rounds at.
        for d in [3i128, 5, 1 << (w / 2), mx] {
            let lim = mx / d;
            probes.extend([lim - 1, lim, lim + 1, -lim - 1, -lim, -lim + 1]);
        }
        for a in &probes {
            for b in &probes {
                if let Some(got) = wraps(w, *a, *b) {
                    assert_eq!(
                        got,
                        want(w, *a, *b),
                        "{w}-bit {a} * {b}: predicate said {got} but wrapping is {}",
                        want(w, *a, *b)
                    );
                }
            }
        }
    }

    // The `MIN * -1` pair by name. It is the one overflow a round-trip form cannot
    // see, because the wrapped product is `MIN` and `|MIN| / 1` is `|MIN|`; the
    // range form used here reaches it as the different-signs bound, so this pins
    // that it did -- and that the *evaluated* predicate says so, not just the
    // oracle.
    for w in [8u8, 16, 32] {
        let half = 1i128 << (w - 1);
        assert_eq!(
            wraps(w, -half, -1),
            Some(true),
            "{w}-bit MIN * -1 must be reported as wrapping"
        );
        assert_eq!(
            wraps(w, -half, 1),
            Some(false),
            "{w}-bit MIN * 1 is representable and must not be reported as wrapping"
        );
    }
    for w in [8u8, 16, 32, 64] {
        let half = 1i128 << (w - 1);
        assert!(want(w, -half, -1), "{w}-bit MIN * -1 wraps");
        assert!(!want(w, -half, 1), "{w}-bit MIN * 1 does not wrap");
    }
}

/// The unsigned arm is untouched by the signed one: both signs are asked the same
/// question and must give different answers where signedness matters.
///
/// `-1` at `i8` is `255u8`, and `255 * 255` wraps *unsigned* (the product is past
/// `255`) while `-1 * -1` does not wrap *signed*. A predicate that read the bit
/// pattern without the sign would give one answer to both, so the two are asked
/// together and required to differ.
#[test]
fn the_signed_and_unsigned_arms_are_not_confused() {
    let wraps = |signed: bool, w: u8, c: u64, v: u64| -> bool {
        smt::with_fresh(|| {
            let x = smt::var(w);
            let y = smt::word(c, w);
            let sign = if signed { Sign::Signed } else { Sign::Unsigned };
            let p = overflow_pred(BinOp::Mul, Val::Sym(x, sign), Val::Sym(y, sign), w)
                .expect("a constant multiply must produce a predicate");
            smt::evaluate_pred(p, |_| Some(v)).expect("predicate is over `x`")
        })
    };
    // `-1 * -1` is `1` in `i8`: no signed overflow. `255 * 255` is `65025`: unsigned
    // overflow at 8 bits.
    assert!(!wraps(true, 8, 0xFF, 0xFF), "-1 * -1 must not wrap as signed");
    assert!(wraps(false, 8, 0xFF, 0xFF), "255 * 255 must wrap as unsigned");
    // `127 * -1` is `-127`, representable, while the *same bits* read unsigned are
    // `127 * 255`, far past `255`. A predicate that ignored the sign would answer one
    // of these wrong.
    assert!(!wraps(true, 8, 0xFF, 0x7F), "127 * -1 must not wrap as signed");
    assert!(wraps(false, 8, 0xFF, 0x7F), "127 * 255 must wrap as unsigned");
    // The regression for the minus-one bound: `-1 * MIN` is `2^(w-1)`, one past the
    // largest signed value, so it *does* overflow -- while the same product read as
    // unsigned magnitudes is `128 * 255`, which also overflows but for its own
    // reason. The first version of the predicate called the signed one safe.
    assert!(
        wraps(true, 8, 0xFF, 0x80),
        "MIN * -1 must wrap as signed: 2^(w-1) is not representable"
    );
}

/// A multiply with *both* operands constant is decided, and exactly.
///
/// Both operands are literals only when the precondition pins the argument to a
/// constant (`a == 3` with the body `a * 2`), because rustc folds a genuinely
/// constant body itself. That shape used to fall through to the general signed
/// path, which has no sound predicate at `w == 64` and returned `None` -- so the
/// `assert(!overflow)` that follows was unmodelled and the whole query came back
/// `incomplete` even though every input was known. The oracle is `i128`, and the
/// negative constants are the interesting half because the product's sign follows
/// the *signs*, not the magnitudes.
#[test]
fn a_constant_times_a_constant_multiply_is_decided() {
    // `overflow_pred` with both operands literal, at the width `w`.
    let wraps = |signed: bool, w: u8, a: i128, b: i128| -> bool {
        smt::with_fresh(|| {
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            let sign = if signed { Sign::Signed } else { Sign::Unsigned };
            let x = smt::word((a as u64) & mask, w);
            let y = smt::word((b as u64) & mask, w);
            let p = overflow_pred(BinOp::Mul, Val::Sym(x, sign), Val::Sym(y, sign), w)
                .expect("two constant operands must still produce a predicate");
            smt::evaluate_pred(p, |_| None).expect("a constant predicate must be evaluable")
        })
    };

    // Exhaustive at the small widths, both signs: every pair of values, against the
    // true product. This is what pins the arms rather than a hand-picked few.
    for w in [2u8, 3, 4, 5] {
        let half = 1i128 << (w - 1);
        let (mn, mx) = (-half, half - 1);
        let umax = (1i128 << w) - 1;
        for a in mn..=mx {
            for b in mn..=mx {
                let want = a.checked_mul(b).is_none_or(|p| p < mn || p > mx);
                assert_eq!(
                    wraps(true, w, a, b),
                    want,
                    "{w}-bit signed {a} * {b}: said {} but wrapping is {want}",
                    wraps(true, w, a, b)
                );
            }
        }
        for a in 0..=umax {
            for b in 0..=umax {
                let want = (a as u128) * (b as u128) > umax as u128;
                assert_eq!(
                    wraps(false, w, a, b),
                    want,
                    "{w}-bit unsigned {a} * {b}: said {} but wrapping is {want}",
                    wraps(false, w, a, b)
                );
            }
        }
    }

    // `i64`, where the bug bit. The pairs straddle the representable boundary:
    // `MIN * -1` is one past `MAX` and must wrap; `MIN * 1` and `-1 * -1` do not.
    for (a, b) in [
        (1i128, 1i128),
        (i64::MAX as i128, 1),
        (i64::MAX as i128, 2),
        (i64::MIN as i128, 1),
        (i64::MIN as i128, -1),
        (-1, -1),
        (-1, 1),
        (1 << 31, 1 << 31),
        (1 << 31, -(1 << 31)),
        (i64::MIN as i128, i64::MIN as i128),
        (0, i64::MIN as i128),
    ] {
        let (mn, mx) = (i64::MIN as i128, i64::MAX as i128);
        let want = a.checked_mul(b).is_none_or(|p| p < mn || p > mx);
        assert_eq!(
            wraps(true, 64, a, b),
            want,
            "64-bit signed {a} * {b}: said {} but wrapping is {want}",
            wraps(true, 64, a, b)
        );
    }
}

/// `overflow_pred` is *exact* for a constant multiply, checked exhaustively at
/// a width small enough to enumerate and at the real boundary of a wide one.
///
/// The predicate is one comparison against `MAX / c`, and the reason it is
/// worth a test of its own is the failure mode: a predicate that is merely
/// *sufficient* would still refuse the safe cases, and a predicate that is too
/// *weak* would let rustc's `assert(!overflow)` discharge on a program that
/// overflows, reporting a false panic-free result. So the check is two-sided --
/// it must fire on every wrapping input and on no other.
///
/// At `u8` the whole domain is 256 values, so "no other" is checked rather than
/// sampled. `u32` cannot be enumerated, so the two values straddling the
/// boundary `ceil(2^32 / c) - 1` are used, which is where a fencepost error
/// lives.
#[test]
fn a_constant_multiply_overflow_is_exact() {
    // `true` when the engine's predicate says the multiply wraps.
    let wraps = |w: u8, c: u64, v: u64| -> bool {
        smt::with_fresh(|| {
            // `x` must be *symbolic*: with both operands constant the
            // constant-operand path is not taken at all, and the test would
            // exercise the widening path it is meant to be independent of.
            let x = smt::var(w);
            let y = smt::word(c, w);
            let p = overflow_pred(
                BinOp::Mul,
                Val::Sym(x, Sign::Unsigned),
                Val::Sym(y, Sign::Unsigned),
                w,
            )
            .expect("a constant multiply must produce a predicate");
            // The predicate is over fresh variables, so asking whether it holds
            // for this one point means substituting the point and evaluating.
            smt::evaluate_pred(p, |_| Some(v)).expect("the predicate is over `x`")
        })
    };

    // Exhaustive at `u8`: every value against every constant that can wrap.
    for w in [4u8, 8] {
        let max = (1u64 << w) - 1;
        for c in 0..=max {
            for v in 0..=max {
                let want = v.checked_mul(c).is_none_or(|p| p > max);
                assert_eq!(
                    wraps(w, c, v),
                    want,
                    "{w}-bit {v} * {c}: predicate said {} but wrapping is {want}",
                    wraps(w, c, v)
                );
            }
        }
    }

    // The boundary of a wide width, where a fencepost error would sit.
    for c in [2u64, 3, 5, 7, 8, 1000] {
        let boundary = (1u64 << 32).div_ceil(c); // ceil(2^32 / c)
        for v in [boundary - 1, boundary] {
            let want = (v as u128) * (c as u128) > (u32::MAX as u128);
            assert_eq!(wraps(32, c, v), want, "32-bit {v} * {c}");
        }
    }

    // Multiplying by zero and by one never wraps, at any width -- the two cases
    // that are decided by a constant `false` rather than by a comparison, and so
    // the two that would panic if `MAX / c` were computed for them.
    for w in [1u8, 8, 16, 32, 64] {
        let max = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
        for c in [0u64, 1] {
            for v in [0u64, 1, max] {
                assert!(!wraps(w, c, v), "{w}-bit {v} * {c} must not wrap");
            }
        }
    }
}

/// The name-shape rules a call name is resolved by, on the shapes rustc
/// actually prints.
///
/// These are pure string rules, so they are pinned here rather than only
/// through a `rustc` run: the resolver is what stands between a call and the
/// body it is answered from, and answering it from the wrong body is a false
/// proof, not a lost one. The shapes below are the ones measured from a real
/// `--emit=mir` dump.
#[test]
fn call_names_resolve_to_the_right_body() {
    // `base_type` strips the wrapper rustc prints on a definition and the
    // generics it prints on a call, and takes the last path segment.
    assert_eq!(base_type("Vec2"), "Vec2");
    assert_eq!(base_type("G::<T>"), "G");
    assert_eq!(base_type("<S2 as T2>"), "S2");
    assert_eq!(base_type("core::num::<impl u8>"), "u8");
    assert_eq!(base_type("&Vec2"), "&Vec2");

    // `call_type` is the type a method is called on.
    assert_eq!(call_type("Vec2::push").as_deref(), Some("Vec2"));
    assert_eq!(call_type("G::<T>::walk").as_deref(), Some("G"));
    assert_eq!(call_type("<S as T>::m").as_deref(), Some("S"));
    assert_eq!(call_type("free_fn"), None, "a bare name has no type segment");

    // An intrinsic call keeps its `<impl` projection, which marks it external.
    assert_eq!(call_type("core::num::<impl u8>::wrapping_add").as_deref(), Some("u8"));
}

/// The tail of a path is read through its generics.
///
/// The dump spells these calls with their generics, so a naive last-segment
/// split gives `<1>`/`<T>` rather than the method name -- and the model would
/// then answer nothing at all, which is how the MSRV run reported
/// `Arguments::<'_>::new_const::<1>` as unmodelled while stable was green.
/// The turbofish separator (`new_const::<1>`) and a nested group
/// (`Argument::<&'_ str>`) are both covered.
#[test]
fn a_path_tail_is_read_through_its_generics() {
    assert_eq!(path_tail("Arguments::<'_>::new_const::<1>"), "new_const");
    assert_eq!(path_tail("Arguments::<'_>::new_v1::<2, 2>"), "new_v1");
    assert_eq!(path_tail("Arguments::<'_>::new::<7, 1>"), "new");
    assert_eq!(path_tail("Arguments::<'_>::from_str"), "from_str");
    assert_eq!(path_tail("core::fmt::rt::Argument::<'_>::new_display::<u8>"), "new_display");
    assert_eq!(path_tail("std::rt::panic_fmt"), "panic_fmt");
    assert_eq!(path_tail("panic_fmt"), "panic_fmt");
}

/// The generic argument list is read as data, and a missing item is refused.
#[test]
fn a_generic_argument_is_read_or_refused() {
    assert_eq!(generic_arg("Arguments::<'_>::new_v1::<2, 1>", 1), Some(1));
    assert_eq!(generic_arg("Arguments::<'_>::new::<7, 1>", 1), Some(1));
    // No turbofish, a missing index, and a non-numeric item are all `None`.
    assert_eq!(generic_arg("Arguments::<'_>::new_const", 1), None);
    assert_eq!(generic_arg("Arguments::<'_>::new_v1::<2>", 1), None);
    assert_eq!(generic_arg("Arguments::<'_>::new_v1::<2, A>", 1), None);
}

/// A promoted constant's use-site spelling is reconciled with its definition's.
///
/// On the MSRV rustc prints a trait default body's `panic!` promoted constant as
/// `const a::Custom::into_iter::promoted[0]` but uses it as
/// `const <Self as range_shim::a::Custom>::into_iter::promoted[0]`. An exact
/// lookup misses and the `new_const` call becomes unmodelled, so the function is
/// `incomplete` instead of refuted. The owner paths (the `<T as Trait>` projection
/// on the use side, the qualifier on the definition side) are what reconcile them,
/// and two sibling traits of the same method must not answer for each other.
#[test]
fn a_promoted_const_use_is_reconciled_with_its_definition() {
    let mut m: BTreeMap<String, Vec<String>> = BTreeMap::new();
    m.insert("a::Custom::into_iter::promoted[0]".into(), vec!["from a".into()]);
    m.insert("b::Custom::into_iter::promoted[0]".into(), vec!["from b".into()]);
    m.insert("g::promoted[0]".into(), vec!["from g".into()]);
    // The MSRV use spelling resolves to the trait it names, not its sibling.
    assert_eq!(
        lookup_promoted(&m, "<Self as range_shim::a::Custom>::into_iter::promoted[0]"),
        Some(vec!["from a".to_string()])
    );
    assert_eq!(
        lookup_promoted(&m, "<Self as range_shim::b::Custom>::into_iter::promoted[0]"),
        Some(vec!["from b".to_string()])
    );
    // An exact match still wins, and an unrelated name resolves to nothing.
    assert_eq!(lookup_promoted(&m, "g::promoted[0]"), Some(vec!["from g".to_string()]));
    assert_eq!(lookup_promoted(&m, "z::promoted[0]"), None);
    assert_eq!(lookup_promoted(&m, "SOME_CONST"), None);
}

/// A diverging call is labelled by *what* it does, not always `panic`.
///
/// `std::process::exit(0)` and `std::process::abort()` end the path exactly as
/// a panic does, so all three carry the same obligation -- but calling a clean
/// `exit` a `panic` tells a reader the program crashed when it did not. The
/// kind is read from the callee's printed name; an unrecognised `!`-returning
/// function is `Never`, which is honest about not classifying it.
#[test]
fn a_diverging_call_is_labelled_by_its_kind() {
    assert_eq!(Divergence::of("core::panicking::panic"), Divergence::Panic);
    assert_eq!(Divergence::of("std::rt::panic_fmt"), Divergence::Panic);
    assert_eq!(Divergence::of("core::panicking::panic_nounwind"), Divergence::Panic);
    // `exit(…)` is printed with its tail alone (it is `std::process::exit`, but
    // the dump elides the path).
    assert_eq!(Divergence::of("exit"), Divergence::Exit);
    assert_eq!(Divergence::of("std::process::exit"), Divergence::Exit);
    assert_eq!(Divergence::of("std::process::abort"), Divergence::Abort);
    // A user function returning `!` is not classified as any of the three.
    assert_eq!(Divergence::of("my_crate::never_returns"), Divergence::Never);
    assert_eq!(Divergence::Never.label(), "diverges");
    assert_eq!(Divergence::Exit.label(), "exit");
}

/// Which types carry no drop glue, so a `drop` of one runs nothing.
///
/// This is the *defensive* arm of the `Term::Drop` executor, not a live path:
/// rustc emits no `drop` for a type with no drop glue (measured -- 0 of 6
/// `drop` terms over `realistic.rs` are glue-free). So the arm cannot be
/// exercised through the frontend, and the check lives here where it can be
/// asserted directly. It matters because the alternative to a no-op is a
/// refusal, and a refusal of `drop(_2)` for an integer would lose a proof.
#[test]
fn a_glue_free_type_has_a_noop_drop() {
    for ty in
        [Ty::Bool, Ty::U8, Ty::U64, Ty::I8, Ty::I64, Ty::Usize, Ty::Unit, Ty::Ref(Box::new(Ty::U8))]
    {
        assert!(drop_is_noop(&ty), "`{ty:?}` has no drop glue");
    }
    // An aggregate is glue-free exactly when every leaf is.
    assert!(drop_is_noop(&Ty::Array(Box::new(Ty::U8), 4)));
    assert!(drop_is_noop(&Ty::Tuple(vec![Ty::U8, Ty::Bool])));
    // A nominal type is not known glue-free from the dump, so it is *not* a
    // no-op -- it is resolved to a destructor or refused.
    assert!(!drop_is_noop(&Ty::Other("Guard".into())));
    // A `Vec<T>` is glue-free exactly when its element is: the container's own
    // destructor only runs `T`'s, so `Vec<u8>` runs nothing observable while a
    // `Vec<Guard>` (a nominal element) does not. The standard container's
    // *type* is `std::vec::Vec<T>`; a bare `Vec<T>` is a *user* type, so it is
    // not the container -- reading it as one would skip a user destructor.
    assert!(drop_is_noop(&Ty::Other("std::vec::Vec<u8>".into())));
    assert!(drop_is_noop(&Ty::Other("alloc::vec::Vec<u8>".into())));
    assert!(!drop_is_noop(&Ty::Other("std::vec::Vec<Guard>".into())));
    assert!(!drop_is_noop(&Ty::Other("std::vec::Vec<String>".into())));
    assert!(!drop_is_noop(&Ty::Other("Vec<u8>".into())), "a bare `Vec` is a user type");
    assert!(!drop_is_noop(&Ty::Other("m::Vec<u8>".into())), "a user `Vec` is not the container");
    // A tuple/array with a nominal leaf inherits the nominal's glue.
    assert!(!drop_is_noop(&Ty::Array(Box::new(Ty::Other("Guard".into())), 2)));
    assert!(!drop_is_noop(&Ty::Tuple(vec![Ty::U8, Ty::Other("String".into())])));
}

/// A projected promoted-constant use resolves to *its own* method's pieces.
///
/// Two trait defaults each own a `promoted[0]`; the use
/// `<Self as Custom>::zzz::promoted[0]` names the `zzz` method, but the
/// fallback compared only the trait owner and the promotion index, so it
/// returned `aaa`'s pieces (whichever the map iterated first) and the report
/// named a panic message the caller never reached.
#[test]
fn a_projected_promoted_use_resolves_its_own_method() {
    let mut promoted: BTreeMap<String, Vec<String>> = BTreeMap::new();
    promoted.insert("Custom::aaa::promoted[0]".into(), vec!["from aaa".into()]);
    promoted.insert("Custom::zzz::promoted[0]".into(), vec!["from zzz".into()]);

    // Exact spellings resolve exactly.
    assert_eq!(
        lookup_promoted(&promoted, "Custom::zzz::promoted[0]"),
        Some(vec!["from zzz".to_string()])
    );
    // The projected spelling `rustc` prints for a trait default's use resolves
    // to the *same* method, not to whichever sibling the map yields first.
    assert_eq!(
        lookup_promoted(&promoted, "<Self as Custom>::zzz::promoted[0]"),
        Some(vec!["from zzz".to_string()])
    );
    assert_eq!(
        lookup_promoted(&promoted, "<Self as Custom>::aaa::promoted[0]"),
        Some(vec!["from aaa".to_string()])
    );

    // Two definitions that share owner *and* method (a genuine ambiguity) are
    // refused rather than answered with one of them. The use is a *projected*
    // spelling (`call_trait_path` reduces its owner to `a::Custom`), and both
    // candidates' owners match it -- `a::Custom` exactly and `Custom` as a
    // `::`-aligned suffix -- so the only reason to return `None` is the
    // ambiguity branch. The single-candidate control below returns `Some`, so
    // the refusal is not merely "nothing matched".
    let mut ambiguous: BTreeMap<String, Vec<String>> = BTreeMap::new();
    ambiguous.insert("a::Custom::m::promoted[0]".into(), vec!["one".into()]);
    ambiguous.insert("Custom::m::promoted[0]".into(), vec!["two".into()]);
    assert_eq!(
        lookup_promoted(&ambiguous, "<Self as a::Custom>::m::promoted[0]"),
        None,
        "two candidates whose owner matches the use must be refused"
    );
    // The control: with only the exact-owner candidate, the same use resolves,
    // so the `None` above is the ambiguity and not a failed match.
    let mut single: BTreeMap<String, Vec<String>> = BTreeMap::new();
    single.insert("a::Custom::m::promoted[0]".into(), vec!["one".into()]);
    assert_eq!(
        lookup_promoted(&single, "<Self as a::Custom>::m::promoted[0]"),
        Some(vec!["one".to_string()]),
        "a single matching candidate must resolve"
    );
}

/// A concrete-index write reaches the `last()` sentinel, so the pre-write
/// value cannot be read back after a write that *is* the last element.
///
/// The sentinel (`LAST_INDEX`) is one variable per slice, so a write to a
/// concrete index used to leave it at its pre-write value. That was a false
/// proof: `let before = *xs.last().unwrap(); xs[0] = 1; before ==
/// *xs.last().unwrap()` was *proved* for a one-element slice, though the write
/// replaced the only element. The write now refreshes the sentinel with the
/// exact relationship `last == x` when `len == index + 1`, so the two facts
/// must hold together: after a write of `1` to index `0`, the sentinel is `1`
/// at `len == 1` and the *old* element otherwise. Reading the store directly is
/// what makes the check independent of the executor's path machinery.
#[test]
fn a_concrete_index_write_reaches_the_last_sentinel() {
    smt::with_fresh(|| {
        let mut env = Env::new();
        let len = smt::var_named(0, 8);
        let old = smt::var_named(1, 8);
        let mut elems = BTreeMap::new();
        elems.insert(LAST_INDEX, old);
        env.indexed.insert(
            2,
            Indexed {
                len,
                len_mutable: false,
                elem_w: 8,
                elem_signed: false,
                elems,
                fixed_len: None,
                slice_steps: None,
                poisoned: false,
            },
        );
        let one = smt::word(1, 8);
        env.write_elem(2, 0, Val::Sym(one, Sign::Unsigned));
        let merged = env.indexed.get(&2).and_then(|s| s.elems.get(&LAST_INDEX).copied());
        let merged = merged.expect("the sentinel must still be present after a write");
        assert_ne!(
            merged, old,
            "a write to index 0 must refresh the sentinel rather than leave it stale"
        );
        // The refreshed value is `1` exactly when the write index is the last
        // one (`len == 1`), and the old element otherwise. Both readings are
        // checked, so a merge that dropped either branch fails here.
        let at_len_1 = smt::substitute_word(merged, &[(len, smt::word(1, 8))]);
        assert_eq!(
            smt::evaluate(at_len_1, |_| None),
            Some(1),
            "at `len == 1` the sentinel is the written value"
        );
        let at_len_2 = smt::substitute_word(merged, &[(len, smt::word(2, 8))]);
        let old_val = smt::evaluate(old, |_| None);
        assert_eq!(
            smt::evaluate(at_len_2, |_| None),
            old_val,
            "at `len == 2` the write of index 0 is not the last element, so the \
                 sentinel keeps the old element"
        );
    });
}

/// A call cycle in the write-set walk adds the call's reference arguments,
/// which is what terminates a recursive callee and keeps its write visible.
///
/// This pins the *cycle branch* of [`collect_writes`] directly, because no
/// verdict-level fixture reaches it observably: for every corpus shape the
/// callee's own direct scan already names the written referent, so the
/// branch's inclusion is a conservative *superset* -- measured, deleting it
/// changes no verdict. A branch that is reached (35 times in the recursion
/// test) but never load-bearing is exactly the kind of guard the suite has
/// no teeth for, so it is pinned here on the traversal's own output.
///
/// The shape is a *mutual* cycle that writes through a reference the fold
/// cannot map back: `a` calls `b` (a cycle, since `b` calls `a`), and `b`
/// takes `&mut u8`. `a`'s header walk enters `b`, finds `b`'s self-cycle
/// through `a`, and must add `b`'s reference argument to the write set.
#[test]
fn a_call_cycle_adds_its_reference_arguments_to_the_write_set() {
    fn block(id: usize, stmts: Vec<Stmt>, term: Term) -> Block {
        Block { id, stmts, term, cleanup: false }
    }
    // `b(c: &mut u8)`: calls `a` again, passing `c` -- and does *not* write
    // `c` directly, so the only way `_1` enters the write set is the cycle
    // branch. (With a direct write here the branch would be redundant and the
    // test would pass even with it deleted.)
    let b = MirFn {
        name: "b".into(),
        arg_locals: vec![1],
        ret_ty: Ty::U8,
        locals: [(0u32, Ty::U8), (1, Ty::Ref(Box::new(Ty::U8)))].into_iter().collect(),
        local_names: Default::default(),
        debug_bindings: Vec::new(),
        blocks: vec![block(
            0,
            Vec::new(),
            Term::Call {
                callee: Callee::Name("a".into()),
                args: vec![Operand::Copy(Place::new(1))],
                dest: Place::new(0),
                diverges: false,
                target: 1,
            },
        )],
        written: [0u32].into_iter().collect(),
        impl_loc: None,
        impl_snap: None,
    };
    // `a(x: &mut u8)`: calls `b` (so `b`'s walk sees `a` on the stack -> cycle).
    let a = MirFn {
        name: "a".into(),
        arg_locals: vec![1],
        ret_ty: Ty::U8,
        locals: [(0u32, Ty::U8), (1, Ty::Ref(Box::new(Ty::U8)))].into_iter().collect(),
        local_names: Default::default(),
        debug_bindings: Vec::new(),
        blocks: vec![block(
            0,
            Vec::new(),
            Term::Call {
                callee: Callee::Name("b".into()),
                args: vec![Operand::Copy(Place::new(1))],
                dest: Place::new(0),
                diverges: false,
                target: 1,
            },
        )],
        written: [0u32].into_iter().collect(),
        impl_loc: None,
        impl_snap: None,
    };
    let prog = MirProgram { fns: vec![a, b], ..Default::default() };
    // The walk starts at `a`'s header (block 0) with `a` already `visiting`.
    let writes = loop_writes(&prog, &prog.fns[0], 0);
    assert!(
        writes.contains(&1),
        "the cycle's reference argument (`_1`) must be in the write set, got: {writes:?}"
    );
}
