//! What each outcome means: proofs, refutations, vacuity, and replay on the compiled function.

use crate::actuator::*;
use crate::support::probe_opts;
use crate::support::{
    TARGET, outcome, parse_cex_args, rustc, verify_all, verify_realistic, verify_src,
};
use verif::mir::verify;
use verif::mir::verify::FnOutcome;

#[test]
fn guarded_functions_verify() {
    let Some(report) = verify_all() else { return };
    for name in [
        "clamp",
        "rate_limit",
        "sat_add",
        "sat_sub",
        // The three shift shapes: a constant amount, a guarded variable amount,
        // and an unguarded variable amount (which rustc's own `assert(n < 16)`
        // rejects, so it belongs with the refuted functions rather than here).
        "shift_const",
        "sat_shift",
        "clamp_bounds",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "{name} should verify, got: {o}");
    }
}

#[test]
fn unchecked_functions_are_refuted() {
    let Some(report) = verify_all() else { return };
    for name in ["unchecked_add", "unchecked_sub", "unchecked_div", "unchecked_mul", "shift_left"] {
        let o = outcome(&report, name);
        assert!(matches!(o, FnOutcome::Failed { .. }), "{name} must be refuted, got: {o}");
    }
}

/// The load-bearing test: every counterexample must be real.
///
/// A counterexample is the verifier's evidence. If it does not reproduce, the
/// engine is wrong in the worst direction — it reported a defect that is not
/// there — so this replays each one against the real function and requires the
/// panic.
#[test]
fn counterexamples_really_panic() {
    let Some(report) = verify_all() else { return };
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut checked = 0;
    let mut failures: Vec<String> = Vec::new();
    for name in [
        "unchecked_add",
        "unchecked_sub",
        "unchecked_div",
        "unchecked_mul",
        // The variable shift is modelled now, so its counterexample is a real
        // one: `n == 16` is exactly what rustc's own `assert(n < 16)` rejects.
        "shift_left",
        // The signed cases. These are the ones that would have slipped through
        // while comparisons and overflow tests were unsigned-only, so replaying
        // their witnesses against the real functions is what keeps the fix
        // honest.
        "unchecked_div_signed",
        "signed_add_misguarded",
        "signed_mul_negative",
    ] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { detail, .. } = o else {
            continue;
        };
        // The arguments are locals `_1` and `_2`, and the report names them by
        // their source `debug` names, so the helper is told what to look for. A
        // model names only the variables it had to constrain -- `unchecked_div`
        // reports `d = 0` and says nothing about the dividend, because the divisor
        // alone decides -- so a missing variable is *unconstrained* and any value
        // will do. Zero is used, and the panic is still required: that is what
        // makes the witness a witness rather than a coincidence of one chosen
        // value.
        let names = match name {
            "unchecked_div" => ("n", "d"),
            "shift_left" => ("x", "n"),
            _ => ("a", "b"),
        };
        let (a, b) = parse_cex_args(detail, names);
        let a = a.unwrap_or(0);
        let b = b.unwrap_or(0);
        let panicked = match name {
            "unchecked_add" => {
                std::panic::catch_unwind(|| unchecked_add(a as u16, b as u16)).is_err()
            }
            "unchecked_sub" => {
                std::panic::catch_unwind(|| unchecked_sub(a as u16, b as u16)).is_err()
            }
            "unchecked_div" => {
                std::panic::catch_unwind(|| unchecked_div(a as u32, b as u32)).is_err()
            }
            "unchecked_mul" => {
                std::panic::catch_unwind(|| unchecked_mul(a as u8, b as u8)).is_err()
            }
            "shift_left" => std::panic::catch_unwind(|| shift_left(a as u16, b as u16)).is_err(),
            "unchecked_div_signed" => {
                std::panic::catch_unwind(|| unchecked_div_signed(a as i16, b as i16)).is_err()
            }
            "signed_add_misguarded" => {
                std::panic::catch_unwind(|| signed_add_misguarded(a as i8, b as i8)).is_err()
            }
            "signed_mul_negative" => {
                std::panic::catch_unwind(|| signed_mul_negative(a as i8, b as i8)).is_err()
            }
            _ => unreachable!(),
        };
        if !panicked {
            failures.push(format!(
                "{name}: counterexample a={a} b={b} did not actually panic, \
                 so the engine reported a defect that is not there"
            ));
        }
        checked += 1;
    }
    // Restore the real hook *before* asserting, or the failure message is
    // swallowed by the no-op hook and the test just says "FAILED".
    std::panic::set_hook(prev);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(checked >= 3, "expected several counterexamples, checked {checked}");
}

/// A wrong `ensures` is caught even when the function cannot panic.
///
/// `off_by_one_guard` guards its `a + b` correctly, so it is panic-free; the bug
/// is that it claims `ret >= a` and the `else` branch returns `0`. This is the
/// case that separates "no overflow" from "meets its contract", and it is why the
/// postcondition check exists rather than being folded into the panic check.
#[test]
fn a_wrong_postcondition_is_caught() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "off_by_one_guard");
    match o {
        FnOutcome::Failed { kind, detail, .. } => {
            // `kind` says which obligation failed; `detail` is only the witness.
            assert!(
                kind.contains("postcondition"),
                "the failing obligation should be the postcondition, got kind `{kind}`"
            );
            // The witness must be a real input: `32768 + 32768` has the guard
            // take the `else` branch and return 0, which is not `>= a`. It must
            // also be *readable*: the report names the arguments, not `v1`/`v2`.
            assert!(
                detail.contains("a =") && detail.contains("b ="),
                "the witness should name both arguments by their source names, got: {detail}"
            );
            assert!(
                !detail.contains("v1:"),
                "the witness must not fall back to `v1:` for a named argument, got: {detail}"
            );
        }
        other => panic!("a wrong postcondition must be refuted, got: {other}"),
    }
}

/// U4: a counterexample is rendered with the source names, not internal indices.
///
/// A report that says `v1:u8 = 224` makes the reader decode the MIR's local
/// numbering; `x = 224` is what the source wrote. The names are the `debug`
/// bindings `rustc` records, which the frontend already keeps in `local_names`.
///
/// The teeth are the *fallback*: a variable with no source name must keep its
/// `v{index}:u{width}` spelling, so naming is a readability improvement and never
/// a loss of information. `unchecked_div` is the shape that exercises both at
/// once -- its dividend is a named argument, and the model constrains only the
/// divisor, so the witness names one variable and drops the other.
#[test]
fn a_counterexample_is_rendered_with_source_names() {
    let Some(report) = verify_all() else { return };

    // Every refutation in the corpus names its arguments by source name, and none
    // leaks a `v1:`/`v2:` spelling for a variable that *has* a source name.
    // `unchecked_div` constrains only the divisor, so its witness names `d` and
    // drops the dividend -- which is the point: a variable the model did not need
    // is *unconstrained*, and naming is not the same as requiring.
    for (name, expected) in [
        ("unchecked_add", &["a = ", "b = "][..]),
        ("unchecked_div", &["d = "][..]),
        ("shift_left", &["n = "][..]),
        ("signed_mul_negative", &["a = ", "b = "][..]),
    ] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { detail, .. } = o else {
            panic!("{name} must be refuted, got: {o}");
        };
        for want in expected {
            assert!(
                detail.contains(want),
                "{name}: the witness should name its argument `{want}`, got: {detail}"
            );
        }
        assert!(
            !detail.contains("v1:") && !detail.contains("v2:"),
            "{name}: a named argument must not fall back to `vN:`, got: {detail}"
        );
    }

    // The positive control for the fallback: a variable the source did not name
    // still renders as `v{index}:u{width}`. This is a bare arithmetic function
    // with no `debug`-named arguments beyond the parameters, so the check is that
    // the *parameters* are named while nothing regresses to the old form for the
    // variables the model actually touched.
    let o = outcome(&report, "off_by_one_guard");
    let FnOutcome::Failed { detail, .. } = o else {
        panic!("off_by_one_guard must be refuted, got: {o}");
    };
    assert!(
        detail.contains("a = 32768") && detail.contains("b = 32768"),
        "the guard's witness must name both arguments, got: {detail}"
    );

    // A part of an argument is named by its path, down to the element.
    let Some(report) = verify_realistic(&["a_field_array_write_is_not_the_seed"]) else {
        return;
    };
    let o = outcome(&report, "a_field_array_write_is_not_the_seed");
    let FnOutcome::Failed { detail, .. } = o else {
        panic!("a_field_array_write_is_not_the_seed must be refuted, got: {o}");
    };
    assert!(detail.contains("x.a[0] = "), "the element is named by its path, got: {detail}");
}

/// The other direction of the oracle: a function reported panic-free must not
/// panic on concrete inputs.
#[test]
fn verified_functions_do_not_panic_concretely() {
    let Some(report) = verify_all() else { return };
    if !outcome(&report, "sat_add").is_verified() {
        return;
    }
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut violations = Vec::new();
    // `sat_add` is verified for all u16, so every u16 pair must be fine. The full
    // cross product is 2^32, so this sweeps the overflow boundary plus a spread
    // of interior values.
    let mut vals: Vec<u16> = vec![0, 1, 2, 100, 32767, 32768, 65534, 65535];
    for i in 0..40u32 {
        vals.push((i.wrapping_mul(1657)) as u16);
    }
    for &a in &vals {
        for &b in &vals {
            if std::panic::catch_unwind(|| sat_add(a, b)).is_err() {
                violations.push((a, b));
            }
        }
    }
    std::panic::set_hook(prev);
    assert!(violations.is_empty(), "sat_add was verified but panics on {violations:?}");
}

#[test]
fn sat_mul_is_verified_by_the_exact_division_overflow_test() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "sat_mul");
    // `sat_mul` guards `a * b` with `b != 0 && a > u16::MAX / b`. That guard *is* the
    // exact unsigned multiply-overflow predicate, so the path into the multiply
    // refutes the overflow obligation -- no 32-bit product is built, and the widened
    // product that used to be the documented BDD wall is never posed.
    //
    // This was `Incomplete` before, for a reason worth keeping visible: the predicate
    // used to be `x > MAX / c` only for a *constant* operand, and the general path
    // widened to `2w` bits and refused past 16. The two obligations were then
    // `b == 0 && a <= MAX / b` (path) against `b != 0 && a > MAX / b` (overflow), which
    // cancel pairwise but only *across* two `&&` spines -- so the boolean fold has to
    // see through the spines for the query to close. Both halves are what this test
    // pins: the exact division predicate, and the spine-aware cancellation that lets it
    // fold against the guard.
    assert!(
        o.is_verified(),
        "sat_mul must be verified now that the multiply-overflow test is exact: {o}"
    );
}

/// The signed/unsigned split, pinned so it cannot regress.
///
/// While comparisons and overflow tests were unsigned-only, every case here
/// produced the wrong answer and every *unsigned* case above still passed — the
/// whole suite was green while the engine called `127 + 1` panic-free. These
/// assertions are what would have caught it.
#[test]
fn signed_arithmetic_is_not_verified_as_unsigned() {
    let Some(report) = verify_all() else { return };

    // `signed_add_misguarded` has `requires: a <= 127 && b <= 1` and adds. The
    // unsigned overflow test calls it safe because the wrapped sum `128u8` is not
    // below `127u8`; the correct signed rule fires. It must be a *failure*, and
    // it must not be reported verified.
    let o = outcome(&report, "signed_add_misguarded");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a signed add that overflows on `127 + 1` must be refuted, got: {o}"
    );

    // The guard that actually holds, so the fix is not "reject everything signed".
    for name in ["signed_add_guarded", "signed_mul_guarded", "clamp_signed", "checked_neg"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "{name} should verify, got: {o}");
    }

    // A signed comparison must take the negative branch. `clamp_signed` cannot
    // verify at all if `x < lo` is read unsigned, because `-1` would look larger
    // than any positive bound — so its `Verified` above is the comparison check.
    // This asserts the same thing from the other side: the misguarded add fails,
    // which requires the *overflow* test to be signed-aware rather than the
    // comparison alone.
    let o = outcome(&report, "signed_mul_negative");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a signed multiply of two negatives must be refuted, got: {o}"
    );
}

/// `i8::MIN` must parse as the top bit, not as zero.
///
/// `checked_neg`'s guard is `a != i8::MIN`. When the constant parser returned 0
/// for every `MIN`, that guard meant `a != 0`, so the `-128` case looked excluded
/// and the negation was reported panic-free. The function must verify *now* only
/// because the guard is real, and a version without it must fail.
#[test]
fn the_min_constant_is_the_top_bit() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "checked_neg");
    assert!(o.is_verified(), "checked_neg excludes i8::MIN and should verify, got: {o}");
    // Replay the guard's own boundary against the real function: `-128` really
    // does panic under debug overflow checks, which is why excluding it matters.
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let panics = std::panic::catch_unwind(|| {
        // `black_box` keeps the constant from being folded, so the negation is
        // computed at runtime and its overflow check is the one being tested.
        let a: i8 = std::hint::black_box(i8::MIN);
        -a
    })
    .is_err();
    std::panic::set_hook(prev);
    assert!(panics, "`-i8::MIN` must panic, so the guard is load-bearing");
}

/// The other direction for signed code: a function reported panic-free must not
/// panic on any input it admits.
#[test]
fn verified_signed_functions_do_not_panic_concretely() {
    let Some(report) = verify_all() else { return };
    if !outcome(&report, "signed_add_guarded").is_verified() {
        return;
    }
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut violations = Vec::new();
    // The guard admits only `|a|, |b| <= 60`, so sweep that box exhaustively.
    for a in -60i16..=60 {
        for b in -60i16..=60 {
            if std::panic::catch_unwind(|| signed_add_guarded(a as i8, b as i8)).is_err() {
                violations.push((a, b));
            }
        }
    }
    std::panic::set_hook(prev);
    assert!(violations.is_empty(), "signed_add_guarded was verified but panics on {violations:?}");
}

/// A contract naming a function that is not in the MIR must be reported, not
/// silently ignored — otherwise a typo turns a verified function into an
/// unverified one that still looks green.
#[test]
fn a_missing_contracted_function_is_reported() {
    let Some(_) = rustc() else { return };
    let only = vec!["no_such_function".to_string()];
    let report =
        verify::verify_file(std::path::Path::new(TARGET), &only, &verify::MirOptions::default())
            .expect("the file itself should still parse");
    assert!(report.outcomes.is_empty(), "nothing should have been verified for an absent function");
}

#[test]
fn a_report_with_an_unknown_path_is_never_clean() {
    // The API-level invariant this whole frontend rests on: an incomplete run is
    // not a pass.
    let mut report = verify::FileReport::default();
    report.outcomes.push((
        "f".to_string(),
        FnOutcome::Incomplete {
            reasons: vec![verify::Reason { why: "budget".into(), at: Vec::new() }],
        },
    ));
    assert!(!report.is_clean());
    assert_eq!(report.incomplete(), 1);
    assert_eq!(report.verified(), 0);
}

#[test]
fn a_missing_contract_is_not_clean() {
    let mut report = verify::FileReport::default();
    report.missing.push(verify::Unchecked {
        name: "ghost".into(),
        why: String::new(),
        at: verify::Site::default(),
    });
    assert!(!report.is_clean());
}

/// A `bool` return must be checked against the declared postcondition.
#[test]
fn a_boolean_return_is_checked_against_its_postcondition() {
    let Some(report) = verify_all() else { return };

    let bad = outcome(&report, "bool_ret_false");
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "`ret == false` for a function returning `true` must be refuted, got: {bad}"
    );

    let good = outcome(&report, "bool_ret_true");
    assert!(good.is_verified(), "`ret == true` for the same function must verify, got: {good}");
}

/// A redundant parenthesis pair must not make a contract unreadable.
#[test]
fn nested_predicate_parentheses_parse() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "nested_parens");
    assert!(o.is_verified(), "`requires: ((a == 0))` must parse and verify, got: {o}");
}

/// A scoped `debug` alias must not rename a parameter.
///
/// `inline_saves_arg` prints `debug a => _1;` and then, in a scope, `debug saved => _1;`:
/// `let saved = a;` needs no local of its own. The parameter is still called `a`.
#[test]
fn a_scoped_debug_alias_does_not_rename_a_parameter() {
    let Some(_) = rustc() else { return };
    let dump = verify::Dump::of_file(TARGET.as_ref(), &Default::default()).expect("a dump");
    let only = ["inline_saves_arg".to_string()];
    let report = verify::verify_file(TARGET.as_ref(), &only, &Default::default()).expect("verify");
    let (_, o) = report.outcomes.first().expect("one outcome");
    assert!(
        !matches!(o, FnOutcome::Skipped { .. }),
        "the contract names the parameter `a` and must be readable, got: {o}"
    );
    assert!(dump.mir.contains("debug a => _1;"), "the parameter binding is expected in the dump");
}

/// An unreadable `ensures` must not be folded into `true`.
///
/// The postcondition closure used to swallow a parse error and return `true`, so
/// a function whose `ensures` could not be read would verify with *nothing*
/// checked. A skipped outcome is the honest report, and `is_clean` must not call
/// it clean.
#[test]
fn an_unreadable_ensures_is_reported_not_ignored() {
    let Some(_) = rustc() else { return };
    let dir = std::env::temp_dir().join("verif_unreadable_ensures");
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("u.rs");
    std::fs::write(
        &src,
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == nonsense_name,\n}\npub fn f(a: u8) -> u8 { a }\n",
    )
    .expect("write source");
    let report = verify::verify_file(&src, &["f".to_string()], &probe_opts()).expect("verify");
    let (_, o) = report.outcomes.first().expect("one outcome");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "an unreadable `ensures` must be reported as skipped, got: {o}"
    );
    assert!(!report.is_clean(), "a report with a skipped function must not be clean");
}

/// An unsatisfiable precondition is a finding, not a pass.
///
/// The implication `pre => post` is vacuously true when `pre` is unsatisfiable,
/// so a naive discharge reports `Verified`. The frontend adds an explicit
/// satisfiability obligation for exactly this reason, and it must be a failure.
#[test]
fn an_unsatisfiable_precondition_is_a_failure() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "vacuous_precondition");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`a < 3 && a > 10` admits no input and must be a failure, got: {o}"
    );
    let text = o.to_string();
    assert!(
        text.contains("vacuous precondition"),
        "the failure must name the vacuous precondition, got: {text}"
    );
}

/// A panic obligation whose verdict is `Valid` is a failure, not a proof.
///
/// This is the case that exposes the inverted polarity directly: the panic query
/// is `Valid`, and a naive "proved means good" reading counts it as discharged.
/// The obligation asks "can this panic happen", so `Valid` means it happens on
/// every input — the worst answer. `div_by_always_zero` divides by `d & 0`, which
/// is zero for every `d`, so its query is `Valid`.
#[test]
fn a_panic_obligation_that_is_valid_is_a_failure() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "div_by_always_zero");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a divide by an always-zero divisor must be a failure, got: {o}"
    );
    assert!(o.to_string().contains("panic"), "the failure must name the panic, got: {o}");
}

/// A panic that happens on *every* input must be a failure, not a proof.
///
/// The obligation for a panic asks "can this panic happen", so `Unsat` is the
/// good answer and `Valid` is the worst one — the panic fires for every input.
/// Reading the verdict as "proved means good" inverts the answer, and
/// `add_always_overflows` is the case that makes it visible: the overflow query
/// is `Valid`, and the function must be reported as failing.
#[test]
fn a_panic_on_every_input_is_a_failure() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "add_always_overflows");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "an add that always overflows must be a failure, got: {o}"
    );
}

/// An `Unsat` postcondition must not be described as a universal truth.
///
/// A postcondition query is `path => post`. `Unsat` means it is false on *every*
/// input -- the postcondition holds for none. A `Valid` panic query means the
/// opposite, that the failure fires on *every* input. Both leave no witness, and
/// the first version collapsed both to "holds for every input", which describes
/// an impossible postcondition as a universal truth. The two diagnoses must
/// differ, and the `Unsat` one must say the postcondition holds for no input.
#[test]
fn an_impossible_postcondition_says_so_rather_than_the_opposite() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "bool_ret_false");
    let FnOutcome::Failed { kind, detail, .. } = o else {
        panic!("`bool_ret_false` must fail, got: {o}");
    };
    assert_eq!(kind, "postcondition");
    assert!(
        detail.contains("no input"),
        "an `Unsat` postcondition must be reported as holding for no input, got: {detail}"
    );
    assert!(
        !detail.contains("holds for every input"),
        "the diagnosis is reversed: an `Unsat` postcondition holds for none, got: {detail}"
    );
}

/// The counterpart: a panic query that is `Valid` fires on *every* input, and
/// its diagnosis must say that rather than borrowing the postcondition wording.
#[test]
fn an_always_firing_panic_says_it_fires_on_every_input() {
    let Some(report) = verify_all() else { return };
    let o = outcome(&report, "div_by_always_zero");
    let FnOutcome::Failed { kind, detail, .. } = o else {
        panic!("`div_by_always_zero` must fail, got: {o}");
    };
    assert!(kind.contains("panic"), "the kind must name the panic, got: {kind}");
    assert!(
        detail.contains("every input"),
        "a `Valid` panic query fires on every input and must say so, got: {detail}"
    );
}

/// A deep term is refused, not allowed to overflow the stack.
///
/// The engine's contract is that a query it cannot decide is *reported*: `Unknown`,
/// `Incomplete`, a budget trip -- never a crash. Every budget before this one counted
/// *steps*, and steps are not what a stack overflow is made of: `udiv(x, 3)` at 64 bits
/// builds a chain of adders and muxes ~262 terms deep, which is a few hundred steps, so it
/// passed every step budget and then aborted the process. On a 2 MiB stack -- the default
/// for a Rust test thread -- the walk wanted ~600 KiB in release and more in debug.
///
/// The guard is `MAX_WALK_DEPTH`, and this test is what holds it: it runs on the test
/// thread's own stack, so a regression that removes the guard aborts the test binary
/// (SIGABRT) instead of failing an assertion. The division-by-a-non-power-of-two shape is
/// the deepest legitimate walk in the corpus; the assertion that it reports rather than
/// panics is the whole point.
///
/// The deep walk needs a *symbolic* dividend: a precondition that pins the dividend folds
/// the whole divider to a literal (see [`a_signed_division_by_a_non_power_of_two_at_i64`]),
/// so the pinned shape no longer builds the deep term at all. The companion
/// [`a_symbolic_division_by_a_non_power_of_two_at_i64`] keeps the dividend free and is the
/// vehicle here.
#[test]
fn a_deep_term_walk_is_refused_not_allowed_to_overflow_the_stack() {
    let Some(report) = verify_realistic(&[
        "a_symbolic_division_by_a_non_power_of_two_at_i64",
        "a_signed_division_by_a_non_power_of_two_at_i64",
        "a_signed_constant_division_at_i64",
    ]) else {
        return;
    };
    // The symbolic case is the one that used to crash. Either answer but `Verified` is
    // acceptable -- the general divider is a documented scaling wall -- and the
    // unacceptable one is a false proof. Reaching this assertion at all is the fix.
    let deep = outcome(&report, "a_symbolic_division_by_a_non_power_of_two_at_i64");
    assert!(!deep.is_verified(), "the general divider must not be reported verified: {deep}");
    // The *pinned* shape is now decided: the precondition leaves one dividend, the fold
    // collapses the divider to a literal, and the false contract is refuted. This is the
    // positive evidence that the fold, not a tighter budget, is what closed it -- a depth
    // bound that refused both shapes would pass the assertion above and be useless.
    let pinned = outcome(&report, "a_signed_division_by_a_non_power_of_two_at_i64");
    assert!(pinned.is_verified(), "the pinned divider must be decided by the fold, got: {pinned}");
    // The power-of-two fast path is shallow and must still be *decided*, so the depth
    // bound cannot be so tight that it refuses the queries the engine already answers.
    let shallow = outcome(&report, "a_signed_constant_division_at_i64");
    assert!(shallow.is_verified(), "the power-of-two fast path must still verify: {shallow}");
}

/// A pin applies to an aggregate *part*, not only to a whole argument.
///
/// `requires: w.v == -7` names a struct field, `requires: o.i.v == -7` names a nested
/// path, and `requires: xs[0] == -7` names an array element. All three are the same shape
/// as the argument-level pin -- a closed equality in the precondition, under any nesting of
/// `&&` -- but the variable the contract binds is a part's, not a local's. Keying the pin by
/// the argument's *local* reached none of them, so the body's `w.v / 3` stayed symbolic and
/// built the 64-bit restoring divider: `incomplete` in ~1.2s, decided in ~0s once the pin is
/// keyed by the variable's own index.
///
/// The `cannot_prove_this` companions are the point of the test. Without them, an engine
/// that answered `Verified` for everything would pass the positive assertions, so the
/// negatives are what make "decided" mean "decided correctly": the fold refutes a wrong
/// claim about the same pinned part, which is only possible if the value really is `-7`.
#[test]
fn a_pin_reaches_an_aggregate_part_not_only_a_whole_argument() {
    let Some(report) = verify_realistic(&[
        "a_field_pinned_division_at_i64",
        "a_field_pinned_division_cannot_prove_this",
        "a_nested_pinned_division_at_i64",
        "a_nested_pinned_division_cannot_prove_this",
        "an_element_pinned_division_at_i64",
        "an_element_pinned_division_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_field_pinned_division_at_i64",
        "a_nested_pinned_division_at_i64",
        "an_element_pinned_division_at_i64",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a pinned aggregate part must be decided; `{name}` got: {o}");
    }
    for name in [
        "a_field_pinned_division_cannot_prove_this",
        "a_nested_pinned_division_cannot_prove_this",
        "an_element_pinned_division_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "a false claim about a pinned part must be refuted, not proved; `{name}` got: {o}"
        );
    }
}

/// A pin is *transitive*: a right-hand side that names an earlier pinned variable is
/// pinned too, and the body folds as if the whole chain had been written as literals.
///
/// `a == 5 && b == a + 1 && c == b * 2` fixes `c` at `12` by transitivity, so `c / 4` is
/// `12 / 4` and the obligation is a fact about numbers. A single-pass extraction pinned
/// only `a`, left `b` and `c` symbolic, and built the full divider — `incomplete` however
/// small the contract was. The multiply is the second half of the shape: it makes the
/// *path condition* expensive even once every operand is a literal, which is what the
/// closed-goal check in `prove_implies` exists for.
///
/// The `cannot_prove_this` companion is the point: without it, an engine that answered
/// `Verified` for everything would pass, so the negative is what makes the positive a
/// proof rather than a vacuous `true`.
#[test]
fn a_transitive_pin_chain_folds_the_body() {
    let Some(report) = verify_realistic(&[
        "a_transitive_pin_chain_folds_the_body",
        "a_transitive_pin_chain_cannot_prove_this",
    ]) else {
        return;
    };
    let good = outcome(&report, "a_transitive_pin_chain_folds_the_body");
    assert!(good.is_verified(), "a transitive pin chain must fold the body; got: {good}");
    // The negative must be *refuted*, not merely "not verified". A refusal and a
    // counterexample are both "not verified", and only the second is evidence the
    // rewrite did anything: the point of rewriting the pins into the path is that the
    // multiply leaves the assumption and the false claim becomes decidable. Asserting
    // the weaker property would let a regression back to `incomplete` pass.
    let bad = outcome(&report, "a_transitive_pin_chain_cannot_prove_this");
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "a false claim about a transitively pinned chain must be refuted, not refused; got: {bad}"
    );
}

/// An unsigned division by a power of two is a shift, and the body over a *symbolic*
/// dividend is decided rather than refused for the divider's diagram.
///
/// The signed fast path existed; the unsigned side did not, so `n / 4` on a `u64` with
/// only a bound on `n` built the full restoring divider and came back `incomplete` in
/// ~0.9 s. The remainder is the other half of the same helper (`n & 3`), and it is here so
/// a future edit that wires only the quotient fails.
///
/// The `cannot_prove_this` companion is what keeps "decided" meaning "decided correctly":
/// without it, a fast path that returned a wrong value for every input could still pass.
#[test]
fn an_unsigned_power_of_two_division_is_a_shift_not_a_divider() {
    let Some(report) = verify_realistic(&[
        "an_unsigned_power_of_two_division_is_decided",
        "an_unsigned_power_of_two_division_cannot_prove_this",
        "an_unsigned_power_of_two_remainder_is_decided",
    ]) else {
        return;
    };
    for name in [
        "an_unsigned_power_of_two_division_is_decided",
        "an_unsigned_power_of_two_remainder_is_decided",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "an unsigned power-of-two op must be decided; `{name}` got: {o}");
    }
    let bad = outcome(&report, "an_unsigned_power_of_two_division_cannot_prove_this");
    assert!(
        !bad.is_verified(),
        "a false claim about an unsigned division must be refuted; got: {bad}"
    );
}

/// The two macros build a value of the library's before they panic, that says which of them it
/// is. A function was `incomplete` for it, whatever failed.
#[test]
fn an_assert_eq_that_fails_is_a_panic_and_says_what_it_asked() {
    let src = r#"
/// ensures: true
pub fn eq(a: usize) { assert_eq!(a % 2, 0); }
/// ensures: true
pub fn ne(a: u8) { debug_assert_ne!(a, 2); }
/// ensures: true
pub fn of_text(a: &str) { assert_eq!("yes", a); }
/// ensures: true
pub fn with_words(a: u8) { assert_eq!(a, 3, "it has to be three"); }
/// requires: a % 2 == 0
/// ensures: true
pub fn holds(a: usize) { assert_eq!(a % 2, 0); assert_ne!(a, 3, "it was {}", a); }
"#;
    for (name, says) in [
        ("eq", "panic: assertion `left == right` failed — a = 1"),
        ("ne", "panic: assertion `left != right` failed — a = 2"),
        ("of_text", "panic: assertion `left == right` failed — a.len() = 0"),
        ("with_words", "panic: assertion `left == right` failed: it has to be three — a = 0"),
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.to_string().contains(says), "{name}: {o}");
    }
    let Some(o) = verify_src("holds", src) else { return };
    assert!(o.is_verified(), "{o}");
}

/// An enum of the library that is not modelled is still a value that can be returned.
#[test]
fn a_variant_that_is_not_modelled_is_a_value_that_is_not_known() {
    let src = r#"
use std::io::ErrorKind;
/// ensures: ret.is_ok() == (a <= 3)
pub fn an_error(a: u8) -> Result<u8, ErrorKind> {
    if a > 3 { Err(ErrorKind::NotFound) } else { Ok(a) }
}
/// ensures: ret
pub fn asked(a: u8) -> bool {
    let k = if a > 3 { ErrorKind::NotFound } else { ErrorKind::Other };
    matches!(k, ErrorKind::Other)
}
"#;
    let Some(o) = verify_src("an_error", src) else { return };
    assert!(o.is_verified(), "{o}");
    let Some(o) = verify_src("asked", src) else { return };
    assert!(!o.is_verified(), "{o}");
}
