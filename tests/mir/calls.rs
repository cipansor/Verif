//! Calls: inlining, contracts, induction, and method resolution.

use crate::support::{
    outcome, pick, verify_all, verify_all_outcomes, verify_all_src, verify_realistic, verify_src,
};
use verif::mir::verify::FnOutcome;

/// An inlined call must not hand the caller the callee's locals.
///
/// Both functions have the same shape — save an argument, call something, return
/// the saved value — and differ only in the postcondition. The correct one must
/// verify and the false one must be refuted. If the caller's environment is not
/// restored, the continuation reads the callee's `_1` (holding `b`), so both
/// would verify.
#[test]
fn an_inlined_call_does_not_clobber_the_caller() {
    let Some(report) = verify_all() else { return };

    let good = outcome(&report, "inline_saves_arg");
    assert!(good.is_verified(), "returning the caller's saved argument must verify, got: {good}");

    let bad = outcome(&report, "inline_clobber_would_pass");
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "`ret == b` is false for `inline_clobber_would_pass` and must be refuted, got: {bad}"
    );
}

/// A method is inlined by its *last* path component plus its receiver's type,
/// because rustc defines an inherent method as `<impl at file:line:col>::set_lo`
/// but calls it as `Config::set_lo`; a shared tail is disambiguated by the type
/// rather than guessed at.
///
/// Before the tail match, a call to any method was "unmodelled function", so a
/// method's write through `&mut self` was invisible to its caller. The tripwire
/// pins the other direction: `twist` is both a method and a free function here, so
/// the tail alone names two bodies. The call `w.twist(5)` names the receiver's
/// type, so it resolves to `Widget::twist`; inlining the free function instead
/// would write through the wrong shape and *prove* a false contract, so the
/// resolution must pick the method and refute the claim.
#[test]
fn a_method_is_inlined_by_its_tail_and_a_shared_tail_resolves_by_type() {
    let Some(report) = verify_realistic(&[
        "a_method_write_reaches_the_caller",
        "a_method_write_cannot_prove_this",
        "a_method_read_modify_write",
        "a_method_leaves_its_sibling",
        "a_stale_sibling_cannot_prove_this",
        "an_ambiguous_method_tail_cannot_prove_this",
        "a_generic_method",
        "an_associated_fn_and_builder_chain",
        "a_trait_method",
        "a_tuple_struct_read_method",
        "a_method_with_an_argument",
        "a_reborrow_target_reaches_the_caller",
        "a_stale_reborrow_cannot_prove_this",
        "a_tuple_component_target_reaches_the_caller",
        "a_stale_tuple_component_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_method_write_reaches_the_caller",
        "a_method_read_modify_write",
        "a_method_leaves_its_sibling",
        // The shapes a method can take: a generic receiver, an associated function
        // feeding a `&mut self` builder that returns `&mut Self`, a trait method,
        // and a `&self` read (on a tuple struct, and with an argument).
        "a_generic_method",
        "an_associated_fn_and_builder_chain",
        "a_trait_method",
        "a_tuple_struct_read_method",
        "a_method_with_an_argument",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a method write must reach its caller; got: {o}");
    }
    for name in ["a_method_write_cannot_prove_this", "a_stale_sibling_cannot_prove_this"] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale caller value must not prove this false contract; got: {o}"
        );
    }
    // A reborrow (`&mut *r`) and a tuple component (`&mut t.0`) are sub-place targets
    // too, and both land on the caller's storage.
    for name in
        ["a_reborrow_target_reaches_the_caller", "a_tuple_component_target_reaches_the_caller"]
    {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a sub-place target must reach the caller; got: {o}");
    }
    for name in ["a_stale_reborrow_cannot_prove_this", "a_stale_tuple_component_cannot_prove_this"]
    {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale caller value must not prove this false contract; got: {o}"
        );
    }
    // The tail `twist` is shared by `Widget::twist` and a free `twist`, but the
    // call `w.twist(5)` names its receiver's type, so the resolver picks the
    // method by that type rather than by the tail alone. Answering it from the
    // free function -- which writes through a `&mut u8` -- would *prove* this
    // false contract; the correct body sets `w.v = 5`, so the postcondition is
    // refuted. Refuted is the evidence the right body was chosen.
    let o = outcome(&report, "an_ambiguous_method_tail_cannot_prove_this");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a shared method tail must resolve to the receiver's own body and refute \
         the false contract, not prove it; got: {o}"
    );
}

/// A callee's contract is never taken on faith: its body is inlined, so a lying
/// `ensures` cannot be inherited by a caller, and a vacuous `requires` cannot be
/// used to assume a false postcondition.
///
/// This is the soundness property with the largest blast radius -- assuming a
/// callee's postcondition is the canonical way a modular verifier proves a false
/// contract -- so it is pinned directly rather than left implied by the absence of
/// a bug report. The recursion cases are the same property under the inductive
/// hypothesis, where an unguarded assumption is easiest to make.
#[test]
fn a_callee_contract_is_never_assumed() {
    let Some(report) = verify_realistic(&[
        "a_helper_whose_contract_is_false",
        "a_caller_of_a_lying_helper_cannot_prove_this",
        "a_caller_of_a_lying_helper_knows_the_truth",
        "a_call_that_violates_a_precondition_is_not_checked",
        "a_call_that_divides_by_zero_cannot_prove_this",
        "a_vacuous_helper_whose_postcondition_is_false",
        "a_caller_inheriting_a_vacuous_lie_cannot_prove_this",
        "a_caller_of_a_vacuous_helper_knows_the_truth",
        "a_recursive_contract_that_is_false_cannot_prove_this",
        "a_mutual_lie_a_cannot_prove_this",
        "a_mutual_lie_b_cannot_prove_this",
        "an_invariant_false_on_entry_cannot_prove_this",
        "an_invariant_not_preserved_cannot_prove_this",
    ]) else {
        return;
    };

    // The two entries that must verify are the *honest* directions: they are what
    // proves the shapes above are decidable at all, rather than undecided for a
    // reason that happens to look safe.
    for name in [
        "a_caller_of_a_lying_helper_knows_the_truth",
        "a_caller_of_a_vacuous_helper_knows_the_truth",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "the honest direction must verify; `{name}` got: {o}");
    }

    // A callee's `requires` is not an obligation at the call site -- the body is
    // inlined instead -- so this one verifies, and that is the honest answer rather
    // than a false proof: the helper returns its argument whatever it is. Pinning it
    // makes the *choice* visible instead of accidental.
    let unchecked = outcome(&report, "a_call_that_violates_a_precondition_is_not_checked");
    assert!(
        unchecked.is_verified(),
        "a callee precondition is not a call-site obligation; expected verified, got: {unchecked}"
    );

    for name in [
        "a_helper_whose_contract_is_false",
        "a_caller_of_a_lying_helper_cannot_prove_this",
        "a_call_that_divides_by_zero_cannot_prove_this",
        "a_vacuous_helper_whose_postcondition_is_false",
        "a_caller_inheriting_a_vacuous_lie_cannot_prove_this",
        "a_recursive_contract_that_is_false_cannot_prove_this",
        "a_mutual_lie_a_cannot_prove_this",
        "a_mutual_lie_b_cannot_prove_this",
        "an_invariant_false_on_entry_cannot_prove_this",
        "an_invariant_not_preserved_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "an assumed callee contract, an unchecked induction, or a vacuous \
             precondition must not prove this; `{name}` got: {o}"
        );
    }
}

/// A callee's 128-bit local is invisible to the *root's* width guard, and the
/// callee's body is executed by the inliner: `ryu`'s `mul_shift_all_64` calls
/// `mul_shift_64`, whose `m as u128` panicked the whole run in `smt::truncate`.
/// A panic is not a refusal, so the call is refused instead.
#[test]
fn an_inlined_callee_with_a_128_bit_local_is_refused_not_panicked() {
    let src = "\nfn wide(m: u64) -> u64 {\n    let b = m as u128 * 3;\n    b as u64\n}\n\
               /// requires: true\n\
               /// ensures: ret >= 1\n\
               pub fn caller(m: u64) -> u64 { wide(m) + 1 }\n";
    let Some(t) = verify_src("caller", src) else { return };
    assert!(
        matches!(&t, FnOutcome::Incomplete { .. }),
        "an inlined 128-bit local is a refusal, not a crash and not a proof: {t}"
    );
    let detail = format!("{t}");
    assert!(
        detail.contains("64-bit engine") || detail.contains("wider than"),
        "the refusal names the width: {detail}"
    );
}

/// A recursive function is proved by induction, not by unrolling.
///
/// The self-call is answered by the function's own contract: its precondition is
/// proved of `n - 1`, the `decreases:` measure is proved to shrink, and the
/// postcondition is assumed for the result. The base case is proved by the body,
/// which is what makes the induction well-founded rather than circular.
///
/// Before `decreases:` existed, this function hit `DEFAULT_INLINE_DEPTH` and came
/// back `Incomplete`, so a proof here is the whole point of the feature.
#[test]
fn a_recursive_function_is_proved_by_its_decreases_measure() {
    let Some(report) = verify_realistic(&["a_recursive_identity"]) else { return };
    let o = outcome(&report, "a_recursive_identity");
    assert!(
        o.is_verified(),
        "a recursive function with a decreasing measure must be proved by induction, got: {o}"
    );
}

/// The inductive assumption must not rescue a body that is simply wrong.
///
/// `a_recursive_lie_cannot_prove_this` has `a_recursive_identity`'s contract but a
/// body that returns `n + 1` in the recursive case. If the postcondition were
/// assumed at the base case too -- or if the `return` obligations were skipped --
/// it would come back `verified`, which is a false proof. It must be a definite
/// failure, with a counterexample.
#[test]
fn a_recursive_body_that_does_not_establish_its_postcondition_is_refuted() {
    let Some(report) = verify_realistic(&["a_recursive_lie_cannot_prove_this"]) else { return };
    let o = outcome(&report, "a_recursive_lie_cannot_prove_this");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a recursive body that breaks its postcondition must fail, got: {o}");
    };
    assert_eq!(kind, "postcondition", "got: {o}");
}

/// An assumption with no decreasing measure is circular, so it must be refused.
///
/// `a_recursive_call_that_does_not_decrease_cannot_prove_this` calls itself on the
/// same `n`. Its precondition and postcondition are both true of the body, so
/// nothing but the measure check stands between it and a false proof. It must not
/// verify.
#[test]
fn a_recursive_call_without_a_decreasing_measure_is_not_assumed() {
    let Some(report) =
        verify_realistic(&["a_recursive_call_that_does_not_decrease_cannot_prove_this"])
    else {
        return;
    };
    let o = outcome(&report, "a_recursive_call_that_does_not_decrease_cannot_prove_this");
    assert!(
        !o.is_verified(),
        "an induction without a decreasing measure must not be assumed, got: {o}"
    );
}

/// The recursive call's *precondition* is an obligation, not a formality.
///
/// `a_recursive_call_out_of_range_cannot_prove_this` has `requires: n <= 3` and
/// calls itself on `n + 1`, leaving that range. Proving the precondition at the
/// call is what keeps the induction hypothesis applicable only where the contract
/// holds; without it the postcondition would be assumed for an input the function
/// never promised anything about.
#[test]
fn a_recursive_call_must_satisfy_its_own_precondition() {
    let Some(report) = verify_realistic(&["a_recursive_call_out_of_range_cannot_prove_this"])
    else {
        return;
    };
    let o = outcome(&report, "a_recursive_call_out_of_range_cannot_prove_this");
    assert!(
        !o.is_verified(),
        "a recursive call that violates its own precondition must not be assumed, got: {o}"
    );
}

/// A contract on an *inherent method* is resolved, and its postcondition is
/// actually checked.
///
/// The MIR dump names a method's body `<impl at FILE:L:C: L:C>::bump`, but the
/// source scanner keys the contract by the bare `bump`. Resolving only the exact
/// dump name matched nothing, and a missing contract is not a refusal:
/// `verify_function` derives `requires` and `ensures` from it, so the method was
/// checked against `true` and *no* postcondition and came back `verified` with
/// **zero obligations**. The obligation count is the load-bearing part of this
/// assertion -- a fix that merely matched the name but skipped the body would
/// still report `Verified`, and only the count catches that.
#[test]
fn a_contract_on_an_inherent_method_is_resolved_and_checked() {
    let Some(report) = verify_realistic(&["bump"]) else { return };
    let o = outcome(&report, "bump");
    let FnOutcome::Verified { obligations, .. } = o else {
        panic!("a method whose contract holds must verify, got: {o}");
    };
    assert!(
        *obligations > 0,
        "the method's postcondition must be checked, not silently dropped; got {obligations} \
         obligation(s)"
    );
}

/// The false direction: a method whose postcondition the body does not establish
/// must be refuted, never `verified`.
///
/// `bump_cannot_prove_this` has `bump`'s body but demands `ret == self.n + 2`, so
/// the claim is false on every input. Before the tail resolution this was
/// `Verified { obligations: 0 }` -- a false proof, because the contract never
/// reached the checker. The failure kind is pinned to the postcondition so a fix
/// that refused the method for an unrelated reason cannot pass this.
#[test]
fn a_contract_on_an_inherent_method_that_is_false_is_refuted() {
    let Some(report) = verify_realistic(&["bump_cannot_prove_this"]) else { return };
    let o = outcome(&report, "bump_cannot_prove_this");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a method whose postcondition is false must fail, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

// ---------------------------------------------------------------------------
// Frontend soundness regressions (F1-F4)
//
// Each of these four was a confirmed defect in the MIR frontend, found by probe
// and fixed in the same change. They are pinned here so a later refactor cannot
// quietly reopen them.

/// F1: a free function named exactly like an intrinsic that calls the *intrinsic*
/// is not calling itself.
///
/// `wrapping_add` calls `u8::wrapping_add` on its non-base path. The intrinsic is
/// printed fully qualified (`core::num::<impl u8>::wrapping_add`), and the old
/// resolver matched call names to definitions on the last `::` component alone,
/// so the intrinsic call resolved to *this function*. `try_recursive_call` then
/// assumed this function's own postcondition for the result -- a genuine false
/// proof: `ret == 0` was "proved" while the body returns `n` for `n > 0`. The
/// resolver now also requires the method's `self` type to agree, so `u8` and the
/// free function are distinct and the intrinsic model handles the call.
///
/// The name must be the intrinsic's *exact* tail, and the function needs a
/// `decreases:` measure, or the recursion route that carries the false proof never
/// fires -- a name like `wrapping_add_cannot_prove_this` does not reproduce it.
#[test]
fn an_intrinsic_call_is_not_a_self_recursive_call() {
    let Some(report) = verify_realistic(&["wrapping_add"]) else { return };
    let o = outcome(&report, "wrapping_add");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!(
            "a function named like an intrinsic that calls the intrinsic must be \
             refuted, not proved from its own postcondition; got: {o}"
        );
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// F1 companion: a free function named like an intrinsic that *does* recurse must
/// still be proved by induction.
///
/// The guard that fixes F1 must not refuse a real self-call just because the name
/// matches an intrinsic. `wrapping_add_still_recurses` calls itself, printed bare
/// (`wrapping_add_still_recurses`), which matches it by exact name.
#[test]
fn a_free_recursion_named_like_an_intrinsic_still_recurses() {
    let Some(report) = verify_realistic(&["wrapping_add_still_recurses"]) else { return };
    let o = outcome(&report, "wrapping_add_still_recurses");
    assert!(
        o.is_verified(),
        "a free function named like an intrinsic that recurses must verify; got: {o}"
    );
}

/// F1 companion: a *static associated function* named like an intrinsic that
/// genuinely recurses must still be proved by induction.
///
/// The type check that fixes F1 must not refuse a real self-call just because the
/// tail matches an intrinsic name. `Recursing::wrapping_sub` calls itself, and a
/// `core` intrinsic's call name carries an `<impl` projection that the resolver
/// refuses, so the real self-call still fires.
#[test]
fn a_method_named_like_an_intrinsic_still_recurses() {
    let Some(report) = verify_realistic(&["wrapping_sub"]) else { return };
    let o = outcome(&report, "wrapping_sub");
    assert!(
        o.is_verified(),
        "a method named like an intrinsic that recurses must verify; got: {o}"
    );
}

/// A call to a function whose body is not in the dump, but whose contract is,
/// is decided by the contract.
///
/// This is the gap the README used to state as "calls are inlined one level": a
/// callee with no body had no route to a verdict at all. The contract gives one,
/// and the two obligations it produces are visible in the count -- the
/// precondition proved, and (with the postcondition assumed) the caller's own
/// postcondition proved from it.
#[test]
fn a_callee_contract_decides_a_call_with_no_body() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\n    spec! {\n        requires: n <= 10,\n        ensures: ret <= n + 1,\n    }\n    fn ext_bump(n: u32) -> u32;\n}\n\nspec! {\n    requires: x <= 10,\n    ensures: ret <= 11,\n}\npub fn caller_ok(x: u32) -> u32 { unsafe { ext_bump(x) } }\n";
    let Some(all) = verify_all_src(src) else { return };
    let o = pick(&all, "caller_ok");
    assert!(o.is_verified(), "the contract should decide this call, got: {o}");
    match o {
        FnOutcome::Verified { obligations, .. } => assert!(
            *obligations >= 2,
            "the precondition obligation and the caller's postcondition must both \
             be present, got {obligations}"
        ),
        _ => unreachable!(),
    }
}

/// A caller that does not establish the callee's precondition is refused.
///
/// The postcondition is *assumed*, so a caller that reaches the call with an
/// argument outside the precondition would be assuming something the callee
/// never promised. Only the precondition obligation catches this -- the
/// postcondition `ret <= 101` follows from the assumption -- which is exactly
/// why the precondition has to be a proof obligation rather than a comment.
#[test]
fn a_caller_that_does_not_establish_the_precondition_fails() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\n    spec! {\n        requires: n <= 10,\n        ensures: ret <= n + 1,\n    }\n    fn ext_bump(n: u32) -> u32;\n}\n\nspec! {\n    requires: x <= 100,\n    ensures: ret <= 101,\n}\npub fn caller_pre_fails(x: u32) -> u32 { unsafe { ext_bump(x) } }\n";
    let Some(all) = verify_all_src(src) else { return };
    let o = pick(&all, "caller_pre_fails");
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("callee's precondition"),
            "the failure must name the precondition, got: {kind}"
        ),
        _ => panic!("a call outside the callee's precondition must FAIL, got: {o}"),
    }
}

/// A callee whose postcondition is unsatisfiable never returns, and the caller
/// must not be credited with a proof past the call.
///
/// `ensures false` describes a function that cannot return. Assuming it would
/// make every claim after the call vacuously true, so a caller whose body is
/// `diverge(x); unreachable` would "verify". This is the MIR twin of `wp`'s
/// `Rule::DivergentCall`, and the verdict is a *refutation* of the
/// postcondition -- `Unsat` -- so its discharge is `Unsat` rather than `Valid`.
#[test]
fn a_call_to_a_callee_whose_postcondition_is_unsatisfiable_fails() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\n    spec! {\n        requires: n <= 10,\n        ensures: false,\n    }\n    fn ext_never_returns(n: u32) -> u32;\n}\n\nspec! {\n    requires: x <= 10,\n    ensures: ret == 0,\n}\npub fn caller_of_divergent(x: u32) -> u32 { unsafe { ext_never_returns(x) } }\n";
    let Some(all) = verify_all_src(src) else { return };
    let o = pick(&all, "caller_of_divergent");
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("postcondition is unsatisfiable"),
            "the failure must name the divergence, got: {kind}"
        ),
        _ => panic!("a divergent callee must FAIL the caller, got: {o}"),
    }
}

/// A callee with a precondition but no postcondition promises nothing about its
/// result, so there is nothing to assume and the call is incomplete.
///
/// The alternative reading -- no `ensures` means `ensures true` -- would let the
/// caller's own postcondition be proved from nothing at all. An absent clause is
/// the absence of a promise, not a promise of everything.
#[test]
fn a_callee_with_no_postcondition_is_not_assumed_to_promise_everything() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\n    spec! {\n        requires: n <= 10,\n    }\n    fn ext_no_post(n: u32) -> u32;\n}\n\nspec! {\n    requires: x <= 10,\n    ensures: ret <= 11,\n}\npub fn caller_of_silent(x: u32) -> u32 { unsafe { ext_no_post(x) } }\n";
    let Some(all) = verify_all_src(src) else { return };
    let o = pick(&all, "caller_of_silent");
    assert!(!o.is_verified(), "a callee with no `ensures` gives nothing to assume, got: {o}");
    match o {
        FnOutcome::Incomplete { reasons, .. } => assert!(
            reasons.iter().any(|r| r.contains("no `ensures`")),
            "the reason must say the callee has no postcondition, got: {reasons:?}"
        ),
        _ => panic!("expected Incomplete, got: {o}"),
    }
}

/// A callee whose signature the scanner cannot read is refused rather than bound
/// positionally to the wrong parameter.
///
/// rustc enforces a call's arity, so a *real* mismatch cannot come from valid
/// Rust. It comes from the scanner: a parameter written as a pattern (`_: u32`)
/// has no name for a contract to mention, so [`spec`]'s signature reader stops
/// and reports no parameters at all. The call still has an argument, the two
/// counts disagree, and the contract's `requires: n <= 10` has no parameter to
/// attach to. Binding it to the first argument anyway would prove a precondition
/// nobody stated, so the call is refused.
#[test]
fn a_signature_the_scanner_cannot_read_refuses_the_call() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\n    spec! {\n        requires: n <= 10,\n        ensures: ret <= n + 1,\n    }\n    fn ext_bump(_: u32) -> u32;\n}\n\nspec! {\n    requires: x <= 10,\n    ensures: ret <= 11,\n}\npub fn caller_unnamed(x: u32) -> u32 { unsafe { ext_bump(x) } }\n";
    let Some(all) = verify_all_src(src) else { return };
    let o = pick(&all, "caller_unnamed");
    assert!(
        !o.is_verified(),
        "a parameter the scanner could not name must not be bound positionally, got: {o}"
    );
    match o {
        FnOutcome::Incomplete { reasons, .. } => assert!(
            reasons.iter().any(|r| r.contains("parameter(s)") || r.contains("signature")),
            "the reason must name the arity or the unreadable signature, got: {reasons:?}"
        ),
        _ => panic!("expected Incomplete, got: {o}"),
    }
}

/// A caller that passes a reference to a callee outside the dump is refused.
///
/// `Ty::Ref` is modelled as its referent, so a `&mut` argument handed to a callee
/// with no body would have its write vanish: the callee's contract talks about
/// the referent, the caller holds the value, and a postcondition about the write
/// would be checked against a state the callee never produced. No aliasing model,
/// no contract route.
#[test]
fn a_call_passing_a_reference_to_a_bodyless_callee_is_refused() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\n    spec! {\n        requires: *r <= 10,\n        ensures: true,\n    }\n    fn ext_take(r: &mut u32);\n}\n\nspec! {\n    requires: x <= 10,\n    ensures: ret <= 10,\n}\npub fn caller_by_ref(x: u32) -> u32 {\n    let mut y = x;\n    unsafe { ext_take(&mut y) };\n    y\n}\n";
    let Some(all) = verify_all_src(src) else { return };
    let o = pick(&all, "caller_by_ref");
    assert!(!o.is_verified(), "a reference argument needs the aliasing model, got: {o}");
    match o {
        FnOutcome::Incomplete { reasons, .. } => assert!(
            reasons.iter().any(|r| r.contains("passes a reference")),
            "the reason must name the reference, got: {reasons:?}"
        ),
        _ => panic!("expected Incomplete, got: {o}"),
    }
}

/// A callee whose body *is* in the dump is inlined, not answered from its
/// contract.
///
/// Inlining is strictly more precise -- it executes the callee rather than
/// trusting what it promised -- so the contract route must not shadow it. The
/// discriminating test is a callee whose contract is *weaker* than its body: the
/// caller's claim is only provable from the body, so a pass proves the body was
/// used. A contract-only route would leave it undecided.
#[test]
fn a_callee_with_a_body_is_inlined_rather_than_answered_from_its_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret <= 100,\n}\npub fn callee(a: u32) -> u32 { a }\n\nspec! {\n    requires: x <= 3,\n    ensures: ret <= 3,\n}\npub fn caller(x: u32) -> u32 { callee(x) }\n";
    let Some(all) = verify_all_src(src) else { return };
    let o = pick(&all, "caller");
    assert!(
        o.is_verified(),
        "the callee's body is in the dump, so inlining proves `ret <= 3`; a contract-only \
         route would only give `ret <= 100`, got: {o}"
    );
}

/// An implementation may name its parameters differently from the trait it
/// implements, and the declaration's contract means the *declaration's* names.
///
/// The two signatures are the same method, so their parameters correspond by
/// position: the declaration's first value parameter is the implementation's first
/// value parameter, whatever either is called. Binding the contract by the
/// implementation's own names instead attached `ret == a` to whichever argument the
/// implementation called `a`, which is the wrong value whenever the names are
/// swapped. That is a false proof, not a lost one: the body returned its *second*
/// argument and the tool reported the postcondition proved.
///
/// Both directions are pinned. The body that returns the implementation's `a` is
/// the trait's `b`, so it must be refuted; the body that returns the
/// implementation's `b` is the trait's `a`, so it must verify. A tool that bound by
/// name would get exactly these two backwards.
#[test]
fn an_inherited_contract_binds_parameters_by_position_not_by_name() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait T {\nspec! {\n    ensures: ret == a,\n}\nfn f(&self, a: u8, b: u8) -> u8;\n}\npub struct S;\nimpl T for S { fn f(&self, b: u8, a: u8) -> u8 { a } }\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(
        missing.is_empty(),
        "the impl carries the declaration's contract, so nothing is missing: {missing:?}"
    );
    let o = pick(&outcomes, "f");
    assert!(
        !o.is_verified(),
        "the body returns the implementation's `a`, which is the trait's `b`, so \
         `ret == a` (the trait's `a`) must be refuted, got: {o}"
    );

    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait T {\nspec! {\n    ensures: ret == a,\n}\nfn f(&self, a: u8, b: u8) -> u8;\n}\npub struct S;\nimpl T for S { fn f(&self, b: u8, a: u8) -> u8 { b } }\n";
    let (outcomes, _) = verify_all_outcomes(src);
    let o = pick(&outcomes, "f");
    assert!(
        o.is_verified(),
        "the body returns the implementation's `b`, which is the trait's `a`, so \
         `ret == a` holds, got: {o}"
    );
}

/// The same alignment holds for a field a contract names: `c.lo` means the
/// *declaration's* parameter `c`, at whatever position the implementation puts it.
///
/// A struct argument's fields are bound under the argument's name, so an inherited
/// contract that names `c.lo` has to find the fields under the declaration's `c`,
/// not the implementation's. Binding them under the implementation's name would
/// leave the contract unreadable -- refused rather than mis-proved, but still a
/// lost proof.
#[test]
fn an_inherited_contract_binds_a_field_to_the_declarations_parameter() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub struct Config { pub lo: u8, pub hi: u8 }\npub trait T {\nspec! {\n    requires: c.lo <= c.hi,\n    ensures: ret == c.hi,\n}\nfn hi_of(&self, c: Config) -> u8;\n}\npub struct S;\nimpl T for S { fn hi_of(&self, k: Config) -> u8 { k.hi } }\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "nothing is missing here: {missing:?}");
    let o = pick(&outcomes, "hi_of");
    assert!(
        o.is_verified(),
        "the contract names the declaration's `c`, which is the implementation's \
         `k` by position, so `c.hi` is `k.hi` and the body satisfies it, got: {o}"
    );
}

/// An inherited contract that cannot be aligned is refused, not bound by guess.
///
/// A declaration whose parameter list the scanner cannot read whole -- here a
/// pattern (`_: u8`) with no name for a contract to mention -- leaves the positions
/// unknown, so "the Nth name means the Nth local" stops being true. Binding by
/// position anyway would attach the contract to an argument it may not mean, which
/// is the failure the alignment exists to prevent. The implementation is *skipped*
/// with a reason that names the unreadable signature, rather than verified against a
/// guess or silently dropped.
#[test]
fn an_inherited_contract_that_cannot_be_aligned_is_refused() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait T {\nspec! {\n    ensures: ret == 1,\n}\nfn f(&self, _: u8) -> u8;\n}\npub struct S;\nimpl T for S { fn f(&self, a: u8) -> u8 { let _ = a; 2 } }\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "the impl is present, so nothing is missing: {missing:?}");
    let o = pick(&outcomes, "f");
    assert!(
        !o.is_verified(),
        "a contract whose declaration cannot be aligned must not be bound by guess, got: {o}"
    );
    match o {
        FnOutcome::Skipped { reason } => assert!(
            reason.contains("signature"),
            "the refusal must name the unreadable declaration signature, got: {reason}"
        ),
        _ => panic!("expected Skipped, got: {o}"),
    }
}

/// A return type that wraps to the next line leaves the signature unreadable, and
/// an unreadable signature refuses the call.
///
/// The reader used to take everything between `->` and the end of the line, so
/// `fn ext() ->` followed by `i8;` produced an empty type, which reads as unsigned.
/// A caller testing `ext() < 0` then took the unsigned branch and a postcondition
/// that does not hold was reported proved. The whole signature is refused instead,
/// which is the same discipline the parameter list already followed.
#[test]
fn a_return_type_that_wraps_to_the_next_line_refuses_the_call() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\nspec! {\n    ensures: ret == i8::MIN,\n}\nfn ext() ->\ni8;\n}\nspec! {\n    ensures: ret == 0,\n}\npub fn caller() -> u8 { if unsafe { ext() } < 0 { 1u8 } else { 0u8 } }\n";
    let (outcomes, _) = verify_all_outcomes(src);
    let o = pick(&outcomes, "caller");
    assert!(
        !o.is_verified(),
        "the return type was not read whole, so the call must be refused rather than \
         checked against an unsigned reading, got: {o}"
    );
    match o {
        FnOutcome::Incomplete { reasons, .. } => assert!(
            reasons.iter().any(|r| r.contains("signature")),
            "the reason must name the unreadable signature, got: {reasons:?}"
        ),
        _ => panic!("expected Incomplete, got: {o}"),
    }
}

/// The control: the same signature on one line *is* read, and the caller's false
/// postcondition is refuted rather than verified.
#[test]
fn a_return_type_on_one_line_is_read_and_refutes_the_false_claim() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\nspec! {\n    ensures: ret == i8::MIN,\n}\nfn ext() -> i8;\n}\nspec! {\n    ensures: ret == 0,\n}\npub fn caller() -> u8 { if unsafe { ext() } < 0 { 1u8 } else { 0u8 } }\n";
    let (outcomes, _) = verify_all_outcomes(src);
    let o = pick(&outcomes, "caller");
    assert!(
        !o.is_verified(),
        "a signed return of i8::MIN makes `ext() < 0` true, so `ret == 0` is false \
         for that input, got: {o}"
    );
    match o {
        FnOutcome::Failed { .. } => {}
        _ => panic!("expected a definite counterexample, got: {o}"),
    }
}

/// `impl crate::T for S` is an implementation of `T`, so the declaration's contract
/// is checked on it.
///
/// The qualifier used to be kept as written, so the impl's trait path never matched
/// the declaration's module-qualified key: the impl was checked against nothing and
/// the declaration was reported as having no implementation. Both halves of that are
/// a silently unenforced promise. `crate::` at the root and `self::` inside a module
/// resolve to the same key as the bare name.
#[test]
fn a_trait_impl_written_with_a_relative_root_is_checked() {
    for (label, path) in [("crate::T", "crate::T"), ("self::T", "self::T")] {
        let src = format!(
            "pub trait T {{\n\
             /// ensures: ret == 9\n\
             fn f(&self) -> u8;\n\
             }}\n\
             pub struct S;\n\
             impl {path} for S {{ fn f(&self) -> u8 {{ 7 }} }}\n"
        );
        let (outcomes, missing) = verify_all_outcomes(&src);
        assert!(
            missing.is_empty(),
            "`{label}` names the declared trait, so nothing is missing: {missing:?}"
        );
        let o = pick(&outcomes, "f");
        assert!(
            !o.is_verified(),
            "the body returns 7 and the trait promises 9, so `{label}` must be \
             refuted, got: {o}"
        );
    }
}

/// A file whose only external call verified is clean.
///
/// An `extern` item has no MIR by construction, so its contract is assumed at each
/// call rather than checked on a body. Reporting it `missing` made `is_clean()`
/// false for a file with nothing wrong, which is the false alarm that trains a
/// reader to ignore the report. The call itself must still be verified.
#[test]
fn a_bodyless_declaration_is_assumed_not_reported_missing() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\nspec! {\n    ensures: ret == 1,\n}\nfn ext() -> u8;\n}\nspec! {\n    ensures: ret == 1,\n}\npub fn caller() -> u8 { unsafe { ext() } }\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(
        missing.is_empty(),
        "an `extern` declaration is assumed at its calls, not missing: {missing:?}"
    );
    let o = pick(&outcomes, "caller");
    assert!(o.is_verified(), "the call is decided by the callee's contract, got: {o}");
}

/// A bodyless declaration that is *called* with an unsatisfiable postcondition is
/// still a failure -- being assumed is not being ignored.
#[test]
fn an_assumed_bodyless_contract_is_still_refuted_when_unsatisfiable() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\nspec! {\n    ensures: ret == 1 && ret == 2,\n}\nfn ext() -> u8;\n}\nspec! {\n    ensures: ret == 1,\n}\npub fn caller() -> u8 { unsafe { ext() } }\n";
    let (outcomes, _) = verify_all_outcomes(src);
    let o = pick(&outcomes, "caller");
    assert!(
        !o.is_verified(),
        "a postcondition no input satisfies must not verify the caller, got: {o}"
    );
}

/// A call under contradictory guards is never executed, so it is not a divergence.
///
/// The divergence check asks whether any input satisfies the callee's postcondition,
/// and an unsatisfiable path condition makes that query `Unsat` for a reason that has
/// nothing to do with the callee: the path is dead. Reporting divergence there is a
/// false failure about a call that cannot happen. The dead path is dropped, and the
/// function verifies on the reachable ones.
#[test]
fn an_unreachable_call_is_not_a_divergence() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nunsafe extern \"C\" {\nspec! {\n    ensures: true,\n}\nfn ext() -> u8;\n}\nspec! {\n    ensures: ret == 0,\n}\npub fn caller(x: u8) -> u8 {\nif x == 0 { if x != 0 { unsafe { ext() }; } }\n0\n}\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "the extern is assumed, so nothing is missing: {missing:?}");
    let o = pick(&outcomes, "caller");
    assert!(
        o.is_verified(),
        "the call sits under contradictory guards, so it cannot happen and is not a \
         divergence, got: {o}"
    );
}

/// A measured loop whose step is a same-dump call still proves termination.
///
/// Entering a callee cleared the caller's `cut` *and* its measure, and only the cut
/// was restored on return. The resumed caller was still inside its loop with a cut
/// but no head value, so the back edge had nothing to compare and the loop was
/// reported incomplete -- "the loop head was never entered" -- even though its
/// measure was sufficient. A proof silently discarded, which this crate treats as a
/// defect. The two now travel together.
#[test]
fn a_helper_call_in_a_measured_loop_keeps_the_termination_measure() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: i < 255,\n    ensures: ret == i + 1,\n}\npub fn step(i: u8) -> u8 { i + 1 }\n\nspec! {\n    requires: n <= 200,\n    invariant: i <= n,\n    variant: n - i,\n    ensures: ret == n,\n}\npub fn f(n: u8) -> u8 {\nlet mut i = 0u8;\nwhile i < n { i = step(i); }\ni\n}\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "both bodies are present: {missing:?}");
    let o = pick(&outcomes, "f");
    assert!(o.is_verified(), "the helper call must not erase the loop's measure, got: {o}");
}

/// A **turbofish** call to a local method resolves, so its body is inlined.
///
/// `call_type` read the receiver from the text before the *last* `::`, which for
/// `V::scaled::<u8>` is `V::scaled` -- whose last segment is the method, not the
/// receiver. Every explicit-generic-argument call to a local method therefore found
/// no candidate and was reported "call to unmodelled function", which on `serde_json`
/// was the single largest refusal (38 functions on one call to
/// `value::de::<impl Value>::invalid_type::<error::Error>`).
///
/// The trailing group is now stripped before the receiver is read. Both halves are
/// asserted: the true contract verifies *because* the body was inlined (a refused
/// call would be `incomplete`), and the false one is refuted with a witness.
#[test]
fn a_turbofish_call_to_a_local_method_is_inlined() {
    let src = "pub struct V;\n\
               impl V {\n\
                   fn scaled<T>(&self, k: u8) -> u8 { k + 1 }\n\
               }\n\
               /// ensures: ret <= 1\n\
               pub fn use_it(v: &V) -> u8 { v.scaled::<u8>(0) }\n\
               /// ensures: ret == 2\n\
               pub fn use_it_tripwire(v: &V) -> u8 { v.scaled::<u8>(0) }\n";
    let Some(f) = verify_src("use_it", src) else { return };
    assert!(
        matches!(f, FnOutcome::Verified { .. }),
        "a turbofish method call must be inlined, got {f}"
    );
    let Some(bad) = verify_src("use_it_tripwire", src) else { return };
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "the inlined body returns 1, so `ret == 2` must be refuted, got {bad}"
    );
}

/// A local method whose *type* lives in another module is called through an
/// `<impl V>` projection, and that is not a `core` callee.
///
/// rustc prints a call to a method whose `impl` block is in the calling module but
/// whose *type* is imported as `de::<impl V>::h`. The resolver used to refuse **any**
/// name containing `<impl`, on the reasoning that only `core`/`std` print that
/// projection -- which is false, and on `serde_json` cost 38 functions
/// (`value::de::<impl Value>::invalid_type::<error::Error>`, a *local* function).
/// What separates the two is the module prefix, which a local definition prints
/// identically: a `core` call (`core::num::<impl u8>::wrapping_add`) then finds no
/// candidate whose prefix matches, and is refused exactly as before.
///
/// The generic-argument form (`h::<u8>`) needs the turbofish strip as well, so the
/// two halves are asserted separately.
#[test]
fn a_local_method_called_through_an_impl_projection_is_inlined() {
    let src = "pub mod val { pub enum V { X } }\n\
               pub mod de {\n\
                   use crate::val::V;\n\
                   impl V {\n\
                       pub fn scaled(&self, k: u8) -> u8 { k + 1 }\n\
                       pub fn twice<T>(&self, k: u8) -> u8 { k + k }\n\
                   }\n\
                   /// ensures: ret <= 1\n\
                   pub fn use_scaled(v: &V) -> u8 { v.scaled(0) }\n\
                   /// ensures: ret <= 2\n\
                   pub fn use_twice(v: &V) -> u8 { v.twice::<u8>(1) }\n\
                   /// ensures: ret == 9\n\
                   pub fn use_scaled_tripwire(v: &V) -> u8 { v.scaled(0) }\n\
               }\n";
    for name in ["de::use_scaled", "de::use_twice"] {
        let Some(f) = verify_src(name, src) else { return };
        assert!(
            matches!(f, FnOutcome::Verified { .. }),
            "a local method behind `<impl V>` must be inlined, got {f}"
        );
    }
    let Some(bad) = verify_src("de::use_scaled_tripwire", src) else { return };
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "the inlined body returns 1, so `ret == 9` must be refuted, got {bad}"
    );
}
