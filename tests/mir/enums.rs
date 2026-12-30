//! Enums, `Option`, `Result`, `?` and their tags.

use crate::support::{
    assert_refuted, none_is_proved, outcome, pick, probe_opts, probe_opts_with_cfgs, told_apart,
    verdict, verify_all_src, verify_realistic, verify_src, verify_src_with,
};
use verif::mir::verify::FnOutcome;

/// A *qualified* standard construction (`Option::<u8>::Some`) resolves.
///
/// rustc prints a standard construction with its generic arguments, so the
/// qualifier is `Option`, not `u8`. A reader that only consults declared layouts
/// for a qualified name finds none for `Option` and refuses the construction,
/// losing a shape the unqualified spelling handles. The true contract must
/// verify and the false one must be refuted, which only happens if the tag and
/// the payload are both read.
#[test]
fn a_qualified_standard_construction_resolves() {
    let Some(report) = verify_realistic(&[
        "option_qualified_some_payload",
        "option_qualified_some_payload_tripwire",
    ]) else {
        return;
    };
    let o = outcome(&report, "option_qualified_some_payload");
    assert!(o.is_verified(), "`option_qualified_some_payload` must verify, got: {o}");
    let t = outcome(&report, "option_qualified_some_payload_tripwire");
    assert!(!t.is_verified(), "the qualified-construction tripwire must be refuted, got: {t}");
}

/// The `Option` *methods* read the receiver's tag and payload, not a bit-vector
/// operand.
///
/// `unwrap_or`, `unwrap`, `expect`, `is_some` and `is_none` are the first modelled
/// calls whose input is an enum's state rather than a word. Each true direction
/// must verify and each tripwire must be *refuted* (not merely undecided): the
/// tripwires are the evidence the tag and payload are read, because a model that
/// returned a constant -- a fixed tag, or the payload unconditionally -- would
/// prove the false contract instead.
///
/// The two panic tripwires (`option_unwrap_unguarded`, `option_expect_unguarded`)
/// are the sharpest: they must fail with a *panic* obligation, because an
/// unguarded `unwrap` on a value that can be `None` really does panic. A model
/// that reported the method total would report them verified.
#[test]
fn the_option_methods_read_the_receivers_tag_and_payload() {
    let names = [
        "option_unwrap_or_fallback",
        "option_unwrap_or_fallback_tripwire",
        "option_is_some_true_on_some",
        "option_is_some_true_on_some_tripwire",
        "option_is_some_false_on_none",
        "option_is_some_false_on_none_tripwire",
        "option_is_none_false_on_some",
        "option_is_none_false_on_some_tripwire",
        "option_is_none_true_on_none",
        "option_is_none_true_on_none_tripwire",
        "option_unwrap_guarded",
        "option_unwrap_unguarded",
        "option_expect_guarded",
        "option_expect_unguarded",
        "option_is_some_guards_unwrap",
        "option_is_none_guards_unwrap",
        "option_guard_tripwire",
        "option_arg_unwrap_or",
        "option_arg_unwrap_or_tripwire",
        "option_arg_unwrap_unguarded",
        "result_is_ok",
        "result_is_ok_tripwire",
        "result_is_err",
        "result_is_err_tripwire",
        "result_unwrap_or",
        "result_unwrap_or_tripwire",
        "result_unwrap_unguarded",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    // The true directions.
    for name in [
        "option_unwrap_or_fallback",
        "option_is_some_true_on_some",
        "option_is_some_false_on_none",
        "option_is_none_false_on_some",
        "option_is_none_true_on_none",
        "option_unwrap_guarded",
        "option_expect_guarded",
        "option_is_some_guards_unwrap",
        "option_is_none_guards_unwrap",
        "option_arg_unwrap_or",
        "result_is_ok",
        "result_is_err",
        "result_unwrap_or",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    // The postcondition tripwires: refuted, so the tag and payload are read.
    for name in [
        "option_unwrap_or_fallback_tripwire",
        "option_is_some_true_on_some_tripwire",
        "option_is_some_false_on_none_tripwire",
        "option_is_none_false_on_some_tripwire",
        "option_is_none_true_on_none_tripwire",
        "option_arg_unwrap_or_tripwire",
        "result_is_ok_tripwire",
        "result_is_err_tripwire",
        "result_unwrap_or_tripwire",
    ] {
        let o = outcome(&report, name);
        assert!(!o.is_verified(), "`{name}` must be refuted, got: {o}");
    }
    // The panic tripwires: an unguarded `unwrap`/`expect`/argument `unwrap` panics
    // on the failure value, and the *wrong-arm* guard unwraps on that path, so each
    // must fail with a *panic* obligation, not merely be undecided.
    for name in [
        "option_unwrap_unguarded",
        "option_expect_unguarded",
        "option_guard_tripwire",
        "option_arg_unwrap_unguarded",
        "result_unwrap_unguarded",
    ] {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => {
                assert!(
                    kind.contains("panic"),
                    "`{name}` must fail on a panic obligation, got kind: {kind}"
                );
            }
            other => panic!("`{name}` must fail with a panic, got: {other}"),
        }
    }
    // The `Result` panic message names `Err`, not `None`: the evidence the model
    // read the `Result` tag (payload on `Ok`) rather than the `Option` one. A model
    // that assumed `Some` would report the panic at the wrong variant, or (worse)
    // read the `Err` payload as the value.
    let FnOutcome::Failed { kind, .. } = outcome(&report, "result_unwrap_unguarded") else {
        panic!("`result_unwrap_unguarded` must fail on the `Err` panic");
    };
    assert!(
        kind.contains("Err") && !kind.contains("None"),
        "the `Result::unwrap` panic must name `Err`, got kind: {kind}"
    );
}

/// An enum-returning function's contract can name the *discriminant* methods:
/// `ret.is_ok()`, `ret.is_some()`, `ret.is_err()`, `ret.is_none()`.
///
/// A function returning `Option`/`Result` has no single return word, so a bare
/// `ret <= n` is refused. The four methods read the return place's tag, which the
/// executor passes as the return word. Each is total over the tag -- unlike
/// `ret.Ok`, which names a payload that exists on only one variant -- so they are
/// admitted without a payload guard.
///
/// The pairs are the teeth: a body that always returns `Some`/`Ok` must *verify*
/// `ret.is_some()`/`ret.is_ok()` and *refute* `ret.is_none()`/`ret.is_err()`, and
/// the `None`/`Err` bodies the other way round. A model that read the tag as a
/// constant, or swapped the two discriminants, would prove the tripwires.
#[test]
fn an_enum_return_contract_can_name_the_discriminant_methods() {
    let names = [
        "enum_ret_is_some",
        "enum_ret_is_some_tripwire",
        "enum_ret_is_none",
        "enum_ret_is_none_tripwire",
        "enum_ret_is_ok",
        "enum_ret_is_ok_tripwire",
        "enum_ret_is_err",
        "enum_ret_is_err_tripwire",
        "enum_ret_is_ok_or_err",
        "enum_ret_is_ok_and_err_tripwire",
        "enum_ret_passthrough",
        "enum_ret_passthrough_tripwire",
        "enum_ret_from_match",
        "enum_ret_from_match_tripwire",
        "enum_ret_method_on_non_enum",
        "enum_arg_is_ok_guarded",
        "enum_arg_is_ok_guarded_tripwire",
        "enum_arg_is_ok_or_err",
        "enum_arg_is_ok_and_err_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    // The true directions: the success/failure tag matches the method.
    for name in [
        "enum_ret_is_some",
        "enum_ret_is_none",
        "enum_ret_is_ok",
        "enum_ret_is_err",
        "enum_ret_is_ok_or_err",
        "enum_ret_passthrough",
        "enum_ret_from_match",
        "enum_arg_is_ok_guarded",
        "enum_arg_is_ok_or_err",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    // The tripwires: refuted, so the method read the *right* discriminant.
    for name in [
        "enum_ret_is_some_tripwire",
        "enum_ret_is_none_tripwire",
        "enum_ret_is_ok_tripwire",
        "enum_ret_is_err_tripwire",
        "enum_ret_is_ok_and_err_tripwire",
        "enum_ret_passthrough_tripwire",
        "enum_ret_from_match_tripwire",
        "enum_arg_is_ok_guarded_tripwire",
        "enum_arg_is_ok_and_err_tripwire",
    ] {
        let o = outcome(&report, name);
        assert!(!o.is_verified(), "`{name}` must be refuted, got: {o}");
    }
    // The refusal: a non-enum return names a tag that does not exist, so the
    // method is unreadable -- a skip, never a verdict against a fabricated tag.
    let o = outcome(&report, "enum_ret_method_on_non_enum");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "`ret.is_ok()` on a non-enum return must be refused, got: {o}"
    );
}

/// An enum-returning function's contract can name a *payload*: `ret.Ok`,
/// `ret.Some`, `ret.Err`, `ret.Data` (a user enum's variant).
///
/// A payload exists only on the variant's paths, so the clause naming it is
/// *guarded on the discriminant* (`tag == disc => clause`) and is vacuous on the
/// other variant. The true entries verify because the contract's `ret.Ok` and the
/// body's `((_0 as Ok).0)` are one variable; the tripwires claim a value the
/// payload cannot be, so a model that bound the payload to a fresh unconstrained
/// variable (or dropped the guard) would prove them. The two refusals pin the
/// boundary: a non-enum return and a unit variant have no payload to read.
#[test]
fn an_enum_return_contract_can_name_a_payload() {
    let names = [
        "ret_ok_payload",
        "ret_ok_payload_tripwire",
        "ret_some_payload",
        "ret_some_payload_tripwire",
        "ret_err_payload",
        "ret_err_payload_tripwire",
        "ret_payload_guarded",
        "ret_payload_guarded_tripwire",
        "an_unguarded_ret_payload_cannot_prove_this",
        "ret_user_enum_payload",
        "ret_user_enum_payload_tripwire",
        "ret_payload_on_non_enum",
        "ret_payload_on_unit_variant",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "ret_ok_payload",
        "ret_some_payload",
        "ret_err_payload",
        "ret_payload_guarded",
        "ret_user_enum_payload",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "ret_ok_payload_tripwire",
        "ret_some_payload_tripwire",
        "ret_err_payload_tripwire",
        "ret_payload_guarded_tripwire",
        "an_unguarded_ret_payload_cannot_prove_this",
        "ret_user_enum_payload_tripwire",
    ] {
        assert_refuted(&report, name);
    }
    // The refusals: a non-enum return and a unit variant have no payload, so the
    // contract is unreadable -- a skip, never a verdict against a fabricated value.
    for name in ["ret_payload_on_non_enum", "ret_payload_on_unit_variant"] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "`{name}` must be refused (no such payload), got: {o}"
        );
    }
}

/// A parenthesized comparison used as an operand is a `bool` value, and a bare
/// one-bit word at the predicate position reads as the value itself.
///
/// `ret == (x == 1)` is the natural spelling of a `bool`-returning function's
/// postcondition, and the arithmetic parser refused it with "missing `)`" -- a
/// dropped obligation for an ordinary shape. The group's predicate is turned into a
/// one-bit value, so the surrounding `==` compares two `bool`s as Rust does. The
/// true/tripwire pairs pin that the group is read as the comparison's *value*: a
/// reader that dropped the group would prove the tripwire, and one that read it as
/// a constant could not verify the true direction at every input.
#[test]
fn a_parenthesized_comparison_is_a_bool_operand() {
    let names = [
        "bool_ret_is_comparison",
        "bool_ret_is_comparison_tripwire",
        "bool_ret_grouped_arithmetic",
        "bool_ret_bare",
        "bool_ret_bare_tripwire",
        "bool_ret_negated",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "bool_ret_is_comparison",
        "bool_ret_grouped_arithmetic",
        "bool_ret_bare",
        "bool_ret_negated",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in ["bool_ret_is_comparison_tripwire", "bool_ret_bare_tripwire"] {
        assert_refuted(&report, name);
    }
}

/// Three payload-summary defects, each of which let a *false* claim be verified.
///
/// * **A parenthesized conjunction of payload clauses** re-guarded both payloads
///   with a combined `tag == 0 && tag == 1` -- unsatisfiable -- so the group was
///   vacuously true and `(ret.Ok == 9 && ret.Err == 8)` was *verified* on a body
///   returning `Err(7)`. The grouped and ungrouped spellings must now agree: both
///   refuted. The true companion pins that the fix did not simply refuse every
///   group.
/// * **A multi-field payload variant** wrote every operand to the single-valued
///   payload store, so the last field won and `ret.Pair` (field 0) denoted field 1.
///   `ret.Pair == 2` was verified; it is refuted now, and `ret.Pair == 1` verifies.
/// * **An argument named like the generated payload binding** (`ret__v_Ok`) was
///   overwritten by it, so `ret.Ok == ret__v_Ok` compared the payload with itself
///   and verified. The binding is now dropped on a collision, so the contract is
///   refused -- a skip, never a proof against the wrong value.
/// * **A *negated* payload comparison** read its discriminant guard from *inside*
///   the `!`: `!(ret.Ok == 9)` became `!(tag == 0 => payload == 9)`, which is false
///   on an `Err` return, so a valid contract was refuted while the equivalent
///   `ret.Ok != 9` verified. The guard is now applied outside the negation, and
///   the two spellings agree -- both verify, and both are refuted on an `Ok(9)`
///   body. A negation that spans two variants has no single scope, so it is
///   refused rather than given a contradictory guard.
#[test]
fn payload_summaries_cannot_prove_a_false_claim() {
    let names = [
        "grouped_payload_conjunction_cannot_prove_this",
        "grouped_payload_disjunction_ok",
        "a_conjunction_of_both_payloads_cannot_prove_this",
        "ungrouped_payload_conjunction_cannot_prove_this",
        "duo_pair_first_field",
        "duo_pair_second_field_cannot_prove_this",
        "payload_binding_shadow_tripwire",
        "negated_payload_comparison",
        "negated_payload_comparison_inequality",
        "negated_payload_comparison_cannot_prove_this",
        "a_negated_absent_payload_cannot_prove_this",
        "an_unequal_absent_payload_cannot_prove_this",
        "negated_payload_mixed_variant_cannot_prove_this",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    let o = outcome(&report, "grouped_payload_disjunction_ok");
    assert!(o.is_verified(), "`grouped_payload_disjunction_ok` must verify, got: {o}");
    let o = outcome(&report, "duo_pair_first_field");
    assert!(o.is_verified(), "`duo_pair_first_field` must verify, got: {o}");
    for name in [
        "grouped_payload_conjunction_cannot_prove_this",
        "ungrouped_payload_conjunction_cannot_prove_this",
        "duo_pair_second_field_cannot_prove_this",
        "a_conjunction_of_both_payloads_cannot_prove_this",
        // An argument whose name looks like a name the reader might make up.
        "payload_binding_shadow_tripwire",
        // A comparison with a payload that is not there does not hold, and neither
        // does its negation.
        "a_negated_absent_payload_cannot_prove_this",
        "an_unequal_absent_payload_cannot_prove_this",
        "negated_payload_comparison_cannot_prove_this",
        "negated_payload_mixed_variant_cannot_prove_this",
    ] {
        assert_refuted(&report, name);
    }
    for name in ["negated_payload_comparison", "negated_payload_comparison_inequality"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// The `?` operator decides, on both the `Ok`/`Some` and the `Err`/`None` paths,
/// and its false directions are refuted.
///
/// `expr?` lowers to three steps the model has to agree on: `<T as Try>::branch`
/// produces a `ControlFlow<Residual, T>`, a `switchInt` reads its discriminant,
/// and on `Break` a `FromResidual::from_residual` call re-wraps the error as the
/// function's return enum. The test pins each step's own observable:
///
/// * the *success* value: `result_try_value_used` uses the yielded value
///   (`r.Ok + 1`), so a model that bound the `Continue` payload to the wrong
///   variant, or to the wrong width, would refute it.
/// * the *tag* the `switchInt` reads: the `Err`-propagation pair, where the
///   failure path must produce `ret.is_err()` and the opposite claim is refuted.
/// * `from_residual`'s re-wrap: `ret.Err == r.Err`, so the error value has to
///   survive the conversion, not just the tag.
///
/// Both families (`Result` and `Option`) are covered, because they differ in
/// where the payload lives (`Ok` is 0, `Some` is 1) and in whether the residual
/// carries a value (`Result` does, `Option`'s `None` does not).
#[test]
fn the_try_operator_decides_on_both_paths() {
    let names = [
        "result_try_ok_value",
        "result_try_ok_value_cannot_prove_this",
        "result_try_err_propagates",
        "result_try_err_propagates_cannot_prove_this",
        "result_try_value_used",
        "result_try_value_used_cannot_prove_this",
        "option_try_some_value",
        "option_try_some_value_cannot_prove_this",
        "option_try_none_propagates",
        "option_try_none_propagates_cannot_prove_this",
        "result_try_of_a_known_ok",
        "result_try_of_a_known_err",
        "result_try_of_a_known_err_cannot_prove_this",
        "option_try_of_a_known_none",
        "option_try_of_a_known_none_cannot_prove_this",
        "result_try_chained",
        "result_try_chained_cannot_prove_this",
        "result_try_in_either_branch",
        "result_try_in_either_branch_cannot_prove_this",
        "result_try_widens_the_error",
        "result_try_widens_the_error_cannot_prove_this",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "result_try_ok_value",
        "result_try_err_propagates",
        "result_try_value_used",
        "option_try_some_value",
        "option_try_none_propagates",
        "result_try_of_a_known_ok",
        "result_try_of_a_known_err",
        "option_try_of_a_known_none",
        "result_try_chained",
        "result_try_in_either_branch",
        "result_try_widens_the_error",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "result_try_ok_value_cannot_prove_this",
        "result_try_err_propagates_cannot_prove_this",
        "result_try_value_used_cannot_prove_this",
        "option_try_some_value_cannot_prove_this",
        "option_try_none_propagates_cannot_prove_this",
        "result_try_of_a_known_err_cannot_prove_this",
        "option_try_of_a_known_none_cannot_prove_this",
        "result_try_chained_cannot_prove_this",
        "result_try_in_either_branch_cannot_prove_this",
        "result_try_widens_the_error_cannot_prove_this",
    ] {
        assert_refuted(&report, name);
    }
}

/// The `Option`↔`Result` conversions -- `Option::ok_or`, `Result::ok`,
/// `Result::err` -- decide, and both the *tag* and the *payload* cross.
///
/// Three things are pinned, and each is a way the model could be wrong:
///
/// * the tag: `ok_or`/`ok` reinterpret the receiver's tag (`Ok` and `Some` are
///   discriminants 0 and 1, so `1 - tag`), while `err` *keeps* it (`Err` is
///   already the payload-carrying variant). A model that inverted `err`'s tag, or
///   read the result tag as a constant, proves a tripwire.
/// * the payload: the moved payload is recorded under the discriminant the
///   consuming `switchInt` selects, at the *payload's* width. The `_moves_the_payload`
///   pair reads it back through `unwrap`; a model that recorded the wrong width (as
///   the first cut did -- it stored the error argument as the `Ok` payload) refutes
///   the true direction and cannot prove the false one.
/// * the classifier: `ok_or` is printed with a *method* turbofish
///   (`Option::<u8>::ok_or::<i32>`), so its name must be found past the `<…>`
///   segment, or the call is reported unmodelled.
#[test]
fn the_option_result_conversions_decide_and_move_the_payload() {
    let names = [
        "ok_or_some_is_ok",
        "ok_or_some_is_ok_tripwire",
        "ok_or_none_is_err",
        "ok_or_none_is_err_tripwire",
        "ok_or_moves_the_payload",
        "ok_or_moves_the_payload_tripwire",
        "ok_ok_is_some",
        "ok_ok_is_some_tripwire",
        "ok_err_is_none",
        "ok_err_is_none_tripwire",
        "ok_moves_the_payload",
        "ok_moves_the_payload_tripwire",
        "err_err_is_some",
        "err_err_is_some_tripwire",
        "err_ok_is_none",
        "err_ok_is_none_tripwire",
        "err_moves_the_payload",
        "err_moves_the_payload_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "ok_or_some_is_ok",
        "ok_or_none_is_err",
        "ok_or_moves_the_payload",
        "ok_ok_is_some",
        "ok_err_is_none",
        "ok_moves_the_payload",
        "err_err_is_some",
        "err_ok_is_none",
        "err_moves_the_payload",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "ok_or_some_is_ok_tripwire",
        "ok_or_none_is_err_tripwire",
        "ok_or_moves_the_payload_tripwire",
        "ok_ok_is_some_tripwire",
        "ok_err_is_none_tripwire",
        "ok_moves_the_payload_tripwire",
        "err_err_is_some_tripwire",
        "err_ok_is_none_tripwire",
        "err_moves_the_payload_tripwire",
    ] {
        // A *refutation*: the conversion is only pinned if the false contract
        // produced a counterexample. `!is_verified()` would also accept a skip.
        assert_refuted(&report, name);
    }
}

/// The three findings of the PR #8 review round on the enum conversions.
///
/// * A *constructed* source variant (`None::<u8>.ok_or(e)`, `Err(e).ok()`,
///   `Ok(x).err()`) records no payload for the variant that is absent, so the
///   conversion must still produce a result. It is sound to leave the unreachable
///   payload unbound when the tag is a *known* other discriminant; a symbolic tag
///   still refuses. The tripwires refute the *tag*, which is what proves the
///   conversion ran rather than the whole call being dropped.
/// * The grouping and negation lookaheads recognise the `base.method()` enum
///   predicate, so `(ret.is_ok())` and `!x.is_none()` read instead of being routed
///   into arithmetic.
#[test]
fn the_option_result_conversions_handle_constructed_variants_and_grouping() {
    let names = [
        "constructed_none_ok_or_is_err",
        "constructed_none_ok_or_is_err_tripwire",
        "constructed_err_ok_is_none",
        "constructed_err_ok_is_none_tripwire",
        "constructed_ok_err_is_none",
        "constructed_ok_err_is_none_tripwire",
        "constructed_ok_ok_is_some",
        "constructed_ok_ok_is_some_tripwire",
        "grouped_enum_predicate",
        "grouped_enum_predicate_tripwire",
        "negated_enum_predicate",
        "negated_enum_predicate_tripwire",
        "grouped_enum_predicate_conjunction",
        "grouped_enum_predicate_conjunction_tripwire",
        "bare_negated_enum_predicate",
        "bare_negated_enum_predicate_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "constructed_none_ok_or_is_err",
        "constructed_err_ok_is_none",
        "constructed_ok_err_is_none",
        "constructed_ok_ok_is_some",
        "grouped_enum_predicate",
        "negated_enum_predicate",
        "grouped_enum_predicate_conjunction",
        "bare_negated_enum_predicate",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "constructed_none_ok_or_is_err_tripwire",
        "constructed_err_ok_is_none_tripwire",
        "constructed_ok_err_is_none_tripwire",
        "constructed_ok_ok_is_some_tripwire",
        "grouped_enum_predicate_tripwire",
        "negated_enum_predicate_tripwire",
        "grouped_enum_predicate_conjunction_tripwire",
        "bare_negated_enum_predicate_tripwire",
    ] {
        // A *refutation*, not merely "not verified": these tripwires are only
        // evidence of the conversion/parser if the false contract produced a
        // counterexample. `!is_verified()` would also accept a skip.
        assert_refuted(&report, name);
    }
}

/// `Option::or` and `Option::and` are total, and the *right* operand's tag and
/// payload cross.
///
/// Each combinator returns one of its two `Option`s by the receiver's tag, so the
/// result's tag is an `ite` on that tag and both payloads are carried. `or` is the
/// receiver on `Some` and the argument on `None`; `and` is the mirror, dropping the
/// receiver's payload on `Some`.
///
/// Three things are pinned, each a way the model could be wrong:
///
/// * the tag: `or` on a `None` receiver must take the *argument's* tag, and `and`
///   on a `Some` receiver must take the argument's -- so the two tripwires that
///   claim the receiver's own value are refuted.
/// * the payload: the selected payload is read back through `unwrap`, so a model
///   that recorded the wrong one refutes the true direction and cannot prove the
///   false one.
///
/// The drop-glue rule is shared with `ok`/`err`: `or` drops the argument's payload
/// on the `Some` path and `and` drops the receiver's, so a `T` whose destructor is
/// not modelled is refused rather than read as glue-free.
///
/// The *operand shapes* are pinned separately: a `checked_*` receiver's tag is the
/// arithmetic width while a seeded `Option` argument's is one bit, so the tags must
/// be normalised; `Option<T>::and<U>` returns `Option<U>`, so the receiver's
/// payload must never be `ite`-d with the argument's; and a constructed `None`
/// records no payload, so its absence must not refuse the call.
#[test]
fn option_or_and_are_total_and_select_the_right_operand() {
    let names = [
        "or_some_is_the_receiver",
        "or_some_is_the_receiver_tripwire",
        "or_none_is_the_argument",
        "or_none_is_the_argument_tripwire",
        "and_some_is_the_argument",
        "and_some_is_the_argument_tripwire",
        "and_none_is_the_receiver",
        "and_none_is_the_receiver_tripwire",
        "or_mixed_tag_widths_is_none",
        "or_mixed_tag_widths_tripwire",
        "or_mixed_tag_widths_none_is_argument",
        "and_different_payload_widths",
        "and_different_payload_widths_tripwire",
        "and_none_receiver_decides",
        "constructed_none_or_some",
        "constructed_some_or_none",
        "constructed_none_or_some_tripwire",
        "or_slices_selects_the_receiver",
        "or_slices_selects_the_receiver_tripwire",
        "and_slices_selects_the_argument",
        "and_slices_selects_the_argument_tripwire",
        "and_different_width_deref",
        "and_different_width_deref_tripwire",
        "and_scalar_receiver_ref_argument",
        "and_scalar_receiver_ref_argument_tripwire",
        "chained_or_selects_the_first",
        "chained_or_selects_the_first_cannot_prove_this",
        "and_with_a_conditional_argument",
        "and_with_a_conditional_argument_cannot_prove_this",
        "signed_or_element_is_signed",
        "signed_or_element_is_signed_cannot_prove_this",
        "signed_or_element_divides_signed",
        "signed_or_element_divides_signed_cannot_prove_this",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "or_some_is_the_receiver",
        "or_none_is_the_argument",
        "and_some_is_the_argument",
        "and_none_is_the_receiver",
        "or_mixed_tag_widths_is_none",
        "or_mixed_tag_widths_none_is_argument",
        "and_different_payload_widths",
        "and_none_receiver_decides",
        "constructed_none_or_some",
        "constructed_some_or_none",
        "or_slices_selects_the_receiver",
        "and_slices_selects_the_argument",
        "and_different_width_deref",
        "and_scalar_receiver_ref_argument",
        "chained_or_selects_the_first",
        "and_with_a_conditional_argument",
        "signed_or_element_is_signed",
        "signed_or_element_divides_signed",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "or_some_is_the_receiver_tripwire",
        "or_none_is_the_argument_tripwire",
        "and_some_is_the_argument_tripwire",
        "and_none_is_the_receiver_tripwire",
        "or_mixed_tag_widths_tripwire",
        "and_different_payload_widths_tripwire",
        "constructed_none_or_some_tripwire",
        "or_slices_selects_the_receiver_tripwire",
        "and_slices_selects_the_argument_tripwire",
        "and_different_width_deref_tripwire",
        "and_scalar_receiver_ref_argument_tripwire",
        "chained_or_selects_the_first_cannot_prove_this",
        "and_with_a_conditional_argument_cannot_prove_this",
        "signed_or_element_is_signed_cannot_prove_this",
        "signed_or_element_divides_signed_cannot_prove_this",
    ] {
        // A *refutation*, not merely "not verified": a swap of the two operands
        // must produce a counterexample, and a skip would not be evidence.
        assert_refuted(&report, name);
    }
}

/// `Option<&T>::copied()`/`cloned()` is the everyday `v.first().copied()` idiom:
/// the value the payload reference addresses, with the receiver's tag unchanged.
///
/// The model stores a `&T` payload as the value it addresses, so the result's
/// payload is the receiver's -- `v.first().copied()` and `*v.first().unwrap()`
/// name one word. Two things are pinned, each a way the model could be wrong:
///
/// * the payload: the copied value must be the slice's own element, so a claim
///   about the element verifies and a claim about a different value is refuted.
/// * the tag: `copied` keeps the receiver's tag, so on an empty slice `unwrap_or`
///   takes the default rather than panicking -- a model that fixed the tag to
///   `Some` would refute `copied_empty_is_none`.
///
/// `cloned` is the same shape as `copied` for a `Copy` element, so one arm serves
/// both and the `cloned` fixture pins that the shared arm is reached.
#[test]
fn option_copied_and_cloned_copy_the_payload_with_the_tag() {
    let names = [
        "copied_first_is_the_element",
        "copied_first_tripwire",
        "copied_get_is_the_element",
        "copied_get_tripwire",
        "copied_empty_is_none",
        "cloned_first_is_the_element",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "copied_first_is_the_element",
        "copied_get_is_the_element",
        "copied_empty_is_none",
        "cloned_first_is_the_element",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in ["copied_first_tripwire", "copied_get_tripwire"] {
        assert_refuted(&report, name);
    }
}

/// A trailing line comment on a variant line does not erase the enum layout.
///
/// `B = 3, // special` keeps the comma *before* the comment, so the reader that
/// trims a trailing comma from the raw line no longer finds one, rejects the
/// discriminant, and drops the whole layout -- taking every contract that names
/// a variant with it. The true contract must verify and the tripwire refute.
#[test]
fn a_trailing_comment_on_a_variant_keeps_the_layout() {
    let Some(report) = verify_realistic(&[
        "enum_trailing_comment_keeps_the_layout",
        "enum_trailing_comment_tripwire",
    ]) else {
        return;
    };
    let o = outcome(&report, "enum_trailing_comment_keeps_the_layout");
    assert!(o.is_verified(), "`enum_trailing_comment_keeps_the_layout` must verify, got: {o}");
    let t = outcome(&report, "enum_trailing_comment_tripwire");
    assert!(!t.is_verified(), "the trailing-comment tripwire must be refuted, got: {t}");
}

/// `Option::unwrap_or_default` is total, and its default is the payload's own zero.
///
/// The default of every scalar `Default` this tool models is the zero of the
/// payload's width (`0u8`, `0i32`, `false`), so the failure variant yields that
/// word rather than a fresh input. The `x.is_none()` pin makes the body's read the
/// default on every path, and the false twin (`ret == 7`) is refuted because the
/// `Some` path can carry any payload.
#[test]
fn option_unwrap_or_default_is_the_payload_or_zero() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret <= 255,
}
pub fn or_zero(x: Option<u8>) -> u8 { x.unwrap_or_default() }

spec! {
    requires: x.is_none(),
    ensures: ret == 0,
}
pub fn none_is_zero(x: Option<u8>) -> u8 { x.unwrap_or_default() }

spec! {
    requires: true,
    ensures: ret == 7,
}
pub fn cannot_prove_this(x: Option<u8>) -> u8 { x.unwrap_or_default() }
"#;
    for name in ["or_zero", "none_is_zero"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    let Some(o) = verify_src("cannot_prove_this", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`unwrap_or_default` must not be provable as a fixed `7`; got: {o}"
    );
}

/// Stage 2, enums: a `match` is a `switchInt` on a symbolic tag.
///
/// A `match` lowers to `_2 = discriminant(_1); switchInt(move _2) -> [...]`, so
/// the tag is an input. Before this it was read as unknown and every `match` was
/// `incomplete` with `unmodelled switch discriminant`. The tag's domain is the
/// enum's arity, which is a fact about the *type*, so assuming it is sound and is
/// what makes the `otherwise` arm -- lowered to `unreachable` -- genuinely
/// unreachable rather than a spurious panic.
///
/// The tripwire is what makes this evidence rather than a claim: a constant tag
/// (or one read as zero) would prove `enum_match_tripwire`, which is false.
#[test]
fn an_enum_match_is_a_switch_on_a_symbolic_tag() {
    let Some(report) = verify_realistic(&["enum_match_is_bounded"]) else { return };
    let o = outcome(&report, "enum_match_is_bounded");
    assert!(o.is_verified(), "`enum_match_is_bounded` must verify, got: {o}");
}

/// A variant payload is read through the downcast and is a symbolic input.
///
/// `Msg::Data(x)` lowers to `_3 = copy ((_1 as Data).0)`, so the payload is field
/// 0 of variant 1. The contract's `m.Data` is bound to the same variable the
/// downcast reads, so `ret == m.Data` on that arm is a claim about one value.
#[test]
fn an_enum_payload_is_read_through_the_downcast() {
    let Some(report) = verify_realistic(&["enum_payload_reads_through"]) else { return };
    let o = outcome(&report, "enum_payload_reads_through");
    assert!(o.is_verified(), "`enum_payload_reads_through` must verify, got: {o}");
}

/// A `match` arm *guard* is decided by the payload its borrow of a downcast reads.
///
/// `Msg::Data(n) if n < 10` lowers to `_4 = &((_1 as Data).0: u8); _6 = copy
/// (*_4)`, and the rvalue contains the word ` as ` inside its parentheses. A
/// parser that checked for a cast before a reference split that at the ` as `, so
/// the borrow got no address, `copy (*_4)` read `Unknown`, and the `switchInt` on
/// the guard reported "unmodelled switch discriminant". The true contract must
/// verify and the tripwire -- which claims the guard's *other* arm ran -- must be
/// refuted with a witness naming the payload.
#[test]
fn a_match_guard_reads_its_payload_through_a_borrow() {
    let Some(report) = verify_realistic(&["guarded_match_reads_its_payload"]) else { return };
    let o = outcome(&report, "guarded_match_reads_its_payload");
    assert!(o.is_verified(), "`guarded_match_reads_its_payload` must verify, got: {o}");

    let Some(report) = verify_realistic(&["guarded_match_tripwire"]) else { return };
    let t = outcome(&report, "guarded_match_tripwire");
    match t {
        FnOutcome::Failed { kind, .. } => assert_eq!(kind, "postcondition"),
        other => panic!("`guarded_match_tripwire` must be refuted, got: {other}"),
    }
}

/// A locally constructed variant has a *known* tag, so its `match` decides.
///
/// `let m = Mode::Idle;` lowers to `_1 = Mode::Idle;`, a bare path constant with
/// no `const ` prefix, and `Mode::Idle` resolves to the enum's declaration index.
/// The tag is therefore a constant, only the `Idle` arm is reachable, and the
/// contract is decided rather than left as a coverage gap. The companion
/// tripwire claims the `Off` arm ran, which the same model must refute.
#[test]
fn a_locally_constructed_variant_has_a_known_tag() {
    let Some(report) = verify_realistic(&["enum_constructed_locally"]) else { return };
    let o = outcome(&report, "enum_constructed_locally");
    assert!(o.is_verified(), "`enum_constructed_locally` must verify, got: {o}");
}

/// A constructed variant's payload is written where the downcast reads it.
///
/// `Msg::Data(9)` lowers to `_1 = Msg::Data(const 9_u8);`, so the tag is `1` and
/// the payload is field 0 of that variant. The match's `Data(x)` arm reads
/// `((_1 as Data).0: u8)`, which is the same field, so `ret == 9` is a claim
/// about the value the construction wrote -- not about a fresh input.
#[test]
fn a_constructed_variants_payload_is_read_through_the_downcast() {
    let Some(report) = verify_realistic(&["enum_constructed_payload_reads_through"]) else {
        return;
    };
    let o = outcome(&report, "enum_constructed_payload_reads_through");
    assert!(o.is_verified(), "`enum_constructed_payload_reads_through` must verify, got: {o}");
}

/// A unit variant has no payload, so naming one is refused rather than bound.
///
/// `m.Ping` is a unit variant. There is no value to read, so the contract must be
/// refused -- a model that bound every variant to the same payload would prove
/// this false contract. The refusal is `Skipped`, which is reported, not a
/// silent pass.
#[test]
fn a_unit_variant_has_no_payload_to_name() {
    let Some(report) = verify_realistic(&["enum_payload_tripwire"]) else { return };
    let o = outcome(&report, "enum_payload_tripwire");
    assert!(
        !o.is_verified(),
        "`enum_payload_tripwire` names a unit variant's payload and must be refused, got: {o}"
    );
}

/// A `match` on a standard-library enum *argument* is modelled.
///
/// `Option` and `Result` are the two enums a real function reads without any
/// source file declaring them: `checked_add` returns `Option<u8>`, and `?` threads
/// a `Result`. An *argument* of one of those types had no layout, so its tag was
/// never seeded and the `switchInt` on it came back an unmodelled switch
/// discriminant -- a refusal, not a verdict. The declared-enum argument (`Mode`)
/// and the locally constructed `Option` both worked; the argument form is the gap.
///
/// Both halves matter: the true contracts must verify (the tag and the payload are
/// seeded) and the tripwires must be refuted (the tag and the payload are *read*,
/// not free variables the contract could make true). A model that seeded a
/// constant tag would take one arm always and prove a false tripwire.
#[test]
fn a_standard_enum_argument_is_a_switch_on_a_seeded_tag() {
    let Some(report) = verify_realistic(&[
        "option_arg_match",
        "option_arg_match_tripwire",
        "result_arg_match",
        "result_arg_match_tripwire",
        "option_arg_payload_passthrough",
        "option_arg_payload_tripwire",
        "an_unguarded_option_payload_cannot_prove_this",
    ]) else {
        return;
    };
    for name in ["option_arg_match", "result_arg_match", "option_arg_payload_passthrough"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "option_arg_match_tripwire",
        "result_arg_match_tripwire",
        "option_arg_payload_tripwire",
        "an_unguarded_option_payload_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL: a `Skipped` means the shape is not modelled, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// The same shape in an isolated file, so the fix is pinned even if the corpus
/// entry is edited: a `match` on `Option<u8>` must produce a verdict, not the
/// "unmodelled switch discriminant" refusal.
///
/// The nested-type spelling is the part worth pinning separately -- the payload is
/// the type argument as *one* type, so `Option<u8>` carries a `u8` and a
/// `Result<u8, u16>` carries a `u8` for `Ok` and a `u16` for `Err`. Splitting the
/// argument list at the wrong level (or reading the payload as the whole `u8, u16`
/// text) would size the payload wrongly and the width assertion in the contract
/// would fail.
#[test]
fn a_standard_enum_argument_payload_has_its_own_width() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

        spec! {
            requires: true,
            ensures: ret <= 255,
        }
        pub fn opt_payload(x: Option<u8>) -> u8 {
            match x { Some(v) => v, None => 0 }
        }
        spec! {
            requires: true,
            ensures: ret <= 1,
        }
        pub fn res_payload(r: Result<u8, u16>) -> u8 {
            match r { Ok(_) => 0, Err(_) => 1 }
        }
    "#;
    let Some(o) = verify_src("opt_payload", src) else { return };
    assert!(o.is_verified(), "`opt_payload` must verify, got: {o}");
    let Some(o) = verify_src("res_payload", src) else { return };
    assert!(o.is_verified(), "`res_payload` must verify, got: {o}");
}

/// A `match` on an enum reached **through a reference** must decide.
///
/// `match *e` lowers to `_2 = discriminant((*_1))`, which has *two* closing parens.
/// The parser trimmed only one, so the place failed to parse, the discriminant was
/// `Unknown`, and every such `match` was reported `unmodelled switch discriminant`.
/// Measured on `serde_json`: 172 functions. Found by running the frontend over the
/// crate; the curated corpora never matched through a reference.
#[test]
fn an_enum_matched_through_a_reference_decides() {
    let src = "pub enum E { A(u8), B, C }\n\
               /// ensures: ret <= 1\n\
               pub fn f(e: &E) -> u8 { match *e { E::A(x) => x % 2, E::B => 1, E::C => 0 } }\n\
               /// ensures: ret == 2\n\
               pub fn f_tripwire(e: &E) -> u8 { match *e { E::A(x) => x % 2, E::B => 1, E::C => 0 } }\n";
    let Some(ok) = verify_src("f", src) else { return };
    assert!(matches!(ok, FnOutcome::Verified { .. }), "a reference match must decide, got {ok}");
    let Some(bad) = verify_src("f_tripwire", src) else { return };
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "`ret == 2` is false on every arm, so it must be refuted, got {bad}"
    );
}

/// A tag a *caller* built must reach the callee's `match`.
///
/// The caller's `E::A(x)` writes a tag into its own local; the callee matches on it.
/// The tag has to cross the call boundary, or the callee's `switchInt` has nothing to
/// compare against. Found on `serde_json` (`ParserNumber::visit` called from
/// `deserialize_any`); measured before the fix as `incomplete`.
#[test]
fn an_enum_tag_built_by_a_caller_reaches_the_callee() {
    let src = "pub enum E { A(u8), B, C }\n\
               /// ensures: ret <= 1\n\
               fn inner(e: &E) -> u8 { match *e { E::A(x) => x, E::B => 1, E::C => 0 } }\n\
               /// requires: x == 0\n\
               /// ensures: ret == 0\n\
               pub fn outer(x: u8) -> u8 { let e = E::A(x); inner(&e) }\n\
               /// requires: x == 0\n\
               /// ensures: ret == 1\n\
               pub fn outer_tripwire(x: u8) -> u8 { let e = E::A(x); inner(&e) }\n";
    let Some(ok) = verify_src("outer", src) else { return };
    assert!(
        matches!(ok, FnOutcome::Verified { .. }),
        "the caller's tag must reach the callee, got {ok}"
    );
    let Some(bad) = verify_src("outer_tripwire", src) else { return };
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "`ret == 1` is false when the tag reached the callee (the A arm returns 0), got {bad}"
    );
}

/// A `#[cfg]`-disabled enum variant is not part of the type, so a `match` over the
/// enabled ones is exhaustive and its `otherwise` arm is unreachable.
///
/// The reader counted every variant the *source* writes. With one extra, the tag
/// domain is too wide, rustc's `unreachable` arm looks reachable, and the function is
/// reported as a panic -- `serde_json`'s `ParserNumber` has a
/// `#[cfg(feature = "arbitrary_precision")]` variant and three functions were `failed`
/// for a panic that cannot happen.
#[test]
fn a_cfg_gated_variant_is_not_part_of_the_tag_domain() {
    let src = "pub enum P { A(u8), B, #[cfg(feature = \"extra\")] C(String) }\n\
               /// ensures: ret <= 1\n\
               pub fn f(p: P) -> u8 { match p { P::A(x) => x % 2, P::B => 1 } }\n";
    // The feature is off, which is how the crate is compiled: the match is exhaustive.
    let Some(ok) = verify_src_with("f", src, &probe_opts_with_cfgs(&["feature=\"std\""])) else {
        return;
    };
    assert!(
        matches!(ok, FnOutcome::Verified { .. }),
        "a disabled variant must not widen the tag domain, got {ok}"
    );
    // Nobody has to name the features: the compiler is asked which options are on.
    let Some(plain) = verify_src_with("f", src, &probe_opts()) else { return };
    assert!(plain.is_verified(), "a feature nobody turned on is off, got {plain}");
}

/// A `discriminant` of a **projected** place is refused, not answered with the base
/// local's tag.
///
/// `match o { Outer::A(Inner::X(_)) => 0, Outer::A(Inner::Y) => 1, _ => 2 }` lowers
/// the inner match to `discriminant((((*_1) as A).0))`: a downcast and a field on
/// the *outer* enum's local. The tag store is keyed by local, so answering it there
/// returned the **outer** tag -- and both inner arms share `Outer::A`'s tag, so the
/// inner match collapsed to its first arm and a contract about the second was
/// proved. A projected place is refused (`Val::Unknown`), which is the refusal the
/// shape had before the parser learned to read a parenthesised place; the
/// unprojected `discriminant((*_1))` -- the outer match, and every `match` on an
/// enum *reference* -- still decides.
#[test]
fn a_nested_enum_match_is_not_the_outer_tag() {
    let src = "pub enum Inner { X(u8), Y }\n\
               pub enum Outer { A(Inner), B }\n\
               /// ensures: ret <= 1\n\
               pub fn outer_only(o: &Outer) -> u8 { match o { Outer::A(_) => 0, Outer::B => 1 } }\n\
               /// ensures: ret == 0\n\
               pub fn nested_pattern_tripwire(o: &Outer) -> u8 {\n\
                   match o { Outer::A(Inner::X(_)) => 0, Outer::A(Inner::Y) => 1, Outer::B => 0 }\n\
               }\n";
    let Some(ok) = verify_src("outer_only", src) else { return };
    assert!(
        matches!(ok, FnOutcome::Verified { .. }),
        "an unprojected discriminant must still decide, got {ok}"
    );
    // `Outer::A(Inner::Y)` returns 1 and every other arm returns 0, so `ret == 0` is
    // false. Reading the *outer* tag for the inner match collapses the two `A` arms
    // onto the first and proves it -- the tag is `Outer::A`'s, `0`, for both.
    let Some(bad) = verify_src("nested_pattern_tripwire", src) else { return };
    assert!(
        !matches!(bad, FnOutcome::Verified { .. }),
        "the inner tag is not the outer one, so `ret == 0` must not be proved, got {bad}"
    );
}

/// Which enum a field has is its struct's to say, whatever else has the name: every arm of
/// a `match` on it can be reached, and no other.
#[test]
fn a_field_has_the_variants_of_its_own_enum() {
    let arms = "{ Op::A => 1, Op::B => 2 }";
    let cases = [
        ("alone", "pub enum Op { A, B } pub struct C { pub op: Op }", "&C"),
        ("in a tuple struct", "pub enum Op { A, B } pub struct C(Op);", "&C"),
        (
            "with one of the name in another module",
            "pub enum Op { A, B } pub struct C { pub op: Op } pub mod b { pub enum Op { Other } }",
            "&C",
        ),
        (
            "as a type argument besides",
            "pub enum Op { A, B }
             pub struct C { pub op: Op, pub marker: core::marker::PhantomData<Op> }",
            "&C",
        ),
        (
            "with a const parameter of the name",
            "pub enum Op { A, B } pub struct C<T: Copy, const Op: usize> { pub op: Op, pub t: T }",
            "&C<u8, 4>",
        ),
        (
            "behind a field that is not in this build",
            "pub enum Small { Only } pub enum Op { A, B }
             pub struct C { #[cfg(any())] pub spare: Small, pub op: Op }",
            "&C",
        ),
        (
            "through a type parameter of the name",
            "pub enum Op { A, B }
             pub mod a { pub enum Op { Only } pub struct C /* it */ <Op> { pub op: Op } }",
            "&a::C<Op>",
        ),
    ];
    for (what, items, ty) in cases {
        let field = if items.contains("C(Op)") { "c.0" } else { "c.op" };
        let source = format!(
            "{items}\n/// ensures: ret >= 1 && ret <= 2\npub fn good(c: {ty}) -> u8 {{ match {field} {arms} }}\n\
             /// ensures: ret == 1\npub fn first(c: {ty}) -> u8 {{ match {field} {arms} }}\n\
             /// ensures: ret == 2\npub fn second(c: {ty}) -> u8 {{ match {field} {arms} }}\n"
        );
        let Some(all) = verify_all_src(&source) else { return };
        let got = ["good", "first", "second"].map(|f| verdict(pick(&all, f)));
        assert_eq!(got, ["verified", "failed", "failed"], "{what}");
    }
}

/// A field that is written is what was written, by the function itself or by one it calls.
#[test]
fn a_match_reads_the_variant_a_field_was_given() {
    let items = "#[derive(Clone, Copy)] pub enum Op { A, B } pub struct C { pub op: Op }
                 fn set(c: &mut C) { c.op = Op::B; }
                 fn pick(c: &C) -> u8 { match c.op { Op::A => 1, Op::B => 2 } }";
    let cases = [
        ("", "let mut c = C { op: Op::A }; c.op = Op::B; pick(&c)"),
        ("c: &mut C", "c.op = Op::B; match c.op { Op::A => 1, Op::B => 2 }"),
        ("c: &mut C", "set(c); match c.op { Op::A => 1, Op::B => 2 }"),
        (
            "d: C",
            "let mut c = C { op: Op::A }; if let Op::A = d.op { set(&mut c) } else { c = d } pick(&c)",
        ),
    ];
    for (i, (params, body)) in cases.iter().enumerate() {
        let source = format!(
            "{items}\n/// ensures: ret == 2\npub fn good({params}) -> u8 {{ {body} }}\n\
             /// ensures: ret == 1\npub fn stale({params}) -> u8 {{ {body} }}\n"
        );
        let Some(all) = verify_all_src(&source) else { return };
        let got = ["good", "stale"].map(|f| verdict(pick(&all, f)));
        assert_eq!(got, ["verified", "failed"], "case {i}: {body}");
    }
}

/// The discriminants of an `i16` whose low eight bits are the same are two all the same.
#[test]
fn an_arm_is_for_one_discriminant() {
    told_apart(
        r#"
#[repr(i16)]
#[derive(Clone, Copy)]
pub enum E { A = -1, B = 255, C = 3 }
spec! { requires: matches!(e, E::A), ensures: ret == 1 }
pub fn first(e: E) -> u8 { match e { E::A => 1, E::B => 2, E::C => 3 } }
spec! { requires: matches!(e, E::A), ensures: ret == 2 }
pub fn first_cannot_prove_this(e: E) -> u8 { match e { E::A => 1, E::B => 2, E::C => 3 } }
spec! { ensures: ret == matches!(e, E::B) }
pub fn second(e: E) -> bool { match e { E::B => true, _ => false } }
spec! { ensures: ret }
pub fn one_of_them(e: E) -> bool {
    let seen = match e { E::A => 1u32, E::B => 2, E::C => 4 };
    seen.count_ones() == 1 && !(seen == 2 && matches!(e, E::A))
}
"#,
    );
}

/// The methods of `Ordering`, in functions and in contracts. `then_with` calls its closure
/// where the two are equal and nowhere else, and a method of the crate is not the library's.
#[test]
fn the_methods_of_an_order_say_what_it_is() {
    told_apart(
        r#"
use std::cmp::Ordering;
/// ensures: ret == (a < b)
pub fn lt(a: u8, b: u8) -> bool { a.cmp(&b).is_lt() }
/// ensures: ret == (a < b)
pub fn lt_cannot_prove_this(a: u8, b: u8) -> bool { a.cmp(&b).is_le() }
/// ensures: ret == ((a > b, a == b), (a != b, a <= b))
pub fn others(a: u8, b: u8) -> ((bool, bool), (bool, bool)) {
    let o = a.cmp(&b);
    ((o.is_gt(), o.is_eq()), (o.is_ne(), o.is_le()))
}
/// ensures: ret == (a >= b)
pub fn of_floats(a: f32, b: f32) -> bool { a.partial_cmp(&b).is_some_and(Ordering::is_ge) }
/// ensures: ret == !(a < b)
pub fn of_floats_cannot_prove_this(a: f32, b: f32) -> bool {
    a.partial_cmp(&b).is_some_and(|o| o.is_ge())
}
/// ensures: ret == b.cmp(&a) && ret.is_lt() == (a > b)
pub fn turned(a: i64, b: i64) -> Ordering { a.cmp(&b).reverse() }
/// ensures: ret == a.cmp(&b)
pub fn turned_cannot_prove_this(a: i64, b: i64) -> Ordering { a.cmp(&b).reverse() }
/// ensures: ret == a.cmp(&b)
pub fn then(a: (u8, i8), b: (u8, i8)) -> Ordering { a.0.cmp(&b.0).then(a.1.cmp(&b.1)) }
/// ensures: ret == a.cmp(&b)
pub fn then_with(a: (u8, i8), b: (u8, i8)) -> Ordering {
    a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1))
}
/// ensures: ret == a.cmp(&b)
pub fn then_with_cannot_prove_this(a: (u8, i8), b: (u8, i8)) -> Ordering {
    a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1))
}
/// requires: a != b
pub fn no_call(a: u8, b: u8) -> Ordering { a.cmp(&b).then_with(|| panic!()) }
/// requires: a != b || a == 3
pub fn a_call_cannot_prove_this(a: u8, b: u8) -> Ordering { a.cmp(&b).then_with(|| panic!()) }
/// ensures: ret == (a.cmp(&b) == Ordering::Less) && a.partial_cmp(&b) == Some(a.cmp(&b))
pub fn in_a_contract(a: Option<i8>, b: Option<i8>) -> bool { a < b }
/// ensures: ret == a.cmp(&3)
pub fn with_a_number(a: i8) -> Ordering { a.cmp(&3) }
/// ensures: ret == a.cmp(&3)
pub fn with_a_number_cannot_prove_this(a: i8) -> Ordering { (a as u8).cmp(&3) }
trait Backwards { fn is_lt(&self) -> bool; }
struct Mine(Ordering);
impl Backwards for Mine { fn is_lt(&self) -> bool { self.0.is_gt() } }
/// ensures: ret == (a > b)
pub fn a_name_of_the_crate(a: u8, b: u8) -> bool { Mine(a.cmp(&b)).is_lt() }
/// ensures: ret == (a < b)
pub fn a_name_of_the_crate_cannot_prove_this(a: u8, b: u8) -> bool { Mine(a.cmp(&b)).is_lt() }
pub struct Flat(u8);
impl Flat { pub fn cmp(&self, _: &Flat) -> bool { true } }
/// ensures: ret == a.cmp(&b)
pub fn a_cmp_of_the_crate(a: Flat, b: Flat) -> bool { a.0 == a.0 || b.0 == 1 }
"#,
    );
    // The order of a pair is not that of its last part, floats have none, and numbers of two types
    // are not ordered.
    none_is_proved(
        r#"
use std::cmp::Ordering;
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct K(u8, u8);
/// ensures: ret == a.cmp(&b)
pub fn derived(a: K, b: K) -> Ordering { a.1.cmp(&b.1) }
/// ensures: ret == a.cmp(&b)
pub fn no_total_order(a: f32, b: f32) -> Ordering { a.total_cmp(&b) }
/// ensures: ret == a.cmp(&b)
pub fn two_types(a: u8, b: u16) -> Ordering { u16::from(a).cmp(&b) }
"#,
    );
}

/// `as` gives the discriminant, in the type that it is cast to.
#[test]
fn an_enum_is_cast_to_its_discriminant() {
    told_apart(
        r#"
#[derive(Clone, Copy)]
pub enum Level { High = 3, Low = -1, Mid = 200 }
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Byte { A, B = 200, C }
/// ensures: ret == a as i64
pub fn a(a: Level) -> i64 { a as i64 }
/// ensures: ret == a as i64
pub fn a_cannot_prove_this(a: Level) -> i64 { a as u8 as i64 }
/// ensures: ret == a as i8 as i32
pub fn b(a: Byte) -> i32 { a as i8 as i32 }
/// ensures: ret == a as i32
pub fn b_cannot_prove_this(a: Byte) -> i32 { a as i8 as i32 }
/// ensures: ret == (Level::Low as u8) - (Level::Mid as u8)
pub fn c() -> u8 { 55 }
/// ensures: ret == a.cmp(&b) as i8
pub fn d(a: u8, b: u8) -> i8 { a.cmp(&b) as i8 }
/// ensures: ret == a.cmp(&b) as i8
pub fn d_cannot_prove_this(a: u8, b: u8) -> i8 { b.cmp(&a) as i8 }
"#,
    );
    // One with fields has no number, and none is a `char` or an `f32`.
    none_is_proved(
        r#"
#[derive(Clone, Copy)]
pub enum Has { A(u8), B }
#[derive(Clone, Copy)]
pub enum One { X = 5 }
/// ensures: ret == a as u8
pub fn fields(a: Has) -> u8 { if let Has::A(_) = a { 0 } else { 1 } }
/// ensures: ret == a as f32
pub fn a_real(a: One) -> f32 { 5.0 }
/// ensures: ret == a as char
pub fn a_char(a: One) -> char { '\u{5}' }
"#,
    );
}

/// `PhantomData` holds nothing, and is what a struct with it is made and compared with.
#[test]
fn a_marker_is_a_value_like_any_other() {
    told_apart(
        r#"
use std::marker::PhantomData;
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Id<T> { n: u32, of: PhantomData<T> }
pub struct Bytes<'a> { n: u32, of: PhantomData<&'a [u8]> }
/// ensures: ret.n == n
pub fn made<T>(n: u32) -> Id<T> { Id { n, of: PhantomData } }
/// ensures: ret.n == 1
pub fn made_cannot_prove_this<T>(n: u32) -> Id<T> { Id { n, of: PhantomData } }
/// ensures: ret.n == n
pub fn of_a_reference<'a>(n: u32) -> Bytes<'a> { Bytes { n, of: PhantomData } }
/// ensures: ret == (a.n == b.n)
pub fn compared(a: Id<u8>, b: Id<u8>) -> bool { a == b }
/// ensures: ret
pub fn compared_cannot_prove_this(a: Id<u8>, b: Id<u8>) -> bool { a == b }
/// ensures: ret == (a.n < b.n)
pub fn ordered(a: Id<u8>, b: Id<u8>) -> bool { a < b }
/// ensures: ret.n == 0
pub fn by_default() -> Id<u8> { Id::default() }
/// ensures: ret == 0
pub fn has_no_size<T>() -> usize { std::mem::size_of::<PhantomData<T>>() }
"#,
    );
}

/// A variant that would hold a value of a type that has none is never there.
#[test]
fn a_variant_that_cannot_be_is_none() {
    told_apart(
        r#"
use std::convert::Infallible;
use std::mem::MaybeUninit;
pub enum No {}
pub struct Never { no: No }
/// ensures: x == Ok(ret)
pub fn unwrapped(x: Result<u8, Infallible>) -> u8 { x.unwrap() }
/// ensures: ret == 0
pub fn unwrapped_cannot_prove_this(x: Result<u8, Infallible>) -> u8 { x.unwrap() }
/// ensures: ret == 1
pub fn deep(x: Option<(u8, Never)>, y: Option<&No>, z: Option<Box<No>>) -> u8 {
    if x.is_some() || y.is_some() || z.is_some() { panic!() }
    1
}
/// ensures: ret == 1
pub fn deep_cannot_prove_this(x: Option<(u8, bool)>) -> u8 { if x.is_some() { panic!() } 1 }
/// requires: xs.len() > 3
/// ensures: ret
pub fn in_a_slice(xs: &[Result<u8, Infallible>]) -> bool { xs[2].is_ok() }
/// requires: xs.len() > 3
/// ensures: ret
pub fn in_a_slice_cannot_prove_this(xs: &[Result<Infallible, u8>]) -> bool { xs[2].is_ok() }
/// ensures: ret
pub fn not_written_cannot_prove_this(x: Option<MaybeUninit<No>>) -> bool { x.is_none() }
/// ensures: false
pub fn nobody_calls_this(x: No, y: u8) -> u8 { y + 1 }
/// ensures: ret == 2
pub fn beside(x: Result<Never, Never>, y: u8) -> u8 { y }
/// ensures: ret == 2
pub fn beside_cannot_prove_this(x: Result<Never, u8>, y: u8) -> u8 { y }
"#,
    );
}

#[test]
fn an_option_is_filled_and_emptied_in_its_place() {
    told_apart(
        "/// ensures: ret == x.unwrap_or(4)\n\
         pub fn filled(mut x: Option<u8>) -> u8 { *x.get_or_insert(4) }\n\
         /// ensures: ret == 4\n\
         pub fn filled_cannot_prove_this(mut x: Option<u8>) -> u8 { *x.get_or_insert(4) }\n\
         /// ensures: ret == Some(5)\n\
         pub fn set(mut x: Option<u8>) -> Option<u8> {\n    \
             x.insert(4);\n    *x.get_or_insert_with(|| 7) += 1;\n    x\n}\n\
         /// ensures: ret == Some(8)\n\
         pub fn set_cannot_prove_this(mut x: Option<u8>) -> Option<u8> {\n    \
             x.insert(4);\n    *x.get_or_insert_with(|| 7) += 1;\n    x\n}\n\
         /// ensures: ret.0.is_some() == (x.is_some() && x.unwrap() > 3)\n\
         /// ensures: ret.1.is_some() == (x.is_some() && x.unwrap() <= 3)\n\
         pub fn taken(mut x: Option<u8>) -> (Option<u8>, Option<u8>) {\n    \
             let t = x.take_if(|v| *v > 3);\n    (t, x)\n}\n\
         /// ensures: ret.is_none_or(|v| v > 3)\n\
         pub fn taken_cannot_prove_this(mut x: Option<u8>) -> Option<u8> {\n    \
             x.take_if(|v| { *v = v.wrapping_add(1); *v > 3 });\n    x\n}\n",
    );
}

#[test]
fn an_option_in_a_result_is_turned_inside_out() {
    told_apart(
        "/// ensures: ret.is_err() == (x.is_some() && x.unwrap().is_err())\n\
         /// ensures: ret.is_err() || ret.unwrap().is_some() == x.is_some()\n\
         pub fn out(x: Option<Result<u8, u16>>) -> Result<Option<u8>, u16> { x.transpose() }\n\
         /// ensures: ret.is_ok()\n\
         pub fn out_cannot_prove_this(x: Option<Result<u8, u16>>) -> Result<Option<u8>, u16> {\n    \
             x.transpose()\n}\n\
         /// ensures: ret.is_some() == (x.is_err() || x.unwrap().is_some())\n\
         /// ensures: ret.is_none() || ret.unwrap().is_err() == x.is_err()\n\
         pub fn back(x: Result<Option<u8>, u16>) -> Option<Result<u8, u16>> { x.transpose() }\n\
         /// ensures: ret.is_some()\n\
         pub fn back_cannot_prove_this(x: Result<Option<u8>, u16>) -> Option<Result<u8, u16>> {\n    \
             x.transpose()\n}\n\
         /// ensures: ret.is_some() == (x.is_some() && x.unwrap().is_some() && y.is_some())\n\
         /// ensures: ret.is_none_or(|p| Some(p.1) == y)\n\
         pub fn both(x: Option<Option<u8>>, y: Option<u8>) -> Option<(u8, u8)> {\n    \
             x.flatten().zip(y)\n}\n\
         /// ensures: ret.is_some() == x.is_some()\n\
         pub fn both_cannot_prove_this(x: Option<Option<u8>>, y: Option<u8>) -> Option<(u8, u8)> {\n    \
             x.flatten().zip(y)\n}\n\
         /// ensures: ret == (x.is_none() || x.unwrap() > 3)\n\
         pub fn none_or(x: Option<u8>) -> bool { x.is_none_or(|v| v > 3) }\n\
         /// ensures: ret == (x.is_some() && x.unwrap() > 3)\n\
         pub fn none_or_cannot_prove_this(x: Option<u8>) -> bool { x.is_none_or(|v| v > 3) }\n\
         /// ensures: ret == x\n\
         pub fn shown(x: Option<u8>) -> Option<u8> { x.inspect(|v| assert!(*v < 255 || true)) }\n\
         /// ensures: ret == x\n\
         pub fn shown_cannot_prove_this(x: Option<u8>) -> Option<u8> { x.inspect(|v| assert!(*v < 255)) }\n",
    );
}
