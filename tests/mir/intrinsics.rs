//! Models of `core`'s integer, ordering and conversion methods.

use crate::support::{assert_refuted, outcome, verify_realistic, verify_src};
use verif::mir::verify::FnOutcome;

/// A `u16` product is decided end to end, which the product bound now admits.
///
/// The `u16` `saturating_mul` in the corpus used to report "past what the model
/// covers": the widened product test needs a `2w`-bit multiplier, and the bound
/// stopped the widening at `2w == 16`. The bound is 16 now, so the guarded
/// fixture must verify and the deliberately unguarded one must still be refuted.
/// The pair matters more than the verify: a bound raised without the refutation
/// would be a model that proves the wrong thing, which is worse than one that
/// declines.
#[test]
fn a_u16_product_is_decided_end_to_end() {
    let Some(report) = verify_realistic(&["u16_product_guarded"]) else { return };
    let o = outcome(&report, "u16_product_guarded");
    assert!(o.is_verified(), "`u16_product_guarded` must verify, got: {o}");

    let Some(report) = verify_realistic(&["u16_product_unguarded_tripwire"]) else { return };
    let o = outcome(&report, "u16_product_unguarded_tripwire");
    let FnOutcome::Failed { .. } = o else {
        panic!("`u16_product_unguarded_tripwire` is false and must be refuted, got: {o}");
    };
}

/// The complement bit counts `count_zeros`, `leading_ones` and `trailing_ones`,
/// each pinned by a true half and a tripwire.
///
/// Each is `core`'s own definition -- the corresponding *positive* count of `!x`
/// -- so a model that summed the wrong polarity would be wrong by the complement,
/// which is a wrong value and not a weaker proof. `count_zeros` is pinned at a
/// single operand where the two polarities disagree, and the two one-sided counts
/// are pinned at the boundary of their precondition. The tripwires are the
/// evidence the count is read at all: a constant answer would prove neither the
/// true half nor the false one.
#[test]
fn the_complement_bit_counts_agree_with_rust() {
    let verified = [
        "count_zeros_of_zero_is_the_width",
        "leading_ones_of_a_top_bit_value",
        "trailing_ones_of_a_small_value",
    ];
    let refuted = [
        "count_zeros_of_zero_is_the_width_tripwire",
        "leading_ones_of_a_top_bit_value_tripwire",
        "trailing_ones_of_a_small_value_tripwire",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
    }
}

/// `is_power_of_two` is modelled as a `bool` the `if` branches on.
///
/// This is the `bool`-channel pin, and it is a different kind of test from the
/// bit counts: the model produces a `Pred` rather than a `Var`, and the executor
/// writes it as a `Val::Bool`. A model that wrote a one-bit *word* into the
/// destination would leave the local readable only as a word, and the postcondition
/// `ret == true` would not read it -- so `is_power_of_two_of_the_top_bit` fails
/// rather than passing by accident. The zero tripwire is the sharp one: `0` is the
/// single value the bare `x & (x - 1) == 0` mask test would accept, so a model
/// that dropped the `x != 0` conjunct would *prove* the false contract.
#[test]
fn is_power_of_two_is_a_modelled_bool() {
    let verified = ["is_power_of_two_of_the_top_bit", "is_power_of_two_of_three"];
    let refuted = ["is_power_of_two_of_zero_tripwire"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
    }
}

/// The `bool` is consumed by a `switchInt`, not only read in a postcondition.
///
/// `is_power_of_two_is_a_modelled_bool` returns the predicate, so the `bool`
/// reaches the return place and the obligation reads it there; a regression in
/// *branching* on it would leave those tests green. These fixtures put the
/// predicate in an `if`, where the executor has to turn the `Pred` into a path
/// condition and take one of two arms returning different constants. The two
/// arms are pinned separately, so a model that took a constant arm fails one of
/// them, and the zero tripwire pins the `x != 0` conjunct *through the branch*:
/// a model that dropped it takes the `then` arm and proves the false `ret == 7`.
#[test]
fn is_power_of_two_branches_on_the_predicate() {
    let verified = [
        "is_power_of_two_branching_takes_the_true_arm",
        "is_power_of_two_branching_takes_the_false_arm",
    ];
    let refuted = ["is_power_of_two_branching_of_zero_tripwire"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
    }
}

/// `midpoint`, `next_multiple_of` (and its `checked_` counterpart), the two
/// logarithms and the `next_power_of_two` pair, pinned in both directions.
///
/// `core::num` methods added as a group. The true halves pin the *value* --
/// `midpoint` of an overflowing sum (`255.midpoint(255) == 255`, not the wrapped
/// `254`), the truncating rounding (`(-5).midpoint(-2) == -3`, not the floor
/// `-4`), `next_multiple_of` of an exact multiple (the identity, which a model
/// that always added `b` gets wrong), the logs at their boundary values
/// (`ilog2(1) == 0`, `ilog10(9) == 0`), and `next_power_of_two` at the three
/// boundaries that separate a right model from a plausible wrong one (`0 -> 1`,
/// a power of two rounding to itself, and `100 -> 128`). Each true half has a
/// `_cannot_prove_this` twin that the same wrong model would prove, so a green
/// verdict on the twin fails the test.
///
/// The panic-shaped methods carry the opposite evidence: `next_multiple_of` that
/// overflows, `ilog2`/`ilog10` of zero, and `next_power_of_two` of `129` must
/// *fail* with the panic obligation, and a control
/// (`next_multiple_of_is_panic_free_here`, `next_power_of_two_is_panic_free_here`)
/// must verify, so a model that reported a panic unconditionally cannot pass. The
/// `checked_` counterparts are the value-shaped ones: `Some(128)` where the plain
/// method would not panic, `None` where it would -- for both the power-of-two and
/// the multiple-of pairs, including the zero divisor for the latter.
#[test]
fn the_new_num_methods_verify_and_their_tripwires_refute() {
    let verified = [
        "midpoint_self_is_the_identity",
        "midpoint_of_an_overflowing_sum",
        "midpoint_rounds_toward_zero",
        "midpoint_signed_truncates",
        "midpoint_is_between",
        "next_multiple_of_rounds_up",
        "next_multiple_of_an_exact_multiple_is_the_identity",
        "next_multiple_of_is_panic_free_here",
        "checked_next_multiple_of_rounds_up",
        "checked_next_multiple_of_that_overflows_is_none",
        "checked_next_multiple_of_by_zero_is_none",
        "ilog2_of_100",
        "ilog2_of_one_is_zero",
        "ilog2_of_a_signed_100",
        "ilog2_is_bounded",
        "ilog10_of_100",
        "ilog10_below_ten_is_zero",
        "ilog10_of_a_u32_thousand",
        "ilog10_is_bounded",
        "checked_ilog2_in_range",
        "checked_ilog2_of_zero_is_none",
        "checked_ilog10_in_range",
        "checked_ilog10_of_zero_is_none",
        "checked_ilog2_of_a_negative_is_none",
        "next_power_of_two_rounds_up",
        "next_power_of_two_of_a_power_is_itself",
        "next_power_of_two_of_zero_is_one",
        "next_power_of_two_of_a_u32_thousand",
        "next_power_of_two_is_panic_free_here",
        "checked_next_power_of_two_in_range",
        "checked_next_power_of_two_out_of_range_is_none",
    ];
    let refuted = [
        "midpoint_of_an_overflowing_sum_cannot_prove_this",
        "midpoint_rounds_toward_zero_cannot_prove_this",
        "midpoint_signed_truncates_cannot_prove_this",
        "midpoint_is_between_cannot_prove_this",
        "next_multiple_of_rounds_up_cannot_prove_this",
        "checked_next_multiple_of_overflow_is_some_cannot_prove_this",
        "ilog2_of_100_cannot_prove_this",
        "ilog10_of_100_cannot_prove_this",
        "checked_ilog2_overflow_is_some_cannot_prove_this",
        "checked_ilog2_of_a_negative_cannot_prove_this",
        "next_power_of_two_rounds_up_cannot_prove_this",
        "checked_next_power_of_two_in_range_cannot_prove_this",
        "checked_next_power_of_two_payload_cannot_prove_this",
    ];
    // The panic-shaped fixtures fail with a *panic* obligation, so the kind is
    // asserted too: a postcondition failure on one of them would be a different
    // finding and must not satisfy the test.
    let panics = [
        "next_multiple_of_that_overflows_panics",
        "ilog2_of_zero_panics",
        "ilog10_of_zero_panics",
        "next_power_of_two_that_overflows_panics",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
    }
    let Some(report) = verify_realistic(&panics) else { return };
    for name in panics {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must fail on its panic obligation, got: {o}");
        };
        assert!(
            kind.starts_with("panic"),
            "`{name}` must fail on a panic obligation, got kind `{kind}`"
        );
    }
}

/// `is_negative`/`is_positive` are modelled as signed comparisons, not bit tests.
///
/// The signedness is the whole point: `i8::MIN` is `0x80`, the *largest* unsigned
/// byte, so a model that read the top bit as a plain bit (or compared unsigned)
/// would call it positive and refute `is_negative_of_min`. The zero tripwire is
/// the sharp one in the other direction: `0` is neither sign, so a model that
/// answered `x != 0` for `is_positive`, or the bare top bit for `is_negative`,
/// would *prove* a false contract. The `MAX`/`MIN`/`-1` pins name the boundary
/// values, so a failure names the value that broke rather than only the function.
#[test]
fn the_sign_predicates_are_signed_comparisons() {
    let verified = [
        "is_negative_of_min",
        "is_negative_of_max",
        "is_positive_of_max",
        "is_negative_branching_takes_the_true_arm",
    ];
    let refuted = ["is_negative_of_zero_tripwire", "is_positive_of_minus_one_tripwire"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
    }
}

/// The mixed-signedness additions, each pinned in both directions.
///
/// Every shape gets a true contract *and* a false one with a concrete witness, so
/// the suite carries the negative direction the standing tripwire rule requires:
/// a model that proves a false claim about `add_signed`/`add_unsigned` fails here
/// rather than passing because every fixture happened to be true. The false pins
/// are chosen to separate the readings that the true pins cannot:
///
/// * `overflowing_add_signed_wrong_flag_tripwire` (`250u8 + (-1i8)`, in range) is
///   the one a *bare-carry* flag model would prove, since the carry fires there.
/// * `overflowing_add_unsigned_wrong_flag_tripwire` (`1i8 + 1u8`, in range) is
///   the one a *signed-addition* flag model would prove.
/// * `saturating_add_unsigned_wrong_value_tripwire` names the *wrapping* answer,
///   which pins that the two families are not the same shape.
///
/// The checked family is read through a `match` rather than `ret.is_some()`,
/// because the contract language cannot name an `Option` payload; the arm the
/// match takes is what the `Some`/`None` verdicts pin.
#[test]
fn the_mixed_signedness_additions_verify_and_their_tripwires_refute() {
    let verified = [
        "wrapping_add_signed_of_a_negative",
        "saturating_add_signed_clamps_to_zero",
        "overflowing_add_signed_below_zero_is_overflow",
        "overflowing_add_signed_within_range_is_not_overflow",
        "overflowing_add_signed_past_the_top_tripwire",
        "wrapping_add_unsigned_of_the_top_bit",
        "saturating_add_unsigned_clamps_to_signed_max",
        "saturating_add_unsigned_top_bit_tripwire",
        "checked_add_signed_in_range_is_the_sum",
        "checked_add_unsigned_in_range_is_the_sum",
        "overflowing_add_unsigned_within_range_is_not_overflow",
        "overflowing_add_unsigned_past_the_top_is_overflow",
    ];
    let refuted = [
        "wrapping_add_signed_wrong_value_tripwire",
        "saturating_add_signed_wrong_value_tripwire",
        "overflowing_add_signed_wrong_flag_tripwire",
        "checked_add_signed_none_tripwire",
        "wrapping_add_unsigned_wrong_value_tripwire",
        "saturating_add_unsigned_wrong_value_tripwire",
        "overflowing_add_unsigned_wrong_flag_tripwire",
        "checked_add_unsigned_wrong_value_tripwire",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` is a false mixed-add contract that must be refuted, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// A local method sharing an intrinsic's name is answered by its body, not `core`.
///
/// rustc prints a trait impl's call as `<u8 as Trait>::is_power_of_two` and its
/// definition as `<impl at …>::is_power_of_two`, so the exact-name lookup missed
/// and the intrinsic model -- classifying on the suffix -- answered first. A trait
/// that disagrees with `core` then got a *false proof*: the body returns `false`
/// at `x == 1`, but the model returned `core`'s `true` and proved `ret == true`.
/// The true contract must verify (the body really is `false` there) and the false
/// one must be refuted, which pins both that the body was read and that the model
/// no longer shadows it.
#[test]
fn a_trait_method_sharing_an_intrinsic_name_is_answered_by_its_body() {
    let verified = ["trait_is_power_of_two_disagrees_with_core"];
    let refuted = ["trait_is_power_of_two_disagrees_with_core_tripwire"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(
            o.is_verified(),
            "`{name}` must verify: the trait body returns `false` at `x == 1`, so a \
             model that answered from `core`'s predicate would refute it; got: {o}"
        );
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!(
                "`{name}` must be refuted: it claims `core`'s answer, which the trait \
                 body does not produce. A pass is the false proof this pins. got: {o}"
            );
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// `Ord::min`/`Ord::max` are modelled, and a local trait sharing their name is
/// answered by its body rather than by the model.
///
/// The two halves pin both directions. The verifying half covers the unsigned and
/// signed orderings and the explicit `Ord::min` spelling; `ord_min_of_min_and_one_is_min`
/// is the one that separates them, since `i8::MIN`'s bits sort the other way
/// unsigned. The refuting half is the tripwire on the method form, plus the
/// local-trait pair: `local_ord_min_is_answered_by_its_body` verifies only from the
/// body's constant, and `local_ord_min_is_not_the_model_tripwire` is refuted only
/// if the body -- not the model -- answered, so the model cannot silently take the
/// call over.
#[test]
fn ord_min_and_max_are_modelled_and_a_local_trait_still_wins() {
    let verified = [
        "ord_min_is_at_most_both",
        "ord_max_is_at_least_x",
        "ord_min_of_min_and_one_is_min",
        "explicit_ord_min_is_modelled",
        "local_ord_min_is_answered_by_its_body",
    ];
    let refuted = ["ord_min_is_x_tripwire", "local_ord_min_is_not_the_model_tripwire"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// `PartialEq::eq`/`ne` and `PartialOrd::lt`/`le`/`gt`/`ge` are modelled as the
/// comparison operators they denote, and a local trait sharing their name is
/// answered by its body rather than by the model.
///
/// The verifying half pins all six operators, with `partial_ge_method_is_the_operator`
/// choosing `x < y` so `>=` is separated from `<=`, and
/// `partial_lt_signed_is_not_unsigned` pinning the ordering choice on `i8::MIN` (the
/// one value whose bits sort the other way unsigned). The refuting half is the
/// tripwire on the method form plus the local-trait pair:
/// `local_partial_ord_lt_is_answered_by_its_body` verifies only from the body's
/// constant, and `local_partial_ord_lt_is_not_the_model_tripwire` is refuted only
/// if the body -- not the model -- answered.
#[test]
fn partial_cmp_methods_are_modelled_and_a_local_trait_still_wins() {
    let verified = [
        "partial_eq_method_is_the_operator",
        "partial_ne_method_is_the_operator",
        "partial_lt_method_is_the_operator",
        "partial_ge_method_is_the_operator",
        "partial_lt_signed_is_not_unsigned",
        "local_partial_ord_lt_is_answered_by_its_body",
        // A comparison against a *constant* operand: the literal is a promoted
        // constant referenced by place in unoptimised MIR, so this is the shape
        // that pins the promoted-scalar collection.
        "partial_eq_const_is_the_operator",
        "partial_lt_const_signed_is_not_unsigned",
    ];
    let refuted = [
        "partial_lt_is_not_le_tripwire",
        "local_partial_ord_lt_is_not_the_model_tripwire",
        "partial_lt_const_is_not_le_tripwire",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// `Ord::cmp` is modelled, returning the `Ordering` enum whose three variants a
/// `switchInt` on `discriminant(_)` selects.
///
/// The verifying entries pin all three arms -- `ord_cmp_less_arm`,
/// `ord_cmp_equal_arm` and `ord_cmp_greater_arm` return distinct constants so each
/// arm proves which tag the model produced -- plus `ord_cmp_matches_less` (the
/// `matches!` spelling) and `ord_cmp_signed_is_not_unsigned`, which pins the signed
/// ordering on `i8::MIN` (its bits sort the other way unsigned, so an unsigned
/// model would take the `Greater` arm). The refuting entry is the tripwire:
/// `x.cmp(&y) == Less` is not `x <= y`, so it fails at `x == y` -- a model that
/// read the tag as unsigned (comparing the `Less` discriminant `0xff` against
/// `255`) or that confused `Less` with `Equal` would *prove* it.
#[test]
fn ord_cmp_returns_the_ordering_enum() {
    let verified = [
        "ord_cmp_less_arm",
        "ord_cmp_equal_arm",
        "ord_cmp_greater_arm",
        "ord_cmp_matches_less",
        "ord_cmp_signed_is_not_unsigned",
    ];
    let refuted = ["ord_cmp_is_not_le_tripwire"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// A widening conversion (`From::from`/`Into::into`) is modelled, by the source's
/// signedness.
///
/// The three verifying entries pin the three cases that separate a correct model
/// from a wrong one: `from_u8_is_modelled` and `into_u8_is_modelled` are the two
/// trait spellings reaching one value, and
/// `unsigned_source_widens_to_signed_destination` is the *signedness change* that
/// must zero-fill (the source is unsigned) even though the destination is signed.
/// `signed_widening_keeps_negative_values` is the sign-extension half: `i8::MIN`
/// stays `i8::MIN` in an `i16`.
///
/// The tripwire is the evidence the source's signedness is read at all:
/// `-1i8` widens to `-1i16` (`0xffff`), so a model that zero-filled a signed source
/// would return `255` and *prove* `ret == 255`. Refuting it is what shows the
/// extension is chosen by the source's sign and not by `truncate`.
#[test]
fn widening_conversions_are_modelled_by_the_sources_signedness() {
    let verified = [
        "from_u8_is_modelled",
        "into_u8_is_modelled",
        "signed_widening_keeps_negative_values",
        "unsigned_source_widens_to_signed_destination",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let refuted = ["signed_widening_is_not_zero_fill_tripwire"];
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// The bitwise complement `!x`, pinned by a true half and a tripwire.
///
/// `!x` is `all_ones ^ x` at the *operand's* width. The model reads that width
/// off the value and refuses a destination local that disagrees with it, rather
/// than masking at `dest_w`. The three verifying entries name the operand's width
/// at three different widths (`u8`, `i8`, `u32`), so a model that masked at the
/// wrong width would fail the `u32` one; `not_of_zero_is_minus_one` pins the sign
/// the value keeps; and the tripwire is the evidence the operand is read at all,
/// since a constant `255` (or `all_ones ^ 0`) would prove it.
#[test]
fn the_bitwise_complement_reads_the_operands_width() {
    let verified = [
        "not_of_zero_is_all_ones",
        "not_is_255_minus_x",
        "not_of_zero_is_minus_one",
        "not_of_zero_u32_is_all_ones",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&["not_is_always_255_tripwire"]) else { return };
    let o = outcome(&report, "not_is_always_255_tripwire");
    let FnOutcome::Failed { .. } = o else {
        panic!("`not_is_always_255_tripwire` is false and must be refuted, got: {o}");
    };
}

/// `u8::from(bool)` -- the one conversion the integer model would otherwise refuse.
///
/// A `bool` has no integer width, so `conversion_types` reads the pair but
/// `int_width` refuses the source. The conversion is the zero-extension of the
/// one-bit value: `false` -> 0, `true` -> 1. The `true`/`false` pair pins that the
/// bit is the *value*: a model that fixed it to a constant would prove one and
/// refute the other, and here `bool_to_u8_of_true_is_one` verifies while its
/// `false` twin refutes with the witness `b = 0`. The `u32` destination pins the
/// widening.
#[test]
fn a_bool_conversion_is_the_zero_extended_bit() {
    let names = [
        "bool_to_u8_is_zero_or_one",
        "bool_to_u8_of_true_is_one",
        "bool_to_u8_of_true_is_one_cannot_prove_this",
        "bool_to_u32_is_zero_or_one",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in
        ["bool_to_u8_is_zero_or_one", "bool_to_u8_of_true_is_one", "bool_to_u32_is_zero_or_one"]
    {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    // A real refutation, so the bit is the value and not a constant one.
    assert_refuted(&report, "bool_to_u8_of_true_is_one_cannot_prove_this");
}

/// `count_ones` is modelled, and its result is *widened* to the return type.
///
/// The operand is `u8` and the result is `u32`, so this is the one modelled call
/// whose result width differs from its operand's. A model that built an 8-bit
/// term and wrote it to a `u32` local would be ill-formed, and a contract at the
/// top of the count's range would not decide. Both entries must verify.
#[test]
fn count_ones_is_modelled_and_widens_its_result() {
    let Some(report) = verify_realistic(&["popcount_of_nonzero", "popcount_bounded_by_width"])
    else {
        return;
    };
    for name in ["popcount_of_nonzero", "popcount_bounded_by_width"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// The tripwire: if `count_ones` were left unmodelled, both entries would be
/// `Skipped` rather than decided, and if it were modelled *wrongly* the false
/// claims would pass. A failure on the tripwires is the evidence the model was
/// contradicted; a decision at all is the evidence it is modelled.
#[test]
fn the_count_ones_tripwires_are_refuted_not_skipped() {
    let Some(report) =
        verify_realistic(&["popcount_of_nonzero_tripwire", "popcount_bounded_by_width_tripwire"])
    else {
        return;
    };
    for name in ["popcount_of_nonzero_tripwire", "popcount_bounded_by_width_tripwire"] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL: a `Skipped` means `count_ones` is not modelled, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// `wrapping_abs` is modelled, unary, and reads its operand's sign.
///
/// The verifying entry is `ret >= x`, which holds at every `i8` including `MIN`
/// (where `abs` wraps back to `MIN`). The tripwire is `ret > x`, false at `x == 0`
/// where `abs` is the identity. Both must be *decided*: a `Skipped` would mean the
/// unary shape is not modelled at all, which is the gap this closed.
#[test]
fn wrapping_abs_is_modelled_unary_and_signed() {
    let Some(report) = verify_realistic(&["abs_never_below_operand"]) else { return };
    let o = outcome(&report, "abs_never_below_operand");
    assert!(o.is_verified(), "`abs_never_below_operand` must verify, got: {o}");

    let Some(report) = verify_realistic(&["abs_never_below_operand_tripwire"]) else { return };
    let o = outcome(&report, "abs_never_below_operand_tripwire");
    let FnOutcome::Failed { kind, detail } = o else {
        panic!("`abs_never_below_operand_tripwire` must FAIL, got: {o}");
    };
    assert_eq!(kind, "postcondition", "got: {o}");
    // The counterexample must be `x == 0`, the one point where `abs` is the
    // identity: if the model were wrong on the negative side the witness would
    // name a negative value instead.
    assert!(
        detail.contains("= 0"),
        "the witness should be x == 0 (where abs is the identity), got: {detail}"
    );
}

/// The zero-counts beside `count_ones` are modelled, and `leading_zeros` of a
/// zero operand is the *full* width.
///
/// `leading_zeros` is the shape where an off-by-one hides: every non-zero operand
/// has at most `w - 1` leading zeros, so a model that counted only those would
/// agree with `core` everywhere except `x == 0`, and that is exactly the input the
/// tripwire names. Both entries must be *decided* -- a `Skipped` would mean the
/// name is not modelled at all.
#[test]
fn the_zero_counts_are_modelled() {
    let Some(report) =
        verify_realistic(&["leading_zeros_of_a_small_value", "trailing_zeros_of_a_top_bit_value"])
    else {
        return;
    };
    for name in ["leading_zeros_of_a_small_value", "trailing_zeros_of_a_top_bit_value"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    let Some(report) = verify_realistic(&[
        "leading_zeros_of_a_small_value_tripwire",
        "trailing_zeros_of_a_top_bit_value_tripwire",
    ]) else {
        return;
    };
    for name in
        ["leading_zeros_of_a_small_value_tripwire", "trailing_zeros_of_a_top_bit_value_tripwire"]
    {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL: a `Skipped` means the name is not modelled, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
    // The `leading_zeros` witness must be `x == 0`, the only input where the count
    // is the full width. A model that counted `w - 1` there would name a non-zero
    // witness instead.
    let o = outcome(&report, "leading_zeros_of_a_small_value_tripwire");
    let FnOutcome::Failed { detail, .. } = o else { panic!("got: {o}") };
    assert!(detail.contains("= 0"), "the `leading_zeros` witness should be x == 0, got: {detail}");
}

/// The four `pow` families are modelled, and the exponent is a `u32` *beside* a
/// base of the method's own width.
///
/// `pow` is the first modelled call whose two operands have different types. The
/// verifying entries pin the fold where the base's width matters (`2^7 == 128`
/// fits a `u8`, `2^8` wraps), and each tripwire states a *neighbouring* value --
/// one step off the true result -- so a model that folded at the wrong width, or
/// stopped a step early, refutes it. The signed entries pin the *clamp
/// direction*: `saturating_pow` of a negative base with an odd exponent clamps to
/// `MIN`, and a "clamp everything to `MAX`" model proves the `MAX` tripwire
/// instead of refuting it.
///
/// Every tripwire must be `Failed`, not `Skipped`: a `Skipped` would mean the
/// name is not modelled at all.
#[test]
fn the_pow_families_are_modelled_with_a_wide_exponent() {
    let Some(report) = verify_realistic(&[
        "wrapping_pow_two_to_seven_is_128",
        "checked_pow_two_to_seven_is_some_128",
        "saturating_pow_three_to_five_is_243",
        "overflowing_pow_two_to_seven_did_not_overflow",
        "wrapping_pow_negative_two_to_seven_is_min",
        "saturating_pow_negative_base_clamps_to_min",
        "wrapping_pow_zero_exponent_is_one",
    ]) else {
        return;
    };
    for name in [
        "wrapping_pow_two_to_seven_is_128",
        "checked_pow_two_to_seven_is_some_128",
        "saturating_pow_three_to_five_is_243",
        "overflowing_pow_two_to_seven_did_not_overflow",
        "wrapping_pow_negative_two_to_seven_is_min",
        "saturating_pow_negative_base_clamps_to_min",
        "wrapping_pow_zero_exponent_is_one",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    let Some(report) = verify_realistic(&[
        "wrapping_pow_two_to_eight_is_256_tripwire",
        "checked_pow_two_to_eight_is_none_tripwire",
        "saturating_pow_three_to_six_clamps_tripwire",
        "overflowing_pow_two_to_eight_flag_tripwire",
        "wrapping_pow_negative_two_to_eight_wraps_tripwire",
        "saturating_pow_negative_base_to_max_tripwire",
        "wrapping_pow_one_exponent_is_one_tripwire",
    ]) else {
        return;
    };
    for name in [
        "wrapping_pow_two_to_eight_is_256_tripwire",
        "checked_pow_two_to_eight_is_none_tripwire",
        "saturating_pow_three_to_six_clamps_tripwire",
        "overflowing_pow_two_to_eight_flag_tripwire",
        "wrapping_pow_negative_two_to_eight_wraps_tripwire",
        "saturating_pow_negative_base_to_max_tripwire",
        "wrapping_pow_one_exponent_is_one_tripwire",
    ] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL: a `Skipped` means the name is not modelled, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// The plain inherent `pow` is modelled, and its failure is a *panic* obligation
/// rather than a wrapped value.
///
/// This is the polarity the shape exists to pin: the families' `pow` expresses
/// overflow as a value (wrap, clamp, `None`, flag), but the plain `pow` panics, so
/// a model that treated it as total would discharge `plain_pow_panic_is_reachable`
/// as panic-free -- a false proof that an overflowing `pow` is safe. The two
/// verifying entries are the in-range case and the exact-boundary case; the two
/// failing entries must fail on the *panic* obligation, not on a postcondition, so
/// a model that wrapped instead of panicking is caught by the kind rather than by
/// a value that happens to differ.
#[test]
fn the_plain_pow_panics_where_it_overflows() {
    let Some(report) = verify_realistic(&[
        "plain_pow_three_to_five_is_243",
        "plain_pow_two_to_seven_does_not_panic",
    ]) else {
        return;
    };
    for name in ["plain_pow_three_to_five_is_243", "plain_pow_two_to_seven_does_not_panic"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    let Some(report) = verify_realistic(&[
        "plain_pow_panic_is_reachable",
        "plain_pow_two_to_eight_would_panic_tripwire",
    ]) else {
        return;
    };
    for name in ["plain_pow_panic_is_reachable", "plain_pow_two_to_eight_would_panic_tripwire"] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL on a panic, got: {o}");
        };
        // The panic must be *`pow`'s overflow*, not merely any panic: a model that
        // wrapped and then tripped a later shift, or a divide, would pass a bare
        // `starts_with("panic")`. The message names the method, so pin both.
        assert!(
            kind.starts_with("panic") && kind.contains("pow"),
            "`{name}` must fail on the `pow` overflow panic, got: {o}"
        );
    }
}

/// The four unary `neg`/`abs` families are modelled, and they disagree about
/// `MIN` -- which is what proves each is the right one and not a shared stand-in.
///
/// `saturating_neg` and `saturating_abs` clamp at `MIN`, so their results are
/// never negative; `wrapping_neg` and `wrapping_abs` return `MIN` there, which
/// *is* negative. The verifying entries state the clamp; the tripwires state the
/// same claim about the wrapping family, where `MIN` refutes it. If the four
/// shared one definition, either the clamps would fail or the tripwires would
/// pass, and both are caught here.
#[test]
fn the_unary_neg_and_abs_families_disagree_at_min() {
    let Some(report) = verify_realistic(&[
        "saturating_neg_of_positive_is_negative",
        "saturating_neg_of_non_positive_is_non_negative",
        "saturating_abs_is_never_negative",
        "saturating_abs_of_non_negative_is_identity",
    ]) else {
        return;
    };
    for name in [
        "saturating_neg_of_positive_is_negative",
        "saturating_neg_of_non_positive_is_non_negative",
        "saturating_abs_is_never_negative",
        "saturating_abs_of_non_negative_is_identity",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    let Some(report) = verify_realistic(&[
        "wrapping_neg_is_negative_tripwire",
        "wrapping_neg_of_non_positive_is_non_negative_tripwire",
        "wrapping_abs_is_never_negative_tripwire",
        "saturating_abs_is_identity_tripwire",
    ]) else {
        return;
    };
    for name in [
        "wrapping_neg_is_negative_tripwire",
        "wrapping_neg_of_non_positive_is_non_negative_tripwire",
        "wrapping_abs_is_never_negative_tripwire",
        "saturating_abs_is_identity_tripwire",
    ] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL: a `Skipped` means the shape is not modelled, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
    // The `abs`-at-`MIN` tripwire must name `x == 128`, which is `i8::MIN` read
    // unsigned -- the one input where the magnitude is unrepresentable. Naming
    // any other witness would mean the model disagrees with `core` elsewhere.
    let o = outcome(&report, "wrapping_abs_is_never_negative_tripwire");
    let FnOutcome::Failed { detail, .. } = o else { panic!("got: {o}") };
    assert!(
        detail.contains("= 128"),
        "the `wrapping_abs` witness should be x == i8::MIN (bits 128), got: {detail}"
    );
}

/// `wrapping_shl`/`wrapping_shr` are modelled as a shift by the amount reduced
/// modulo the width, with `shr` arithmetic on a signed receiver and logical on an
/// unsigned one. The model was checked against Rust's own methods over the whole
/// `u8`/`i8` operand domain in `intrinsics::tests::wrapping_shifts_agree_with_rust`
/// (a mutation to a logical shift, and one that drops the amount reduction, each
/// fail it); these corpus entries pin the *end-to-end* verdicts, so a regression
/// in the wiring -- not just the model -- is caught.
///
/// Each true entry has a false twin that a wrong model would *prove*, and each
/// pair is *discriminating*: the left-shift pair pins the amount reduction (the
/// true entry claims `1`, the twin claims the saturated `0`, so only a reducing
/// model proves one and refutes the other -- a `ret <= 255` bound would satisfy
/// both), the signed right-shift pair pins the shift *kind* (`-4` vs the logical
/// `124`), and the unsigned right-shift entry pins both at once (`64`: a sign fill
/// would give `192`, a saturating shift `0`).
#[test]
fn wrapping_shifts_are_modelled_with_the_amount_reduced_modulo_the_width() {
    let Some(report) = verify_realistic(&[
        "wrapping_shl_reduces_its_amount",
        "wrapping_shl_amount_is_not_saturated_tripwire",
        "wrapping_shr_signed_is_arithmetic",
        "wrapping_shr_signed_is_not_logical_tripwire",
        "wrapping_shr_unsigned_is_logical",
    ]) else {
        return;
    };
    for name in [
        "wrapping_shl_reduces_its_amount",
        "wrapping_shr_signed_is_arithmetic",
        "wrapping_shr_unsigned_is_logical",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "wrapping_shl_amount_is_not_saturated_tripwire",
        "wrapping_shr_signed_is_not_logical_tripwire",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` is false under the correct model and must be refuted, got: {o}"
        );
    }
}

/// `iN::abs`, `iN::unsigned_abs` and `Ord::clamp` are modelled, and `abs`'s
/// *panic* is modelled too.
///
/// `abs` and `clamp` are the first modelled methods whose failure is a **panic**
/// rather than a value or an `Option`, so the two halves have to be checked
/// apart. A model that returned `|x|` with no panic predicate would verify
/// `abs_min_can_overflow` (which panics at `i8::MIN`); a model that returned a
/// constant would prove the value tripwires. Each true direction is asserted
/// `Verified` and each false direction `Failed`, and the panic entries are pinned
/// to a `panic` kind so an unrelated refusal cannot satisfy them.
///
/// `unsigned_abs` is the contrast that makes `abs`'s panic meaningful: the same
/// magnitude, read as the unsigned type, so it is *total* even at `MIN`
/// (`i8::MIN.unsigned_abs()` is `128u8`). Its `requires: true` control must
/// verify, which a model that gave it `abs`'s failure predicate could not.
#[test]
fn abs_and_clamp_are_modelled_with_their_panics() {
    let names = [
        "abs_small_reads",
        "abs_small_is_a_value_cannot_prove_this",
        "abs_min_can_overflow",
        "unsigned_abs_reads",
        "unsigned_abs_of_min_is_the_magnitude",
        "unsigned_abs_of_min_is_panic_free",
        "unsigned_abs_is_a_value_cannot_prove_this",
        "clamp_builtin_reads",
        "clamp_builtin_can_panic",
        "clamp_builtin_is_a_value_cannot_prove_this",
        "clamp_builtin_signed_reads",
    ];
    let Some(report) = verify_realistic(&names) else { return };

    for name in [
        "abs_small_reads",
        "unsigned_abs_reads",
        "unsigned_abs_of_min_is_the_magnitude",
        "unsigned_abs_of_min_is_panic_free",
        "clamp_builtin_reads",
        "clamp_builtin_signed_reads",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    // The value tripwires: the call is a value, not an uninterpreted one. The
    // failure *kind* is asserted, not just `Failed`, because both entries carry a
    // precondition that discharges the panic -- so a refutation on the panic
    // instead of the postcondition would mean the entry is not testing the value
    // at all (the `abs` panic fires at `i32::MIN`, before the value is read).
    for name in [
        "abs_small_is_a_value_cannot_prove_this",
        "unsigned_abs_is_a_value_cannot_prove_this",
        "clamp_builtin_is_a_value_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.starts_with("postcondition"),
                "`{name}` must be refuted on the value (postcondition), got `{kind}`"
            ),
            other => panic!("`{name}` claims a false value and must be refuted, got: {other}"),
        }
    }

    // The panic obligations: the call *can* panic, so the function fails on the
    // panic, not on a postcondition.
    for name in ["abs_min_can_overflow", "clamp_builtin_can_panic"] {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => {
                assert!(kind.starts_with("panic"), "`{name}` must fail on the panic, got `{kind}`")
            }
            other => panic!("`{name}` must be a failing panic, got: {other}"),
        }
    }
}

/// The ASCII class tests on `u8` are modelled, and each one is a *predicate*
/// rather than an uninterpreted value.
///
/// The shape is the one `is_power_of_two` already had -- a `bool`-valued method
/// whose destination is a `bool`, not a one-bit word -- with one difference: the
/// receiver is `&self`, so the operand is the *referent* of a reference the body
/// materialises (`_3 = &_1`). The three tripwires are the evidence the predicates
/// are read at all: a model that returned a constant would prove them.
#[test]
fn the_ascii_classes_are_modelled_with_their_boundaries() {
    let names = [
        "ascii_digit_value",
        "ascii_digit_is_not_every_byte_cannot_prove_this",
        "ascii_class_discriminates",
        "ascii_class_hex_arm_is_not_every_byte_cannot_prove_this",
        "ascii_is_ascii_boundary",
        "ascii_is_ascii_is_not_every_byte_cannot_prove_this",
    ];
    let Some(report) = verify_realistic(&names) else { return };

    for name in ["ascii_digit_value", "ascii_class_discriminates", "ascii_is_ascii_boundary"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    // Each tripwire must be refuted on the *postcondition*, with a witness at a
    // byte that really takes the other arm -- so an unrelated refusal cannot
    // satisfy it, and the model cannot be passing by answering a constant.
    for (name, byte) in [
        ("ascii_digit_is_not_every_byte_cannot_prove_this", 48u64),
        ("ascii_class_hex_arm_is_not_every_byte_cannot_prove_this", 80),
        ("ascii_is_ascii_is_not_every_byte_cannot_prove_this", 128),
    ] {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.starts_with("postcondition"),
                "`{name}` must be refuted on the postcondition, got `{kind}`"
            ),
            other => panic!("`{name}` claims a false value and must be refuted, got: {other}"),
        }
        // The witness names the byte that takes the else arm: `b'0'` for the digit
        // test, `b'P'` (80) for the hex arm, and `0x80` for `is_ascii`.
        let detail = format!("{o}");
        assert!(
            detail.contains(&byte.to_string()),
            "`{name}`'s witness should name the byte {byte}, got: {detail}"
        );
    }
}

/// `abs_diff` and the rotations are modelled, and each has a tripwire that a
/// wrong model would *prove*.
///
/// `abs_diff`'s result is the *unsigned* magnitude, so the model computes the
/// difference at one bit of headroom and takes the absolute value there; a model
/// that returned the signed difference would read a negative result as a huge
/// unsigned one. The rotations reduce the amount modulo the width (`rotate by the
/// width` is the identity, `by w + 1` is `by 1`), which is the property a shift
/// model gets wrong. Both tripwires claim the shape a *shift or signed-difference*
/// model would produce, so they must be refuted.
#[test]
fn abs_diff_and_rotations_are_modelled_with_their_boundaries() {
    let names = [
        "abs_diff_ordered",
        "abs_diff_is_symmetric_cannot_prove_this",
        "rotate_left_wraps_the_top_bit",
        "rotate_is_not_a_shift_cannot_prove_this",
        "rotate_by_the_width_is_the_identity",
        "rotate_by_more_than_the_width_wraps",
    ];
    let Some(report) = verify_realistic(&names) else { return };

    for name in [
        "abs_diff_ordered",
        "rotate_left_wraps_the_top_bit",
        "rotate_by_the_width_is_the_identity",
        "rotate_by_more_than_the_width_wraps",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    // The tripwires must be refuted on the *postcondition*, not by an unrelated
    // refusal, so the model cannot pass by answering a constant.
    for name in
        ["abs_diff_is_symmetric_cannot_prove_this", "rotate_is_not_a_shift_cannot_prove_this"]
    {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.starts_with("postcondition"),
                "`{name}` must be refuted on the postcondition, got `{kind}`"
            ),
            other => panic!("`{name}` claims a false value and must be refuted, got: {other}"),
        }
    }
}

/// The next batch of `core` value methods is modelled: `signum`, the Euclidean
/// pair (`div_euclid`/`rem_euclid`), `div_ceil`, the byte permutations
/// (`reverse_bits`/`swap_bytes`), the byte orders (`to_be`/`to_le`), the ASCII
/// case conversions and `is_multiple_of`.
///
/// Each shape has a true pin and a tripwire that claims the value a *plausible
/// wrong model* would produce (the truncating `/` for the Euclidean pair, the
/// identity for the permutations, an unconditional `+32` for the ASCII case, an
/// unguarded `%` for `is_multiple_of`). The tripwires must be refuted on the
/// *postcondition*, so the model cannot pass by answering a constant, and the
/// signedness pins (`signum_of_min`) fail for a model that read the top bit
/// unsigned.
#[test]
fn the_next_core_value_methods_are_modelled_with_their_tripwires() {
    let names = [
        "signum_of_min_is_minus_one",
        "signum_of_a_negative_cannot_prove_this",
        "cast_unsigned_reinterprets_negative_as_large",
        "cast_unsigned_reinterprets_negative_cannot_prove_this",
        "cast_signed_reinterprets_large_as_negative",
        "cast_signed_reinterprets_large_cannot_prove_this",
        "cast_unsigned_makes_a_comparison_unsigned",
        "div_euclid_rounds_toward_negative_infinity",
        "div_euclid_is_not_truncating_division_cannot_prove_this",
        "rem_euclid_is_non_negative",
        "rem_euclid_is_not_the_truncating_remainder_cannot_prove_this",
        "unsigned_rem_euclid_is_the_plain_remainder",
        "unsigned_rem_euclid_is_not_the_signed_adjustment_cannot_prove_this",
        "unsigned_div_euclid_is_the_plain_quotient",
        "unsigned_div_euclid_is_not_the_signed_adjustment_cannot_prove_this",
        "div_ceil_rounds_toward_positive_infinity",
        "div_ceil_is_not_truncating_division_cannot_prove_this",
        "reverse_bits_of_the_top_bit",
        "reverse_bits_is_not_the_identity_cannot_prove_this",
        "swap_bytes_reverses_the_bytes",
        "swap_bytes_is_not_the_identity_cannot_prove_this",
        "to_be_on_a_little_endian_target_swaps",
        "to_be_is_not_the_identity_here_cannot_prove_this",
        "to_le_on_a_little_endian_target_is_the_identity",
        "from_be_on_a_little_endian_target_swaps",
        "from_be_is_not_the_identity_here_cannot_prove_this",
        "from_le_on_a_little_endian_target_is_the_identity",
        "to_be_then_from_be_is_the_identity",
        "to_le_then_from_be_is_not_the_identity_cannot_prove_this",
        "to_ascii_uppercase_of_a_lowercase_letter",
        "to_ascii_uppercase_leaves_uppercase_cannot_prove_this",
        "to_ascii_lowercase_of_an_uppercase_letter",
        "is_multiple_of_six_by_three",
        "is_multiple_of_seven_by_three_cannot_prove_this",
        "is_multiple_of_zero_by_zero",
        "is_multiple_of_five_by_zero",
    ];
    let Some(report) = verify_realistic(&names) else { return };

    for name in [
        "signum_of_min_is_minus_one",
        "cast_unsigned_reinterprets_negative_as_large",
        "cast_signed_reinterprets_large_as_negative",
        "cast_unsigned_makes_a_comparison_unsigned",
        "div_euclid_rounds_toward_negative_infinity",
        "rem_euclid_is_non_negative",
        "unsigned_rem_euclid_is_the_plain_remainder",
        "unsigned_div_euclid_is_the_plain_quotient",
        "div_ceil_rounds_toward_positive_infinity",
        "reverse_bits_of_the_top_bit",
        "swap_bytes_reverses_the_bytes",
        "to_be_on_a_little_endian_target_swaps",
        "to_le_on_a_little_endian_target_is_the_identity",
        "from_be_on_a_little_endian_target_swaps",
        "from_le_on_a_little_endian_target_is_the_identity",
        "to_be_then_from_be_is_the_identity",
        "to_ascii_uppercase_of_a_lowercase_letter",
        "to_ascii_lowercase_of_an_uppercase_letter",
        "is_multiple_of_six_by_three",
        "is_multiple_of_zero_by_zero",
        "is_multiple_of_five_by_zero",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    for name in [
        "signum_of_a_negative_cannot_prove_this",
        "cast_unsigned_reinterprets_negative_cannot_prove_this",
        "cast_signed_reinterprets_large_cannot_prove_this",
        "div_euclid_is_not_truncating_division_cannot_prove_this",
        "rem_euclid_is_not_the_truncating_remainder_cannot_prove_this",
        "unsigned_rem_euclid_is_not_the_signed_adjustment_cannot_prove_this",
        "unsigned_div_euclid_is_not_the_signed_adjustment_cannot_prove_this",
        "div_ceil_is_not_truncating_division_cannot_prove_this",
        "reverse_bits_is_not_the_identity_cannot_prove_this",
        "swap_bytes_is_not_the_identity_cannot_prove_this",
        "to_be_is_not_the_identity_here_cannot_prove_this",
        "from_be_is_not_the_identity_here_cannot_prove_this",
        "to_le_then_from_be_is_not_the_identity_cannot_prove_this",
        "to_ascii_uppercase_leaves_uppercase_cannot_prove_this",
        "is_multiple_of_seven_by_three_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.starts_with("postcondition"),
                "`{name}` must be refuted on the postcondition, got `{kind}`"
            ),
            other => panic!("`{name}` claims a false value and must be refuted, got: {other}"),
        }
    }
}

/// The `u32` product surface is modelled: `wrapping_mul` as a value, and a
/// `saturating_mul` whose widened `2w == 64` failure predicate is built.
///
/// `MUL_MAX_WIDTH` was 16, so every `u32` product reported "past what the model
/// covers" and `hash_step` — the flagship `u32` example — was `incomplete`. At 32
/// the value half (`wrapping_mul`) is a plain `w`-bit multiply and settles at once,
/// and the constant-multiplier `saturating_mul` folds rather than blasting the
/// 64-bit multiplier. The tripwires pin that the value is the *product* rather
/// than a constant: a model that answered `0` or the operand would prove them.
///
/// The pinned-argument equality is the discriminating half: `100000 * 31` is
/// `3_100_000`, which does not fit a 16-bit result, so a model that wrapped
/// narrower would refute the true fixture instead of proving it.
#[test]
fn the_u32_product_surface_is_modelled() {
    let names = [
        "u32_wrapping_product",
        "u32_wrapping_product_tripwire",
        "u32_saturating_product",
        "u32_saturating_product_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else { return };

    for name in ["u32_wrapping_product", "u32_saturating_product"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }

    for name in ["u32_wrapping_product_tripwire", "u32_saturating_product_tripwire"] {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.starts_with("postcondition"),
                "`{name}` must be refuted on the postcondition, got `{kind}`"
            ),
            other => panic!("`{name}` claims a false value and must be refuted, got: {other}"),
        }
    }
}

/// A real algorithm from a real crate, with the contract its own doc comment
/// states: `itoa`'s `divmod100` (`{value / 100, value % 100}` for a value of up to
/// four digits), computed as `(value * SIG) >> 19` rather than by dividing.
///
/// This is the experiment's evidence, not a synthetic case: `verif` proves the
/// multiply-shift identity against the *algebraic* definition of `divmod`
/// (`ret.0 * 100 + ret.1 == value && ret.1 < 100`), which is what lets the contract
/// avoid a divider at `u32` -- the same documented wall `div5` at `u64` still hits.
///
/// Both directions are asserted. The true contract must verify, and the `+ 1` twin
/// must be *refuted* (measured: `postcondition — value = 0`), so the proof is not
/// the query being vacuous. Run against the un-fixed frontend it would be
/// `incomplete`, which is the coverage this pins.
#[test]
fn an_itoa_divmod_identity_is_proved() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: value < 10_000, ensures: ret.0 * 100 + ret.1 == value && ret.1 < 100, }
pub fn divmod100(value: u32) -> (u32, u32) {
    debug_assert!(value < 10_000);
    const EXP: u32 = 19;
    const SIG: u32 = (1 << EXP) / 100 + 1;
    let div = (value * SIG) >> EXP;
    (div, value - div * 100)
}

spec! { requires: value < 10_000, ensures: ret.0 * 100 + ret.1 == value + 1, }
pub fn divmod100_tripwire(value: u32) -> (u32, u32) {
    debug_assert!(value < 10_000);
    const EXP: u32 = 19;
    const SIG: u32 = (1 << EXP) / 100 + 1;
    let div = (value * SIG) >> EXP;
    (div, value - div * 100)
}

spec! { requires: value < 100_000, ensures: ret.0 * 100 + ret.1 == value && ret.1 < 100, }
pub fn divmod100_weak_precondition(value: u32) -> (u32, u32) {
    debug_assert!(value < 10_000);
    const EXP: u32 = 19;
    const SIG: u32 = (1 << EXP) / 100 + 1;
    let div = (value * SIG) >> EXP;
    (div, value - div * 100)
}
"#;
    let Some(ok) = verify_src("divmod100", src) else { return };
    assert!(
        matches!(ok, FnOutcome::Verified { .. }),
        "the documented divmod identity must be proved, got {ok:?}"
    );
    // The kind is asserted, not just "failed": any unrelated refusal would satisfy a
    // bare `Failed`, and these two are here to pin *which* obligation fires.
    for (name, want, why) in [
        (
            "divmod100_tripwire",
            "postcondition",
            "the false postcondition is the obligation that must be refuted",
        ),
        (
            "divmod100_weak_precondition",
            "panic: assertion failed: value < 10_000",
            "a precondition that admits an overflow must expose the debug_assert itself",
        ),
    ] {
        let Some(out) = verify_src(name, src) else { return };
        match out {
            FnOutcome::Failed { kind, detail } => {
                assert!(kind == want, "{why}: expected kind `{want}`, got `{kind}` ({detail})")
            }
            other => panic!("{why}, got {other:?}"),
        }
    }
}
