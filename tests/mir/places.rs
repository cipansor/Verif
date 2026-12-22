//! Fields, elements, references and writes: one store for a place, however it is spelled.

use crate::driver::probe_opts;
use crate::support::{assert_refuted, outcome, rustc, verify_realistic, verify_src};
use verif::mir::verify::FnOutcome;
use verif::mir::{spec, verify};

/// A contract can name a struct field, and the field's *value* reaches the body.
///
/// `pick_from`'s precondition is `c.lo <= c.hi` and its postcondition is
/// `ret >= c.lo`. Both name fields of a `&Config`, which the MIR dump prints only
/// as `_1: &Config` with no layout — the frontend has to read the layout from the
/// source. Before that, this function was `skipped` with "unknown name".
#[test]
fn a_contract_can_name_a_struct_field() {
    let Some(report) = verify_realistic(&["pick_from", "clamp_by_value"]) else { return };
    for name in ["pick_from", "clamp_by_value"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// The tripwire for field *independence*.
///
/// `field_alias_tripwire` has the same shape as `clamp_by_value` but claims
/// `ret >= c.hi`, which is false whenever `v < c.lo <= c.hi`. It must FAIL. If
/// `c.lo` and `c.hi` were bound to the same symbolic variable the claim would be
/// `ret >= x` with `ret` in `{x, v}` and `v` unconstrained-but-`<= x`... which is
/// exactly the vacuous pass this test exists to catch. A counterexample is the
/// positive evidence that the two fields are distinct inputs.
#[test]
fn struct_fields_are_independent_inputs_not_one_aliased_variable() {
    let Some(report) = verify_realistic(&["field_alias_tripwire"]) else { return };
    let o = outcome(&report, "field_alias_tripwire");
    let FnOutcome::Failed { kind, detail } = o else {
        panic!(
            "`field_alias_tripwire` must fail: a pass means `c.lo` and `c.hi` \
             collapsed to one variable and the contract was vacuous. got: {o}"
        );
    };
    assert_eq!(kind, "postcondition", "got: {o}");
    // The witness must name two different variables for the two fields. If the
    // binding aliased, the same variable index would appear for both.
    let names: Vec<&str> = detail.split_whitespace().filter(|t| t.starts_with('v')).collect();
    assert!(
        names.len() >= 2,
        "the counterexample must assign both fields to show they differ, got: {detail}"
    );
    assert!(
        names.iter().collect::<std::collections::BTreeSet<_>>().len() >= 2,
        "the two fields were assigned the same variable, so they are aliased: {detail}"
    );
}

/// A slice contract the frontend must *not* prove: `first_of` is sound, but
/// `slice_alias_tripwire` claims `ret == xs[1]` where the body returns `xs[0]`.
///
/// The tripwire exists because the tempting wrong model is to give a slice one
/// "element" variable. Then `xs[0] == xs[1]` and the claim would hold. A failure
/// is the evidence that two indices are two inputs; a pass means the slice was
/// collapsed and `first_of`'s proof is not worth anything.
#[test]
fn slice_elements_are_independent_inputs_not_one_aliased_variable() {
    let Some(report) = verify_realistic(&["slice_alias_tripwire"]) else { return };
    let o = outcome(&report, "slice_alias_tripwire");
    let FnOutcome::Failed { kind, detail } = o else {
        panic!(
            "`slice_alias_tripwire` must fail: a pass means `xs[0]` and `xs[1]` \
             collapsed to one variable and the slice contract was vacuous. got: {o}"
        );
    };
    assert_eq!(kind, "postcondition", "got: {o}");
    let names: Vec<&str> = detail.split_whitespace().filter(|t| t.starts_with('v')).collect();
    assert!(
        names.iter().collect::<std::collections::BTreeSet<_>>().len() >= 2,
        "the two elements were assigned the same variable, so they are aliased: {detail}"
    );
}

/// The slice length is a symbolic input, not a constant, and `xs.len()` in a
/// contract names the same variable the body's `PtrMetadata` reads.
///
/// `first_of` requires `xs.len() > 0` and claims `ret == xs[0]`. If the length
/// were a fixed constant (say `0`), the precondition would be unsatisfiable and
/// the function would be reported vacuous rather than verified; if the contract's
/// `xs.len()` and the body's `PtrMetadata` were *different* variables, the
/// bounds `assert` could not be discharged from the precondition and the function
/// would be incomplete. Verified is the only outcome that shows both hold.
#[test]
fn a_slice_length_is_a_symbolic_input_shared_with_the_body() {
    let Some(report) = verify_realistic(&["first_of"]) else { return };
    let o = outcome(&report, "first_of");
    assert!(o.is_verified(), "`first_of` must verify, got: {o}");
}

/// A fixed-size array argument: elements are inputs, but the length is not.
///
/// `max_of_pair` requires `a[0] <= a[1]` and claims `ret == a[1]`. This is the
/// array counterpart of `first_of`, and the difference is the point: a slice's
/// length is a symbolic input read through `PtrMetadata`, while an array's length
/// is a *type* constant, so the bounds check in the body is against the literal
/// `4` and `a.len()` in a contract is `4` rather than a fresh variable.
#[test]
fn a_contract_can_name_a_fixed_size_array_element() {
    let Some(report) = verify_realistic(&["max_of_pair", "array_third"]) else { return };
    for name in ["max_of_pair", "array_third"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// An array built in the body has *concrete* elements, not inputs.
///
/// `array_literal_elem` returns `a[1]` of `[10, 20, 30, 40]` and claims
/// `ret == 20`. Verified is the evidence that the element map holds the literal
/// values: if the index were modelled as an unconstrained input the claim would
/// fail with a counterexample instead.
#[test]
fn an_array_literal_element_is_concrete() {
    let Some(report) = verify_realistic(&["array_literal_elem"]) else { return };
    let o = outcome(&report, "array_literal_elem");
    assert!(o.is_verified(), "`array_literal_elem` must verify, got: {o}");
}

/// The tripwire for array *element independence*.
///
/// `array_alias_tripwire` has the same body as `max_of_pair` but claims
/// `ret <= a[0]`, which is false when `a[1] > a[0]`. It must FAIL, and the
/// counterexample must assign `a[0]` and `a[1]` to *different* variables -- a
/// pass would mean the elements collapsed to one input and `max_of_pair`'s proof
/// was vacuous.
#[test]
fn array_elements_are_independent_inputs_not_one_aliased_variable() {
    let Some(report) = verify_realistic(&["array_alias_tripwire"]) else { return };
    let o = outcome(&report, "array_alias_tripwire");
    let FnOutcome::Failed { kind, detail } = o else {
        panic!(
            "`array_alias_tripwire` must fail: a pass means `a[0]` and `a[1]` \
             collapsed to one variable and the array contract was vacuous. got: {o}"
        );
    };
    assert_eq!(kind, "postcondition", "got: {o}");
    let names: Vec<&str> = detail.split_whitespace().filter(|t| t.starts_with('v')).collect();
    assert!(
        names.iter().collect::<std::collections::BTreeSet<_>>().len() >= 2,
        "the two elements were assigned the same variable, so they are aliased: {detail}"
    );
}

/// The corpus tripwires for the write/read-store desync, asserted end to end.
///
/// Each of these contracts is *false* and the frontend used to prove one of them.
/// The corpus (`examples/mir_targets/realistic.rs`) carries them so
/// `examples/mir_coverage` measures the shape; this pins the verdict so a
/// regression is a test failure rather than a quiet false proof.
#[test]
fn a_write_cannot_prove_a_stale_contract() {
    let names = [
        "array_write_then_symbolic_read",
        "mut_ref_array_write_then_symbolic_read",
        "generated_name_shadows_argument",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in names {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` proves a false contract; got: {o}"
        );
    }
    // The struct-reassignment shape is refused rather than refuted: the write
    // poisons `c.lo`, and the postcondition then has no single value to check.
    // The requirement is the same -- never `Verified`.
    let Some(report) = verify_realistic(&["struct_reassign_then_field_read"]) else { return };
    let o = outcome(&report, "struct_reassign_then_field_read");
    assert!(!o.is_verified(), "`struct_reassign_then_field_read` proves a stale field; got: {o}");
}

/// Stage 2: the newly modelled rvalues, each with its tripwire.
///
/// These four shapes -- a struct literal, a reference to a place, `.len()` on an
/// array, and a whole-struct reassignment -- were all `Unknown` before, so their
/// contracts were unreadable rather than checked. Each pair below is a true
/// contract that must now verify and a false one that a wrong model would prove.
/// The tripwires are the point: verifying the true half alone would not show the
/// model is right, only that it is present.
#[test]
fn stage_two_rvalues_are_modelled_and_their_tripwires_refuted() {
    let verified = [
        "struct_literal_reads_its_field",
        "struct_literal_order",
        "reference_reads_through",
        "reference_write_reaches_target",
        "array_len_is_the_type_constant",
        "struct_reassign_reads_new_field",
        "enum_match_is_bounded",
        "enum_match_selects_by_tag",
        "enum_payload_reads_through",
        "enum_constructed_locally",
        "enum_constructed_payload_reads_through",
        "enum_explicit_discriminant_selects_by_tag",
        "enum_user_variant_not_option",
        "enum_user_variant_not_option_constructed",
    ];
    let refuted = [
        // Written in reverse order; a positional-by-write-order model proves it.
        "struct_literal_order_tripwire",
        // The pre-write value; a snapshot model of `&mut` proves it.
        "reference_write_tripwire",
        // Claims every arm returns `2`; only a constant tag proves it.
        "enum_match_tripwire",
        // Claims the `Off` arm ran for a value built as `Mode::Idle`; a model
        // that resolved the variant to the wrong index (or to a symbolic tag)
        // would prove it.
        "enum_constructed_locally_tripwire",
        // Claims the `B` arm ran for `Gap::C`, whose real tag is `4`; a reader
        // numbering variants by position would call it `1` and prove this.
        "enum_explicit_discriminant_tripwire",
        // Claims the `None` arm ran for `Shadow::Some`, whose real tag is `0`;
        // taking `Option`'s numbering for the qualified name proves this.
        "enum_user_variant_not_option_tripwire",
        "enum_user_variant_not_option_constructed_tripwire",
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

/// The struct-literal tripwire's counterexample is the `hi` operand, not `lo`.
///
/// [`struct_literal_order_tripwire`] writes `lo: 7` and `hi: a` and claims
/// `ret == a`. Refuting it is not enough on its own: a wrong model could refute
/// it for the wrong reason. What makes the refutation *evidence* is the witness,
/// which must be `a == 0` -- the value that differs from `lo`'s `7`. A model that
/// read the fields in write order would have *proved* this contract instead, so
/// reaching a witness at all is the proof the order is declaration order.
#[test]
fn a_struct_literal_reads_fields_in_declaration_order() {
    let Some(report) = verify_realistic(&["struct_literal_order_tripwire"]) else { return };
    let o = outcome(&report, "struct_literal_order_tripwire");
    let FnOutcome::Failed { detail, .. } = o else {
        panic!("`struct_literal_order_tripwire` must be refuted, got: {o}");
    };
    assert!(
        detail.contains("= 0"),
        "the witness must be `a == 0`, the value that is not `lo` (7); got: {detail}"
    );
}

/// A contract can name a *tuple struct's* field, numbered by position.
///
/// `struct_head` recognised only a braced body, so `pub struct Pair(pub u8, pub u8)`
/// was never read as a struct at all: the argument's type stayed an opaque
/// `Other("Pair")` with no layout, and a contract naming `p.0` was refused as
/// "unknown name `p`". The positional index *is* the MIR field index, so `p.0` and
/// the body's `(*_1).0` must name one variable -- and each field must be its own
/// input, not one aliased word.
///
/// The four verdicts pin the four things that could go wrong: the read itself
/// (`verified`), the read through a reference as well as by value (`verified`),
/// the declared *signedness* of the field (`verified`, and only under the signed
/// reading), and the independence of the two fields (`FAILED`, which is the
/// evidence they are distinct -- one shared variable would make the contract hold).
#[test]
fn a_contract_can_name_a_tuple_struct_field() {
    let Some(report) = verify_realistic(&[
        "tuple_struct_reads_its_field",
        "tuple_struct_by_value_reads_its_field",
        "tuple_struct_signed_field_reads",
        "tuple_struct_fields_are_independent",
    ]) else {
        return;
    };
    for name in [
        "tuple_struct_reads_its_field",
        "tuple_struct_by_value_reads_its_field",
        "tuple_struct_signed_field_reads",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must be read and verified; got: {o}");
    }
    let o = outcome(&report, "tuple_struct_fields_are_independent");
    assert!(
        !o.is_verified(),
        "`tuple_struct_fields_are_independent` must be refuted -- a reader that aliased \
         `p.0` and `p.1` to one variable would prove it; got: {o}"
    );
}

/// A tuple field the layout does not have is refused, and so is a *nested* path
/// that walks off the layout.
///
/// `Pair` has two fields, so `p.2` names nothing. Binding it to a fabricated word
/// would let a contract about a field that does not exist be proved, which is a
/// false proof rather than a missing one. `n.p.q` is the nested form: `n.p` *is*
/// bound (it is a `Pair` with a layout), but `Pair` has no field `q`, so the walk
/// stops and the path is refused -- naming the segment that failed, not the whole
/// path. Both refusals are the safe direction, and this pins them.
#[test]
fn a_tuple_struct_field_that_does_not_exist_is_refused() {
    let Some(report) = verify_realistic(&[
        "tuple_struct_out_of_range_field_is_refused",
        "nested_path_off_the_layout_is_refused",
    ]) else {
        return;
    };
    for name in
        ["tuple_struct_out_of_range_field_is_refused", "nested_path_off_the_layout_is_refused"]
    {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "`{name}` names a field the layout does not have and must be refused; got: {o}"
        );
    }
}

/// A *nested* field projection is read: the contract's `n.p.0` and the body's
/// `(((*_1).0).0)` are one input.
///
/// This is the coverage the nested support adds. `n.p.0` is a walk of two field
/// projections, and the single-field store would answer it by looking up the
/// *outer* field `(local, 0)` twice -- returning `n.p` for `n.p.0`, a wrong value
/// rather than a missing one. The positive entry pins that the contract and the
/// body agree; the false entry pins that a disagreeing postcondition is refuted,
/// so the agreement is not vacuous.
#[test]
fn a_nested_field_projection_is_read_and_agrees_with_the_body() {
    let Some(report) = verify_realistic(&[
        "nested_tuple_projection_reads",
        "nested_tuple_projection_is_the_body_value",
        "nested_named_field_reads_its_leaf",
        "nested_named_field_is_the_body_value",
    ]) else {
        return;
    };
    for name in [
        "nested_tuple_projection_reads",
        "nested_tuple_projection_is_the_body_value",
        "nested_named_field_reads_its_leaf",
        "nested_named_field_is_the_body_value",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// Two nested leaves are *independent* inputs, which is what makes the binding a
/// walk rather than a single field.
///
/// The entries are toothed: each claims a value the body does not return, so a
/// reader that aliased the leaves (`n.p.0` with `n.p.1`, or `o.i.v` with `o.j.v`)
/// would *verify* them -- a false proof. Refuted is the evidence the leaves are
/// distinct, and each counterexample names two different variables, which is the
/// same evidence at the term level.
#[test]
fn nested_leaves_under_different_paths_are_independent() {
    let Some(report) = verify_realistic(&[
        "nested_tuple_projection_leaves_are_independent",
        "nested_named_leaves_under_different_fields",
    ]) else {
        return;
    };
    for name in [
        "nested_tuple_projection_leaves_are_independent",
        "nested_named_leaves_under_different_fields",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` must be refuted: aliasing its leaves would make it a false proof; got: {o}"
        );
    }
}

/// A field write through a `&mut` is applied, not dropped -- and the *false*
/// direction is refuted rather than proved.
///
/// This is the regression for the two-sided soundness bug: `((*_1).0) = v` (a
/// `Deref` then a `Field`) had no arm in the store and fell to the drop arm. The
/// true entry pins that the write lands (the read after it is `5`); the false entry
/// pins that the postcondition is checked against the written value, so a contract
/// the body cannot satisfy is refuted instead of proved. Dropping the write makes
/// the false entry *verify* and the true entry fail, so both directions are toothed.
#[test]
fn a_field_write_through_a_mutable_reference_is_applied() {
    let Some(report) = verify_realistic(&[
        "field_write_through_ref_mut_takes_effect",
        "field_write_through_ref_mut_is_not_dropped",
    ]) else {
        return;
    };
    let true_dir = outcome(&report, "field_write_through_ref_mut_takes_effect");
    assert!(
        true_dir.is_verified(),
        "the write must land, so the read after it is 5; got: {true_dir}"
    );
    let false_dir = outcome(&report, "field_write_through_ref_mut_is_not_dropped");
    assert!(
        matches!(false_dir, FnOutcome::Failed { .. }),
        "the postcondition must be checked against the written value, so `ret == 0` \
         is refuted rather than proved; got: {false_dir}"
    );
}

/// A *nested* write through a `&mut` lands where the nested read looks, and the
/// false direction is refuted rather than proved.
///
/// The nested store is keyed by the whole chain, so `o.i.v = 5` and the later
/// `o.i.v` meet in one entry. A write keyed by a single field index would land on
/// the *outer* field and the read would see the caller's value: the true entry
/// would fail and the false entry would *verify*. Both are toothed here.
#[test]
fn a_nested_field_write_through_a_mutable_reference_is_applied() {
    let Some(report) = verify_realistic(&[
        "nested_field_write_through_ref_mut_takes_effect",
        "nested_field_write_through_ref_mut_is_not_dropped",
    ]) else {
        return;
    };
    let true_dir = outcome(&report, "nested_field_write_through_ref_mut_takes_effect");
    assert!(true_dir.is_verified(), "the nested write must land; got: {true_dir}");
    let false_dir = outcome(&report, "nested_field_write_through_ref_mut_is_not_dropped");
    assert!(
        matches!(false_dir, FnOutcome::Failed { .. }),
        "the nested write must be seen by the read, so `ret == 0` is refuted; got: {false_dir}"
    );
}

/// A seeded nested path is invalidated by a write that replaces the value it was
/// part of, and carried across by a whole-struct copy.
///
/// Both are the "parts" rules one level down. `o.i = Inner { v: 9 }` makes the seed
/// for `o.i.v` stale, so the false entry must be *refuted*: the body returns 9, and
/// `ret == 3` holds for no input. Refutation and not merely "not proved" is the
/// assertion, because a refusal also satisfies "not proved" and says nothing about
/// whether the write landed. The body lowers to a struct literal into a temp
/// followed by `(_1.0) = move _2`, so reaching the refutation is the evidence the
/// temp's parts were re-rooted under the destination's nested place.
///
/// And `c = d` must move `c.i.v` with the copy, so the true entry verifies -- it
/// pins `c.i.v` and `d.i.v` to different values, so `verified` is the evidence the
/// copy moved the right one rather than leaving `c`'s own seed.
#[test]
fn a_nested_seed_is_invalidated_by_a_write_and_carried_by_a_copy() {
    let Some(report) = verify_realistic(&[
        "whole_inner_write_makes_nested_seed_stale",
        "whole_inner_write_is_seen_by_the_leaf",
        "whole_inner_write_through_a_mutable_reference_is_seen",
        "whole_inner_move_carries_the_source_leaf",
        "whole_inner_move_is_not_the_stale_destination",
        "nested_swap_carries_the_other_side",
        "nested_swap_is_not_the_stale_side",
        "nested_aggregate_argument_reaches_the_helper",
        "nested_aggregate_argument_is_not_the_stale_destination",
        "nested_return_carries_the_field",
        "nested_return_is_not_the_stale_field",
        "whole_struct_copy_carries_nested_paths",
    ]) else {
        return;
    };
    let stale = outcome(&report, "whole_inner_write_makes_nested_seed_stale");
    assert!(
        matches!(stale, FnOutcome::Failed { .. }),
        "a stale nested seed must let the false contract be refuted, not refused; got: {stale}"
    );
    // The positive direction: the same body's true contract (`ret == 9`) verifies, so
    // the refutation above is the write landing and not a blanket refusal. Without this
    // pair, an engine that answered `Unknown` for the whole shape would pass.
    let landed = outcome(&report, "whole_inner_write_is_seen_by_the_leaf");
    assert!(
        landed.is_verified(),
        "a nested aggregate write must land where the leaf reads it; got: {landed}"
    );
    // The `&mut` companion: the same write's destination carries a leading deref, so the
    // re-rooting must resolve it or the field path never matches the read.
    let via_ref = outcome(&report, "whole_inner_write_through_a_mutable_reference_is_seen");
    assert!(
        via_ref.is_verified(),
        "a nested aggregate write through a &mut must reach the target's field path; got: {via_ref}"
    );
    let copy = outcome(&report, "whole_struct_copy_carries_nested_paths");
    assert!(copy.is_verified(), "a whole-struct copy must carry nested paths; got: {copy}");
    // A nested-to-nested move: the *source* is a projection, which `copy_parts` refuses, so
    // the re-rooting has to run on a nested source too. The pair pins both directions -- the
    // source's leaf arrives (true `ret == 3`), and the destination's stale leaf is gone (the
    // false `ret == 7` is refuted rather than proved against the seed the move replaced).
    let carried = outcome(&report, "whole_inner_move_carries_the_source_leaf");
    assert!(
        carried.is_verified(),
        "a nested-to-nested move must carry the source's leaf; got: {carried}"
    );
    let stale_move = outcome(&report, "whole_inner_move_is_not_the_stale_destination");
    assert!(
        matches!(stale_move, FnOutcome::Failed { .. }),
        "the destination's pre-move leaf must not survive the move; got: {stale_move}"
    );
    // A nested swap: both sides are nested, so this is the shape that needs the guard to be
    // "either side nested". The two seeds are distinct, so the positive verdict is the
    // *other* side's leaf, and the twin claims the pre-swap one survived.
    let swap = outcome(&report, "nested_swap_carries_the_other_side");
    assert!(swap.is_verified(), "a nested swap must exchange the leaves; got: {swap}");
    let swap_stale = outcome(&report, "nested_swap_is_not_the_stale_side");
    assert!(
        matches!(swap_stale, FnOutcome::Failed { .. }),
        "a nested swap must not keep each side's own leaf; got: {swap_stale}"
    );
    // A nested aggregate handed to a helper by value and read back: the callee's return is a
    // struct it built field-by-field, so the merge has to carry the *fields* (not only the
    // tuple components). The positive verdict is the value that crossed; the twin claims a
    // different one survived and must be refuted.
    let through = outcome(&report, "nested_aggregate_argument_reaches_the_helper");
    assert!(
        through.is_verified(),
        "a returned nested aggregate must keep its fields; got: {through}"
    );
    let through_stale = outcome(&report, "nested_aggregate_argument_is_not_the_stale_destination");
    assert!(
        matches!(through_stale, FnOutcome::Failed { .. }),
        "a returned nested aggregate must not keep a stale field; got: {through_stale}"
    );
    // A returned struct's *field* read back through a two-level path: the `Struct` literal
    // stores the field value but not the operand aggregate's own parts, so the field's parts
    // have to be re-rooted. The positive verdict is the value that crossed; the twin claims a
    // different leaf and must be refuted.
    let field = outcome(&report, "nested_return_carries_the_field");
    assert!(field.is_verified(), "a returned struct's field must keep its parts; got: {field}");
    let field_stale = outcome(&report, "nested_return_is_not_the_stale_field");
    assert!(
        matches!(field_stale, FnOutcome::Failed { .. }),
        "a returned struct's field must not keep a stale leaf; got: {field_stale}"
    );
}

/// A helper's write through a `&mut` argument reaches the caller, and the false
/// direction is refuted rather than proved.
///
/// The write happens one frame down. Only an *indexed* reference argument's store
/// used to cross back, so a field or scalar write through a `&mut` died with the
/// callee's frame: the caller read its own seed, and the false entries here were
/// *proved* against bodies that return 5. Both directions are toothed.
#[test]
fn a_helpers_write_through_a_mutable_reference_reaches_the_caller() {
    let Some(report) = verify_realistic(&[
        "helper_field_write_reaches_the_caller",
        "a_stale_caller_field_cannot_prove_this",
        "helper_scalar_write_reaches_the_caller",
        "a_stale_caller_scalar_cannot_prove_this",
    ]) else {
        return;
    };
    for name in ["helper_field_write_reaches_the_caller", "helper_scalar_write_reaches_the_caller"]
    {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "the helper's write must reach the caller; got: {o}");
    }
    for name in
        ["a_stale_caller_field_cannot_prove_this", "a_stale_caller_scalar_cannot_prove_this"]
    {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale caller value must not prove this false contract; got: {o}"
        );
    }
}

/// An array element reached through a struct field is one word for the contract and
/// the body, and the write does not spill onto a sibling array's element.
///
/// `x.a[0] = 9; x.a[0]` lowers to `(_1.0)[_2] = 9` and `_0 = copy (_1.0)[_4]`. The
/// element store used to be keyed by the local and index alone, so the write landed
/// under a key the read never consulted and the read returned the *seed* -- the false
/// direction, where `ret == 5` was proved against a body returning 9. The pair below
/// toothes both directions, and the sibling entry catches a store that collides
/// `x.a[0]` with `x.b[0]`.
#[test]
fn a_field_array_element_is_one_word_for_contract_and_body() {
    let Some(report) = verify_realistic(&[
        "a_field_array_write_is_read_back",
        "a_field_array_write_is_not_the_seed",
        "a_sibling_field_array_is_untouched",
    ]) else {
        return;
    };
    let read_back = outcome(&report, "a_field_array_write_is_read_back");
    assert!(
        read_back.is_verified(),
        "a write to `x.a[0]` must be seen by the read of `x.a[0]`; got: {read_back}"
    );
    let seed = outcome(&report, "a_field_array_write_is_not_the_seed");
    assert!(
        matches!(seed, FnOutcome::Failed { .. }),
        "the pre-write seed must not prove a contract the body refutes; got: {seed}"
    );
    let sibling = outcome(&report, "a_sibling_field_array_is_untouched");
    assert!(sibling.is_verified(), "writing `x.a[0]` must leave `x.b[0]` alone; got: {sibling}");
}

/// A *nested* array field is the same word on both sides, and the false direction is
/// refuted rather than proved.
///
/// `o.i.a[0] = 9; o.i.a[0]` lowers to `(_1.0.0)[_2] = 9` and `_0 = copy (_1.0.0)[_4]`. The
/// element's key is the whole field chain, so a store that stopped at the first field
/// (`o.i`) would key the write and the read differently and leave the read at the seed --
/// the false direction, where `ret == 5` was proved against a body returning 9.
#[test]
fn a_nested_field_array_element_is_one_word_for_contract_and_body() {
    let Some(report) = verify_realistic(&[
        "a_nested_field_array_write_is_read_back",
        "a_nested_field_array_write_is_not_the_seed",
    ]) else {
        return;
    };
    let read_back = outcome(&report, "a_nested_field_array_write_is_read_back");
    assert!(
        read_back.is_verified(),
        "a nested `o.i.a[0]` write must be seen by the read; got: {read_back}"
    );
    let seed = outcome(&report, "a_nested_field_array_write_is_not_the_seed");
    assert!(
        matches!(seed, FnOutcome::Failed { .. }),
        "the nested pre-write seed must not prove a refuted contract; got: {seed}"
    );
}

/// A helper's write to a field-array element crosses back through a `&mut`, and the read
/// crosses *in* through a `&`; both directions are pinned, with their false twins.
///
/// The callee's write lands in its own element store, so the caller's store has to be
/// re-based on return -- for a whole-local target (`set_first_element(&mut x)`) unchanged,
/// and for a sub-place target (`set_holder_first_element(&mut o.i)`) prefixed with the
/// target's chain. Without either the write died with the frame, the caller read its seed,
/// and the false `ret == 5` was **proved** against a body returning 9. The read direction is
/// the same re-basing run the other way: `read_holder_first_element(&o.i)` reads the
/// caller's `o.i.a[0]`, so its contract decides rather than being unreadable.
#[test]
fn a_field_array_element_crosses_a_reference_argument() {
    let Some(report) = verify_realistic(&[
        "a_helper_field_array_write_is_read_back",
        "a_helper_field_array_write_is_not_the_seed",
        "a_helper_nested_aggregate_element_write_is_read_back",
        "a_helper_nested_aggregate_element_write_is_not_the_seed",
        "a_helper_nested_aggregate_element_read",
    ]) else {
        return;
    };
    for name in [
        "a_helper_field_array_write_is_read_back",
        "a_helper_nested_aggregate_element_write_is_read_back",
        "a_helper_nested_aggregate_element_read",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must decide and verify; got: {o}");
    }
    for name in [
        "a_helper_field_array_write_is_not_the_seed",
        "a_helper_nested_aggregate_element_write_is_not_the_seed",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` claims the caller's seed after the helper wrote; must be refuted, got: {o}"
        );
    }
}

/// An array handed over *as* a reference target (`&mut x.a`) used to be `Incomplete` in
/// both directions. It now *decides*: the true contract is `Verified` and the false twin is
/// refuted -- and the pair is what makes the decision trustworthy.
///
/// The callee's `(*_1)[0] = 9` lands in its own element store, and the return path re-bases
/// it onto the caller's field-path store (`elems_path`, keyed by the target's *field* chain
/// `x.a`) instead of dropping it. So the caller's `x.a[0]` read is the callee's write, and
/// `ensures: ret == 9` is provable while `ensures: ret == 5` is refuted.
///
/// This test is the tripwire the *hole* was pinned with, kept in its stronger form. While
/// the shape was unmodelled it asserted `Incomplete`; the fix that made it decide is the
/// change the pin existed to police, because a re-basing that connected the two stores the
/// *wrong* way would turn the false twin `Verified` first. It did not: the twin is `Failed`.
/// If a later change makes this shape incomplete again, this test fails and the two
/// assertions say exactly which direction broke.
#[test]
fn a_whole_array_target_decides_without_a_false_proof() {
    let Some(report) = verify_realistic(&[
        "a_whole_array_target_crosses_a_reference_argument",
        "a_whole_array_target_cannot_prove_this",
        "a_whole_array_target_sibling_cannot_prove_this",
        "a_whole_array_target_read_crosses_a_reference_argument",
        "a_whole_array_target_read_cannot_prove_this",
        "a_whole_array_target_read_modify_write",
        "a_whole_array_target_read_modify_write_cannot_prove_this",
        "a_nested_whole_array_target_crosses_a_reference_argument",
        "a_nested_whole_array_target_cannot_prove_this",
        "a_whole_array_target_crosses_two_frames",
        "a_whole_array_target_crosses_two_frames_cannot_prove_this",
    ]) else {
        return;
    };
    let o = outcome(&report, "a_whole_array_target_crosses_a_reference_argument");
    assert!(
        o.is_verified(),
        "a `&mut x.a` array target re-bases the callee's element onto the caller's \
         field-path store, so the true contract `ret == 9` must verify; got: {o}"
    );
    let twin = outcome(&report, "a_whole_array_target_cannot_prove_this");
    assert!(
        matches!(twin, FnOutcome::Failed { .. }),
        "the false twin of the whole-array target must be refuted -- a false proof is the \
         only unacceptable outcome, and `Verified` here would be one; got: {twin}"
    );
    let sibling = outcome(&report, "a_whole_array_target_sibling_cannot_prove_this");
    assert!(
        !sibling.is_verified(),
        "the write to `x.a` must not leak into the sibling `x.b`, so claiming `x.b[0]` \
         changed must not verify; got: {sibling}"
    );
    let read = outcome(&report, "a_whole_array_target_read_crosses_a_reference_argument");
    assert!(
        read.is_verified(),
        "the read-only direction (`peek_of(&x.a)`) must also decide -- the carry-in \
         re-bases the caller's field-path element onto the callee's store, so `ret == 5` \
         verifies; got: {read}"
    );
    let read_twin = outcome(&report, "a_whole_array_target_read_cannot_prove_this");
    assert!(
        !read_twin.is_verified(),
        "the false read-only twin (`ret == 7` against a seed of 5) must not verify; \
         got: {read_twin}"
    );
    // The three shapes below are the re-basing rule applied where it is easy to get it
    // *partly* right: a read-modify-write (both directions in one call), a target two
    // fields deep, and a write that crosses two frames. Each true contract must decide
    // and each false twin must be refuted -- a fix that handled only the write, or only
    // a single-field chain, or only one frame, would show up as a true direction stuck
    // `Incomplete` (or, worse, a twin `Verified`).
    for (name, want) in [
        ("a_whole_array_target_read_modify_write", true),
        ("a_whole_array_target_read_modify_write_cannot_prove_this", false),
        ("a_nested_whole_array_target_crosses_a_reference_argument", true),
        ("a_nested_whole_array_target_cannot_prove_this", false),
        ("a_whole_array_target_crosses_two_frames", true),
        ("a_whole_array_target_crosses_two_frames_cannot_prove_this", false),
    ] {
        let got = outcome(&report, name);
        if want {
            assert!(got.is_verified(), "`{name}` must verify; got: {got}");
        } else {
            assert!(
                !got.is_verified(),
                "`{name}` is a false direction and must not verify; got: {got}"
            );
        }
    }
}

/// A method's returned reference to an *element* re-bases onto the caller's element.
///
/// `x.first_mut()` is `&mut x.a[0]`, and the dump names the element index with a
/// local (`_2`), not the literal. Translating the returned reference to the caller
/// therefore has to resolve that local *before* the callee's frame is gone; carrying
/// it through left a place no element store is keyed by, the write `*x.first_mut() = 9`
/// was dropped, and the contract was unreadable -- `Incomplete` in both directions.
/// The true contract must now decide and the false twin must be refuted; the sibling
/// element is the second tooth, because a fix that pinned every returned element to
/// index 0 would decide the first case and read the wrong element here.
#[test]
fn a_returned_reference_to_an_element_reaches_the_caller() {
    let Some(report) = verify_realistic(&[
        "returned_ref_to_an_element_crosses_the_frame",
        "returned_ref_to_an_element_cannot_prove_this",
        "returned_ref_to_a_sibling_element",
        "returned_ref_to_a_sibling_element_cannot_prove_this",
        "returned_ref_write_is_not_the_wrong_element_cannot_prove_this",
        "returned_ref_to_a_whole_array_element",
        "returned_ref_to_a_whole_array_element_cannot_prove_this",
        "returned_ref_to_a_nested_whole_array_element",
        "returned_ref_to_a_nested_whole_array_element_cannot_prove_this",
        "returned_ref_to_a_guarded_symbolic_element",
        "returned_ref_to_a_guarded_symbolic_element_cannot_prove_this",
        "returned_ref_to_an_unpinned_symbolic_element_cannot_prove_this",
        "a_shifted_symbolic_element_cannot_prove_this",
        "a_shifted_symbolic_element_is_not_proved",
    ]) else {
        return;
    };
    for name in [
        "returned_ref_to_an_element_crosses_the_frame",
        "returned_ref_to_a_sibling_element",
        "returned_ref_to_a_whole_array_element",
        "returned_ref_to_a_nested_whole_array_element",
        "returned_ref_to_a_guarded_symbolic_element",
    ] {
        let o = outcome(&report, name);
        assert!(
            o.is_verified(),
            "the write through the returned element reference must reach the caller's \
             element, so `{name}` must verify; got: {o}"
        );
    }
    for name in [
        "returned_ref_to_an_element_cannot_prove_this",
        "returned_ref_to_a_sibling_element_cannot_prove_this",
        "returned_ref_write_is_not_the_wrong_element_cannot_prove_this",
        "returned_ref_to_a_whole_array_element_cannot_prove_this",
        "returned_ref_to_a_nested_whole_array_element_cannot_prove_this",
        "returned_ref_to_a_guarded_symbolic_element_cannot_prove_this",
        "returned_ref_to_an_unpinned_symbolic_element_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "`{name}` is a false direction -- a write aimed at the wrong element would \
             prove it; got: {o}"
        );
    }
    // The shifted-numbering pair is a *refusal* in both directions: the write may
    // land on any element, so neither `ret == 9` nor `ret == 5` decides. The false
    // direction must not be proved (the write must not be aimed at a caller local
    // that shares the callee index's number), and the true direction must not be
    // proved either (dropping the write must not leave the seed readable).
    for name in
        ["a_shifted_symbolic_element_cannot_prove_this", "a_shifted_symbolic_element_is_not_proved"]
    {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "`{name}` must be a refusal -- a symbolic returned index names no single \
             element, so neither direction decides; got: {o}"
        );
    }
}

/// A helper's write-back covers a *nested* field and a read-modify-write, and the
/// caller's field seed crosses *into* the callee so the callee's read is modelled.
///
/// Two teeth here. The nested false entry must be refuted rather than proved: the
/// helper sets `o.i.v = 9` and the caller returns it, so `ret == 0` is false, and
/// a write-back that missed the nested chain would leave the caller's seed and
/// prove it. The read-modify-write entry must *verify* rather than go incomplete:
/// the callee reads `c.lo` before writing it, so carrying only the write-back
/// leaves the callee's read unmodelled and the contract unproved.
#[test]
fn a_helpers_nested_and_read_modify_write_through_a_reference_are_modelled() {
    let Some(report) = verify_realistic(&[
        "helper_nested_write_reaches_the_caller",
        "a_stale_caller_nested_cannot_prove_this",
        "read_modify_write_through_helper",
    ]) else {
        return;
    };
    let nested = outcome(&report, "helper_nested_write_reaches_the_caller");
    assert!(
        nested.is_verified(),
        "a nested write through a `&mut` must reach the caller; got: {nested}"
    );
    let stale = outcome(&report, "a_stale_caller_nested_cannot_prove_this");
    assert!(
        matches!(stale, FnOutcome::Failed { .. }),
        "a stale caller nested value must not prove this false contract; got: {stale}"
    );
    let rmw = outcome(&report, "read_modify_write_through_helper");
    assert!(rmw.is_verified(), "a read-modify-write through a `&mut` must be modelled; got: {rmw}");
}

/// The write-back keys the *target's projection*, so `&mut c.lo` lands on the
/// field and a conditional helper write follows the callee's branch.
///
/// A target with a projection (`&mut c.lo`) must not be written to the caller's
/// local: that puts a bit-vector where a struct lives and leaves `c.lo` at its
/// seed, which is how the false twin here was *proved*. A conditional helper write
/// has to reach the caller from the branch it takes, so the `c == true` case reads
/// 5 -- and the false twin, whose precondition pins both the seed and the flag,
/// must be refuted rather than proved.
#[test]
fn a_helper_write_lands_on_the_targets_projection() {
    let Some(report) = verify_realistic(&[
        "helper_write_reaches_a_field_target",
        "a_stale_field_target_cannot_prove_this",
        "helper_write_reaches_a_nested_target",
        "a_stale_nested_target_cannot_prove_this",
        "conditional_helper_write_reaches_the_caller",
        "a_conditional_helper_write_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "helper_write_reaches_a_field_target",
        "helper_write_reaches_a_nested_target",
        "conditional_helper_write_reaches_the_caller",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a helper write must reach the caller; got: {o}");
    }
    for name in [
        "a_stale_field_target_cannot_prove_this",
        "a_stale_nested_target_cannot_prove_this",
        "a_conditional_helper_write_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale caller value must not prove this false contract; got: {o}"
        );
    }
}

/// A reference to an array *element* (`set5(&mut a[0])`) is a sub-place target too,
/// and a by-value argument's callee write must stay in the callee.
///
/// Two opposite directions in one test. The element target has to land the write at
/// `a[0]` and leave `a[1]` readable: the callee holds the caller's array under its
/// own local, its whole-place write poisons that store, and copying the store back
/// unconditionally would make the *untouched* sibling unknown -- which is why the
/// copy-back is gated on a whole-local target. The by-value pair is the other
/// direction: `set_five_by_value(x)` writes its own copy, so the caller must still
/// read its seed, and a leak back would prove the false `ret == 5`.
#[test]
fn an_element_target_is_written_and_a_by_value_copy_is_not() {
    let Some(report) = verify_realistic(&[
        "helper_write_reaches_an_element_target",
        "a_stale_element_target_cannot_prove_this",
        "an_element_write_leaves_its_sibling",
        "a_stale_element_sibling_cannot_prove_this",
        "a_by_value_callee_write_stays_in_the_callee",
        "a_by_value_callee_write_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "helper_write_reaches_an_element_target",
        "an_element_write_leaves_its_sibling",
        "a_by_value_callee_write_stays_in_the_callee",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "this contract must verify; got: {o}");
    }
    for name in [
        "a_stale_element_target_cannot_prove_this",
        "a_stale_element_sibling_cannot_prove_this",
        "a_by_value_callee_write_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale caller value must not prove this false contract; got: {o}"
        );
    }
}

/// A helper that *reads* its referent, a read-modify-write helper, a two-reference
/// call, and a nested *aggregate* target.
///
/// Each of these needs something the write-only case did not. A read needs the
/// referent's value carried *into* the callee (`_1` otherwise holds the reference
/// temp's `Unknown`, so `*v` is an unmodelled operand). A sub-place aggregate target
/// (`&mut o.i`) needs both the carry-in and the write-back re-based on the target's
/// projection -- dropping the write there refuted the true `ret == 5` and *proved*
/// the false `ret == 0`, which is why the false twin is pinned.
#[test]
fn a_reference_argument_is_read_and_written_through_its_target() {
    let Some(report) = verify_realistic(&[
        "a_read_through_a_helper",
        "a_stale_read_through_a_helper_cannot_prove_this",
        "a_bump_through_a_helper",
        "a_stale_bump_cannot_prove_this",
        "two_reference_arguments",
        "two_reference_arguments_other",
        "two_reference_arguments_swapped_cannot_prove_this",
        "a_swap_through_two_references",
        "a_swap_through_two_references_other",
        "a_stale_swap_cannot_prove_this",
        "a_nested_aggregate_target_reaches",
        "a_stale_nested_aggregate_cannot_prove_this",
        "a_nested_aggregate_read",
        "a_stale_nested_aggregate_read_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_read_through_a_helper",
        "a_bump_through_a_helper",
        "two_reference_arguments",
        "two_reference_arguments_other",
        "a_swap_through_two_references",
        "a_swap_through_two_references_other",
        "a_nested_aggregate_target_reaches",
        "a_nested_aggregate_read",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a reference argument must reach its target; got: {o}");
    }
    for name in [
        "a_stale_read_through_a_helper_cannot_prove_this",
        "a_stale_bump_cannot_prove_this",
        "two_reference_arguments_swapped_cannot_prove_this",
        "a_stale_swap_cannot_prove_this",
        "a_stale_nested_aggregate_cannot_prove_this",
        "a_stale_nested_aggregate_read_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale or unread referent must not prove this false contract; got: {o}"
        );
    }
}

/// The receiver *shapes* a method arrives in: a nested-field receiver, two calls in
/// sequence, a reborrowed receiver, a `&self` read feeding a `&mut` write, and a leaf
/// write that must leave its sibling at the caller's seed.
///
/// These decide through the same inlining and write-back as the plain receiver, which
/// is the point: the receiver is just another argument, and its target is a sub-place
/// (`o.i`) rather than a whole local.
#[test]
fn a_method_receiver_is_a_sub_place_like_any_other_argument() {
    let Some(report) = verify_realistic(&[
        "a_method_on_a_nested_receiver",
        "a_stale_nested_receiver_cannot_prove_this",
        "two_methods_in_sequence",
        "a_stale_first_method_cannot_prove_this",
        "a_method_through_a_reborrow",
        "a_stale_reborrow_receiver_cannot_prove_this",
        "a_read_method_feeds_a_write",
        "a_stale_read_method_cannot_prove_this",
        "a_leaf_write_leaves_its_sibling",
        "a_stale_leaf_sibling_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_method_on_a_nested_receiver",
        "two_methods_in_sequence",
        "a_method_through_a_reborrow",
        "a_read_method_feeds_a_write",
        "a_leaf_write_leaves_its_sibling",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a method receiver must reach its target; got: {o}");
    }
    for name in [
        "a_stale_nested_receiver_cannot_prove_this",
        "a_stale_first_method_cannot_prove_this",
        "a_stale_reborrow_receiver_cannot_prove_this",
        "a_stale_read_method_cannot_prove_this",
        "a_stale_leaf_sibling_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale receiver value must not prove this false contract; got: {o}"
        );
    }
}

/// A helper that forwards its reference to another helper, and a helper that
/// *returns* the reference it was given.
///
/// The returned reference is the sharp case: `let r = identity(&mut x); *r = 5`
/// lowers to `_3 = &mut _1; _2 = identity(_3); (*_2) = 5`, so the write is keyed on
/// a local the *call* defined. Without the reference's origin crossing the call,
/// `_2` had no address, the write went to a local no caller reads, and the false
/// `ret == 0` was proved while the true `ret == 5` was refuted.
#[test]
fn a_reference_crosses_a_call_in_both_directions() {
    let Some(report) = verify_realistic(&[
        "a_two_frame_chain",
        "a_stale_two_frame_chain_cannot_prove_this",
        "a_two_frame_constant",
        "a_stale_two_frame_constant_cannot_prove_this",
        "a_write_through_a_returned_reference",
        "a_stale_returned_reference_cannot_prove_this",
    ]) else {
        return;
    };
    for name in
        ["a_two_frame_chain", "a_two_frame_constant", "a_write_through_a_returned_reference"]
    {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a forwarded reference must reach its target; got: {o}");
    }
    for name in [
        "a_stale_two_frame_chain_cannot_prove_this",
        "a_stale_two_frame_constant_cannot_prove_this",
        "a_stale_returned_reference_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a dropped write must not prove this false contract; got: {o}"
        );
    }
}

/// A method that *returns* a reference to one of its own fields.
///
/// `*c.lo_mut() = 5` lowers to `_2 = Config::lo_mut(move _3); (*_2) = 5; _0 = c.lo`,
/// and inside the callee the returned reference is `&mut (*_1).0` -- a place in the
/// *callee's* terms. Translating its head through the argument's caller place gives
/// `c.lo`. Without that the returned reference named nothing, the write was dropped,
/// the true `ret == 5` was refuted, and the false `ret == 0` was **proved**.
#[test]
fn a_method_may_return_a_reference_to_its_own_field() {
    let Some(report) = verify_realistic(&[
        "a_write_through_a_returned_field_reference",
        "a_stale_returned_field_reference_cannot_prove_this",
        "a_write_through_the_other_returned_reference",
        "a_stale_other_returned_reference_cannot_prove_this",
        "a_write_through_a_returned_builder",
        "a_stale_returned_builder_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_write_through_a_returned_field_reference",
        "a_write_through_the_other_returned_reference",
        "a_write_through_a_returned_builder",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a returned field reference must reach the field; got: {o}");
    }
    for name in [
        "a_stale_returned_field_reference_cannot_prove_this",
        "a_stale_other_returned_reference_cannot_prove_this",
        "a_stale_returned_builder_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a dropped write through a returned reference must not prove this; got: {o}"
        );
    }
}

/// A returned reference may name a *nested* place, or a place in a *different*
/// argument.
///
/// The nested case (`&mut o.i.v`) needs the whole projection carried, not just the
/// head local, and the two-argument case needs the translation to pick the argument
/// the reference was actually built from rather than the first one.
#[test]
fn a_returned_reference_carries_its_whole_projection() {
    let Some(report) = verify_realistic(&[
        "a_write_through_a_returned_nested_reference",
        "a_stale_returned_nested_reference_cannot_prove_this",
        "a_returned_nested_reference_leaves_its_sibling",
        "a_write_through_a_method_nested_reference",
        "a_stale_method_nested_reference_cannot_prove_this",
        "a_write_through_a_second_argument_reference",
        "a_stale_second_argument_reference_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_write_through_a_returned_nested_reference",
        "a_returned_nested_reference_leaves_its_sibling",
        "a_write_through_a_method_nested_reference",
        "a_write_through_a_second_argument_reference",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a returned reference must reach its place; got: {o}");
    }
    for name in [
        "a_stale_returned_nested_reference_cannot_prove_this",
        "a_stale_method_nested_reference_cannot_prove_this",
        "a_stale_second_argument_reference_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a dropped write through a returned reference must not prove this; got: {o}"
        );
    }
}

/// A returned reference fed straight into another call, reborrowed, held alongside a
/// second returned reference to a different field, or naming a tuple component.
///
/// The reborrow (`let s = &mut *r` where `r` came from a call) and the pass-through
/// (`write_one(identity(&mut c.lo))`) both go through the same `addressed` mapping
/// the returned reference installs. Two returned references to different fields must
/// not collapse onto one, and a tuple component is a returned place the write-back key
/// *can* spell (`Field(0)`), unlike an array element.
#[test]
fn a_returned_reference_composes_with_the_next_use() {
    let Some(report) = verify_realistic(&[
        "a_reference_returned_into_another_call",
        "a_stale_returned_into_another_call_cannot_prove_this",
        "a_reborrow_of_a_returned_reference",
        "a_stale_reborrow_of_a_returned_reference_cannot_prove_this",
        "two_returned_field_references",
        "a_stale_two_returned_fields_cannot_prove_this",
        "a_returned_tuple_component_reference",
        "a_stale_tuple_component_reference_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_reference_returned_into_another_call",
        "a_reborrow_of_a_returned_reference",
        "two_returned_field_references",
        "a_returned_tuple_component_reference",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a returned reference must compose with its next use; got: {o}");
    }
    for name in [
        "a_stale_returned_into_another_call_cannot_prove_this",
        "a_stale_reborrow_of_a_returned_reference_cannot_prove_this",
        "a_stale_two_returned_fields_cannot_prove_this",
        "a_stale_tuple_component_reference_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a dropped or misplaced write must not prove this false contract; got: {o}"
        );
    }
}

/// Two `&mut` targets in one call: two *aggregate* fields, or two *elements* of one
/// array.
///
/// The two writes must stay independent -- the false twins read the *other* target,
/// and would verify if the two targets collapsed onto one place. The swap shapes read
/// both referents, so they also exercise the carry-in.
#[test]
fn two_reference_targets_in_one_call_stay_independent() {
    let Some(report) = verify_realistic(&[
        "two_aggregate_reference_targets",
        "two_aggregate_reference_targets_other",
        "a_stale_two_aggregate_targets_cannot_prove_this",
        "a_swap_of_two_aggregate_targets",
        "a_stale_swap_of_aggregate_targets_cannot_prove_this",
        "two_elements_through_one_reference",
        "two_elements_through_one_reference_other",
        "a_stale_two_elements_cannot_prove_this",
        "a_swap_of_two_elements",
        "a_stale_swap_of_elements_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "two_aggregate_reference_targets",
        "two_aggregate_reference_targets_other",
        "a_swap_of_two_aggregate_targets",
        "two_elements_through_one_reference",
        "two_elements_through_one_reference_other",
        "a_swap_of_two_elements",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "two reference targets must stay independent; got: {o}");
    }
    for name in [
        "a_stale_two_aggregate_targets_cannot_prove_this",
        "a_stale_swap_of_aggregate_targets_cannot_prove_this",
        "a_stale_two_elements_cannot_prove_this",
        "a_stale_swap_of_elements_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "collapsed or stale targets must not prove this false contract; got: {o}"
        );
    }
}

/// A *scalar* field reached through a `&T`/`&mut T` argument, both read and written.
///
/// The referent's parts are carried into the callee, so the callee's `d.v` resolves to
/// the caller's `d.v`; the write-back then re-bases on the target's projection, which
/// is empty here (the target is the whole local). An enum *payload* through a reference
/// stays sound-incomplete -- the discriminant switch is unmodelled -- which is the
/// honest refusal rather than a dropped write.
#[test]
fn a_scalar_field_crosses_a_reference_argument() {
    let Some(report) = verify_realistic(&[
        "a_scalar_field_read_through_a_reference",
        "a_stale_scalar_field_read_cannot_prove_this",
        "a_scalar_field_write_through_a_reference",
        "a_stale_scalar_field_write_cannot_prove_this",
    ]) else {
        return;
    };
    for name in
        ["a_scalar_field_read_through_a_reference", "a_scalar_field_write_through_a_reference"]
    {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a scalar field must cross a reference argument; got: {o}");
    }
    for name in [
        "a_stale_scalar_field_read_cannot_prove_this",
        "a_stale_scalar_field_write_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale scalar field must not prove this false contract; got: {o}"
        );
    }
}

/// A scalar `&mut` argument named in a contract (C9).
///
/// `Ty::Ref` is modelled as its referent, so a `&mut u16` argument's name denotes
/// the `u16` it addresses. The name is the *final* value -- what the body left
/// there -- and `old(c)` reaches the entry value. Binding a bare `c` to the entry
/// value (the first cut of this feature) was a **false proof**: `ensures: c == 0`
/// on `*c = 5` verified, because `c` still named the input.
#[test]
fn a_scalar_reference_argument_is_named_in_a_contract() {
    let Some(report) = verify_realistic(&[
        "bump_scalar_ref",
        "a_stale_scalar_ref_cannot_prove_this",
        "set_scalar_ref",
        "a_scalar_ref_write_cannot_prove_this",
        "signed_scalar_ref",
        "a_scalar_ref_caller",
        "bump_scalar_ref_star",
    ]) else {
        return;
    };
    for name in [
        "bump_scalar_ref",
        "set_scalar_ref",
        "signed_scalar_ref",
        "a_scalar_ref_caller",
        "bump_scalar_ref_star",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a scalar reference argument must be nameable; got: {o}");
    }
    // The false directions: each claims the *entry* value survived a write, which
    // only a model that bound the postcondition's name to the input would prove.
    for name in ["a_stale_scalar_ref_cannot_prove_this", "a_scalar_ref_write_cannot_prove_this"] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a scalar reference write must not prove the stale contract; got: {o}"
        );
    }
}

/// A scalar `&mut` argument's name and `old(name)`, checked directly so the guard
/// runs even without a nightly `rustc`.
#[test]
fn a_scalar_reference_argument_reads_as_its_referent() {
    use verif::smt;
    smt::with_fresh(|| {
        let mut args = std::collections::BTreeMap::new();
        args.insert("c".to_string(), smt::var(16));
        let mut old = std::collections::BTreeMap::new();
        old.insert("c".to_string(), smt::var(16));
        // `c` (final) and `old(c)` (entry) are distinct inputs, so their equality
        // is not a tautology.
        let p = spec::eval_ensures(
            "c == old(c) + 1",
            &args,
            None,
            spec::RET_IS_AGGREGATE,
            &std::collections::BTreeSet::new(),
            false,
            &spec::FieldEnv::default(),
            &old,
        )
        .expect("a scalar reference argument and `old` must parse");
        assert!(!smt::is_ill_formed(), "the contract must be well-formed");
        // The claim is a real predicate over two distinct variables, not a
        // tautology: it is refutable at `c == old(c)`.
        assert!(
            matches!(smt::prove(p), smt::Verdict::Counterexample(_)),
            "`c == old(c) + 1` must be refutable, not a tautology"
        );
        // `*c` and `old(*c)` are the explicit spellings of the same two bindings,
        // so the roadmap's exit shape parses and means the same predicate.
        let star = spec::eval_ensures(
            "*c == old(*c) + 1",
            &args,
            None,
            spec::RET_IS_AGGREGATE,
            &std::collections::BTreeSet::new(),
            false,
            &spec::FieldEnv::default(),
            &old,
        )
        .expect("`*c` and `old(*c)` must parse");
        assert!(
            matches!(smt::prove(smt::iff(star, p)), smt::Verdict::Valid),
            "`*c == old(*c) + 1` must mean the same as `c == old(c) + 1`"
        );
        // `*NAME` on an unbound name is refused, not read as a fresh variable.
        assert!(
            spec::eval_ensures(
                "*d == 0",
                &args,
                None,
                spec::RET_IS_AGGREGATE,
                &std::collections::BTreeSet::new(),
                false,
                &spec::FieldEnv::default(),
                &old,
            )
            .is_err(),
            "`*d` on an unbound name must be refused"
        );
        // `old` on a name with no entry value is refused, not silently treated as
        // the name itself.
        let err = spec::eval_ensures(
            "c == old(d)",
            &args,
            None,
            spec::RET_IS_AGGREGATE,
            &std::collections::BTreeSet::new(),
            false,
            &spec::FieldEnv::default(),
            &old,
        )
        .expect_err("`old(d)` has no entry value and must be refused");
        assert!(err.to_string().contains("old"), "the refusal must name `old`, got: {err}");
    });
}

/// A reference reached *through* another reference, and a reference to a local copy.
///
/// `**rr = 5` lowers to `_4 = no_retag copy (*_3); (*_4) = 5` with `_4: &mut u8`. The
/// `no_retag` prefix left the rvalue unparsed and the deref-of-a-reference copy had no
/// address, so the write was dropped: the *false* `ret == 0` proved and the true
/// `ret == 5` refuted. The read shape `**rr` had the same hole, and a write through a
/// reference to a local *copy* must not reach the original.
#[test]
fn a_reference_through_a_reference_is_not_dropped() {
    let Some(report) = verify_realistic(&[
        "a_write_through_two_levels_of_reference",
        "a_stale_two_level_write_cannot_prove_this",
        "a_read_through_two_levels_of_reference",
        "a_stale_two_level_read_cannot_prove_this",
        "a_write_to_a_copy_stays_in_the_copy",
        "a_stale_copy_write_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_write_through_two_levels_of_reference",
        "a_read_through_two_levels_of_reference",
        "a_write_to_a_copy_stays_in_the_copy",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a two-level reference must reach its place; got: {o}");
    }
    for name in [
        "a_stale_two_level_write_cannot_prove_this",
        "a_stale_two_level_read_cannot_prove_this",
        "a_stale_copy_write_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a dropped two-level write, or an aliasing copy, must not prove this; got: {o}"
        );
    }
}

/// A copy between two reference targets, a field through a *double* reference, and a
/// call through a reference to a reference.
///
/// `*r = *s` on two `&mut` to different fields must copy the right way, and
/// `(**rr).lo = 5` resolves both levels inside the frame. The *argument* case
/// (`relay(&mut r)` with `v: &mut &mut u8`) crosses two frames and is refused rather
/// than modelled -- the callee's write had been dropped, proving a false `ret == 0`.
#[test]
fn a_reference_to_a_reference_crosses_a_frame_only_when_refused() {
    let Some(report) = verify_realistic(&[
        "a_copy_between_two_reference_targets",
        "a_stale_copy_between_reference_targets_cannot_prove_this",
        "a_write_through_a_double_reference_to_a_struct",
        "a_stale_double_reference_struct_cannot_prove_this",
        "a_call_through_a_reference_to_a_reference_is_refused",
    ]) else {
        return;
    };
    for name in
        ["a_copy_between_two_reference_targets", "a_write_through_a_double_reference_to_a_struct"]
    {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a local reference chain must be modelled; got: {o}");
    }
    for name in [
        "a_stale_copy_between_reference_targets_cannot_prove_this",
        "a_stale_double_reference_struct_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale or misdirected reference write must not prove this; got: {o}"
        );
    }
    let refused = outcome(&report, "a_call_through_a_reference_to_a_reference_is_refused");
    assert!(
        matches!(refused, FnOutcome::Incomplete { .. }),
        "a `&mut &mut T` call must be refused, not decided; got: {refused}"
    );
}

/// An array that is a struct *field* carries its elements when the aggregate is moved.
///
/// `ArrayHolder { a: [9, 1, 2, 3] }` builds the array in a temp whose elements live in the
/// whole-local `elems` store, then moves it into the field. `rebase_parts` re-based
/// `elems_path` (field-path arrays) but missed `elems`, so `x.a[0]` read `Unknown` and the
/// contract stayed `Incomplete` in *both* directions -- a coverage hole, not a false proof,
/// since a missing value proves nothing. A bare array literal always worked, so the hole
/// was specific to the field case. The whole-field write through a reference (`*h = n`)
/// exercises the same carry across a frame, and the sibling check keeps the re-base from
/// spilling the elements onto a neighbouring scalar.
#[test]
fn an_array_field_of_a_moved_aggregate_carries_its_elements() {
    let Some(report) = verify_realistic(&[
        "a_struct_literal_array_element_is_read_back",
        "a_struct_literal_array_element_is_not_the_seed_cannot_prove_this",
        "a_struct_literal_array_second_element_is_read_back",
        "a_struct_literal_array_second_element_is_not_the_first_cannot_prove_this",
        "a_nested_struct_literal_array_element_is_read_back",
        "a_nested_struct_literal_array_element_is_not_the_seed_cannot_prove_this",
        "a_whole_field_assignment_carries_its_array_elements",
        "a_stale_whole_field_array_element_cannot_prove_this",
        "a_whole_field_assignment_leaves_its_sibling",
        "a_whole_field_assignment_leaves_its_sibling_cannot_prove_this",
        "an_array_field_argument_is_read_by_element",
        "an_array_field_argument_is_read_by_element_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "a_struct_literal_array_element_is_read_back",
        "a_struct_literal_array_second_element_is_read_back",
        "a_nested_struct_literal_array_element_is_read_back",
        "a_whole_field_assignment_carries_its_array_elements",
        "a_whole_field_assignment_leaves_its_sibling",
        "an_array_field_argument_is_read_by_element",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "an array field's elements must reach the read; got: {o}");
    }
    for name in [
        "a_struct_literal_array_element_is_not_the_seed_cannot_prove_this",
        "a_struct_literal_array_second_element_is_not_the_first_cannot_prove_this",
        "a_nested_struct_literal_array_element_is_not_the_seed_cannot_prove_this",
        "a_stale_whole_field_array_element_cannot_prove_this",
        "a_whole_field_assignment_leaves_its_sibling_cannot_prove_this",
        "an_array_field_argument_is_read_by_element_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale or misdirected array-field element must not prove this; got: {o}"
        );
    }
}

/// An array or tuple *literal* whose elements are aggregates carries the elements' leaves.
///
/// `[o.i, o.j]` stores each element's own value but not the leaves under it, so
/// `a[0].v` read `Unknown` and the contract stayed `Incomplete` in *both* directions
/// -- a coverage hole, not a false proof, since a missing value proves nothing. The
/// read is `_2[_5].0`: an index *then* a field, the opposite order from `o.a[0]`,
/// which is why it needed its own key rather than `rebase_parts`. The pairs pin both
/// directions: a read that leaked the *other* element's leaf, or kept the pre-write
/// leaf, would decide the false entry and the pair would look green while proving
/// something untrue.
#[test]
fn an_aggregate_literal_element_carries_its_own_leaves() {
    let Some(report) = verify_realistic(&[
        "an_array_literal_of_aggregates_is_read_back",
        "an_array_literal_of_aggregates_is_not_the_other_element_cannot_prove_this",
        "an_array_literal_of_aggregates_second_element_is_read_back",
        "an_array_literal_of_aggregates_second_is_not_the_first_cannot_prove_this",
        "an_array_literal_of_aggregate_fields_is_read_back",
        "an_array_literal_of_aggregate_fields_is_not_the_other_cannot_prove_this",
        "a_tuple_literal_of_aggregates_is_read_back",
        "a_tuple_literal_of_aggregates_is_not_the_other_cannot_prove_this",
        "an_element_write_of_an_aggregate_is_read_back",
        "an_element_write_of_an_aggregate_is_not_the_old_leaf_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "an_array_literal_of_aggregates_is_read_back",
        "an_array_literal_of_aggregates_second_element_is_read_back",
        "an_array_literal_of_aggregate_fields_is_read_back",
        "a_tuple_literal_of_aggregates_is_read_back",
        "an_element_write_of_an_aggregate_is_read_back",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "an aggregate element's leaves must reach the read; got: {o}");
    }
    for name in [
        "an_array_literal_of_aggregates_is_not_the_other_element_cannot_prove_this",
        "an_array_literal_of_aggregates_second_is_not_the_first_cannot_prove_this",
        "an_array_literal_of_aggregate_fields_is_not_the_other_cannot_prove_this",
        "a_tuple_literal_of_aggregates_is_not_the_other_cannot_prove_this",
        "an_element_write_of_an_aggregate_is_not_the_old_leaf_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a leaked or stale element leaf must not prove this; got: {o}"
        );
    }
}

/// A write to a leaf *inside* an element of an array or tuple of aggregates is
/// read back, and a stale leaf cannot prove the false twin.
///
/// `elem_parts` is keyed index-first -- the key the read `a[0].v` consults -- so a
/// write that reached only `elems` (the element's own value) or no store at all left
/// the literal's old leaf in place. A stale leaf is a *wrong* value rather than a
/// missing one, so each `..._cannot_prove_this` twin below is a false contract the
/// old model **proved**; without them a fix that dropped the write would look green.
/// The tuple twin exercises the mirror key, which is the only path a `t.0.v` read
/// takes, and the second-element twin catches a fix that pinned index 0 for every
/// leaf write.
#[test]
fn a_leaf_write_inside_an_element_is_read_back() {
    let verified = [
        "an_element_leaf_write_is_read_back",
        "an_element_leaf_write_leaves_its_sibling",
        "a_second_element_leaf_write_is_read_back",
        "a_tuple_component_leaf_write_is_read_back",
    ];
    let refuted = [
        "an_element_leaf_write_is_not_the_old_leaf_cannot_prove_this",
        "an_element_leaf_write_is_not_the_sibling_cannot_prove_this",
        "a_second_element_leaf_write_is_not_the_old_leaf_cannot_prove_this",
        "a_tuple_component_leaf_write_is_not_the_old_leaf_cannot_prove_this",
    ];
    let mut names = verified.to_vec();
    names.extend_from_slice(&refuted);
    let Some(report) = verify_realistic(&names) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a leaf write inside an element must reach the read; got: {o}");
    }
    for name in refuted {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale element leaf must not prove this; got: {o}"
        );
    }
}

/// A pinned write after a symbolic one re-establishes that element, and the value
/// must be readable -- including through an element copy.
///
/// The poison is array-wide, but the leaf maps are the record of which indices have
/// been re-established: `poison_elems` clears them and a later pinned write
/// re-populates exactly its index. An array-wide veto on top of that hid a leaf the
/// body genuinely knows, so `a[i].v = 7; a[0].v = 9; let x = a[0]; x.v` was
/// `incomplete` although the copy is always `9`. The recovery also has to cross the
/// call boundary, along with the poison it follows.
///
/// The negative twins pin the other half: a rewrite of one element recovers neither
/// its sibling nor its own pre-write leaf, so the fix is per-element and not a
/// blanket un-poisoning.
#[test]
fn a_pinned_rewrite_after_a_symbolic_write_is_read_back() {
    let recovered = [
        "a_pinned_leaf_rewrite_after_a_symbolic_write_is_read_back",
        "a_pinned_element_rewrite_after_a_symbolic_write_is_read_back",
        "a_pinned_leaf_rewrite_after_a_symbolic_element_write_is_read_back",
        "a_helper_pinned_rewrite_after_a_symbolic_write_is_read_back",
    ];
    let Some(report) = verify_realistic(&recovered) else { return };
    for name in recovered {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a pinned rewrite is a known leaf; got: {o}");
    }
    let unknown = [
        "a_pinned_rewrite_does_not_recover_its_sibling",
        "a_pinned_rewrite_does_not_revive_the_old_leaf",
    ];
    let Some(report) = verify_realistic(&unknown) else { return };
    for name in unknown {
        let o = outcome(&report, name);
        assert!(!o.is_verified(), "a sibling stays unknown after a pinned rewrite; got: {o}");
    }
}

/// An unpinned element write poisons the whole array, and a copy of an element
/// must not revive a pre-write leaf.
///
/// `a[i] = E { v: 7 }` with an unpinned `i` marks every element unknown. The poison
/// used to reach only one of the two leaf representations: `poison_elems` cleared
/// `elem_parts` and left its `nested` mirror, so `carry_elem_leaf_onto_local`
/// collected the mirror on the next element *copy* (`let x = a[0]`) and the copy
/// read the value from before the write -- a **false proof** of `ret == 3`. The
/// poison also had to cross the call boundary, which is where a helper's symbolic
/// write lost it: the callee held no leaves, the copy-back inserted none, and the
/// caller's own leaves survived.
///
/// These are asserted `!is_verified()` rather than `Failed`, because `incomplete` is
/// the honest answer for a write the run cannot pin: the array is genuinely unknown,
/// so neither the old leaf nor the new one may be proved. What must never happen is
/// `verified`, which is what the false contracts below were before.
#[test]
fn an_unpinned_write_poisons_the_whole_array() {
    let names = [
        "an_element_copy_after_an_unpinned_write_is_not_the_old_leaf",
        "an_element_copy_after_an_unpinned_write_is_not_the_sibling",
        "an_element_copy_after_an_unpinned_write_is_not_the_new_leaf",
        "an_element_copy_after_an_unpinned_leaf_write_is_not_the_old_leaf",
        "a_helper_unpinned_write_is_not_the_callers_old_leaf",
        "a_helper_unpinned_write_is_not_the_callers_sibling",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in names {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "an unpinned write leaves no element known, so this must not be proved; got: {o}"
        );
    }
}

/// A whole-*element* write of an aggregate crosses a call boundary too.
///
/// The leaf-write family above covers `a[0].v = 7`. This is the other half: the
/// whole element is replaced, which lowers to `(*_1)[_3] = move _2` through a
/// `&mut` argument. The element's own *value* crossed the boundary already, but its
/// leaves did not, so the caller read the leaf its literal had before the call and a
/// false `ret == 3` was **proved**. The gate that re-roots the leaves read
/// `dest.proj` directly and so missed the leading `Deref` this shape carries; it
/// goes through `elem_index_of` now, which reads past it.
///
/// The element-copy case (`a[0] = b[0]`) needed one more piece: reading an element
/// hands over its leaf *scalar*, not its parts, so the leaves died at the temp the
/// copy goes through. `carry_elem_leaf_onto_local` moves them onto that temp. That
/// pair was `incomplete` in both directions before, not a false proof.
#[test]
fn a_whole_element_write_of_an_aggregate_crosses_a_call_boundary() {
    let verified = [
        "an_element_copy_from_another_element_is_read_back",
        "a_helper_whole_element_write_is_read_back",
        "a_helper_whole_element_write_leaves_its_sibling",
        "a_helper_element_copy_is_read_back",
    ];
    let refuted = [
        "an_element_copy_is_not_the_old_leaf_cannot_prove_this",
        "a_helper_whole_element_write_is_not_the_callers_leaf_cannot_prove_this",
        "a_helper_whole_element_write_is_not_the_sibling_cannot_prove_this",
        "a_helper_element_copy_is_not_the_old_leaf_cannot_prove_this",
    ];
    let mut names = verified.to_vec();
    names.extend_from_slice(&refuted);
    let Some(report) = verify_realistic(&names) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a whole-element write must reach the read; got: {o}");
    }
    for name in refuted {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale element leaf must not prove this; got: {o}"
        );
    }
}

/// The leaf store crosses both call boundaries: an argument and a return.
///
/// A helper that writes a leaf through `&mut [T; N]` had its write die with the
/// frame, so the caller read the leaf its literal had before the call and a false
/// `ret == 3` was **proved**. A helper that only *reads* a leaf through its argument
/// saw `Unknown`, and a helper that *returns* an array of aggregates lost every leaf
/// so the caller could not read one at all. Each pair pins one direction: the
/// `..._cannot_prove_this` twins are the false contracts a dropped carry would decide.
#[test]
fn an_element_leaf_store_crosses_a_call_boundary() {
    let verified = [
        "a_helper_leaf_write_through_a_mutable_array_is_read_back",
        "a_helper_leaf_read_through_an_array_argument_decides",
        "a_returned_array_of_aggregates_keeps_its_leaves",
    ];
    let refuted = [
        "a_helper_leaf_write_is_not_the_callers_leaf_cannot_prove_this",
        "a_helper_leaf_read_is_not_a_made_up_value_cannot_prove_this",
        "a_returned_array_of_aggregates_is_not_a_made_up_value_cannot_prove_this",
    ];
    let mut names = verified.to_vec();
    names.extend_from_slice(&refuted);
    let Some(report) = verify_realistic(&names) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a leaf must cross the call boundary; got: {o}");
    }
    for name in refuted {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a dropped or stale leaf carry must not prove this; got: {o}"
        );
    }
}

/// A whole-aggregate replacement through a sub-place target decides.
///
/// `set_whole(&mut o.i, InnerBox { v: 9 })` replaces the whole referent. This was once
/// believed *sound-incomplete* -- a leaf write "cannot spell a whole value" -- but the
/// re-based write-back re-roots the callee's `fields` entry for the moved value under the
/// target's chain, and in this store a whole value and a leaf are both a `fields` entry, so
/// the shape was never actually the blocker. The sibling check keeps the re-root from
/// landing on the whole local, and the local-built value makes the carry come from a temp.
#[test]
fn a_whole_aggregate_replacement_through_a_sub_place_decides() {
    let Some(report) = verify_realistic(&[
        "whole_replacement_through_sub_place",
        "whole_replacement_through_sub_place_cannot_prove_this",
        "whole_replacement_leaves_the_sibling",
        "whole_replacement_leaves_the_sibling_cannot_prove_this",
        "whole_replacement_from_a_local",
        "whole_replacement_from_a_local_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "whole_replacement_through_sub_place",
        "whole_replacement_leaves_the_sibling",
        "whole_replacement_from_a_local",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a whole replacement must reach the caller's leaf; got: {o}");
    }
    for name in [
        "whole_replacement_through_sub_place_cannot_prove_this",
        "whole_replacement_leaves_the_sibling_cannot_prove_this",
        "whole_replacement_from_a_local_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a stale or misdirected whole replacement must not prove this; got: {o}"
        );
    }
}

/// A slice's length is read through the *one* rvalue the compiler prints, on any
/// toolchain.
///
/// `PtrMetadata(copy _1)` is what 1.99 and later print for a `&[T]`'s length;
/// before 1.99 (the MSRV, 1.85) the same query prints as `Len((*_1))`. Two things
/// had to hold for the entry to decide on both: `Len` had to be modelled at all,
/// and its argument had to survive parsing. `trim_end_matches(')')` stripped *both*
/// trailing parens, leaving `(*_1` -- unparseable, so the length was `Unknown` and
/// the bounds check above `a[i]` was unmodelled, turning this decidable entry into
/// an incomplete one on 1.85 only. The entry decides identically on both now.
#[test]
fn a_slices_length_is_read_on_any_toolchain() {
    let Some(report) = verify_realistic(&["slice_symbolic_index"]) else { return };
    let o = outcome(&report, "slice_symbolic_index");
    assert!(o.is_verified(), "the slice entry must decide on any toolchain; got: {o}");
}

/// A postcondition can name a component of a tuple return.
///
/// `split` returns `(u8, u8)` and claims `ret.0 <= a`. The return place is an
/// aggregate, so there is no single word for `ret`; the frontend binds `ret.0`
/// and `ret.1` to the components `_0 = (a, b)` actually stored.
#[test]
fn a_postcondition_can_name_a_tuple_component() {
    let Some(report) = verify_realistic(&["split"]) else { return };
    let o = outcome(&report, "split");
    assert!(o.is_verified(), "`split` must verify, got: {o}");
}

/// A same-dump helper that indexes its parameter must reach the caller's element.
///
/// `head` returns `a[0]` and `caller_of_head` claims `ret == a[0]`. The call is
/// inlined into a fresh callee `Env`, and before that `Env` was handed a copy of
/// the *indexed* store the callee's `_1[_2]` reads, the element was unknown and
/// the caller was incomplete. The two functions are checked together because the
/// property is about what crosses the call boundary.
#[test]
fn a_helper_that_indexes_its_parameter_reaches_the_caller_element() {
    let names = ["head", "caller_of_head"];
    let Some(report) = verify_realistic(&names) else { return };
    for name in names {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// A helper that writes through a `&mut` array changes the *caller's* element.
///
/// `clear_head` writes `a[0] = 0` through the reference and returns it;
/// `caller_of_clear_head` claims `ret == 0`, which is only true if the helper's
/// write is visible to the caller. The reference is the shared store, so the
/// callee's post-state must be copied back.
#[test]
fn a_write_through_a_reference_reaches_the_caller() {
    let names = ["clear_head", "caller_of_clear_head"];
    let Some(report) = verify_realistic(&names) else { return };
    for name in names {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// The soundness tripwire for the call boundary: a by-value helper's write to its
/// *own copy* must not reach the caller.
///
/// `clear_copy` clears its by-value array and returns `0`, but the caller's `a` is
/// the array it passed and is untouched, so `caller_of_written_copy` returning
/// `a[0]` is not `0`. If the callee's copy were shared with the caller's store --
/// the tempting way to make the element reads agree -- this false contract would
/// verify. It must fail.
#[test]
fn a_by_value_helper_cannot_write_the_callers_array() {
    let Some(report) = verify_realistic(&["caller_of_written_copy"]) else { return };
    let o = outcome(&report, "caller_of_written_copy");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a by-value helper's write leaked to the caller; got: {o}"
    );
}

/// A signed comparison whose *left* operand is a constant must be signed.
///
/// `0 < c.lo` lowers to `Lt(const 0_i8, ...)`, and the constant carries the
/// signedness. Reading a constant operand as unsigned made this an unsigned test,
/// under which `i8::MIN` (`0x80`) is the largest value, so `ret == 1` was
/// *proved* for `c.lo == i8::MIN` -- a false proof, since `i8::MIN` is negative
/// and the branch is never taken. The pair pins both directions: the false claim
/// must fail, and the true one must verify.
#[test]
fn a_constant_left_signed_compare_is_signed_not_unsigned() {
    let names = ["signed_const_left_false", "signed_const_left_true"];
    let Some(report) = verify_realistic(&names) else { return };
    let bad = outcome(&report, "signed_const_left_false");
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "`signed_const_left_false` proves a false contract; got: {bad}"
    );
    let good = outcome(&report, "signed_const_left_true");
    assert!(good.is_verified(), "`signed_const_left_true` must verify, got: {good}");
}

/// A `(bool, u8)` return can be checked on its bool component.
///
/// `ret.0` is a `bool` in the type but compared against a one-bit word in the
/// postcondition, so the component has to be widened when it is read out of the
/// return place. Before that, `ret.0` had no binding and the contract was refused
/// as unreadable.
#[test]
fn a_postcondition_can_name_a_bool_tuple_component() {
    let Some(report) = verify_realistic(&["bool_component"]) else { return };
    let o = outcome(&report, "bool_component");
    assert!(o.is_verified(), "`bool_component` must verify, got: {o}");
}

/// A tuple local's component can be read back as a *field* projection.
///
/// `let t = (a, b); t.0` stores the components under an index projection and
/// reads them back as `_3.0`, a field projection. Before the two spellings met in
/// one store, `t.0` was `Unknown` and a contract about the return was unreadable.
#[test]
fn a_tuple_locals_component_can_be_read_back() {
    let Some(report) = verify_realistic(&["tuple_local_component"]) else { return };
    let o = outcome(&report, "tuple_local_component");
    assert!(o.is_verified(), "`tuple_local_component` must verify, got: {o}");
}

/// A component of a tuple-*returning call* reaches the caller.
///
/// `min_call` returns `min2(a, b).0`. The callee's components live in its own
/// return place, so they must cross the call boundary with the aggregate; before
/// that, only the aggregate crossed and the component was lost, leaving the
/// caller's contract unreadable rather than checked.
#[test]
fn a_tuple_returning_calls_component_reaches_the_caller() {
    let names = ["min2", "min_call"];
    let Some(report) = verify_realistic(&names) else { return };
    for name in names {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// The soundness tripwires for the tuple-component reads.
///
/// Each is a *false* contract that the tempting wrong model would prove: reading
/// the wrong component of a tuple local, or carrying the components across a call
/// boundary in the wrong order (or as one shared value). A `verified` verdict
/// here is a proof of something untrue, so both must fail.
#[test]
fn a_tuple_component_read_cannot_prove_the_wrong_component() {
    let names = ["tuple_component_tripwire", "min_call_tripwire"];
    let Some(report) = verify_realistic(&names) else { return };
    for name in names {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` proves the wrong tuple component; got: {o}"
        );
    }
}

/// A signed widening cast sign-extends; an unsigned one zero-fills.
///
/// Both directions are pinned because the two casts need *opposite* rules, and a
/// single-rule implementation is wrong for one of them. `truncate` zero-fills, so
/// using it for every cast modelled `-1i8 as i16` as `255` and *proved*
/// `requires: a == -1; ensures: ret == 255` -- a reachable false proof. A
/// sign-extend-everything rule would instead prove `255u8 as u16 == 65535`.
#[test]
fn a_widening_cast_respects_the_sources_signedness() {
    let names =
        ["widen_signed_true", "widen_signed_false", "widen_unsigned_true", "widen_unsigned_false"];
    let Some(report) = verify_realistic(&names) else { return };
    for name in ["widen_signed_true", "widen_unsigned_true"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in ["widen_signed_false", "widen_unsigned_false"] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` proves a false widening; got: {o}"
        );
    }
}

/// A signed array element stays signed through the subscript.
///
/// The element's signedness lives in the array's element *type* and has to reach
/// the value the subscript produces. The two entries pin both directions: the
/// true one verifies only if `xs[0] < 0` is a signed test, and the tripwire
/// (`xs[0] == i8::MIN`, where the most negative element *is* negative) is
/// *proved* under the unsigned reading, so it must FAIL.
#[test]
fn a_signed_element_comparison_keeps_the_elements_sign() {
    let names = ["signed_slice_element_is_signed", "signed_slice_element_tripwire"];
    let Some(report) = verify_realistic(&names) else { return };
    let o = outcome(&report, "signed_slice_element_is_signed");
    assert!(o.is_verified(), "`signed_slice_element_is_signed` must verify, got: {o}");
    let o = outcome(&report, "signed_slice_element_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`signed_slice_element_tripwire` proves `!(i8::MIN < 0)`; got: {o}"
    );
}

/// A postcondition naming a component a *modelled call* wrote is not refused.
///
/// `overflowing_add` returns `(T, bool)` and the modelled call writes `_0.0` and
/// `_0.1` directly -- it never assigns the tuple local as a whole. So the value
/// component lives in the *field* store while a literal's `_0 = (a, b)` lives in
/// the element store, and a `ret.N` reader that consulted only the latter found
/// the component unbound. The symptom was the whole contract refused as "the
/// return type is an aggregate, so `ret` has no single value" -- a message about
/// the wrong problem, since the reader already knew to look at components.
///
/// The two verifying entries read `ret.1` (the flag) and `ret.0` (the value), so
/// both stores are exercised, and the two tripwires must FAIL: a reader that
/// dropped a component would make those contracts vacuously true.
#[test]
fn a_postcondition_can_name_a_component_a_modelled_call_wrote() {
    let names = [
        "overflowing_add_flag_or_exact_sum",
        "overflowing_add_small_operands_never_flag",
        "overflowing_add_value_is_exact_when_no_overflow",
        "overflowing_add_flag_never_set_tripwire",
        "overflowing_add_one_bound_only_tripwire",
        "overflowing_add_wrapped_value_below_operand_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "overflowing_add_flag_or_exact_sum",
        "overflowing_add_small_operands_never_flag",
        "overflowing_add_value_is_exact_when_no_overflow",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "overflowing_add_flag_never_set_tripwire",
        "overflowing_add_one_bound_only_tripwire",
        "overflowing_add_wrapped_value_below_operand_tripwire",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` states a false contract a dropped component would prove; got: {o}"
        );
    }
}

/// A `(u8, &u8)` return with a postcondition on `ret.0` alone is not skipped.
///
/// Component 1 is a reference with no bit-vector width. Binding every declared
/// component up front made the up-front parse probe refuse, so the function was
/// `Skipped` for a component the contract never named. Only the components a
/// contract names are probed.
#[test]
fn a_reference_component_the_contract_does_not_name_does_not_skip_the_function() {
    let Some(report) = verify_realistic(&["first_component_only"]) else { return };
    let o = outcome(&report, "first_component_only");
    assert!(o.is_verified(), "`first_component_only` must verify, got: {o}");
}

/// `a[i]` on a fixed-length array is modelled as the exact ite chain over `0..N`,
/// and the precondition has to establish `i < N`.
///
/// An array's length is in its type, so unlike a slice there *is* a finite domain
/// to enumerate: `a[i]` is `ite(i == 0, a0, ite(i == 1, a1, ...))`, a definition
/// rather than an approximation. The chain can only be `a[i]` where `i < N`, so
/// `requires: i < 4` is what makes the subscript admissible.
#[test]
fn a_symbolic_array_index_is_modelled_as_an_ite_chain() {
    let Some(report) = verify_realistic(&["array_symbolic_index"]) else { return };
    let o = outcome(&report, "array_symbolic_index");
    assert!(o.is_verified(), "`array_symbolic_index` must verify, got: {o}");
}

/// The soundness gate: a symbolic subscript whose index the precondition does not
/// bound is refused, not checked.
///
/// The ite chain has to return *something* for `i >= N` (it falls through to the
/// last element), so a contract checked without `i < N` would be checked against a
/// value that is not `a[i]`. Refusing is the only honest answer; the tempting bug
/// is to conjoin `i < N` into the precondition, which would silently strengthen
/// what the source asked to be verified.
#[test]
fn an_unbounded_symbolic_array_index_is_refused() {
    let Some(report) = verify_realistic(&["array_unbounded_index_refused"]) else { return };
    let o = outcome(&report, "array_unbounded_index_refused");
    match o {
        FnOutcome::Skipped { reason } => assert!(
            reason.contains("not known to be in range"),
            "the refusal must say the index is unbounded, got: {reason}"
        ),
        other => panic!("`array_unbounded_index_refused` must be skipped, got: {other}"),
    }
}

/// A contract naming a *different* index than the body reads is refused.
///
/// Only `a[i]` has a chain; `a[j]` does not, and rewriting it to the `a[i]` chain
/// would prove `a[j] == a[i]` -- false for every `i != j`. The refusal is what
/// keeps a name that merely looks like the bound one from being silently aliased.
#[test]
fn a_contract_naming_a_different_symbolic_index_is_refused() {
    let Some(report) = verify_realistic(&["array_wrong_index_refused"]) else { return };
    let o = outcome(&report, "array_wrong_index_refused");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "`array_wrong_index_refused` must be skipped, got: {o}"
    );
}

/// A contract error quotes the *source* text, not the rewritten form.
///
/// The parser reads the contract after the field/subscript rewrite, so its errors
/// naturally quote mangled names (`a__chain`, `c__f0`) that appear nowhere in the
/// source. A name the user cannot search for is a diagnosability bug, so the eval
/// boundary re-points the error at the original text. This pins that, because it
/// is the kind of thing a later refactor silently drops.
#[test]
fn a_contract_error_quotes_the_source_text() {
    use verif::mir::spec;
    use verif::smt;
    let mut fields = spec::FieldEnv::default();
    let mut args = std::collections::BTreeMap::new();
    // Bind `a[i]` as a symbolic subscript, so the rewrite fires. `i` is an
    // argument, which is what makes it bindable as an index.
    let i = smt::var(64);
    args.insert("i".to_string(), i);
    fields.bind_array_len(0, "a", 8, false, 4);
    fields.bind_sym_index("a", 8, spec::IndexBound::Const(4), "i", i);
    let src = "ret == a[i] && ret == a[j]";
    let err = spec::eval_ensures(
        src,
        &args,
        Some(smt::var(8)),
        spec::RET_IS_UNKNOWN,
        &std::collections::BTreeSet::new(),
        false,
        &fields,
        &std::collections::BTreeMap::new(),
    )
    .expect_err("`a[j]` has no chain and must be refused");
    assert_eq!(err.text, src, "the error must quote the source contract, not the rewritten one");
    assert!(
        !err.text.contains("__"),
        "no mangled name may leak into the quoted text: {}",
        err.text
    );
}

/// A subscript by a name that is a *direct alias* of an argument is resolved.
///
/// `let k = i;` on a `Copy` value lowers to no local: the body's `a[k]` is
/// `a[i]`, and `k` survives only as a scoped `debug k => _2;`. The contract's `k`
/// therefore names the very index the body reads, so it must verify — and the
/// tripwire must FAIL, which is what shows the name resolved to the real index
/// rather than to a constant the postcondition happened to accept.
#[test]
fn a_symbolic_index_through_a_local_alias_is_resolved() {
    let Some(report) =
        verify_realistic(&["array_local_index_through_alias", "array_local_index_tripwire"])
    else {
        return;
    };
    let o = outcome(&report, "array_local_index_through_alias");
    assert!(o.is_verified(), "`array_local_index_through_alias` must verify, got: {o}");
    let t = outcome(&report, "array_local_index_tripwire");
    assert!(!t.is_verified(), "the alias tripwire must be refuted, got: {t}");
}

/// The alias rule is not a licence to follow a reassigned argument.
///
/// `let k = i; i = 2;` — rustc materialises a real local for the copy and prints
/// `debug k => _3;` pointing at *that* local, not at `_2`. So `k` is not an alias
/// of the argument and the contract's `k` is refused. If the frontend instead
/// aliased `k` to `i` unconditionally, the contract would be checked against a
/// reassigned index and could be proved or refuted about the wrong value.
#[test]
fn a_subscript_through_a_reassigned_argument_is_refused() {
    let Some(report) = verify_realistic(&["array_local_index_written_refused"]) else { return };
    let o = outcome(&report, "array_local_index_written_refused");
    match o {
        FnOutcome::Skipped { reason } => assert!(
            reason.contains("unknown name"),
            "a subscript through a reassigned argument must be refused as an unknown name, \
             got: {reason}"
        ),
        other => panic!("`array_local_index_written_refused` must be skipped, got: {other}"),
    }
}

/// A subscript through an alias is one element under *every* spelling of the
/// index, not just the first.
///
/// `a[i]` and `a[k]` with `let k = i` name the same element, so a contract using
/// both must be readable and verify — the second subscript has to rewrite to the
/// same chain as the first. The tripwire claims they differ and must be refuted.
/// Keeping only the first spelling left the second unrewritten and the parser
/// refused the whole contract, which skipped a function that should have
/// verified; this pins the fix.
#[test]
fn a_symbolic_index_resolves_under_every_spelling() {
    let Some(report) =
        verify_realistic(&["array_two_spellings_of_one_index", "array_two_spellings_tripwire"])
    else {
        return;
    };
    let o = outcome(&report, "array_two_spellings_of_one_index");
    assert!(o.is_verified(), "`array_two_spellings_of_one_index` must verify, got: {o}");
    let t = outcome(&report, "array_two_spellings_tripwire");
    assert!(!t.is_verified(), "the two-spellings tripwire must be refuted, got: {t}");
}

/// A subscript by a name that is *shadowed* is refused.
///
/// `let k = i; let k = 0;` prints two bindings for `k`, and only the second is
/// what `a[k]` reads. Resolving `k` from the first would check the contract
/// against `i` while the body used the constant — a contract that is false for
/// `i == 1` could prove. The name is bound more than once, so it is refused.
#[test]
fn a_shadowed_alias_is_refused() {
    let Some(report) = verify_realistic(&["array_shadowed_alias_refused"]) else { return };
    let o = outcome(&report, "array_shadowed_alias_refused");
    match o {
        FnOutcome::Skipped { reason } => assert!(
            reason.contains("unknown name"),
            "a shadowed alias must be refused as an unknown name, got: {reason}"
        ),
        other => panic!("`array_shadowed_alias_refused` must be skipped, got: {other}"),
    }
}

/// A `&mut bool` argument's final value is a predicate, not a word.
///
/// The postcondition's bare `c` means the value the body left at the target. A
/// `bool` target is a `Val::Bool`, so the word-only collection dropped it and the
/// contract was refused as an unknown name. The predicate is widened to a one-bit
/// word, exactly as a `bool` `ret` is. The false direction pins that the binding is
/// the *final* value, not the entry value.
#[test]
fn a_mutable_bool_reference_postcondition_reads_its_final_value() {
    let names = ["set_bool_ref", "a_bool_ref_write_cannot_prove_this", "keep_bool_ref"];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in ["set_bool_ref", "keep_bool_ref"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    // A real refutation, so the false direction is a counterexample and not a skip.
    assert_refuted(&report, "a_bool_ref_write_cannot_prove_this");
}

/// A *slice* subscripted symbolically is modelled, not refused — when the
/// precondition bounds both the index and the length.
///
/// The whole feature turns on the domain being finite. An array's length is in its
/// type, so `0..N` can be enumerated; a slice's is a symbolic input, so the chain
/// enumerates `0..MAX_INDEX_CHAIN` and is exact only where the length is within
/// that. The precondition has to establish both facts, and this pins that the
/// modelled case really verifies rather than being refused.
#[test]
fn a_symbolic_slice_index_is_modelled_when_both_bounds_hold() {
    let Some(report) = verify_realistic(&["slice_symbolic_index"]) else { return };
    let o = outcome(&report, "slice_symbolic_index");
    assert!(o.is_verified(), "`slice_symbolic_index` must verify, got: {o}");
}

/// The tripwire: a false claim about `xs[i]` must be *refuted*, not refused.
///
/// The body returns `xs[i]`, and the contract claims that is also `xs[0]` — false
/// for every `i != 0`. A pass would mean the chain ignored the index. The
/// assertion is on `Failed` rather than on `!is_verified()` on purpose: a
/// `Skipped` or `Incomplete` outcome is also "not verified", and accepting one
/// would let the tripwire pass without the chain ever having been contradicted.
#[test]
fn a_slice_chain_depends_on_the_index() {
    let Some(report) = verify_realistic(&["slice_symbolic_index_tripwire"]) else { return };
    let o = outcome(&report, "slice_symbolic_index_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`slice_symbolic_index_tripwire` must be refuted (not skipped), got: {o}"
    );
}

/// Each of a slice's two bounds is required on its own, and the refusal names the
/// one that is missing.
///
/// The length bound is the half an index-only rule would miss, and the index bound
/// is the half a length-only rule would miss. Each entry below supplies one fact
/// and withholds the other, so a rule that checked only one of them would model a
/// subscript it should refuse.
#[test]
fn a_slice_subscript_missing_either_bound_is_refused() {
    let cases = [
        ("slice_unbounded_length_refused", "`xs.len() <= 64` does not hold"),
        ("slice_unbounded_index_refused", "`i < xs.len()` does not hold"),
    ];
    for (name, want) in cases {
        let Some(report) = verify_realistic(&[name]) else { return };
        let o = outcome(&report, name);
        match o {
            FnOutcome::Skipped { reason } => assert!(
                reason.contains(want),
                "`{name}`'s refusal must name the missing bound `{want}`, got: {reason}"
            ),
            other => panic!("`{name}` must be skipped, got: {other}"),
        }
    }
}

/// An element write must reach the store a *symbolic* read consults.
///
/// `a[0] = 0; a[i]` returns `0` when `i == 0`, so `ret == a[i]` is false. The
/// chain is built from the seeded elements, so if the write landed anywhere else
/// the chain would select the pre-write `a[0]` and this false contract would
/// verify. The test requires it to be *refuted*, not merely undecided: a
/// counterexample is the evidence that the chain is evaluated against the written
/// value, and `Verified` here would be a false proof.
#[test]
fn an_element_write_reaches_the_symbolic_chain() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: i < 4 && i == 0,
    ensures: ret == a[i],
}
pub fn written_then_symbolic(mut a: [u8; 4], i: usize) -> u8 {
    a[0] = 0;
    a[i]
}
"#;
    let Some(o) = verify_src("written_then_symbolic", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a write must not leave a stale element readable by the chain; got: {o}"
    );
}

/// The same property through a `&mut [u8; 4]` reborrow.
#[test]
fn an_element_write_through_a_mutable_reference_reaches_the_chain() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: i < 4 && i == 0,
    ensures: ret == a[i],
}
pub fn ref_written_then_symbolic(a: &mut [u8; 4], i: usize) -> u8 {
    a[0] = 0;
    a[i]
}
"#;
    let Some(o) = verify_src("ref_written_then_symbolic", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a reborrowed element write must reach the chain too; got: {o}"
    );
}

/// A whole-struct reassignment must invalidate the fields bound from it.
///
/// `c = d; c.lo` returns `d.lo`, so `ret == c.lo` is false unless `c.lo == d.lo`.
/// The field bindings are keyed by local and a plain `locals` write does not
/// touch them, so if the assignment left them the contract's `c.lo` would still
/// name the argument's field and this false contract would verify. It must be
/// refused or refuted -- anything but `Verified`.
#[test]
fn a_whole_struct_assignment_invalidates_its_fields() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct B { pub lo: u8 }

spec! {
    requires: true,
    ensures: ret == c.lo,
}
pub fn reassigned_then_field(mut c: B, d: B) -> u8 {
    c = d;
    c.lo
}
"#;
    let Some(o) = verify_src("reassigned_then_field", src) else { return };
    assert!(
        !o.is_verified(),
        "a reassigned struct's field binding is stale and must not prove a contract; got: {o}"
    );
}

/// A generated binding name must not be able to shadow a real argument.
///
/// The contract's `a[i]` is rewritten to a binding named `a__chain`, and this
/// function has an argument of exactly that name. If the generated binding were
/// inserted unconditionally it would shadow the argument, so `ret == a__chain`
/// would be checked against the array's chain instead of the argument. With
/// `i == 0` and `a__chain == 0` but `a[0] != 0` the contract is false, so
/// `Verified` would be a false proof. Refusing the binding is the fix; this pins
/// it.
#[test]
fn a_generated_binding_cannot_shadow_an_argument() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: i < 4,
    ensures: ret == a__chain,
}
pub fn shadow_probe(a: [u8; 4], i: usize, a__chain: u8) -> u8 {
    a[i]
}
"#;
    let Some(o) = verify_src("shadow_probe", src) else { return };
    assert!(
        !o.is_verified(),
        "`a__chain` is a real argument and must not be replaced by the generated binding; got: {o}"
    );
}

/// A `__len` collision is refused the same way, and the array's length binding is
/// what is dropped rather than the argument.
#[test]
fn a_generated_length_binding_cannot_shadow_an_argument() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: a.len() == 4,
    ensures: ret == a__len,
}
pub fn shadow_len_probe(a: [u8; 4], a__len: usize) -> usize {
    a.len()
}
"#;
    let Some(o) = verify_src("shadow_len_probe", src) else { return };
    assert!(
        !o.is_verified(),
        "`a__len` is a real argument and must not be replaced by the generated length; got: {o}"
    );
}

#[test]
fn a_false_symbolic_index_postcondition_is_caught() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: i < 4,
    ensures: ret <= 9,
}
pub fn chain_must_be_read(a: [u8; 4], i: usize) -> u8 {
    a[i]
}
"#;
    let Some(rustc) = rustc() else { return };
    let dir = std::env::temp_dir().join(format!("verif-chain-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join("chain.rs");
    std::fs::write(&file, src).expect("write probe");
    let report =
        verify::verify_file_with_opts(&rustc, &file, &[], &probe_opts()).expect("frontend");
    let o = outcome(&report, "chain_must_be_read");
    match o {
        FnOutcome::Failed { detail, .. } => assert!(
            !detail.is_empty(),
            "a failed symbolic-index obligation must carry a counterexample"
        ),
        other => panic!("`chain_must_be_read` must FAIL (ret <= 9 is false), got: {other}"),
    }
    let _ = std::fs::remove_dir_all(&dir);
}
