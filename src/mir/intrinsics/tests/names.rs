//! Which names classify, and which neighbours must not.

use crate::mir::intrinsics::classify::classify;
use crate::mir::intrinsics::eval::{eval, int_width, is_modelled};
use crate::mir::intrinsics::kinds::{
    AsciiCaseKind, AsciiKind, BitKind, BoolKind, ByteOrderKind, Conversion, Family, Intrinsic,
    LogKind, MinMaxKind, OptionMethod, PartialCmpKind, RangeMethod, RotateKind, ShiftKind, UnOp,
    VecMethod, conversion_types,
};
use crate::mir::parse::{BinOp, Ty};
use crate::smt;

/// The `pow` names classify into the four families, and their neighbours do
/// not.
///
/// `pow` is matched before the operator table, so the thing to pin is that
/// the family prefix is read and that a name *containing* `pow` -- or the
/// panic-on-overflow `pow` itself -- does not silently become a modelled call.
#[test]
fn the_pow_names_classify_and_their_neighbours_do_not() {
    assert_eq!(classify("wrapping_pow"), Some(Intrinsic::Pow(Family::Wrapping)));
    assert_eq!(classify("saturating_pow"), Some(Intrinsic::Pow(Family::Saturating)));
    assert_eq!(classify("checked_pow"), Some(Intrinsic::Pow(Family::Checked)));
    assert_eq!(classify("overflowing_pow"), Some(Intrinsic::Pow(Family::Overflowing)));
    // The qualified path rustc prints resolves to the same item.
    assert_eq!(
        classify("core::num::<impl u8>::wrapping_pow"),
        Some(Intrinsic::Pow(Family::Wrapping))
    );
    // The plain `pow` panics on overflow and has no family prefix, so it is its
    // own shape (`Intrinsic::PowPanic`) rather than a family member -- the
    // prefix split below must not see it, and `pow` under a prefix that is not
    // one of the four is refused.
    assert_eq!(classify("pow"), Some(Intrinsic::PowPanic));
    assert_eq!(classify("core::num::<impl u8>::pow"), Some(Intrinsic::PowPanic));
    assert_eq!(classify("unchecked_pow"), None);
    assert_eq!(classify("powf"), None);
    // `next_power_of_two` is modelled now, but the prefix split must not read
    // it as a `pow`: it is its own shape, not `Intrinsic::Pow`.
    assert_eq!(classify("next_power_of_two"), Some(Intrinsic::NextPowerOfTwo));
    assert_eq!(classify("checked_next_power_of_two"), Some(Intrinsic::CheckedNextPowerOfTwo));
}

/// The `Option`/`Result` method names classify, and a *user* type spelled
/// `Option`/`Result` does not.
///
/// `names_option_impl`/`names_result_impl` key on the `option::Option` /
/// `result::Result` path rustc prints for the standard library's types, so the
/// interesting cases are the ones that must be refused: a local `Option` in a
/// module (`m::Option`) and a bare `Option::unwrap` that names neither. A
/// same-dump body is answered by the executor before the model, so these
/// predicates only have to keep the model from claiming a different type's
/// method. The success/failure variants are checked too, because `Result` puts
/// the payload on the *other* discriminant from `Option`.
#[test]
fn the_option_and_result_method_names_classify_and_a_local_type_does_not() {
    assert_eq!(
        classify("core::option::Option::<u32>::unwrap_or"),
        Some(Intrinsic::OptionMethod(OptionMethod::UnwrapOr))
    );
    assert_eq!(
        classify("std::option::Option::<u8>::unwrap"),
        Some(Intrinsic::OptionMethod(OptionMethod::Unwrap))
    );
    assert_eq!(
        classify("Option::<u32>::expect"),
        Some(Intrinsic::OptionMethod(OptionMethod::Expect))
    );
    assert_eq!(
        classify("core::option::Option::<u8>::is_some"),
        Some(Intrinsic::OptionMethod(OptionMethod::IsSuccess))
    );
    assert_eq!(
        classify("core::option::Option::<u8>::is_none"),
        Some(Intrinsic::OptionMethod(OptionMethod::IsFailure))
    );
    // The `Result` family: `is_ok` is the success variant (`Ok`), `is_err` the
    // failure one.
    assert_eq!(
        classify("core::result::Result::<u8, u16>::is_ok"),
        Some(Intrinsic::OptionMethod(OptionMethod::IsSuccess))
    );
    assert_eq!(
        classify("std::result::Result::<u8, u16>::is_err"),
        Some(Intrinsic::OptionMethod(OptionMethod::IsFailure))
    );
    assert_eq!(
        classify("Result::<u8, u16>::unwrap"),
        Some(Intrinsic::OptionMethod(OptionMethod::Unwrap))
    );
    assert_eq!(
        classify("core::result::Result::<u8, u16>::unwrap_or"),
        Some(Intrinsic::OptionMethod(OptionMethod::UnwrapOr))
    );
    // The `Option`↔`Result` conversions: `ok_or` on `Option`, `ok`/`err` on
    // `Result`. `ok_or` is printed with a *method* turbofish
    // (`Option::<u8>::ok_or::<i32>`), so the classifier's last-segment read has
    // to skip a `<…>` segment to find `ok_or`.
    assert_eq!(
        classify("core::option::Option::<u8>::ok_or::<i32>"),
        Some(Intrinsic::OptionMethod(OptionMethod::OkOr))
    );
    assert_eq!(
        classify("Option::<u32>::ok_or::<u32>"),
        Some(Intrinsic::OptionMethod(OptionMethod::OkOr))
    );
    assert_eq!(
        classify("core::result::Result::<u8, u16>::ok"),
        Some(Intrinsic::OptionMethod(OptionMethod::Ok))
    );
    assert_eq!(
        classify("core::result::Result::<u8, u16>::err"),
        Some(Intrinsic::OptionMethod(OptionMethod::Err))
    );
    // A local type spelled `Option`/`Result` in a module is not the standard
    // library's.
    assert_eq!(classify("m::Option::<u8>::unwrap"), None);
    assert_eq!(classify("m::Result::<u8, u16>::is_ok"), None);
    assert_eq!(classify("m::Option::<u8>::ok_or::<u8>"), None);
    // A different method the model does not know stays unmodelled.
    assert_eq!(classify("core::option::Option::<u8>::map"), None);
    assert_eq!(classify("core::result::Result::<u8, u16>::map"), None);
}

/// A *method* turbofish puts a `<…>` segment where the method name would be,
/// so the classifier's last-segment read must skip it -- or `ok_or` is never
/// classified and the call is reported unmodelled. A plain path segment that
/// merely contains a `<` (a generic type) is skipped too, and a method name
/// never begins with `<`.
#[test]
fn a_method_turbofish_does_not_hide_the_method_name() {
    assert_eq!(
        classify("Option::<u8>::ok_or::<i32>"),
        Some(Intrinsic::OptionMethod(OptionMethod::OkOr))
    );
    // The ordinary spelling (no method turbofish) still classifies.
    assert_eq!(
        classify("core::option::Option::<u8>::is_some"),
        Some(Intrinsic::OptionMethod(OptionMethod::IsSuccess))
    );
    // A generic *argument* segment is skipped for an inherent method too.
    assert_eq!(
        classify("core::num::<impl u8>::wrapping_add"),
        Some(Intrinsic::Wrapping(BinOp::Add))
    );
}

/// The `for`-loop range names classify, in the spelling every toolchain prints.
///
/// This is an MSRV defect, not a hypothetical: rustc **1.85** prints the
/// `as`-projection form with the type *unqualified*
/// (`<RangeInclusive<u32> as IntoIterator>::into_iter`) where current stable
/// qualifies it (`<std::ops::RangeInclusive<u32> as IntoIterator>::into_iter`).
/// `names_range` required an `ops::` segment, so every `for` loop was
/// `incomplete: call to unmodelled function` on the compiler the manifest
/// promises to support -- and green on 1.99, which is why only gate 14 (the
/// MSRV run) caught it. Both spellings must classify, and a user type named
/// `RangeInclusive` in a module (`m::RangeInclusive`) must not.
#[test]
fn the_for_loop_range_names_classify_in_both_toolchain_spellings() {
    // The qualified form current stable prints.
    assert_eq!(
        classify("std::ops::RangeInclusive::<u32>::new"),
        Some(Intrinsic::Range(RangeMethod::New))
    );
    assert_eq!(
        classify("<std::ops::RangeInclusive<u32> as IntoIterator>::into_iter"),
        Some(Intrinsic::Range(RangeMethod::IntoIter))
    );
    assert_eq!(
        classify("<std::ops::RangeInclusive<u32> as Iterator>::next"),
        Some(Intrinsic::Range(RangeMethod::Next))
    );
    // The unqualified form rustc 1.85 (the MSRV) prints.
    assert_eq!(
        classify("<RangeInclusive<u32> as IntoIterator>::into_iter"),
        Some(Intrinsic::Range(RangeMethod::IntoIter))
    );
    assert_eq!(
        classify("<RangeInclusive<i8> as IntoIterator>::into_iter"),
        Some(Intrinsic::Range(RangeMethod::IntoIter))
    );
    assert_eq!(
        classify("<RangeInclusive<u32> as Iterator>::next"),
        Some(Intrinsic::Range(RangeMethod::Next))
    );
    assert_eq!(classify("RangeInclusive::<u32>::new"), Some(Intrinsic::Range(RangeMethod::New)));
    // The exclusive range's two spellings.
    assert_eq!(classify("std::ops::Range::<u32>::new"), Some(Intrinsic::Range(RangeMethod::New)));
    assert_eq!(
        classify("<Range<u32> as IntoIterator>::into_iter"),
        Some(Intrinsic::Range(RangeMethod::IntoIter))
    );
    assert_eq!(
        classify("<Range<u32> as Iterator>::next"),
        Some(Intrinsic::Range(RangeMethod::Next))
    );
    // A user type spelled `RangeInclusive`/`Range` in a module is not the
    // standard library's: `m::RangeInclusive` has no `ops::` segment and does
    // not start with `<Range…`, so it is refused. (A same-dump body is answered
    // by the executor before the model in any case.)
    assert_eq!(classify("m::RangeInclusive::<u32>::new"), None);
    assert_eq!(classify("m::Range::<u32>::new"), None);
    // The neighbouring range types are not `Iterator`s and never drive a `for`
    // loop, so they are refused.
    assert_eq!(classify("std::ops::RangeFrom::<u32>::new"), None);
    assert_eq!(classify("std::ops::RangeTo::<u32>::new"), None);
    // The `Iterator` methods are matched on the *trait* as well as the type, so a
    // user type named `Range` with a custom `into_iter` is refused -- answering it
    // with the model's identity semantics would be a false proof of a call the
    // compiler resolved to the user's own method. This is the hole an unqualified
    // `Range` (which rustc 1.85 prints for the standard library) would otherwise
    // open, because a user can name a type `Range` too.
    assert_eq!(classify("<Range<u8> as a::Custom>::into_iter"), None);
    assert_eq!(classify("<Range<u8> as a::Custom>::next"), None);
    assert_eq!(classify("<RangeInclusive<u8> as m::IntoIterator>::into_iter"), None);
    assert_eq!(classify("<Range<u8> as m::Iterator>::next"), None);
    // An `as`-projection whose type is the standard library's but whose trait is a
    // user's is still refused (the trait, not the type, is what a user can spoof).
    assert_eq!(classify("<Range<u8> as core::ops::RangeBounds<u8>>::into_iter"), None);
}

/// A name the model does not cover must be refused, not approximated. This is
/// what keeps an unmodelled call from becoming a *silently weaker* proof.
///
/// Refusal happens at two layers, and the distinction matters. A name whose
/// *family and operator* are unknown does not classify at all. A name that
/// classifies but whose shape cannot be modelled -- `saturating_div` panics on
/// a zero divisor, so treating it as total would hide a panic -- is refused by
/// `is_modelled`/`eval`. Both must refuse; neither may approximate.
#[test]
fn unmodelled_names_are_refused() {
    // Unknown operator: `shl` is not in the operator table, so the whole
    // suffix fails to match. `wrapping_shl` *is* modelled now -- it is its own
    // shape, not a family operator -- so the remaining shift spellings are the
    // examples: `checked_shl` and `overflowing_shl` carry the same suffix and
    // still fail to match an operator.
    assert!(classify("checked_shl").is_none());
    assert!(classify("overflowing_shl").is_none());
    assert!(classify("saturating_shl").is_none());
    assert!(classify("unchecked_add").is_none());
    // The suffix is matched whole, so a near miss is not read as a modelled
    // shape. `add_signed` *is* modelled now, but only the exact spelling: a
    // trailing word does not classify.
    assert!(classify("wrapping_add_signed_thing").is_none());
    assert!(classify("add_signed").is_none());

    // A *known* operator that only some families can model. `saturating_div`
    // classifies as a name, and is then refused by the model: only the
    // `checked_` family may model division, because the others panic on zero.
    let sat_div = classify("core::num::<impl u8>::saturating_div")
        .expect("the name is recognised, so it classifies");
    assert_eq!(sat_div, Intrinsic::Saturating(BinOp::Div));
    assert!(
        eval(sat_div, smt::var(8), smt::var(8), 8, false, 8).is_none(),
        "saturating_div must not be modelled: it panics on a zero divisor"
    );
    assert!(!is_modelled(sat_div, 8, false));

    // And the names that *are* covered classify, under both spellings.
    assert!(classify("core::num::<impl u8>::checked_add").is_some());
    assert!(classify("saturating_sub").is_some());
}

/// The unary shapes classify, and the names that only *look* like them do not.
///
/// The family split must produce a `Unary` for `neg`/`abs` and a `BinOp` for
/// everything else, so the near misses are the ones that would be read as the
/// wrong shape: `neg_signed` is not an operator, `abs` without a prefix is not
/// a method, and `pow` has no model yet.
#[test]
fn the_unary_names_classify_and_their_neighbours_do_not() {
    assert_eq!(
        classify("core::num::<impl i8>::wrapping_neg"),
        Some(Intrinsic::Unary(Family::Wrapping, UnOp::Neg))
    );
    assert_eq!(classify("wrapping_abs"), Some(Intrinsic::Unary(Family::Wrapping, UnOp::Abs)));
    assert_eq!(
        classify("core::num::<impl u8>::overflowing_neg"),
        Some(Intrinsic::Unary(Family::Overflowing, UnOp::Neg))
    );
    assert_eq!(classify("saturating_abs"), Some(Intrinsic::Unary(Family::Saturating, UnOp::Abs)));
    // `neg`/`abs` are *not* read as a `BinOp` operator.
    assert_eq!(classify("checked_neg"), Some(Intrinsic::Unary(Family::Checked, UnOp::Neg)));
    assert_ne!(classify("checked_neg"), Some(Intrinsic::Checked(BinOp::Add)));
    // The plain `abs` is now its own shape (it panics at `MIN`), so it is
    // matched before the prefix split; the families' `wrapping_abs` etc. are
    // still read by the split. The plain `neg` stays unmodelled: `neg` is
    // only a family member, never an inherent method.
    assert_eq!(classify("abs"), Some(Intrinsic::Abs));
    assert!(classify("neg").is_none());
    assert!(classify("wrapping_neg_signed").is_none());
    assert!(classify("checked_abs_signed").is_none());
    // `pow` classifies now (as `Intrinsic::Pow`, its own shape), so the
    // unmodelled examples here are the names that stay unmodelled.
    assert!(classify("powf").is_none());
    assert!(classify("count_ones_signed").is_none());
    // `count_zeros` is modelled now; the near miss that stays unmodelled is
    // the signed spelling, which is not a real method name.
    assert_eq!(classify("count_zeros"), Some(Intrinsic::Bits(BitKind::CountZeros)));
    assert!(classify("count_zeros_signed").is_none());
}

/// The bit-count names classify as counts and not as anything else.
#[test]
fn the_bit_count_names_classify() {
    assert_eq!(classify("core::num::<impl u8>::count_ones"), Some(Intrinsic::Bits(BitKind::Ones)));
    assert_eq!(classify("count_ones"), Some(Intrinsic::Bits(BitKind::Ones)));
    assert_eq!(classify("leading_zeros"), Some(Intrinsic::Bits(BitKind::LeadingZeros)));
    assert_eq!(classify("trailing_zeros"), Some(Intrinsic::Bits(BitKind::TrailingZeros)));
    assert_eq!(classify("count_zeros"), Some(Intrinsic::Bits(BitKind::CountZeros)));
    assert_eq!(classify("leading_ones"), Some(Intrinsic::Bits(BitKind::LeadingOnes)));
    assert_eq!(classify("trailing_ones"), Some(Intrinsic::Bits(BitKind::TrailingOnes)));
    // The six are distinct: a `count_zeros` read as `count_ones` would be the
    // *complement* of the right answer, which is a wrong value rather than a
    // refusal.
    assert_ne!(classify("count_zeros"), Some(Intrinsic::Bits(BitKind::Ones)));
    assert_ne!(classify("leading_ones"), Some(Intrinsic::Bits(BitKind::LeadingZeros)));
    assert_ne!(classify("trailing_ones"), Some(Intrinsic::Bits(BitKind::TrailingZeros)));
    // A near miss that is still refused: the `_signed` spellings are not
    // `core` methods.
    assert!(classify("leading_ones_signed").is_none());
}

/// `is_power_of_two` classifies as a `bool` predicate, and only that name does.
#[test]
fn the_bool_predicate_names_classify() {
    assert_eq!(
        classify("core::num::<impl u32>::is_power_of_two"),
        Some(Intrinsic::Bool(BoolKind::PowerOfTwo))
    );
    assert_eq!(classify("is_power_of_two"), Some(Intrinsic::Bool(BoolKind::PowerOfTwo)));
    // Distinct from the numeric shapes: a `bool` read as a value would write
    // a one-bit word into a `bool` local, which no `if` could read.
    assert_ne!(classify("is_power_of_two"), Some(Intrinsic::Bits(BitKind::Ones)));
    // The ASCII classes are `Bool` too, and each maps to its own variant --
    // a name matched by prefix would confuse `is_ascii` with `is_ascii_digit`.
    assert_eq!(
        classify("core::num::<impl u8>::is_ascii_digit"),
        Some(Intrinsic::Bool(BoolKind::Ascii(AsciiKind::Digit)))
    );
    assert_eq!(
        classify("core::num::<impl u8>::is_ascii_alphanumeric"),
        Some(Intrinsic::Bool(BoolKind::Ascii(AsciiKind::Alphanumeric)))
    );
    assert_eq!(
        classify("core::num::<impl u8>::is_ascii"),
        Some(Intrinsic::Bool(BoolKind::Ascii(AsciiKind::Ascii)))
    );
    assert_ne!(classify("is_ascii"), Some(Intrinsic::Bool(BoolKind::Ascii(AsciiKind::Digit))));
    // Near misses that stay refused. `is_power_of_two` on the signed types is
    // not a `core` method; the other `is_*` predicates are not modelled. The
    // sign predicates *are* modelled now (see `the_sign_predicates_agree_with_rust`),
    // so they are checked as present rather than as near misses.
    assert!(classify("is_power_of_two_signed").is_none());
    assert_eq!(classify("is_negative"), Some(Intrinsic::Bool(BoolKind::Negative)));
    assert_eq!(classify("is_positive"), Some(Intrinsic::Bool(BoolKind::Positive)));
    // The slice shapes are matched on the *path*, so a `Vec`'s `len` is not
    // read as a slice length -- it is its own length model instead.
    assert_eq!(classify("core::slice::<impl [u8]>::len"), Some(Intrinsic::SliceLen));
    assert_eq!(classify("core::slice::<impl [u8]>::is_empty"), Some(Intrinsic::SliceIsEmpty));
    assert_eq!(classify("core::slice::<impl [u8]>::first"), Some(Intrinsic::SliceFirst));
    assert_eq!(classify("core::slice::<impl [u8]>::last"), Some(Intrinsic::SliceLast));
    // A `Vec`'s methods are their own model, not a slice's length: the two
    // lengths are different variables. `new`/`push`/`len` are the modelled
    // surface; `str::len` is neither and stays refused.
    assert_eq!(classify("alloc::vec::Vec<u8>::len"), Some(Intrinsic::VecMethod(VecMethod::Len)));
    assert_eq!(classify("Vec::<u8>::len"), Some(Intrinsic::VecMethod(VecMethod::Len)));
    assert_eq!(classify("Vec::<u8>::new"), Some(Intrinsic::VecMethod(VecMethod::New)));
    assert_eq!(classify("Vec::<u8>::push"), Some(Intrinsic::VecMethod(VecMethod::Push)));
    // The trait calls `v[i]`, `v.first()` and `v.as_slice()` lower to. The head
    // is a *bare* `Vec`, so the trait path is what distinguishes the standard
    // container from a user type spelled `Vec`.
    assert_eq!(
        classify("<Vec<u8> as Index<usize>>::index"),
        Some(Intrinsic::VecMethod(VecMethod::Index))
    );
    assert_eq!(
        classify("<Vec<u8> as std::ops::Index<usize>>::index"),
        Some(Intrinsic::VecMethod(VecMethod::Index))
    );
    assert_eq!(classify("<Vec<u8> as Deref>::deref"), Some(Intrinsic::VecMethod(VecMethod::Deref)));
    assert_eq!(
        classify("<Vec<u8> as core::ops::Deref>::deref"),
        Some(Intrinsic::VecMethod(VecMethod::Deref))
    );
    assert_eq!(classify("Vec::<u8>::as_slice"), Some(Intrinsic::VecMethod(VecMethod::AsSlice)));
    // A user type spelled `Vec` in a local module is not the standard one.
    assert!(classify("m::Vec::<u8>::len").is_none());
    assert!(classify("<m::Vec<u8> as Index<usize>>::index").is_none());
    // `Vec` is not `Index` of any other trait, and `index` of a slice is not the
    // `Vec` model.
    assert!(classify("<Vec<u8> as MyIndex<usize>>::index").is_none());
    assert!(classify("<[u8] as Index<usize>>::index").is_none());
    // `String`/`str` also spell `len` and have neither `vec::Vec` nor a bare
    // `Vec::` head, so they are not answered by the `Vec` model.
    assert!(classify("str::len").is_none());
    // `abs_diff` and the rotations are matched by their exact tail, so a
    // longer name that merely starts the same way is refused rather than read
    // as the shorter one.
    assert_eq!(classify("core::num::<impl u8>::abs_diff"), Some(Intrinsic::AbsDiff));
    assert_eq!(
        classify("core::num::<impl u8>::rotate_left"),
        Some(Intrinsic::Rotate(RotateKind::Left))
    );
    assert_eq!(
        classify("core::num::<impl i32>::rotate_right"),
        Some(Intrinsic::Rotate(RotateKind::Right))
    );
    assert!(classify("rotate_left_signed").is_none());
    assert!(classify("abs_diff_thing").is_none());
    // The wrapping shifts are matched by their exact tail too, so the plain
    // `<<`/`>>` families (which the engine must *not* guess at) stay refused.
    assert_eq!(
        classify("core::num::<impl u8>::wrapping_shl"),
        Some(Intrinsic::WrappingShift(ShiftKind::Left))
    );
    assert_eq!(
        classify("core::num::<impl i32>::wrapping_shr"),
        Some(Intrinsic::WrappingShift(ShiftKind::Right))
    );
    assert!(classify("core::num::<impl u8>::wrapping_shl_thing").is_none());
    assert!(classify("core::num::<impl u8>::checked_shl").is_none());
    assert!(classify("core::num::<impl u8>::overflowing_shr").is_none());
    assert!(classify("core::num::<impl u8>::saturating_shl").is_none());
}
/// Slice iteration classifies on the *path*, so a user iterator is refused.
///
/// `for x in xs` desugars to `into_iter` + `next`; the two heads that must be
/// read are the slice/array and the cursor types (`slice::Iter`,
/// `array::IntoIter`). A user `struct Slice`/`Iter` with the same method tails
/// must not be answered by the model, so each is checked as a near miss.
#[test]
fn slice_iteration_classifies_and_a_user_iterator_does_not() {
    assert_eq!(classify("<&[u8] as IntoIterator>::into_iter"), Some(Intrinsic::SliceIntoIter));
    assert_eq!(classify("<&[u8; 4] as IntoIterator>::into_iter"), Some(Intrinsic::SliceIntoIter));
    assert_eq!(classify("<[u8; 4] as IntoIterator>::into_iter"), Some(Intrinsic::SliceIntoIter));
    assert_eq!(classify("core::slice::<impl [u8]>::iter"), Some(Intrinsic::SliceIntoIter));
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::next"),
        Some(Intrinsic::SliceNext)
    );
    assert_eq!(
        classify("<std::array::IntoIter<u8, 2> as Iterator>::next"),
        Some(Intrinsic::SliceNext)
    );
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as IntoIterator>::into_iter"),
        Some(Intrinsic::SliceIntoIter)
    );
    // A user type spelled `Iter`/`Slice` (a module-qualified head) is refused.
    assert!(classify("<m::Slice<u8> as IntoIterator>::into_iter").is_none());
    assert!(classify("<m::Iter<u8> as Iterator>::next").is_none());
    // The range desugaring's `next` is still the range model, not this one.
    assert_eq!(
        classify("<std::ops::RangeInclusive<u32> as Iterator>::next"),
        Some(Intrinsic::Range(RangeMethod::Next))
    );
    // The cursor-preserving `copied` adapter and the value consumers `count`/
    // `sum`, on a slice iterator and on an adapter over one. `sum`'s tail
    // carries its type argument.
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::copied::<'_, u8>"),
        Some(Intrinsic::SliceCopied)
    );
    // `rev` reverses the cursor's direction; it is the same cursor trait call
    // as `copied`, and the reversed cursor's terminals (`sum`/`count`/`last`/…)
    // still classify because `is_cursor_ty` accepts the `Rev` adapter.
    assert_eq!(classify("<std::slice::Iter<'_, u8> as Iterator>::rev"), Some(Intrinsic::SliceRev));
    assert_eq!(
        classify("<std::iter::Rev<std::slice::Iter<'_, u8>> as Iterator>::last"),
        Some(Intrinsic::SliceIterLast)
    );
    // `skip`/`step_by` are cursor adapters too; their terminals still classify.
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::skip"),
        Some(Intrinsic::SliceSkip)
    );
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::step_by"),
        Some(Intrinsic::SliceStepBy)
    );
    assert_eq!(
        classify("<std::iter::StepBy<std::slice::Iter<'_, u8>> as Iterator>::count"),
        Some(Intrinsic::SliceCount)
    );
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::take"),
        Some(Intrinsic::SliceTake)
    );
    assert_eq!(
        classify("<std::iter::Take<std::slice::Iter<'_, u8>> as Iterator>::last"),
        Some(Intrinsic::SliceIterLast)
    );
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::fold"),
        Some(Intrinsic::SliceFold)
    );
    assert_eq!(
        classify("<Copied<std::slice::Iter<'_, u8>> as Iterator>::map::<u8, {closure@a}>"),
        Some(Intrinsic::SliceMap)
    );
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::filter::<{closure@a}>"),
        Some(Intrinsic::SliceFilter)
    );
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::count"),
        Some(Intrinsic::SliceCount)
    );
    assert_eq!(
        classify("<std::slice::Iter<'_, u8> as Iterator>::sum::<u8>"),
        Some(Intrinsic::SliceSum)
    );
    assert_eq!(
        classify("<Copied<std::slice::Iter<'_, u8>> as Iterator>::sum::<u8>"),
        Some(Intrinsic::SliceSum)
    );
    assert_eq!(
        classify("<std::array::IntoIter<u8, 3> as Iterator>::sum::<u8>"),
        Some(Intrinsic::SliceSum)
    );
    // The identity `into_iter` on an adapter is still the cursor identity.
    assert_eq!(
        classify("<Copied<std::slice::Iter<'_, u8>> as IntoIterator>::into_iter"),
        Some(Intrinsic::SliceIntoIter)
    );
    // A user adapter over a user iterator is refused.
    assert!(classify("<m::Copied<m::Iter> as Iterator>::sum::<u8>").is_none());
}

/// The module header's "what is modelled" list must match the tables below it.
///
/// The header claimed `abs_diff`, `rotate_*` and `is_ascii_*` "remain absent"
/// while all four were modelled -- a doc claim that drifted from the code, the
/// class of defect the README warns about. This pins the four spellings, so a
/// later removal cannot leave the prose behind again.
#[test]
fn the_documented_modelled_set_matches_classify() {
    assert_eq!(classify("core::num::<impl u8>::abs_diff"), Some(Intrinsic::AbsDiff));
    assert_eq!(
        classify("core::num::<impl u8>::rotate_left"),
        Some(Intrinsic::Rotate(RotateKind::Left))
    );
    assert_eq!(
        classify("core::num::<impl u8>::rotate_right"),
        Some(Intrinsic::Rotate(RotateKind::Right))
    );
    assert_eq!(
        classify("core::num::<impl u8>::wrapping_shl"),
        Some(Intrinsic::WrappingShift(ShiftKind::Left))
    );
    assert_eq!(
        classify("core::num::<impl u8>::wrapping_shr"),
        Some(Intrinsic::WrappingShift(ShiftKind::Right))
    );
    // All ten ASCII classes, so "the ten `is_ascii_*` classes" is a count a
    // reader can check rather than a number to trust.
    for name in [
        "is_ascii_digit",
        "is_ascii_alphabetic",
        "is_ascii_alphanumeric",
        "is_ascii_uppercase",
        "is_ascii_lowercase",
        "is_ascii_hexdigit",
        "is_ascii_whitespace",
        "is_ascii_punctuation",
        "is_ascii_control",
        "is_ascii",
    ] {
        assert!(
            classify(&format!("core::num::<impl u8>::{name}")).is_some(),
            "the header says `{name}` is modelled, so it must classify"
        );
    }
    // The sign predicates the header names alongside the ASCII classes.
    assert_eq!(
        classify("core::num::<impl i8>::is_negative"),
        Some(Intrinsic::Bool(BoolKind::Negative))
    );
    assert_eq!(
        classify("core::num::<impl i8>::is_positive"),
        Some(Intrinsic::Bool(BoolKind::Positive))
    );
    // The inherent `abs`/`unsigned_abs`: the same magnitude, one panicking at
    // `MIN` and one total, so they are distinct shapes rather than one.
    assert_eq!(classify("core::num::<impl i32>::abs"), Some(Intrinsic::Abs));
    assert_eq!(classify("core::num::<impl i32>::unsigned_abs"), Some(Intrinsic::UnsignedAbs));
}

/// The unary shapes are `is_unary`; the two-operand families are not.
///
/// The executor branches on this to decide whether to read a second operand,
/// so a family wrongly reported unary would read one argument and mis-shape
/// every call, and a unary shape wrongly reported binary would refuse every
/// call for missing its second argument.
#[test]
fn only_the_unary_shapes_are_unary() {
    assert!(Intrinsic::Bits(BitKind::Ones).is_unary());
    assert!(Intrinsic::Bool(BoolKind::PowerOfTwo).is_unary());
    assert!(Intrinsic::Unary(Family::Wrapping, UnOp::Neg).is_unary());
    assert!(Intrinsic::Unary(Family::Checked, UnOp::Abs).is_unary());
    assert!(!Intrinsic::Wrapping(BinOp::Add).is_unary());
    assert!(!Intrinsic::Saturating(BinOp::Sub).is_unary());
    assert!(!Intrinsic::Checked(BinOp::Mul).is_unary());
    assert!(!Intrinsic::Overflowing(BinOp::Add).is_unary());
    // A mixed-signedness addition takes two operands, so it must *not* be
    // reported unary: the executor would read one argument and mis-shape it.
    assert!(!Intrinsic::MixedAdd(Family::Wrapping).is_unary());
}

/// The `add_signed`/`add_unsigned` names classify into the four families, and
/// no other spelling does.
#[test]
fn the_mixed_add_names_classify() {
    assert_eq!(
        classify("core::num::<impl u8>::wrapping_add_signed"),
        Some(Intrinsic::MixedAdd(Family::Wrapping))
    );
    assert_eq!(classify("saturating_add_signed"), Some(Intrinsic::MixedAdd(Family::Saturating)));
    assert_eq!(classify("checked_add_signed"), Some(Intrinsic::MixedAdd(Family::Checked)));
    assert_eq!(classify("overflowing_add_signed"), Some(Intrinsic::MixedAdd(Family::Overflowing)));
    // The `_unsigned` spelling is the same shape: the direction is read from
    // the operands, not from the name.
    assert_eq!(
        classify("core::num::<impl i8>::wrapping_add_unsigned"),
        Some(Intrinsic::MixedAdd(Family::Wrapping))
    );
    assert_eq!(
        classify("overflowing_add_unsigned"),
        Some(Intrinsic::MixedAdd(Family::Overflowing))
    );
    // The bare `add_signed` is not a `core` name -- every method carries a
    // family prefix -- so it does not classify.
    assert!(classify("add_signed").is_none());
    assert!(classify("add_unsigned").is_none());
}

/// `Ord::min`/`Ord::max` classify only under the standard library's `Ord`.
#[test]
fn the_ord_names_classify_and_their_neighbours_do_not() {
    assert_eq!(classify("<u8 as Ord>::min"), Some(Intrinsic::MinMax(MinMaxKind::Min)));
    assert_eq!(classify("<u8 as Ord>::max"), Some(Intrinsic::MinMax(MinMaxKind::Max)));
    assert_eq!(classify("<i8 as Ord>::min"), Some(Intrinsic::MinMax(MinMaxKind::Min)));
    assert_eq!(classify("<i8 as Ord>::max"), Some(Intrinsic::MinMax(MinMaxKind::Max)));
    // `min` and `max` are distinct shapes: reading `max` as `min` returns the
    // other operand, a wrong value rather than a refusal.
    assert_ne!(classify("<u8 as Ord>::max"), Some(Intrinsic::MinMax(MinMaxKind::Min)));
    // A different trait's `min` is refused. The trait path is the only thing
    // distinguishing `Ord`'s from another trait's, and a local trait in a
    // module spells its call `<u8 as m::Ord>::min` -- a path that is not `Ord`.
    assert!(classify("<u8 as m::Ord>::min").is_none());
    assert!(classify("<u8 as MyOrd>::min").is_none());
    assert!(classify("<u8 as ord_shim::Ord>::min").is_none());
    // `Ord::clamp` is the same trait's three-operand method, so it is admitted
    // on the same trait path and refused for the same foreign ones.
    assert_eq!(classify("<u8 as Ord>::clamp"), Some(Intrinsic::Clamp));
    assert!(classify("<u8 as m::Ord>::clamp").is_none());
    // The `std`/`core`-qualified spelling the prelude's own `Ord` prints with.
    assert_eq!(classify("<i8 as std::cmp::Ord>::max"), Some(Intrinsic::MinMax(MinMaxKind::Max)));
    assert_eq!(classify("<u8 as core::cmp::Ord>::min"), Some(Intrinsic::MinMax(MinMaxKind::Min)));
    // The `_signed` near misses stay refused.
    assert!(classify("<u8 as Ord>::min_signed").is_none());
    // `Ord::cmp` is the third method on the same trait, so it is admitted on
    // the same paths and refused for the same foreign ones. It is its own
    // shape, not `min`/`max`: its result is an `Ordering` enum, not an
    // operand, so reading it as either would be a wrong value.
    assert_eq!(classify("<u8 as Ord>::cmp"), Some(Intrinsic::OrdCmp));
    assert_eq!(classify("<i8 as core::cmp::Ord>::cmp"), Some(Intrinsic::OrdCmp));
    assert_eq!(classify("<u32 as std::cmp::Ord>::cmp"), Some(Intrinsic::OrdCmp));
    assert!(classify("<u8 as m::Ord>::cmp").is_none());
    assert!(classify("<u8 as MyOrd>::cmp").is_none());
    assert!(classify("<u8 as ord_shim::Ord>::cmp").is_none());
    assert_ne!(classify("<u8 as Ord>::cmp"), Some(Intrinsic::MinMax(MinMaxKind::Min)));
}

/// The `PartialEq`/`PartialOrd` comparisons classify only under the standard
/// library's traits, and only with the tail that belongs to the trait.
#[test]
fn the_partial_cmp_names_classify_and_their_neighbours_do_not() {
    for (name, kind) in [
        ("<u8 as PartialEq>::eq", PartialCmpKind::Eq),
        ("<u8 as PartialEq>::ne", PartialCmpKind::Ne),
        ("<u8 as PartialOrd>::lt", PartialCmpKind::Lt),
        ("<u8 as PartialOrd>::le", PartialCmpKind::Le),
        ("<u8 as PartialOrd>::gt", PartialCmpKind::Gt),
        ("<u8 as PartialOrd>::ge", PartialCmpKind::Ge),
        ("<i8 as std::cmp::PartialOrd>::lt", PartialCmpKind::Lt),
        ("<u8 as core::cmp::PartialEq>::eq", PartialCmpKind::Eq),
    ] {
        assert_eq!(classify(name), Some(Intrinsic::Cmp(kind)), "{name}");
    }
    // A module-qualified local trait is refused: the path is the only thing
    // distinguishing the library's `PartialOrd` from a local one.
    assert!(classify("<u8 as m::PartialOrd>::lt").is_none());
    assert!(classify("<u8 as PartialEq>::lt").is_none());
    // A tail that does not belong to the named trait is refused: `eq` is
    // `PartialEq`'s, `lt` is `PartialOrd`'s, and the compiler never emits the
    // crossed pairing.
    assert!(classify("<u8 as PartialOrd>::eq").is_none());
    assert!(classify("<u8 as PartialEq>::lt").is_none());
    // A different trait's `eq`/`lt` is refused.
    assert!(classify("<u8 as MyEq>::eq").is_none());
    assert!(classify("<u8 as PartialOrd>::lt_signed").is_none());
}

/// The new names classify, and the neighbours that only *look* like them do
/// not.
#[test]
fn the_new_value_names_classify_and_their_neighbours_do_not() {
    assert_eq!(classify("core::num::<impl i32>::signum"), Some(Intrinsic::Signum));
    assert_eq!(classify("core::num::<impl i32>::cast_unsigned"), Some(Intrinsic::SignednessCast));
    assert_eq!(classify("core::num::<impl u32>::cast_signed"), Some(Intrinsic::SignednessCast));
    assert_eq!(classify("core::num::<impl i32>::div_euclid"), Some(Intrinsic::DivEuclid));
    assert_eq!(classify("core::num::<impl i32>::rem_euclid"), Some(Intrinsic::RemEuclid));
    assert_eq!(classify("core::num::<impl u32>::div_ceil"), Some(Intrinsic::DivCeil));
    assert_eq!(classify("core::num::<impl u8>::reverse_bits"), Some(Intrinsic::BitReverse));
    assert_eq!(classify("core::num::<impl u16>::swap_bytes"), Some(Intrinsic::ByteSwap));
    assert_eq!(
        classify("core::num::<impl u32>::to_be"),
        Some(Intrinsic::ByteOrder(ByteOrderKind::Be))
    );
    assert_eq!(
        classify("core::num::<impl u32>::to_le"),
        Some(Intrinsic::ByteOrder(ByteOrderKind::Le))
    );
    // `from_be`/`from_le` are the *associated functions* (`u16::from_be(x)`)
    // that invert `to_be`/`to_le` on the same target, so they classify to the
    // same byte-order shapes rather than being refused.
    assert_eq!(
        classify("core::num::<impl u32>::from_be"),
        Some(Intrinsic::ByteOrder(ByteOrderKind::Be))
    );
    assert_eq!(
        classify("core::num::<impl u32>::from_le"),
        Some(Intrinsic::ByteOrder(ByteOrderKind::Le))
    );
    assert_eq!(
        classify("core::num::<impl u8>::to_ascii_uppercase"),
        Some(Intrinsic::AsciiCase(AsciiCaseKind::Upper))
    );
    assert_eq!(
        classify("core::num::<impl u8>::to_ascii_lowercase"),
        Some(Intrinsic::AsciiCase(AsciiCaseKind::Lower))
    );
    assert_eq!(
        classify("core::num::<impl u32>::is_multiple_of"),
        Some(Intrinsic::Bool(BoolKind::MultipleOf))
    );
    assert_eq!(classify("core::num::<impl u32>::midpoint"), Some(Intrinsic::Midpoint));
    assert_eq!(classify("core::num::<impl i32>::midpoint"), Some(Intrinsic::Midpoint));
    assert_eq!(
        classify("core::num::<impl u32>::next_multiple_of"),
        Some(Intrinsic::NextMultipleOf)
    );
    assert_eq!(
        classify("core::num::<impl u32>::checked_next_multiple_of"),
        Some(Intrinsic::CheckedNextMultipleOf)
    );
    assert_eq!(classify("core::num::<impl u32>::ilog2"), Some(Intrinsic::Ilog(LogKind::Ilog2)));
    assert_eq!(classify("core::num::<impl i32>::ilog2"), Some(Intrinsic::Ilog(LogKind::Ilog2)));
    assert_eq!(classify("core::num::<impl u32>::ilog10"), Some(Intrinsic::Ilog(LogKind::Ilog10)));
    assert_eq!(
        classify("core::num::<impl u32>::checked_ilog2"),
        Some(Intrinsic::CheckedIlog(LogKind::Ilog2))
    );
    assert_eq!(
        classify("core::num::<impl i32>::checked_ilog10"),
        Some(Intrinsic::CheckedIlog(LogKind::Ilog10))
    );
    assert_eq!(classify("core::num::<impl i32>::ilog10"), Some(Intrinsic::Ilog(LogKind::Ilog10)));
    // The `_bytes` forms return an array, so they are left unclassified rather
    // than modelled as a word.
    assert_eq!(classify("core::num::<impl u32>::to_be_bytes"), None);
    assert_eq!(classify("core::num::<impl u32>::to_le_bytes"), None);
    // Names that merely end in a modelled name are not the method.
    assert_eq!(classify("core::num::<impl u32>::signum_thing"), None);
    assert_eq!(classify("core::num::<impl u32>::no_div_ceil"), None);
    assert_eq!(classify("core::num::<impl u8>::to_ascii_uppercase_thing"), None);
}

/// The type-specific membership of the new shapes: `signum` and the Euclidean
/// pair are signed-only, `div_ceil` and `is_multiple_of` are unsigned-only, and
/// the ASCII case conversions are `u8`-only. A wrong direction here would read
/// a method `core` does not define on that type.
#[test]
fn the_new_shapes_are_modelled_only_on_the_types_that_have_them() {
    for w in [8u8, 16, 32] {
        assert!(is_modelled(Intrinsic::Signum, w, true), "iN::signum exists");
        assert!(!is_modelled(Intrinsic::Signum, w, false), "uN::signum does not exist");
        assert!(is_modelled(Intrinsic::DivEuclid, w, true));
        assert!(is_modelled(Intrinsic::DivEuclid, w, false));
        assert!(is_modelled(Intrinsic::RemEuclid, w, true));
        assert!(is_modelled(Intrinsic::RemEuclid, w, false));
        assert!(is_modelled(Intrinsic::DivCeil, w, false));
        assert!(!is_modelled(Intrinsic::DivCeil, w, true));
        assert!(is_modelled(Intrinsic::Bool(BoolKind::MultipleOf), w, false));
        assert!(!is_modelled(Intrinsic::Bool(BoolKind::MultipleOf), w, true));
        // `midpoint` and the logs exist on both signednesses and are total
        // (the logs' panic is a *reported* obligation, not a missing model).
        assert!(is_modelled(Intrinsic::Midpoint, w, true));
        assert!(is_modelled(Intrinsic::Midpoint, w, false));
        assert!(is_modelled(Intrinsic::Ilog(LogKind::Ilog2), w, true));
        assert!(is_modelled(Intrinsic::Ilog(LogKind::Ilog2), w, false));
        assert!(is_modelled(Intrinsic::Ilog(LogKind::Ilog10), w, true));
        assert!(is_modelled(Intrinsic::Ilog(LogKind::Ilog10), w, false));
        // `next_multiple_of` is unsigned-only on this toolchain: the signed
        // spelling is unstable, so a signed receiver must be refused rather
        // than read.
        assert!(is_modelled(Intrinsic::NextMultipleOf, w, false));
        assert!(!is_modelled(Intrinsic::NextMultipleOf, w, true));
        // `next_power_of_two` and its `checked_` counterpart are unsigned-only
        // too: `core` has no such method on the signed types, so a signed
        // receiver must be refused rather than read.
        assert!(is_modelled(Intrinsic::NextPowerOfTwo, w, false));
        assert!(!is_modelled(Intrinsic::NextPowerOfTwo, w, true));
        assert!(is_modelled(Intrinsic::CheckedNextPowerOfTwo, w, false));
        assert!(!is_modelled(Intrinsic::CheckedNextPowerOfTwo, w, true));
        // The byte permutations and orders exist on both signednesses.
        assert!(is_modelled(Intrinsic::BitReverse, w, true));
        assert!(is_modelled(Intrinsic::BitReverse, w, false));
        assert!(is_modelled(Intrinsic::ByteSwap, w, true));
        assert!(is_modelled(Intrinsic::ByteOrder(ByteOrderKind::Be), w, false));
    }
    // `signum`, the permutations and the orders are total at 64 bits too, but
    // the divider-backed shapes are not -- they are bounded at `DIV_MAX_WIDTH`.
    for op in [Intrinsic::BitReverse, Intrinsic::ByteSwap, Intrinsic::ByteOrder(ByteOrderKind::Le)]
    {
        assert!(is_modelled(op, 64, true));
        assert!(is_modelled(op, 64, false));
    }
    assert!(is_modelled(Intrinsic::Signum, 64, true));
    // The ASCII case is `u8`-only.
    assert!(is_modelled(Intrinsic::AsciiCase(AsciiCaseKind::Upper), 8, false));
    assert!(!is_modelled(Intrinsic::AsciiCase(AsciiCaseKind::Upper), 16, false));
    assert!(!is_modelled(Intrinsic::AsciiCase(AsciiCaseKind::Upper), 8, true));
    // The division shapes are bounded at `DIV_MAX_WIDTH`, like the other
    // divider-backed models.
    assert!(!is_modelled(Intrinsic::DivEuclid, 64, true));
    assert!(!is_modelled(Intrinsic::DivCeil, 64, false));
}

/// `abs` and `clamp` classify, and the neighbours that only *look* like them
/// do not.
#[test]
fn the_abs_and_clamp_names_classify_and_their_neighbours_do_not() {
    assert_eq!(classify("core::num::<impl i32>::abs"), Some(Intrinsic::Abs));
    assert_eq!(classify("abs"), Some(Intrinsic::Abs));
    // `clamp` is `Ord`'s, so only the standard library's trait path is
    // accepted -- a module-qualified local trait is refused.
    assert_eq!(classify("<u32 as Ord>::clamp"), Some(Intrinsic::Clamp));
    assert_eq!(classify("<i8 as std::cmp::Ord>::clamp"), Some(Intrinsic::Clamp));
    assert_eq!(classify("<i8 as core::cmp::Ord>::clamp"), Some(Intrinsic::Clamp));
    assert_eq!(classify("<MyT as m::Ord>::clamp"), None);
    assert_eq!(classify("<MyT as MyOrd>::clamp"), None);
    assert_eq!(classify("clamp"), None);
    // The families' own `abs` names are still matched by the prefix split, not
    // by the inherent `abs` arm.
    assert_eq!(
        classify("core::num::<impl i8>::wrapping_abs"),
        Some(Intrinsic::Unary(Family::Wrapping, UnOp::Abs))
    );
    assert_eq!(
        classify("core::num::<impl i8>::checked_abs"),
        Some(Intrinsic::Unary(Family::Checked, UnOp::Abs))
    );
    // A name that merely ends in `abs` is not the method.
    assert_eq!(classify("core::num::<impl i8>::no_abs"), None);
}

/// The `from`/`into` names classify, and the neighbours that only *look* like
/// them do not.
#[test]
fn the_conversion_names_classify_and_their_neighbours_do_not() {
    // Both spellings of both directions, bare and fully qualified.
    for name in [
        "<u16 as From<u8>>::from",
        "<u16 as core::convert::From<u8>>::from",
        "<u16 as std::convert::From<u8>>::from",
        "<i8 as Into<i32>>::into",
        "<i8 as core::convert::Into<i32>>::into",
        "<i8 as std::convert::Into<i32>>::into",
    ] {
        assert!(classify(name).is_some(), "`{name}` must classify as a conversion");
    }
    assert_eq!(classify("<u16 as From<u8>>::from"), Some(Intrinsic::Conversion(Conversion::From)));
    assert_eq!(classify("<u8 as Into<u16>>::into"), Some(Intrinsic::Conversion(Conversion::Into)));
    // A module-qualified local trait is a different path, and is refused: the
    // same-dump lookup answers it, and the model must not.
    assert_eq!(classify("<MyT as m::From<u8>>::from"), None);
    assert_eq!(classify("<MyT as m::Into<u16>>::into"), None);
    assert_eq!(classify("<MyT as MyFrom<u8>>::from"), None);
    // An inherent method of the same name is not a trait call, so it names no
    // `From`/`Into` and is not modelled.
    assert_eq!(classify("core::num::<impl u8>::from"), None);
    assert_eq!(classify("from"), None);
    assert_eq!(classify("into"), None);
    // The `From`-like names that are not `From`.
    assert_eq!(classify("<u8 as TryFrom<u16>>::try_from"), None);
    assert_eq!(classify("<u16 as FromIterator<u8>>::from_iter"), None);
}

/// The two types a conversion reads out of its own name.
#[test]
fn a_conversion_reads_its_source_and_destination_from_the_name() {
    // `From`: the self type is the destination, the parameter the source.
    assert_eq!(
        conversion_types("<u16 as From<u8>>::from", Conversion::From),
        Some((Ty::U8, Ty::U16))
    );
    // `Into`: they are the other way round.
    assert_eq!(
        conversion_types("<u8 as Into<u16>>::into", Conversion::Into),
        Some((Ty::U8, Ty::U16))
    );
    assert_eq!(
        conversion_types("<i8 as Into<i64>>::into", Conversion::Into),
        Some((Ty::I8, Ty::I64))
    );
    // A signedness change is a widening too: `i16::from(u8)`.
    assert_eq!(
        conversion_types("<i16 as From<u8>>::from", Conversion::From),
        Some((Ty::U8, Ty::I16))
    );
    // A non-integer operand (the `bool`/`char` `From` impls) parses, but
    // `int_width` refuses it, so the caller reports the path unknown rather
    // than guessing a width.
    let (src, dst) = conversion_types("<u8 as From<bool>>::from", Conversion::From).unwrap();
    assert_eq!(src, Ty::Bool);
    assert_eq!(int_width(&src), None);
    assert_eq!(int_width(&dst), Some(8));
}
