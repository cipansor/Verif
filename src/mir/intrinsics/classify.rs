//! From a printed callee path to an [`Intrinsic`], or to nothing.
//!
//! A name is accepted only when its path is the standard library's. Every rule here
//! is a guard against answering a local item that shares the name.

use crate::mir::intrinsics::kinds::{
    AsciiCaseKind, AsciiKind, BitKind, BoolKind, BoxMethod, ByteOrderKind, Conversion, ExtremeKind,
    Family, Intrinsic, LogKind, MinMaxKind, OptionMethod, PartialCmpKind, RangeMethod, RotateKind,
    ShiftKind, StringMethod, UnOp, VecMethod,
};
use crate::mir::parse::BinOp;

/// The family a `core::num` method name belongs to, if any.
///
/// The name is matched after the last `::`, so both `core::num::<impl
/// u8>::checked_add` and a bare `checked_add` resolve. The whole suffix is
/// matched, not a prefix of it, so `wrapping_add_signed` and `saturating_pow`
/// are refused rather than read as `wrapping_add` and `saturating_add`.
///
/// The bit counts are matched before the prefix split: they have no
/// `wrapping_`/`saturating_`/`checked_`/`overflowing_` prefix, and reading them
/// through the split would look for an operator named `ones`, `zeros`,
/// `leading_zeros` or `trailing_ones` in the operator table. Matching them first
/// keeps the split honest -- it only ever sees a name it could actually have
/// prefixed.
pub fn classify(name: &str) -> Option<Intrinsic> {
    let short = name.rsplit("::").find(|s| !s.starts_with('<')).unwrap_or(name);
    match short {
        "count_ones" => return Some(Intrinsic::Bits(BitKind::Ones)),
        "count_zeros" => return Some(Intrinsic::Bits(BitKind::CountZeros)),
        "leading_zeros" => return Some(Intrinsic::Bits(BitKind::LeadingZeros)),
        "leading_ones" => return Some(Intrinsic::Bits(BitKind::LeadingOnes)),
        "trailing_zeros" => return Some(Intrinsic::Bits(BitKind::TrailingZeros)),
        "trailing_ones" => return Some(Intrinsic::Bits(BitKind::TrailingOnes)),
        _ => {}
    }
    // The `bool`-valued predicates. Like the bit counts they carry no family
    // prefix, so they are matched before the split for the same reason.
    if short == "is_power_of_two" {
        return Some(Intrinsic::Bool(BoolKind::PowerOfTwo));
    }
    // The sign predicates on the signed types. Matched by their exact names, and
    // only on a `core::num::<impl …>` path (see `is_modelled`), so a user method
    // spelled the same way is not read as one.
    if short == "is_negative" {
        return Some(Intrinsic::Bool(BoolKind::Negative));
    }
    if short == "is_positive" {
        return Some(Intrinsic::Bool(BoolKind::Positive));
    }
    // `is_multiple_of`, which like `is_power_of_two` has no family prefix. It is
    // unsigned-only (see `is_modelled`), so it is matched by its exact name and
    // read only on a `core::num::<impl …>` path.
    if short == "is_multiple_of" {
        return Some(Intrinsic::Bool(BoolKind::MultipleOf));
    }
    // The ASCII class tests on `u8`. Their receiver is `&u8`, not `u8` -- the dump
    // prints `_3 = &_1; is_ascii_digit(move _3)` -- but that is the *executor's*
    // concern, not the model's: the model sees the byte. Each is matched by its
    // exact name so no prefix split can mistake it for an operator.
    if let Some(kind) = ascii_kind(short) {
        return Some(Intrinsic::Bool(BoolKind::Ascii(kind)));
    }
    // `slice::len`/`is_empty`. `Vec`, `String` and `str` also spell `len`, and
    // their length is not the slice-length variable this model reads, so the
    // *path* is checked rather than the tail alone: only an inherent `[T]` slice
    // method is read as a slice length. Anything else falls through and stays
    // unmodelled, which is the honest answer for a length the frontend does not
    // hold.
    if names_slice_impl(name) {
        if short == "is_empty" {
            return Some(Intrinsic::SliceIsEmpty);
        }
        if short == "len" {
            return Some(Intrinsic::SliceLen);
        }
        if short == "first" {
            return Some(Intrinsic::SliceFirst);
        }
        if short == "last" {
            return Some(Intrinsic::SliceLast);
        }
        // `get` is printed with its index type (`::<usize>`), so the tail is not
        // the bare name; match the head before any generic arguments.
        if short == "get" || short.starts_with("get::<") {
            return Some(Intrinsic::SliceGet);
        }
    }
    // `str::len`/`is_empty`. A `str` is unsized exactly as `[T]` is, so its
    // length is the same kind of symbolic input and the same two intrinsics
    // answer it; only the *path* differs (`core::str::<impl str>::len`). The
    // length binding is done by the binder for a `&str` argument (see
    // `FieldEnv::bind_indexed_len`), and a receiver whose length is not bound is
    // refused there rather than given an invented number. `String` is a
    // different path (`alloc::string::String`), so a `String::len` stays
    // unmodelled rather than being answered with a slice length it does not
    // have.
    if names_str_impl(name) {
        if short == "is_empty" {
            return Some(Intrinsic::SliceIsEmpty);
        }
        if short == "len" {
            return Some(Intrinsic::SliceLen);
        }
    }
    // `Vec::new`/`push`/`len`. Like the slice shapes these read the receiver's
    // own state (a length the executor tracks) rather than a bit-vector operand,
    // so the executor answers them; `eval` returns `None`. The *path* is checked
    // (see `names_vec_impl`) so a user type spelled `Vec` is refused, and the
    // same-dump lookup still answers a real body before the model.
    if names_vec_impl(name) {
        match short {
            "new" => return Some(Intrinsic::VecMethod(VecMethod::New)),
            "push" => return Some(Intrinsic::VecMethod(VecMethod::Push)),
            "len" => return Some(Intrinsic::VecMethod(VecMethod::Len)),
            "is_empty" => return Some(Intrinsic::VecMethod(VecMethod::IsEmpty)),
            "pop" => return Some(Intrinsic::VecMethod(VecMethod::Pop)),
            "as_slice" => return Some(Intrinsic::VecMethod(VecMethod::AsSlice)),
            "clear" => return Some(Intrinsic::VecMethod(VecMethod::Clear)),
            _ => {}
        }
    }
    // `String::{new, push_str, len, is_empty}`: the `String` length model. The
    // `from(&str)` constructor is the `<String as From<&str>>::from` spelling and
    // is intercepted in the conversion branch below.
    if names_string_impl(name) {
        match short {
            "new" => return Some(Intrinsic::StringMethod(StringMethod::New)),
            "push_str" => return Some(Intrinsic::StringMethod(StringMethod::PushStr)),
            "len" => return Some(Intrinsic::StringMethod(StringMethod::Len)),
            "is_empty" => return Some(Intrinsic::StringMethod(StringMethod::IsEmpty)),
            "clear" => return Some(Intrinsic::StringMethod(StringMethod::Clear)),
            _ => {}
        }
    }
    // `Box::<T>::new(v)`: the boxed-value model.
    if names_box_impl(name) && short == "new" {
        return Some(Intrinsic::BoxMethod(BoxMethod::New));
    }
    if names_mem_drop(name) {
        return Some(Intrinsic::MemDrop);
    }
    // `v[i]` and `v.first()`/`v.get(k)` reach `Vec` through a *trait* projection
    // (`<Vec<u8> as Index<usize>>::index`, `<Vec<u8> as Deref>::deref`), which
    // carries no `vec::Vec` path, so the bare-`Vec` head is matched separately and
    // only on the standard library's trait (`Index`/`Deref`) to keep a user type
    // spelled `Vec` from being read as the container.
    if short == "index" && names_vec_trait(name, "Index") {
        return Some(Intrinsic::VecMethod(VecMethod::Index));
    }
    if short == "deref" && names_vec_trait(name, "Deref") {
        return Some(Intrinsic::VecMethod(VecMethod::Deref));
    }
    if short == "as_slice" && names_vec_trait_head(name) {
        return Some(Intrinsic::VecMethod(VecMethod::AsSlice));
    }
    // The standard library's `Option`/`Result` methods. Like the slice shapes
    // these read the receiver's own state rather than a bit-vector operand -- the
    // tag and the payload -- so the executor answers them from its
    // discriminant/payload stores and `eval` returns `None` for them. The *path*
    // is checked (see `names_option_impl`/`names_result_impl`) so a user type
    // spelled `Option`/`Result` is refused, and the same-dump lookup still answers
    // a real body before the model.
    if names_option_impl(name) {
        match short {
            "unwrap_or" => return Some(Intrinsic::OptionMethod(OptionMethod::UnwrapOr)),
            "unwrap_or_default" => {
                return Some(Intrinsic::OptionMethod(OptionMethod::UnwrapOrDefault));
            }
            "unwrap" => return Some(Intrinsic::OptionMethod(OptionMethod::Unwrap)),
            "expect" => return Some(Intrinsic::OptionMethod(OptionMethod::Expect)),
            "is_some" => return Some(Intrinsic::OptionMethod(OptionMethod::IsSuccess)),
            "is_none" => return Some(Intrinsic::OptionMethod(OptionMethod::IsFailure)),
            "ok_or" => return Some(Intrinsic::OptionMethod(OptionMethod::OkOr)),
            "or" => return Some(Intrinsic::OptionMethod(OptionMethod::Or)),
            "and" => return Some(Intrinsic::OptionMethod(OptionMethod::And)),
            "copied" | "cloned" => return Some(Intrinsic::OptionMethod(OptionMethod::Copied)),
            _ => {}
        }
    }
    if names_result_impl(name) {
        match short {
            "unwrap_or" => return Some(Intrinsic::OptionMethod(OptionMethod::UnwrapOr)),
            "unwrap_or_default" => {
                return Some(Intrinsic::OptionMethod(OptionMethod::UnwrapOrDefault));
            }
            "unwrap" => return Some(Intrinsic::OptionMethod(OptionMethod::Unwrap)),
            "expect" => return Some(Intrinsic::OptionMethod(OptionMethod::Expect)),
            "is_ok" => return Some(Intrinsic::OptionMethod(OptionMethod::IsSuccess)),
            "is_err" => return Some(Intrinsic::OptionMethod(OptionMethod::IsFailure)),
            "ok" => return Some(Intrinsic::OptionMethod(OptionMethod::Ok)),
            "err" => return Some(Intrinsic::OptionMethod(OptionMethod::Err)),
            _ => {}
        }
    }
    // The `for`-loop ranges: `RangeInclusive`/`Range` and the `IntoIterator` /
    // `Iterator` methods the desugaring calls on them. Like the `Option` shapes
    // these are inherent/standard-library methods answered from the executor's
    // stores rather than from a bit-vector operand, and the *path* is checked
    // (see `names_range`) so a user type spelled `RangeInclusive` is refused. The
    // same-dump lookup still answers a real body first.
    if names_range(name) {
        match short {
            "new" => return Some(Intrinsic::Range(RangeMethod::New)),
            "into_iter" => return Some(Intrinsic::Range(RangeMethod::IntoIter)),
            "next" => return Some(Intrinsic::Range(RangeMethod::Next)),
            _ => {}
        }
    }
    // `for x in xs` over a *slice*: `<&[T] as IntoIterator>::into_iter` /
    // `slice::<impl [T]>::iter` begin the cursor, and `<slice::Iter<..> as
    // Iterator>::next` advances it. The *path* is checked (`&[`/`[` head for the
    // slice, `slice::Iter` for the cursor) so a user iterator is refused, and the
    // range `next` above is matched first so this cannot shadow it. The same-dump
    // lookup still answers a real body first.
    if short == "into_iter" && (names_slice_into_iter(name) || names_slice_iter_into_iter(name)) {
        return Some(Intrinsic::SliceIntoIter);
    }
    if names_slice_iter_impl(name) && short == "iter" {
        return Some(Intrinsic::SliceIntoIter);
    }
    if short == "next" && names_slice_iter_next(name) {
        return Some(Intrinsic::SliceNext);
    }
    // The cursor-preserving `copied` adapter and the two value-consuming methods
    // `count`/`sum`. All are trait calls on a slice/array cursor (or an adapter over
    // one), so the *receiver* type and the `Iterator` trait are checked. `sum`'s
    // tail carries its type argument (`sum::<u8>`), which `short` already strips.
    if short == "copied" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceCopied);
    }
    if short == "rev" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceRev);
    }
    if short == "skip" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceSkip);
    }
    if short == "step_by" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceStepBy);
    }
    if short == "take" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceTake);
    }
    if short == "fold" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceFold);
    }
    if short == "map" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceMap);
    }
    if short == "filter" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceFilter);
    }
    if short == "all" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceAll);
    }
    if short == "any" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceAny);
    }
    if short == "count" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceCount);
    }
    // `enumerate()` is a cursor identity, like `copied()`: it wraps the iterator in
    // `Enumerate<..>` but the cursor (base + position) is unchanged. The payload
    // *shape* differs -- `next` yields `(usize, &T)` -- and `next` decides that from
    // the call name.
    if short == "enumerate" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceCopied);
    }
    if short == "sum" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceSum);
    }
    if short == "last" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceIterLast);
    }
    if short == "nth" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceNth);
    }
    if short == "max" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceExtreme(ExtremeKind::Max));
    }
    if short == "min" && names_slice_iter_ty(name) {
        return Some(Intrinsic::SliceExtreme(ExtremeKind::Min));
    }
    // `Try::branch` and `FromResidual::from_residual`, the two calls the `?`
    // operator's desugaring makes. Both are *trait* methods -- the dump spells
    // them `<Result<u8, u8> as Try>::branch` and `<Result<u8, u8> as
    // FromResidual<Result<!, u8>>>::from_residual` -- so there is no
    // `core::num::<impl …>` path and they are admitted by name like `Ord::min`.
    // The trait path must be the standard library's `Try`/`FromResidual` (see
    // `names_try`/`names_from_residual`), so a module-qualified local `m::Try` is
    // refused, and the same-dump lookup answers a real body before the model.
    if short == "branch" {
        if !names_try(name) {
            return None;
        }
        return Some(Intrinsic::TryBranch);
    }
    if short == "from_residual" {
        if !names_from_residual(name) {
            return None;
        }
        return Some(Intrinsic::FromResidual);
    }
    // `Ord::min`/`Ord::max`. These are *trait* methods, so the name is matched on
    // the trait path rather than a `core::num::<impl …>` path: the dump spells the
    // call `<u8 as Ord>::min`, naming the trait itself. `min`/`max` are matched
    // only when that path is the standard library's `Ord` (see `names_ord_trait`),
    // so a same-named method on any other trait (or an inherent one) is not read as
    // `Ord`'s. That is a *narrower* match than the suffix match the other shapes
    // use, deliberately: the trait name is the only thing distinguishing this from
    // an unrelated `min`, and widening it would answer a call the model has no
    // definition for.
    if short == "min" || short == "max" {
        if !names_ord_trait(name) {
            return None;
        }
        let kind = if short == "min" { MinMaxKind::Min } else { MinMaxKind::Max };
        return Some(Intrinsic::MinMax(kind));
    }
    // `PartialEq::eq`/`ne` and `PartialOrd::lt`/`le`/`gt`/`ge`: the six comparison
    // operators in their trait-method spelling. They are admitted by the same
    // narrow rule as `min`/`max` -- the trait path must be the standard library's,
    // so a module-qualified local `m::PartialOrd` is refused, and the caller's
    // same-dump lookup answers a crate-root trait before the model is consulted.
    // The trait is the *only* thing that distinguishes this from an unrelated
    // `eq`/`lt`, so the check is on the path, not the tail alone.
    if let Some(kind) = partial_cmp_kind(short) {
        if !names_cmp_trait(name) {
            return None;
        }
        return Some(Intrinsic::Cmp(kind));
    }
    // `Ord::clamp`: the same trait-method spelling as `min`/`max`, and admitted
    // the same way for the same reason -- a three-operand method has no
    // `core::num::<impl …>` spelling, so refusing the name would make it
    // permanently unmodellable. The trait path must be the standard library's
    // `Ord`, so a module-qualified local `m::Ord` is refused, and the caller's
    // same-dump lookup answers a crate-root `Ord` before the model is consulted.
    if short == "clamp" {
        if !names_ord_trait(name) {
            return None;
        }
        return Some(Intrinsic::Clamp);
    }
    // `Ord::cmp`: the third `Ord` trait method, and admitted the same narrow way
    // as `min`/`max`/`clamp` -- the trait path must be the standard library's
    // `Ord`, so a module-qualified local `m::Ord` is refused, and the caller's
    // same-dump lookup answers a crate-root `Ord` before the model is consulted.
    // The result is an `Ordering` enum, which the executor writes rather than
    // `eval`.
    if short == "cmp" {
        if !names_ord_trait(name) {
            return None;
        }
        return Some(Intrinsic::OrdCmp);
    }
    // `From::from`/`Into::into`. These are *trait* methods with a type parameter,
    // so the dump spells `<u16 as From<u8>>::from`: the trait path is read the same
    // way `Ord`'s is (see `trait_path`), which is what keeps a module-qualified
    // local trait (`m::From`) out. The two operand *types* are not in this name --
    // they are read from the call's arguments and destination by the executor --
    // so `classify` can only answer "this is a conversion"; whether it is one the
    // model covers is decided there, from the types.
    if short == "from" || short == "into" {
        if !names_conversion_trait(name) {
            return None;
        }
        // `<String as From<&str>>::from` is the `String` constructor, not an
        // integer conversion: its self type is `String` and its parameter is a
        // `&str`. Intercept it here, before the integer `Conversion` model, which
        // would refuse it ("converts a type the model does not hold"). The check is
        // on the *name* only -- the executor reads the argument's byte length.
        if short == "from" {
            if let Some((self_part, after_as)) = name.rsplit_once(" as ") {
                let self_is_string = self_part.trim_start_matches('<').trim().ends_with("String");
                let param_is_str = after_as.contains("str");
                if self_is_string && param_is_str {
                    return Some(Intrinsic::StringMethod(StringMethod::From));
                }
            }
        }
        let kind = if short == "from" { Conversion::From } else { Conversion::Into };
        return Some(Intrinsic::Conversion(kind));
    }
    // The inherent `iN::abs`. It is not one of the four families -- there is no
    // `wrapping_abs`-style spelling of the plain call, and its failure is a
    // *panic* (`abs(MIN)` overflows) rather than a value -- so it is matched here,
    // before the prefix split, which would otherwise see `abs` and look for an
    // operator of that name in the table below. It is the plain `abs` only: the
    // families' `wrapping_abs`/`checked_abs`/… are matched by the split below.
    if short == "abs" {
        return Some(Intrinsic::Abs);
    }
    // The inherent `unsigned_abs`: the same magnitude as `abs`, read as the
    // unsigned type. Its result type is the unsigned sibling of the receiver's
    // (`i32::unsigned_abs` is `u32`), so it is labelled unsigned on the way out.
    if short == "unsigned_abs" {
        return Some(Intrinsic::UnsignedAbs);
    }
    // The inherent `abs_diff`, `rotate_left` and `rotate_right`. Like `abs` they
    // are not family-prefixed, so they are matched before the split; unlike it
    // they are total (no panic), so they are plain values rather than a
    // `ValueOrPanic`. `abs_diff` exists on both signednesses; the rotations exist
    // on both too and reduce the amount modulo the width.
    if short == "abs_diff" {
        return Some(Intrinsic::AbsDiff);
    }
    if short == "rotate_left" {
        return Some(Intrinsic::Rotate(RotateKind::Left));
    }
    if short == "rotate_right" {
        return Some(Intrinsic::Rotate(RotateKind::Right));
    }
    // The wrapping shifts. Their amount is reduced modulo the width, exactly as a
    // rotation's is, so they are matched here rather than by the family split --
    // which would see `shl`/`shr` and look for an operator of that name (there is
    // none: the shift families genuinely disagree, so a plain `<<`/`>>` inside a
    // family is not the same operation and is not read).
    if short == "wrapping_shl" {
        return Some(Intrinsic::WrappingShift(ShiftKind::Left));
    }
    if short == "wrapping_shr" {
        return Some(Intrinsic::WrappingShift(ShiftKind::Right));
    }
    // The remaining total, family-less value methods. Like `abs_diff` and the
    // rotations they are matched before the family split, which would otherwise
    // look for an operator of that name. `signum`, the Euclidean pair and
    // `div_ceil` are signed/unsigned-specific in different directions (see
    // `is_modelled`); the byte permutations and orderings exist on both
    // signednesses and are pure bit/byte moves.
    if short == "signum" {
        return Some(Intrinsic::Signum);
    }
    // The same-width signedness re-interpretation: `i32::cast_unsigned` is `u32`
    // and `u32::cast_signed` is `i32`. The value is the operand unchanged, so the
    // model only has to carry the *type*; matched by their exact names so no
    // prefix split can mistake them.
    if short == "cast_unsigned" || short == "cast_signed" {
        return Some(Intrinsic::SignednessCast);
    }
    if short == "div_euclid" {
        return Some(Intrinsic::DivEuclid);
    }
    if short == "rem_euclid" {
        return Some(Intrinsic::RemEuclid);
    }
    if short == "div_ceil" {
        return Some(Intrinsic::DivCeil);
    }
    if short == "midpoint" {
        return Some(Intrinsic::Midpoint);
    }
    if short == "next_multiple_of" {
        return Some(Intrinsic::NextMultipleOf);
    }
    // The `checked_` spelling: the same value and failure as the plain method, as
    // an `Option`. It is its own shape rather than a `Family` member because the
    // plain method is a `ValueOrPanic` (it panics), not a `Value`, so the family
    // split has nothing to attach to.
    if short == "checked_next_multiple_of" {
        return Some(Intrinsic::CheckedNextMultipleOf);
    }
    // The "round up to a power of two" pair, the sibling of `is_power_of_two`.
    // Unsigned-only (there is no such method on the signed types), and matched by
    // their exact names so no prefix split can mistake `next_power_of_two` for
    // `next_multiple_of` or an operator.
    if short == "next_power_of_two" {
        return Some(Intrinsic::NextPowerOfTwo);
    }
    if short == "checked_next_power_of_two" {
        return Some(Intrinsic::CheckedNextPowerOfTwo);
    }
    if short == "ilog2" {
        return Some(Intrinsic::Ilog(LogKind::Ilog2));
    }
    if short == "ilog10" {
        return Some(Intrinsic::Ilog(LogKind::Ilog10));
    }
    // The `checked_` spellings of the logs: the same value as an `Option`, `None`
    // exactly where the plain form panics. They are their own shape for the same
    // reason `checked_next_multiple_of` is -- the plain form is a `ValueOrPanic`.
    if short == "checked_ilog2" {
        return Some(Intrinsic::CheckedIlog(LogKind::Ilog2));
    }
    if short == "checked_ilog10" {
        return Some(Intrinsic::CheckedIlog(LogKind::Ilog10));
    }
    // The inherent `pow`: `a.pow(b)`. Matched by its exact name, before the
    // family split, so it is not read as a family-prefixed `pow` (there is no
    // such spelling) -- the plain call is its own shape because its failure is a
    // *panic*, not a value, exactly like `abs`.
    if short == "pow" {
        return Some(Intrinsic::PowPanic);
    }
    if short == "reverse_bits" {
        return Some(Intrinsic::BitReverse);
    }
    if short == "swap_bytes" {
        return Some(Intrinsic::ByteSwap);
    }
    if let Some(kind) = byte_order_kind(short) {
        return Some(Intrinsic::ByteOrder(kind));
    }
    if let Some(kind) = ascii_case_kind(short) {
        return Some(Intrinsic::AsciiCase(kind));
    }
    let (family, op) = if let Some(rest) = short.strip_prefix("wrapping_") {
        (Family::Wrapping, rest)
    } else if let Some(rest) = short.strip_prefix("saturating_") {
        (Family::Saturating, rest)
    } else if let Some(rest) = short.strip_prefix("overflowing_") {
        (Family::Overflowing, rest)
    } else {
        (Family::Checked, short.strip_prefix("checked_")?)
    };
    // `neg` and `abs` are unary, so they are their own shape rather than a
    // `BinOp`. Everything else in the families is a two-operand operator.
    match op {
        "neg" => return Some(Intrinsic::Unary(family, UnOp::Neg)),
        "abs" => return Some(Intrinsic::Unary(family, UnOp::Abs)),
        // The mixed-signedness additions: their two operands have opposite
        // signedness, so they are their own shape rather than a `BinOp`. The
        // whole suffix is matched, so `add_signed_thing` is refused rather than
        // read as `add_signed`.
        "add_signed" | "add_unsigned" => return Some(Intrinsic::MixedAdd(family)),
        // `pow` is a fold over the exponent's bits rather than one operator, so
        // it is its own shape too. It is matched here rather than falling into
        // the operator table below, which has no `pow` entry and would refuse it.
        "pow" => return Some(Intrinsic::Pow(family)),
        _ => {}
    }
    let op = match op {
        "add" => BinOp::Add,
        "sub" => BinOp::Sub,
        "mul" => BinOp::Mul,
        "and" => BinOp::BitAnd,
        "or" => BinOp::BitOr,
        "xor" => BinOp::BitXor,
        // Only `checked_div`/`checked_rem` are total; the others panic on a zero
        // divisor and are refused by `is_modelled`.
        "div" => BinOp::Div,
        "rem" => BinOp::Rem,
        _ => return None,
    };
    Some(match family {
        Family::Wrapping => Intrinsic::Wrapping(op),
        Family::Saturating => Intrinsic::Saturating(op),
        Family::Checked => Intrinsic::Checked(op),
        Family::Overflowing => Intrinsic::Overflowing(op),
    })
}

/// Whether a `min`/`max` name is `Ord`'s, and `Ord`'s alone.
///
/// The dump spells a trait call `<u8 as Ord>::min`, naming the trait between the
/// `as` and the `>`; a module-qualified trait spells `<u8 as m::Ord>::min`. The
/// trait path rustc prints for the prelude's own `Ord` is not always the bare
/// name: with `std` in scope a call is `<i8 as std::cmp::Ord>::max`, and against
/// `core` it is `<u8 as Ord>::min`. Both spellings are accepted, and so is
/// `core::cmp::Ord`.
///
/// The accepted set is exactly the standard library's `Ord` and nothing else, and
/// that is what makes the match sound: `std::cmp::Ord` and `core::cmp::Ord` cannot
/// name a user item, because a user cannot define items inside `std` or `core`. A
/// local trait is always qualified with *its own* module (`m::Ord`, `ord_shim::Ord`),
/// so it is refused. This is the narrow half of the guard in `try_intrinsic`: it
/// keeps the model from claiming a name that could be a local trait's, and the
/// caller's same-dump lookup is what answers the one spelling that could still
/// collide (a crate-root `Ord`, which the prelude also names `Ord`).
pub fn names_ord_trait(name: &str) -> bool {
    matches!(trait_path(name), Some("Ord" | "core::cmp::Ord" | "std::cmp::Ord"))
}

/// The comparison method a `PartialEq`/`PartialOrd` tail names, or `None`.
///
/// The six operators are one method each: `eq`/`ne` on `PartialEq`, and
/// `lt`/`le`/`gt`/`ge` on `PartialOrd`. The tail alone does not say which trait,
/// so the caller checks the path with [`names_cmp_trait`]; this only maps the
/// name to the comparison it denotes.
pub fn partial_cmp_kind(short: &str) -> Option<PartialCmpKind> {
    Some(match short {
        "eq" => PartialCmpKind::Eq,
        "ne" => PartialCmpKind::Ne,
        "lt" => PartialCmpKind::Lt,
        "le" => PartialCmpKind::Le,
        "gt" => PartialCmpKind::Gt,
        "ge" => PartialCmpKind::Ge,
        _ => return None,
    })
}

/// Whether a comparison name is `PartialEq`'s or `PartialOrd`'s, and the standard
/// library's alone.
///
/// The dump spells a trait call `<u8 as PartialEq>::eq` or `<u8 as
/// PartialOrd>::lt`, naming the trait between the `as` and the `>`; with `std` in
/// scope the paths are `std::cmp::PartialEq`/`std::cmp::PartialOrd`, and against
/// `core` they are the bare names or `core::cmp::…`. The accepted set is exactly
/// those, so a module-qualified local trait (`m::PartialOrd`) is refused, and the
/// caller's same-dump lookup is what answers the one spelling that could still
/// collide (a crate-root trait, which prints bare).
///
/// The method tail is checked against the trait: `eq`/`ne` belong to `PartialEq`
/// and `lt`/`le`/`gt`/`ge` to `PartialOrd`, so a call naming the wrong pairing --
/// a shape the compiler never emits -- is refused rather than read.
pub fn names_cmp_trait(name: &str) -> bool {
    let Some(path) = trait_path(name) else { return false };
    let Some(short) = name.rsplit("::").next() else { return false };
    let eq_trait = matches!(path, "PartialEq" | "core::cmp::PartialEq" | "std::cmp::PartialEq");
    let ord_trait = matches!(path, "PartialOrd" | "core::cmp::PartialOrd" | "std::cmp::PartialOrd");
    match short {
        "eq" | "ne" => eq_trait,
        "lt" | "le" | "gt" | "ge" => ord_trait,
        _ => false,
    }
}

/// Whether a `branch` name is `Try`'s, and the standard library's alone.
///
/// The `?` desugaring spells the call `<Result<u8, u8> as Try>::branch` (or the
/// `std::ops::Try` spelling), naming the trait. A local trait in a module prints
/// `m::Try`, which is refused, and a crate-root `Try` -- which prints bare -- is
/// closed by the caller's same-dump lookup, exactly as for `Ord`. A user cannot
/// define items inside `core`/`std`, so the qualified set cannot name a local
/// item.
pub fn names_try(name: &str) -> bool {
    matches!(trait_path(name), Some("Try" | "core::ops::Try" | "std::ops::Try"))
}

/// Whether a `from_residual` name is `FromResidual`'s, and the standard library's
/// alone. The `Try` twin of [`names_try`]: the desugaring spells the call
/// `<Result<u8, u8> as FromResidual<Result<!, u8>>>::from_residual`.
pub fn names_from_residual(name: &str) -> bool {
    matches!(
        trait_path(name),
        Some("FromResidual" | "core::ops::FromResidual" | "std::ops::FromResidual")
    )
}

/// True when a call names an inherent method on a *slice* `[T]`.
///
/// `len` and `is_empty` are spelled the same on `Vec`, `String`, `str` and many
/// user types, and the model only knows the length of a `&[T]` the frontend
/// bound. The path is the only thing that separates them, so it is checked: the
/// dump prints a slice method as `core::slice::<impl [T]>::len`. A `Vec::len`
/// (`alloc::vec::Vec<T>::len` or `Vec::<u8>::len`) has no `slice::<impl [`, so it
/// is refused and stays unmodelled rather than answered with a slice length it
/// does not have.
pub fn names_slice_impl(name: &str) -> bool {
    name.contains("slice::<impl [")
}

/// True for `<&[T] as IntoIterator>::into_iter` (and the `[T]`, `[T; N]`,
/// `&[T; N]` spellings).
///
/// `into_iter` is spelled on many types, so the *head* is checked: a slice or
/// array's `IntoIterator` impl is the only one printed with a `[` immediately
/// after `&` (or at the start). A user type cannot produce a `[T]`/`[T; N]` head,
/// so this cannot collide. The element is a reference for a `&[T]`/`&[T; N]`
/// receiver and a value for a `[T; N]` one; the executor reads the same element
/// variable either way, so both are modelled.
pub fn names_slice_into_iter(name: &str) -> bool {
    let Some(inner) = name.strip_prefix('<') else { return false };
    let Some((ty, rest)) = inner.split_once(" as ") else { return false };
    let trait_path = rest.split(['<', '>']).next().unwrap_or(rest).trim();
    if !(trait_path == "IntoIterator" || trait_path.ends_with("::IntoIterator")) {
        return false;
    }
    let ty = ty.trim();
    let ty = ty.strip_prefix('&').unwrap_or(ty);
    ty.strip_prefix('[').and_then(|s| s.strip_suffix(']')).is_some()
}

/// True when `ty` (the part before ` as ` in a call name) is a slice/array
/// iterator cursor or a cursor-preserving adapter over one.
///
/// The cursor types are `std::slice::Iter` and `array::IntoIter`; the adapters the
/// model treats as a cursor transform are `Copied<..>` and `Enumerate<..>`, and
/// their *payload* must itself be a slice/array iterator, so a user
/// `Copied<MyIter>` is not read as one.
fn is_cursor_ty(ty: &str) -> bool {
    let head = ty.split('<').next().unwrap_or(ty).trim();
    let is_core = head == "slice::Iter"
        || head.ends_with("::slice::Iter")
        || head == "array::IntoIter"
        || head.ends_with("::array::IntoIter");
    if is_core {
        return true;
    }
    let is_adapter = head == "Copied"
        || head.ends_with("::Copied")
        || head == "Enumerate"
        || head.ends_with("::Enumerate")
        || head == "Rev"
        || head.ends_with("::Rev")
        || head == "Skip"
        || head.ends_with("::Skip")
        || head == "StepBy"
        || head.ends_with("::StepBy")
        || head == "Take"
        || head.ends_with("::Take")
        || head == "Map"
        || head.ends_with("::Map")
        || head == "Filter"
        || head.ends_with("::Filter");
    is_adapter && (ty.contains("slice::Iter") || ty.contains("array::IntoIter"))
}

/// True for `<slice::Iter<..> as IntoIterator>::into_iter` (or `<array::IntoIter<..>
/// as IntoIterator>`, or an adapter over one), the identity call `for x in
/// xs.iter()` / `for x in xs.iter().copied()` makes (an iterator is already an
/// `IntoIterator`).
pub fn names_slice_iter_into_iter(name: &str) -> bool {
    let Some(inner) = name.strip_prefix('<') else { return false };
    let Some((ty, rest)) = inner.split_once(" as ") else { return false };
    if !is_cursor_ty(ty.trim()) {
        return false;
    }
    let trait_path = rest.split(['<', '>']).next().unwrap_or(rest).trim();
    trait_path == "IntoIterator" || trait_path.ends_with("::IntoIterator")
}

/// True when a call names the inherent `iter` on a slice: `core::slice::<impl
/// [T]>::iter`. A `Vec::iter` reaches the slice through `Deref` first, so it is
/// printed against the slice too; a user `iter` has no `slice::<impl [` path.
pub fn names_slice_iter_impl(name: &str) -> bool {
    name.contains("slice::<impl [")
}

/// True when a call names a method on a *slice/array iterator cursor*: a
/// `std::slice::Iter`, an `array::IntoIter`, or one of the adapters modelled as a
/// cursor transform (`Copied<..>`, and the `Enumerate<..>` spelling, which must
/// still contain a slice/array iterator so a user `Enumerate` is refused).
///
/// The receiver is the type before ` as `, and the trait must be the standard
/// library's `Iterator` (or `IntoIterator` for the identity `into_iter`). A user
/// iterator named `Iter`/`Copied` in a local module has no `slice::Iter`/
/// `array::IntoIter` segment, so it is refused.
pub fn names_slice_iter_ty(name: &str) -> bool {
    let Some(inner) = name.strip_prefix('<') else { return false };
    let Some((ty, rest)) = inner.split_once(" as ") else { return false };
    let trait_path = rest.split(['<', '>']).next().unwrap_or(rest).trim();
    if !(trait_path == "Iterator" || trait_path.ends_with("::Iterator")) {
        return false;
    }
    is_cursor_ty(ty.trim())
}

/// True for `<slice::Iter<..> as Iterator>::next` (or the `core::slice` spelling),
/// the by-value array iterator `<array::IntoIter<..> as Iterator>::next`, and the
/// same call on a cursor adapter (`Copied<..>`/`Enumerate<..>`).
///
/// The `next` tail is also the range desugaring's, but that is matched by
/// `names_range` *before* this in `classify`, so the only thing this adds is the
/// slice/array cursor. A user iterator named `Iter` in a local module is `m::Iter`,
/// which has no `slice::Iter`/`array::IntoIter` segment, and is refused.
pub fn names_slice_iter_next(name: &str) -> bool {
    names_slice_iter_ty(name)
}

/// True when a call names an inherent method on `str`.
///
/// `len` and `is_empty` are spelled the same on `[T]`, `Vec`, `String` and many
/// user types, so the *path* is the only thing that separates them. rustc prints
/// a `str` method as `core::str::<impl str>::len` (or the `std::str` spelling),
/// so the `str::<impl str>` projection is what is checked. A `String::len`
/// (`alloc::string::String::len`) has no `str::<impl str>`, and a user type
/// spelled `str` is impossible (it is a primitive), so this cannot collide with
/// a local type.
pub fn names_str_impl(name: &str) -> bool {
    name.contains("str::<impl str>")
}

/// True when a call names an inherent method on the standard library's `Vec`.
///
/// `new`/`push`/`len` are spelled on many types, so the *path* is checked:
/// rustc prints a `Vec` method as `Vec::<u8>::new` or `alloc::vec::Vec::<u8>::push`,
/// naming the `vec` module or starting with the bare `Vec::` (the shortened
/// spelling rustc uses when nothing shadows it). A user type spelled `Vec` in a
/// local module is `m::Vec::<u8>::new`, which has neither, and is refused. The
/// standard library's `Vec` is the only thing rustc prints with `vec::Vec` or a
/// leading `Vec::`, because a user cannot define items inside `alloc`/`std`.
///
/// A `String`/`str` also spell `len`, and a slice's `len` is handled separately
/// (`names_slice_impl`); those paths do not contain `vec::` and do not start with
/// `Vec::`, so they fall through and stay unmodelled rather than being answered
/// with a `Vec` length they do not have.
pub fn names_vec_impl(name: &str) -> bool {
    name.contains("vec::Vec") || name.starts_with("Vec::")
}

/// True when a call names an inherent method on the standard library's `String`.
///
/// `new`/`len`/`is_empty`/`push_str` are spelled on many types, so the *path* is
/// checked: rustc prints a `String` method as `String::new` (the shortened spelling
/// when nothing shadows it) or `alloc::string::String::push_str` /
/// `std::string::String::len`. A user type spelled `String` in a local module is
/// `m::String::new`, which has neither a leading `String::` nor a `string::String`
/// segment, and is refused; the same-dump lookup answers a real body first. A
/// `String::from(&str)` is the `<String as From<&str>>::from` spelling, handled in
/// `classify`'s conversion branch, not here.
pub fn names_string_impl(name: &str) -> bool {
    if name.contains("string::String") {
        return true;
    }
    match name.strip_prefix("String::") {
        Some(rest) => !rest.contains("::"),
        None => false,
    }
}

/// True when a call names the standard library's `Box`.
///
/// `Box::<u8>::new` is printed with the type argument (`Box::<u8>::new`) or as
/// `alloc::boxed::Box::<u8>::new`, so the *path* is checked: a `boxed::Box` segment
/// or a bare `Box::` head. A user type spelled `Box` in a local module is
/// `m::Box::new`, which has neither, and the same-dump lookup answers a real body
/// first regardless.
/// `std::mem::drop::<T>` / `core::mem::drop::<T>`: the explicit drop. A bare
/// `drop` is a user function and is refused, so only the standard paths match.
pub fn names_mem_drop(name: &str) -> bool {
    let head = name.split("::<").next().unwrap_or(name);
    head == "std::mem::drop" || head == "core::mem::drop"
}

pub fn names_box_impl(name: &str) -> bool {
    name.contains("boxed::Box") || name.starts_with("Box::")
}

/// The head of a type spelled `<Vec<T> …>` is the standard container.
///
/// rustc prints a `Vec`'s *trait* call with the bare type (`<Vec<u8> as
/// Deref>::deref`) or the full path (`<std::vec::Vec<u8> as …>`), never a user
/// type's module-qualified name (`<m::Vec<u8> as …>`, which has a `::` in the
/// head and is refused). The same-dump lookup answers a local `Vec`'s own body
/// first, so this only has to keep a *bodiless* user `Vec` from being answered by
/// the model.
fn vec_head_is_std(ty: &str) -> bool {
    let head = ty.split('<').next().unwrap_or(ty).trim();
    head == "Vec" || head.ends_with("vec::Vec")
}

/// True for `<Vec<T> as Trait<…>>::method`, with the standard library's `Trait`.
fn names_vec_trait(name: &str, tr: &str) -> bool {
    let Some(inner) = name.strip_prefix('<') else { return false };
    let Some((ty, rest)) = inner.split_once(" as ") else { return false };
    if !vec_head_is_std(ty) {
        return false;
    }
    let trait_path = rest.split(['<', '>']).next().unwrap_or(rest).trim();
    trait_path == tr || trait_path.ends_with(&format!("::{tr}"))
}

/// True for an `as_slice`-style call whose head is the standard `Vec`, whether it
/// is printed as `Vec::<u8>::as_slice` or `<Vec<u8>>::as_slice`.
fn names_vec_trait_head(name: &str) -> bool {
    if names_vec_impl(name) {
        return true;
    }
    let Some(inner) = name.strip_prefix('<') else { return false };
    let ty = inner.split('>').next().unwrap_or(inner);
    vec_head_is_std(ty)
}

/// True when a call names an inherent method on the standard library's `Option`.
///
/// `unwrap`, `unwrap_or`, `is_some` and `is_none` are spelled the same on a user
/// type that happens to be called `Option`, so the *path* is checked: rustc prints
/// an `Option` method as `core::option::Option::<u32>::unwrap` (or the
/// `std::option::…` spelling), naming the `option` module. A same-dump body is
/// always consulted first (the executor resolves it before the model), so this
/// predicate only has to keep the model from answering a *different* type's
/// method: a user `enum Option` in a local module is `m::Option::<u32>::unwrap`,
/// which has no `option::` segment, and is refused. The standard library's
/// `Option` is the only thing rustc prints with `option::Option`, because a user
/// cannot define items inside `core`/`std`.
pub fn names_option_impl(name: &str) -> bool {
    name.contains("option::Option") || name.starts_with("Option::")
}

/// Whether a name is a `Result` method call, and the standard library's alone.
///
/// The `Result` twin of [`names_option_impl`]: rustc prints the call as
/// `core::result::Result::<u8, u16>::is_ok` (or the `std::result::…` spelling),
/// naming the `result` module. A user `enum Result` in a local module is
/// `m::Result::<…>::is_ok`, which has no `result::` segment and is refused; a
/// same-dump body is answered by the executor before the model either way.
pub fn names_result_impl(name: &str) -> bool {
    name.contains("result::Result") || name.starts_with("Result::")
}

/// Whether a name is a `for`-loop range method, and the standard library's alone.
///
/// The desugaring spells the calls as `std::ops::RangeInclusive::<u32>::new`,
/// `<std::ops::RangeInclusive<u32> as IntoIterator>::into_iter` and
/// `<std::ops::RangeInclusive<u32> as Iterator>::next`, so the *type* segment is
/// `ops::RangeInclusive`/`ops::Range` (or the `core::ops` spelling). rustc 1.85 (the
/// MSRV) prints the same projection with the type *unqualified* -- `<RangeInclusive<u32>
/// as IntoIterator>::into_iter` -- which is also accepted, because an unqualified
/// `Range`/`RangeInclusive` is a name a user type can carry and the two spellings are
/// otherwise identical. A user type spelled `RangeInclusive` in a local module is
/// `m::RangeInclusive::<…>::new`, which has no `ops::` segment and is refused.
///
/// Because the unqualified spelling is one a user type can carry, the two `Iterator`
/// methods are additionally matched on the *trait* ([`names_std_range_trait`]): a user
/// `struct Range<T>` with a custom `into_iter` (`<Range<u8> as a::Custom>::into_iter`)
/// is refused rather than answered with the model's identity semantics, which would be
/// a false proof of a call the compiler resolved to the user's own method.
///
/// `Range::new` is the *exclusive* range's constructor; `Range` itself has no `next`
/// (only `RangeInclusive` does), but the desugaring never calls one, so the shared
/// `new` spelling is enough.
pub fn names_range(name: &str) -> bool {
    // The type segment, followed by a segment boundary, so `RangeFrom`/`RangeTo` --
    // which are not `Iterator`s and so never drive a `for` loop -- are not matched.
    // A path printed with generics puts a `<`, `>` or `::` right after the type
    // segment; a bare `Range::new` starts with the type name.
    let has_type = |seg: &str| {
        name.match_indices(seg).any(|(i, _)| {
            matches!(name[i + seg.len()..].chars().next(), None | Some(':') | Some('<') | Some('>'))
        })
    };
    let is_range = has_type("ops::RangeInclusive")
        || has_type("ops::Range")
        || name.starts_with("RangeInclusive::")
        || name.starts_with("Range::")
        // rustc 1.85 (the MSRV) prints the `as`-projection form with the type
        // *unqualified* -- `<RangeInclusive<u32> as IntoIterator>::into_iter`,
        // `<Range<u32> as Iterator>::next` -- where current stable qualifies it
        // (`<std::ops::RangeInclusive<u32> as …>`).
        || name.starts_with("<RangeInclusive<")
        || name.starts_with("<Range<");
    if !is_range {
        return false;
    }
    // The type name alone is not enough, because an *unqualified* `Range`/`RangeInclusive`
    // is a name a user type can carry, and rustc 1.85 prints the standard library's
    // projection unqualified. So the two `Iterator` methods are matched on the
    // *trait* as well as the type: `into_iter` only when the projection names the
    // standard library's `IntoIterator`, `next` only for `Iterator`. A user
    // `struct Range<T>` with a custom `into_iter` (`<Range<u8> as a::Custom>::into_iter`)
    // is therefore refused -- answering it with the range model's identity semantics
    // would be a false proof of a call the compiler resolved to the user's method.
    // `new` is inherent on the range type (it carries no trait), so it is matched on
    // the type alone; a user's inherent `new` has a body, and the same-dump lookup
    // answers it before the model is ever consulted.
    match name.rsplit("::").next() {
        Some("new") => true,
        Some("into_iter") => names_std_range_trait(name, "IntoIterator"),
        Some("next") => names_std_range_trait(name, "Iterator"),
        _ => false,
    }
}

/// Whether an `as`-projection names the standard library's `IntoIterator`/`Iterator`.
///
/// `<RangeInclusive<u32> as IntoIterator>::into_iter` and
/// `<std::ops::Range<u32> as Iterator>::next` carry the trait between ` as ` and the
/// `>` that closes the projection. The trait must be the bare standard-library name
/// (`IntoIterator`/`Iterator`), never a module-qualified one: `<Range<u8> as
/// a::Custom>::into_iter` and `<Range<u8> as m::IntoIterator>::into_iter` are both
/// refused, so a user type named `Range` cannot be answered by the range model. A
/// *crate-root* user trait named `IntoIterator` prints bare too; the caller's
/// declared-trait guard ([`crate::mir::exec`]'s `try_intrinsic`) refuses that case,
/// and a same-dump body always wins the lookup first.
fn names_std_range_trait(name: &str, want: &str) -> bool {
    let Some(after) = name.rsplit_once(" as ").map(|(_, a)| a) else {
        return false;
    };
    after.starts_with(&format!("{want}>")) || after.starts_with(&format!("{want}<"))
}

/// Whether a `from`/`into` name is `core`'s own `From`/`Into`, and theirs alone.
///
/// The dump spells the call `<u16 as From<u8>>::from` or `<u8 as Into<u16>>::into`,
/// so the trait is named between `as` and the `<` that opens its type parameter.
/// `core::convert::From` and `std::convert::From` are the same trait as the
/// prelude's `From`; rustc prints the bare name, but a program with a local trait
/// also called `From` in scope makes it print the qualified one to disambiguate
/// (the corpus does exactly this), so all three spellings are accepted.
///
/// The accepted set is exactly the standard library's `From` and `Into`: those
/// cannot name a user item, because a user cannot define items inside `core` or
/// `std`. A local trait is qualified with its own module (`m::From`), so it is
/// refused. The one spelling that can still collide is a *crate-root* trait named
/// `From`, which the dump also prints as the bare `From` -- the caller's same-dump
/// lookup is what answers that, and this predicate deliberately does not try to
/// tell it apart by name, because it cannot. See [`Intrinsic::Conversion`].
pub fn names_conversion_trait(name: &str) -> bool {
    matches!(
        trait_path(name),
        Some(
            "From"
                | "core::convert::From"
                | "std::convert::From"
                | "Into"
                | "core::convert::Into"
                | "std::convert::Into"
        )
    )
}

/// The trait a method call names, read out of a rustc-printed path.
///
/// A call is `<SELF as TRAIT<…>>::method`, so the trait is between the last ` as `
/// and the `<` that opens the trait's own type parameters. A name with no ` as `
/// is not a trait call at all -- a free function or an inherent method -- so it
/// names no trait here. A trait with no type parameters has no `<`, and is not one
/// of the shapes this reads, so it yields `None` rather than a truncated guess.
fn trait_path(name: &str) -> Option<&str> {
    let after_as = name.rsplit_once(" as ")?.1;
    // Cut the method off first (`From<i8>>::from` -> `From<i8>`), then drop the
    // trait's type parameters (`From<i8>` -> `From`). Doing it the other way round
    // would consume the `>::` that delimits the method.
    let (trait_ty, _) = after_as.split_once(">::")?;
    Some(trait_ty.split_once('<').map(|(t, _)| t).unwrap_or(trait_ty))
}

/// The ASCII class a method name denotes, for [`BoolKind::Ascii`].
///
/// The names are matched exactly -- not by prefix -- so `is_ascii_digit` cannot be
/// confused with `is_ascii_alphanumeric`, and a name this model does not know
/// returns `None` rather than the nearest class.
fn ascii_kind(short: &str) -> Option<AsciiKind> {
    Some(match short {
        "is_ascii_digit" => AsciiKind::Digit,
        "is_ascii_alphabetic" => AsciiKind::Alphabetic,
        "is_ascii_alphanumeric" => AsciiKind::Alphanumeric,
        "is_ascii_uppercase" => AsciiKind::Uppercase,
        "is_ascii_lowercase" => AsciiKind::Lowercase,
        "is_ascii_hexdigit" => AsciiKind::HexDigit,
        "is_ascii_whitespace" => AsciiKind::Whitespace,
        "is_ascii_punctuation" => AsciiKind::Punctuation,
        "is_ascii_control" => AsciiKind::Control,
        "is_ascii" => AsciiKind::Ascii,
        _ => return None,
    })
}

/// The byte-order method a name is, if any.
///
/// Only the *integer*-returning forms are matched: `to_be`, `to_le`, `from_be`
/// and `from_le`. Each is a byte permutation of the same width, and `from_be`/
/// `from_le` are the involutions of `to_be`/`to_le` -- a conversion from a byte
/// order on the same target endianness is the same swap -- so one model serves
/// both directions. The `_bytes` forms (`to_be_bytes`) return an *array*, not an
/// integer, so the model has no single word to produce for them; they are left
/// unclassified and stay unmodelled, which is the honest answer rather than
/// writing a word into an array local.
fn byte_order_kind(short: &str) -> Option<ByteOrderKind> {
    Some(match short {
        "to_be" | "from_be" => ByteOrderKind::Be,
        "to_le" | "from_le" => ByteOrderKind::Le,
        _ => return None,
    })
}

/// The ASCII case method a name is, if any.
fn ascii_case_kind(short: &str) -> Option<AsciiCaseKind> {
    Some(match short {
        "to_ascii_uppercase" => AsciiCaseKind::Upper,
        "to_ascii_lowercase" => AsciiCaseKind::Lower,
        _ => return None,
    })
}
