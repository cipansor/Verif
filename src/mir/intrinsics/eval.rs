//! From an [`Intrinsic`] and its operands to an [`Outcome`].

use crate::mir::intrinsics::kinds::{
    BoolKind, DIV_MAX_WIDTH, Family, Intrinsic, MUL_MAX_WIDTH, Outcome, POW_MAX_WIDTH, UnOp,
};
use crate::mir::intrinsics::overflow::{
    bounds, failure, mixed_add_failure, mixed_add_result, plain_result, pow_fold, saturation_bound,
    saturation_end,
};
use crate::mir::intrinsics::values::{
    ascii_case_value, bit_count, bit_reverse, bool_pred, byte_order_value, byte_swap, cmp_pred,
    div_ceil_value, div_euclid_value, ilog_fails, ilog_value, midpoint, min_max_result,
    next_multiple_fails, next_multiple_value, next_power_of_two_fails, next_power_of_two_value,
    rem_euclid_value, rotate, unary_failure, unary_result, wrapping_shift,
};
use crate::mir::parse::{BinOp, Ty};
use crate::smt;
use crate::smt::Var;

/// Whether a type is one of the integer types the model reads a width and a
/// signedness from.
///
/// `u128`/`i128` are excluded: the engine is 64 bits wide, so a conversion *into*
/// them has no term to build. `bool` and `char` are excluded too -- `u8::from(true)`
/// and `u32::from('a')` are real `From` impls, but neither is an integer whose bits
/// this function reads a width and a signedness from. A `bool` source is *not* a
/// gap: the executor answers `u8::from(bool)` directly as the zero-extension of the
/// one-bit value (see `convert`), which is why `is_modelled_int` refusing it does
/// not make the call unmodelled.
pub fn is_modelled_int(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::U8
            | Ty::U16
            | Ty::U32
            | Ty::U64
            | Ty::Usize
            | Ty::I8
            | Ty::I16
            | Ty::I32
            | Ty::I64
            | Ty::Isize
    )
}

/// The width of a modelled integer type, in bits.
pub fn int_width(ty: &Ty) -> Option<u8> {
    if !is_modelled_int(ty) {
        return None;
    }
    ty.width()
}

/// The bit-vector of a conversion's argument: the source widened to `dst_w`.
///
/// `x` is the source term at its own width, `src_signed` its signedness. A signed
/// source sign-extends and an unsigned one zero-fills, which is the *same* choice
/// the executor's `as`-cast makes (see the `Rvalue::Cast` arm); a conversion and a
/// cast of the same shape are the same term. When the destination is no wider than
/// the source -- which a real `From` never is, but a malformed dump could spell --
/// the value is truncated, so nothing here can build a term wider than `dst_w`.
pub fn convert_value(x: Var, src_signed: bool, dst_w: u8) -> Var {
    if src_signed { smt::sign_extend(x, dst_w) } else { smt::truncate(x, dst_w) }
}

/// Whether the model has a definition for this operation at this width.
///
/// `w` is the *operand* width, not the return type's: `checked_add` on a `u8`
/// returns `Option<u8>` but overflows at 8 bits. `signed` decides what overflow
/// means, where the saturating bounds sit, and -- for the unary shapes -- whether
/// the method exists at all.
pub fn is_modelled(op: Intrinsic, w: u8, signed: bool) -> bool {
    if w == 0 || w > 64 {
        return false;
    }
    match op {
        // A bit count is a sum over the operand's bits, so it is exact at any
        // width the engine holds. Its *result* is wider than its operand, and
        // the model builds it at the operand's width and zero-extends.
        Intrinsic::Bits(_) => true,
        // A `bool` predicate. `is_power_of_two` exists only on the *unsigned*
        // types, so a signed operand is either a dump of something that is not
        // this method or a reading the model must not guess at: the signed
        // reading would accept `MIN` (its bits are a power of two but its value
        // is negative) and the model has no way to tell the two apart once it
        // has only the sign flag. It is total, so the only question is the width,
        // which is already bounded above.
        //
        // The ASCII classes are stricter still: they exist only on `u8` and
        // `char`, so the operand must be unsigned. The width is deliberately *not*
        // pinned to eight: a `char` is a 32-bit receiver here, and the predicate is
        // exact at any width above eight, because every range it tests lies inside
        // `0..=0x7f` and a value at or above `0x100` is outside all of them -- which
        // is what `char::is_ascii_digit` means too (`(self as u32) as u8` in a byte
        // range, and a `char` above `0xff` is not in one). The only unsigned
        // receivers that reach here are `u8` and `char`, since `u16`/`u32`/`u64`
        // have no such method; a *signed* operand is a different method (or not
        // one), and modelling it as the byte test would answer a call `core` has no
        // definition for.
        Intrinsic::Bool(BoolKind::Ascii(_)) => !signed,
        Intrinsic::Bool(BoolKind::PowerOfTwo) => !signed,
        // `is_negative`/`is_positive` exist only on the *signed* types, so an
        // unsigned receiver is a different method (or not one), and reading the
        // top bit as a sign would answer a call `core` has no definition for.
        Intrinsic::Bool(BoolKind::Negative | BoolKind::Positive) => signed,
        // `is_multiple_of` exists only on the *unsigned* types (`i32::is_multiple_of`
        // does not exist on this toolchain), so a signed receiver is refused. It is
        // total -- `is_multiple_of(0)` is defined -- so the only question is the
        // width, already bounded above.
        Intrinsic::Bool(BoolKind::MultipleOf) => !signed,
        // The slice length, emptiness and element access. All read the executor's
        // own stores (the length variable, the element variable), so none reads the
        // operand width or sign -- they are answered from the executor's state, and
        // `eval` never sees them. Total here so that an `is_modelled` probe does not
        // report them unmodelled; the executor is what refuses a receiver whose
        // length (or index) it does not hold.
        Intrinsic::SliceLen
        | Intrinsic::SliceIsEmpty
        | Intrinsic::SliceFirst
        | Intrinsic::SliceGet
        | Intrinsic::SliceLast
        | Intrinsic::SliceIntoIter
        | Intrinsic::SliceNext
        | Intrinsic::SliceCopied
        | Intrinsic::SliceRev
        | Intrinsic::SliceSkip
        | Intrinsic::SliceStepBy
        | Intrinsic::SliceTake
        | Intrinsic::SliceFold
        | Intrinsic::SliceMap
        | Intrinsic::SliceFilter
        | Intrinsic::SliceAll
        | Intrinsic::SliceAny
        | Intrinsic::SliceCount
        | Intrinsic::SliceSum
        | Intrinsic::SliceIterLast
        | Intrinsic::SliceNth
        | Intrinsic::SliceExtreme(_) => true,
        // The `Vec` methods. Like the slice shapes they read a length the
        // executor tracks rather than an operand term, so there is no width or
        // sign to check here; `eval` never sees them and the executor answers
        // them from its store (or refuses a receiver whose length it does not
        // hold). Total here so an `is_modelled` probe does not report them
        // unmodelled.
        Intrinsic::VecMethod(_) => true,
        // The `String` length model is store-based, answered by the executor.
        Intrinsic::StringMethod(_) => true,
        // The `Box` model is store-based, answered by the executor.
        Intrinsic::BoxMethod(_) => true,
        // The explicit drop is answered by the executor (glue check).
        Intrinsic::MemDrop => true,
        // The `Option` methods. They read the receiver's tag and payload, which
        // live in the executor's stores rather than in an operand term, so there is
        // no width or sign to check here -- `eval` never sees them and the
        // executor answers them from the stores (or refuses a receiver whose
        // `Option` state it does not hold). Total here so a probe does not report
        // them unmodelled.
        Intrinsic::OptionMethod(_) => true,
        // The `for`-loop range methods. Like the `Option` methods they read the
        // receiver's struct fields -- which live in the executor's store rather
        // than in an operand term -- so there is no width or sign to check here;
        // `eval` never sees them and the executor answers them from the fields (or
        // refuses a receiver whose range state it does not hold).
        Intrinsic::Range(_) => true,
        // The `?` operator's two calls. Like the `Option` methods they read the
        // receiver's enum state (or, for `from_residual`, the residual argument's)
        // rather than a bit-vector operand, so there is no width or sign to check
        // here; `eval` never sees them and the executor answers them from the
        // stores (or refuses a receiver whose enum state it does not hold).
        Intrinsic::TryBranch | Intrinsic::FromResidual => true,
        // `Ord::cmp` reads the receiver and the other operand as *values* (a
        // comparison of two bit-vectors), but writes an `Ordering` enum -- a
        // discriminant/payload pair -- rather than a plain value, so `eval` does
        // not serve it and the executor answers it (see `ord_cmp`). Total here so
        // an `is_modelled` probe does not report it unmodelled; the executor
        // refuses an operand whose sign it cannot read.
        Intrinsic::OrdCmp => true,
        // `abs_diff` computes at one bit of headroom, so it needs a width below the
        // engine's 64. It exists on both signednesses -- on an unsigned type it is
        // a plain magnitude -- so there is no membership fact to check.
        Intrinsic::AbsDiff => (1..64).contains(&w),
        // The rotations exist on both signednesses and are total. The width must
        // be a *power of two*: the amount is reduced with the low `log2(w)` bits
        // (one `and`, no divider), which is exactly `n mod w` only when `w` is a
        // power of two. At `w == 12` the reduction is modulo 4, so
        // `rotate_left(1, 4)` would model as `1` where Rust gives `16`. Every real
        // integer type is a power-of-two width, so this costs no coverage; a
        // non-power-of-two width is refused rather than answered with the wrong
        // rotation.
        Intrinsic::Rotate(_) => (1..=64).contains(&w) && w.is_power_of_two(),
        // The wrapping shifts reduce the amount the same way a rotation does, so
        // they share its power-of-two requirement for the same reason: the
        // reduction is the low `log2(w)` bits, which is `n mod w` only when `w` is
        // a power of two. They exist on both signednesses and are total.
        Intrinsic::WrappingShift(_) => (1..=64).contains(&w) && w.is_power_of_two(),
        // `signum` exists only on the *signed* types, so an unsigned receiver is
        // not this method. Total.
        Intrinsic::Signum => signed,
        // The Euclidean pair exist on both signednesses: on the *signed* types
        // the value is built from the signed divider (the adjustment is what makes
        // it Euclidean), and on the *unsigned* types the remainder is never
        // negative so the Euclidean and truncating forms coincide -- the plain
        // unsigned divider. Either way the width is bounded like `checked_div`'s.
        // The panics (a zero divisor, `MIN / -1` signed) are the plain `/`
        // obligations the executor already emits from the operands.
        Intrinsic::DivEuclid | Intrinsic::RemEuclid => w <= DIV_MAX_WIDTH,
        // `div_ceil` is a *total* method on the unsigned types; the signed one is
        // unstable, so a signed receiver is refused. Bounded like a division.
        Intrinsic::DivCeil => !signed && w <= DIV_MAX_WIDTH,
        // `midpoint` exists on both signednesses and is total -- the whole point
        // of the method is that it does not overflow. Its value is built without a
        // sum at the operand width, so it needs no headroom and is modelled at any
        // width the engine holds.
        Intrinsic::Midpoint => true,
        // `next_multiple_of` is modelled on the *unsigned* types only: the signed
        // spelling is unstable on this toolchain, so a signed receiver is refused
        // rather than read. Its value is `a + (b - a % b) % b`, which needs no
        // headroom to *build* -- the overflow it may cause is the panic the
        // executor reports, not a value the model must represent -- but it does use
        // the unsigned divider, so it is bounded like a division.
        Intrinsic::NextMultipleOf => !signed && w <= DIV_MAX_WIDTH,
        // The `checked_` spelling has the same domain as the plain one.
        Intrinsic::CheckedNextMultipleOf => !signed && w <= DIV_MAX_WIDTH,
        // `ilog2`/`ilog10`. Both exist on both signednesses, and both panic on a
        // non-positive argument, which the executor reports. The value is built at
        // the operand width and zero-extended, so any width the engine holds is
        // fine.
        Intrinsic::Ilog(_) => true,
        // The `checked_` logarithms have the same domain as the plain ones.
        Intrinsic::CheckedIlog(_) => true,
        // `next_power_of_two`/`checked_next_power_of_two` are unsigned-only (the
        // signed types have no such method) and build no divider, so any width the
        // engine holds is fine.
        Intrinsic::NextPowerOfTwo | Intrinsic::CheckedNextPowerOfTwo => !signed,
        // The byte permutations and orderings are pure bit/byte moves, so they
        // exist on both signednesses and are total at any width the engine holds.
        Intrinsic::BitReverse | Intrinsic::ByteSwap | Intrinsic::ByteOrder(_) => true,
        // The ASCII case is `u8`-only, like the ASCII class tests: a wider or
        // signed operand is a different method (or not one).
        Intrinsic::AsciiCase(_) => !signed && w == 8,
        // The unary operators. Two membership facts decide whether a call can be
        // modelled at all, and both are about the *type*, not the width:
        //
        // * `abs` exists only on the signed types. `u8::wrapping_abs` is not a
        //   method, so a dump that calls it is either signed or not a real dump.
        // * `saturating_neg` exists only on the signed types too, while
        //   `wrapping_neg`, `checked_neg` and `overflowing_neg` exist on both.
        //   On an unsigned type negation is modular, and the failure case is
        //   `x != 0` -- which is exactly what the model computes once it reads
        //   the sign, so unsigned `neg` is modelled rather than refused.
        Intrinsic::Unary(family, un) => match un {
            UnOp::Abs => signed,
            UnOp::Neg => !(family == Family::Saturating && !signed),
        },
        // The inherent `abs`. Like the families' `abs` it exists only on the
        // signed types, so a signed operand is the method's own meaning and an
        // unsigned one is not this method at all. Unlike them it *panics* at
        // `MIN`, which is the whole reason it is a separate shape: the failure is
        // an obligation, not a value.
        Intrinsic::Abs => signed,
        // `unsigned_abs` is signed-only too (it is the unsigned reading of a
        // signed value), but unlike `abs` it is *total*: the magnitude at `MIN`
        // fits the unsigned result, so there is no failure predicate.
        Intrinsic::UnsignedAbs => signed,
        // The signedness re-interpretation exists on both signednesses (it is the
        // cast *between* them) and is total at any width the engine holds. A sign
        // that could not be read is refused like every other sign-reading shape.
        Intrinsic::SignednessCast => true,
        // `Ord::clamp`. It has a value at every input, and the one panic
        // (`lo > hi`) is a failure predicate the executor discharges. Modelled on
        // both signednesses: the comparisons are the type's own, which the model
        // reads from the sign.
        Intrinsic::Clamp => true,
        // The two-operand families.
        Intrinsic::Wrapping(bin)
        | Intrinsic::Saturating(bin)
        | Intrinsic::Checked(bin)
        | Intrinsic::Overflowing(bin) => match bin {
            // Division is modelled only for the family that can express *both*
            // failures as a value. `checked_div` returns `None`, which covers a
            // zero divisor as well as `MIN / -1`. Nothing else does:
            // `overflowing_div` reports `MIN / -1` in its flag but still *panics*
            // on a zero divisor -- its flag is not the whole failure predicate --
            // and `wrapping_div`/`saturating_div` panic on zero outright.
            // Modelling any of them as total would hide that panic, so only
            // `checked_*` is admitted.
            BinOp::Div | BinOp::Rem => matches!(op, Intrinsic::Checked(_)) && w <= DIV_MAX_WIDTH,
            // A product needs the widened exact result to test, and to clamp.
            BinOp::Mul => w <= MUL_MAX_WIDTH,
            BinOp::Add | BinOp::Sub | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => true,
            BinOp::Shl
            | BinOp::Shr
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge => false,
        },
        // `pow`. Unlike the families above it reads a `u32` exponent beside a
        // base of the method's own width, so it is its own shape. It is modelled
        // only where a *product* is, and then only up to its own tighter bound:
        // the fold's every step is a `mul_failure` query, so its cost is a large
        // multiple of one product's rather than the product's own. See
        // [`POW_MAX_WIDTH`] for the measurement behind the difference.
        //
        // All four families are modelled, and `pow` is not the division trap: its
        // failure is an overflow, and an overflow is a *value* in every family --
        // `wrapping` wraps, `saturating` clamps, `checked` returns `None` and
        // `overflowing` sets the flag. Nothing here can panic, so there is no
        // panic to hide. The plain `pow`, which panics on overflow, is its own
        // shape (`Intrinsic::PowPanic`) and is admitted below.
        Intrinsic::Pow(_) => w <= POW_MAX_WIDTH,
        // The inherent `pow`. Its value and failure are the same fold the families'
        // `pow` uses, so it is admitted at the same bound; the difference is only
        // that its failure is a panic obligation rather than a value.
        Intrinsic::PowPanic => w <= POW_MAX_WIDTH,
        // The mixed-signedness additions. The operand of the method's own type
        // has the method's sign, and the other operand's sign is what tells the
        // model which one it is reading; the method itself exists on *both*
        // signednesses for the opposite operand's sign -- `u8::add_signed` takes
        // an `i8`, `i8::add_unsigned` takes a `u8` -- so there is no membership
        // fact to check, only the width. Nothing here can panic, so all four
        // families are modelled.
        Intrinsic::MixedAdd(_) => true,
        // `Ord::min`/`Ord::max`. Total, and modelled on both signednesses: the
        // model reads the sign to pick the ordering, so a signed operand is not a
        // guess but the method's own meaning. There is no membership fact to
        // check -- `Ord` is implemented for every integer -- only the width,
        // which is already bounded above.
        Intrinsic::MinMax(_) => true,
        // The `PartialEq`/`PartialOrd` comparisons. A comparison is one `cmp`
        // term at the operands' width, exact at any width the engine holds; the
        // result is a `bool`. Both signednesses: the sign picks the ordering for
        // `<`/`<=`/`>`/`>=` and is irrelevant to `==`/`!=`.
        Intrinsic::Cmp(_) => true,
        // A widening conversion. The *value* is a plain extension, so it is total
        // and can fail only at a width the engine cannot hold -- which the guard
        // above already refused. Whether the call is a real integer widening at
        // all is a question about its two *types*, not this one operand width, so
        // it is decided by the executor (see `conversion_types`), which refuses a
        // non-integer or narrowing call rather than reaching here.
        Intrinsic::Conversion(_) => true,
    }
}

/// The value a modelled call yields.
///
/// A mismatch -- a width the engine cannot hold, a shape with no definition --
/// returns `None`, and the caller reports the path as unknown rather than
/// guessing.
///
/// `w` is the operand width. `result_w` is the destination type's width, which
/// differs from `w` for the bit counts (`u8::count_ones` returns `u32`) and for a
/// widening conversion (whose destination is wider than its source); for every
/// other shape the two are equal, and the caller passes `w` for both. The
/// result term is built at `result_w` so that it has the width of the local it is
/// written to -- a term narrower than its local would make the next read of that
/// local ill-formed.
pub fn eval(op: Intrinsic, x: Var, y: Var, w: u8, signed: bool, result_w: u8) -> Option<Outcome> {
    if !is_modelled(op, w, signed) {
        return None;
    }
    // The slice shapes are answered from the length variable the *executor*
    // holds, not from an operand term, so `eval` has nothing to compute for them.
    // Routing them here rather than at a match arm keeps the two-operand `eval`
    // from ever being asked about a shape with no operands.
    if matches!(
        op,
        Intrinsic::SliceLen
            | Intrinsic::SliceIsEmpty
            | Intrinsic::SliceFirst
            | Intrinsic::SliceGet
            | Intrinsic::SliceLast
            | Intrinsic::SliceIntoIter
            | Intrinsic::SliceNext
            | Intrinsic::SliceCopied
            | Intrinsic::SliceRev
            | Intrinsic::SliceSkip
            | Intrinsic::SliceStepBy
            | Intrinsic::SliceTake
            | Intrinsic::SliceFold
            | Intrinsic::SliceMap
            | Intrinsic::SliceFilter
            | Intrinsic::SliceAll
            | Intrinsic::SliceAny
            | Intrinsic::SliceCount
            | Intrinsic::SliceSum
            | Intrinsic::SliceIterLast
            | Intrinsic::SliceNth
            | Intrinsic::SliceExtreme(_)
    ) {
        return None;
    }
    // The `Vec` methods read the length the *executor* tracks, not an operand
    // term, so `eval` has nothing to compute for them. The executor answers them
    // (see `vec_method`).
    if matches!(op, Intrinsic::VecMethod(_)) {
        return None;
    }
    // The `String` methods read the length the executor tracks, so `eval` has
    // nothing to compute. The executor answers them (see `string_method`).
    if matches!(op, Intrinsic::StringMethod(_)) {
        return None;
    }
    // The `Box` model reads the boxed value the executor stored, so `eval` has
    // nothing to compute. The executor answers it (see `box_method`).
    if matches!(op, Intrinsic::BoxMethod(_)) {
        return None;
    }
    if matches!(op, Intrinsic::MemDrop) {
        return None;
    }
    // The `Option` methods read the receiver's tag and payload from the executor's
    // stores, not from an operand term, so `eval` has nothing to compute for them
    // either. The executor answers them (see `enum_method`).
    if matches!(op, Intrinsic::OptionMethod(_)) {
        return None;
    }
    // The `for`-loop range methods read the receiver's struct fields from the
    // executor's store, not from an operand term, so `eval` has nothing to compute
    // for them either. The executor answers them (see `range_method`).
    if matches!(op, Intrinsic::Range(_)) {
        return None;
    }
    // The `?` operator's two calls read the receiver's (or residual's) enum state
    // from the executor's stores, not from an operand term, so `eval` has nothing
    // to compute for them either. The executor answers them (see `try_branch` /
    // `from_residual`).
    if matches!(op, Intrinsic::TryBranch | Intrinsic::FromResidual) {
        return None;
    }
    // `Ord::cmp` produces an `Ordering` enum, which is a discriminant/payload pair
    // rather than a single value, so `eval` has nothing to hand back. The executor
    // answers it (see `ord_cmp`).
    if matches!(op, Intrinsic::OrdCmp) {
        return None;
    }
    Some(match op {
        // The `String` length model is answered by the executor's `string_method`;
        // the early return above keeps it from reaching here.
        Intrinsic::StringMethod(_) => unreachable!("String methods are answered by the executor"),
        Intrinsic::BoxMethod(_) => unreachable!("Box methods are answered by the executor"),
        Intrinsic::MemDrop => unreachable!("the explicit drop is answered by the executor"),
        // Answered by `eval_slice` from the executor's length variable; the early
        // return above keeps them from reaching here.
        Intrinsic::SliceLen
        | Intrinsic::SliceIsEmpty
        | Intrinsic::SliceFirst
        | Intrinsic::SliceGet
        | Intrinsic::SliceLast => {
            unreachable!("slice shapes are answered from the executor's stores")
        }
        Intrinsic::SliceIntoIter
        | Intrinsic::SliceNext
        | Intrinsic::SliceCopied
        | Intrinsic::SliceRev
        | Intrinsic::SliceSkip
        | Intrinsic::SliceStepBy
        | Intrinsic::SliceTake
        | Intrinsic::SliceFold
        | Intrinsic::SliceMap
        | Intrinsic::SliceFilter
        | Intrinsic::SliceAll
        | Intrinsic::SliceAny
        | Intrinsic::SliceCount
        | Intrinsic::SliceSum
        | Intrinsic::SliceIterLast
        | Intrinsic::SliceNth
        | Intrinsic::SliceExtreme(_) => {
            unreachable!("slice iteration is answered from the executor's cursor store")
        }
        // Answered by the executor's `enum_method` from the discriminant/payload
        // stores; the early return above keeps them from reaching here.
        Intrinsic::OptionMethod(_) => {
            unreachable!("Option methods are answered from the tag and payload stores")
        }
        // Answered by the executor's `range_method` from the struct field store;
        // the early return above keeps them from reaching here.
        Intrinsic::Range(_) => {
            unreachable!("range methods are answered from the struct field store")
        }
        // Answered by the executor's `vec_method` from the length store; the early
        // return above keeps them from reaching here.
        Intrinsic::VecMethod(_) => {
            unreachable!("Vec methods are answered from the length store")
        }
        // Answered by the executor's `try_branch`/`from_residual` from the enum
        // stores; the early return above keeps them from reaching here.
        Intrinsic::TryBranch | Intrinsic::FromResidual => {
            unreachable!("the `?` operator's calls are answered from the enum stores")
        }
        // Answered by the executor's `ord_cmp` from the destination's discriminant
        // store; the early return above keeps it from reaching here.
        Intrinsic::OrdCmp => {
            unreachable!("`Ord::cmp` is answered from the discriminant store")
        }
        // The bit counts, each built at the operand's width and widened to the
        // result type. A count cannot exceed the operand width, so `w` bits hold
        // it; zero-extending to `result_w` is the promotion Rust performs (`u8`
        // -> `u32`). Building it wide here would add terms the extension throws
        // away, and for the fixed-width reading where `w == result_w` it is a
        // no-op.
        Intrinsic::Bits(kind) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            Outcome::Value(smt::truncate(bit_count(kind, x), result_w))
        }
        // A `bool` predicate. The result *is* the predicate, so there is no
        // `result_w` to read: a `bool` is one bit and the destination local's
        // type says so. The executor writes it as a `Val::Bool`, which is what
        // the `if` that consumes it reads.
        Intrinsic::Bool(kind) => Outcome::Bool(bool_pred(kind, x, y)),
        Intrinsic::Unary(family, un) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = unary_failure(un, x, w, signed)?;
            let plain = unary_result(un, x, w);
            match family {
                // The wrapped value: `0 - x` for `neg`, `if x < 0 { 0 - x } else
                // { x }` for `abs`. For `abs` the `0 - x` wraps at `MIN`, where
                // the magnitude is unrepresentable, and that wrap *is* the
                // method's answer -- so no separate `MIN` case is needed, and
                // stating one would be a second definition that could drift.
                Family::Wrapping => Outcome::Value(smt::truncate(plain, result_w)),
                // The clamp. The bound is the sign of the *overflow*, which for
                // both unary operators is the sign `-x` cannot reach: a negative
                // `x` overflowing `neg` or `abs` clamps to `MAX`, and `MIN`
                // itself is the only `x` that overflows while being negative.
                Family::Saturating => {
                    let (_, hi) = bounds(w, signed)?;
                    Outcome::Value(smt::truncate(smt::ite(fails, hi, plain), result_w))
                }
                // The `Option`: the tag is `1` exactly where the operation is
                // defined, so the `switchInt` on it takes the `Some` arm on those
                // paths and the `None` arm on the rest. It is a term, not a
                // constant, and it is what lets the payload be recorded
                // unconditionally: rustc only reads the payload inside the `Some`
                // arm, where this tag is `1`.
                Family::Checked => Outcome::Option {
                    tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
                    payload: smt::truncate(plain, result_w),
                },
                // The `(value, flag)` tuple. The flag is the *same* predicate the
                // other two families use, so they cannot disagree about what
                // "overflow" means.
                Family::Overflowing => {
                    Outcome::Tuple { value: smt::truncate(plain, result_w), overflowed: fails }
                }
            }
        }
        Intrinsic::Wrapping(bin) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let plain = plain_result(bin, x, y, signed)?;
            Outcome::Value(smt::truncate(plain, result_w))
        }
        Intrinsic::Saturating(bin) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let plain = plain_result(bin, x, y, signed)?;
            let bound = saturation_bound(bin, x, y, w, signed)?;
            let fails = failure(bin, x, y, w, signed)?;
            Outcome::Value(smt::truncate(smt::ite(fails, bound, plain), result_w))
        }
        Intrinsic::Checked(bin) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let plain = plain_result(bin, x, y, signed)?;
            let fails = failure(bin, x, y, w, signed)?;
            Outcome::Option {
                tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
                payload: smt::truncate(plain, result_w),
            }
        }
        Intrinsic::Overflowing(bin) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let plain = plain_result(bin, x, y, signed)?;
            let fails = failure(bin, x, y, w, signed)?;
            Outcome::Tuple { value: smt::truncate(plain, result_w), overflowed: fails }
        }
        // `pow`. `y` is the *exponent*, a `u32` operand, and `w` is the base's
        // width -- which is why `result_w` is not guarded here: the base and the
        // result share the method's width, so a `result_w` other than `w` would be
        // a different shape, not a wider one.
        Intrinsic::Pow(family) => {
            if result_w != w {
                return None;
            }
            let (value, fails) = pow_fold(x, y, w, signed)?;
            match family {
                Family::Wrapping => Outcome::Value(value),
                Family::Saturating => {
                    // `pow`'s magnitude is non-decreasing in the base, so an
                    // overflow can only push the result past a bound, never back
                    // inside one. `pow(0, 0)` is `1` in every family, which is why
                    // the `0^0` corner is not a failure.
                    Outcome::Value(smt::ite(fails, saturation_end(x, y, w, signed)?, value))
                }
                Family::Checked => Outcome::Option {
                    tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
                    payload: value,
                },
                Family::Overflowing => Outcome::Tuple { value, overflowed: fails },
            }
        }
        // The inherent `pow`: the same fold as the families' `pow`, but the
        // failure is a **panic** rather than a value, so it yields a
        // [`Outcome::ValueOrPanic`] (the same shape `abs` and `clamp` use).
        Intrinsic::PowPanic => {
            if result_w != w {
                return None;
            }
            let (value, fails) = pow_fold(x, y, w, signed)?;
            Outcome::ValueOrPanic { value, fails }
        }
        // The mixed-signedness additions. `y` is the addend, whose signedness is
        // the *opposite* of the method's own, and `signed` is the method's own --
        // so the direction is not carried in the shape, only read here.
        //
        // The value is one term in both directions, so only the failure and the
        // clamp depend on the direction. The clamp is where the two directions
        // genuinely differ: `u8::saturating_add_signed` clamps to the *addend's*
        // end (`MAX` for a non-negative addend, `0` for a negative one), while
        // `i8::saturating_add_unsigned` adds a non-negative count and can only run
        // off the top, so it clamps to `MAX`. Both are the addend's sign read the
        // right way round -- a non-negative addend can only take an unsigned self
        // past `MAX`, and a negative one only below `0`.
        Intrinsic::MixedAdd(family) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let plain = mixed_add_result(x, y);
            let fails = mixed_add_failure(x, y, w, signed)?;
            match family {
                Family::Wrapping => Outcome::Value(smt::truncate(plain, result_w)),
                Family::Saturating => {
                    // The high bound is the *self type's* maximum: `127` for the
                    // signed direction, `255` for the unsigned one. Taking the
                    // unsigned maximum for a signed self would clamp `i8` to
                    // `0xff`, which reads back as `-1`.
                    let (_, hi) = bounds(w, signed)?;
                    let bound = if signed {
                        // The self operand is signed and the addend unsigned, so
                        // the only way past the top is up.
                        hi
                    } else {
                        // The self operand is unsigned: a non-negative addend
                        // takes it above `MAX`, a negative one below `0`.
                        smt::ite(smt::negative(y), smt::word(0, w), hi)
                    };
                    Outcome::Value(smt::truncate(smt::ite(fails, bound, plain), result_w))
                }
                Family::Checked => Outcome::Option {
                    tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
                    payload: smt::truncate(plain, result_w),
                },
                Family::Overflowing => {
                    Outcome::Tuple { value: smt::truncate(plain, result_w), overflowed: fails }
                }
            }
        }
        // `Ord::min`/`Ord::max`: the smaller or larger operand, by the type's own
        // ordering. Total, so the result is a plain value and no failure term is
        // built. The sign selects the ordering -- `sle`/`sge` on a signed type,
        // `ule`/`uge` on an unsigned one -- and that is the *only* thing the sign
        // changes here: on a signed type `i8::MIN` is below `0`, so a `ule` would
        // return the wrong operand for every negative pair, which is a wrong value
        // rather than a weaker proof.
        Intrinsic::MinMax(kind) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            Outcome::Value(smt::truncate(min_max_result(kind, x, y, signed), result_w))
        }
        // The `PartialEq`/`PartialOrd` comparisons: the trait spelling of the six
        // operators. The value is one comparison at the operands' width and sign,
        // which is exactly the term the operators themselves build, so a method
        // call and its operator form cannot disagree. The result is a `bool`, so
        // no `result_w` is read.
        Intrinsic::Cmp(kind) => Outcome::Bool(cmp_pred(kind, x, y, signed)),
        // A widening (or same-width) conversion. The operand *is* the source, so
        // its width and signedness are `w` and `signed`, and the destination is
        // `result_w`. The value is the source extended by its own signedness -- the
        // same rule the executor's `as`-cast uses, so a conversion and a cast of one
        // shape build one term. A destination narrower than the source is refused: a
        // real integer `From` never narrows, so a narrowing call is not the method
        // this model knows, and truncating it would be a guess at a conversion
        // `core` never performs. A same-width destination is `core`'s reflexive
        // `impl<T> From<T> for T`, and the extension leaves the source unchanged.
        Intrinsic::Conversion(_) => {
            if result_w < w {
                return None;
            }
            Outcome::Value(convert_value(x, signed, result_w))
        }
        // The inherent `abs`. The value is the same `unary_result` the families'
        // `abs` uses, and the failure is the same `MIN` predicate `unary_failure`
        // computes for them -- so the four spellings cannot disagree about what
        // `abs` is. The difference is only in what the failure *means*: here it
        // is a panic the executor must discharge, not a value or a flag.
        Intrinsic::Abs => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = unary_failure(UnOp::Abs, x, w, signed)?;
            Outcome::ValueOrPanic {
                value: smt::truncate(unary_result(UnOp::Abs, x, w), result_w),
                fails,
            }
        }
        // The inherent `unsigned_abs`. Its value is the *same* `unary_result` the
        // families' `abs` uses -- `0 - x` where the operand is negative, `x`
        // otherwise -- but read as an unsigned value with no failure: the
        // truncating subtraction is exactly the magnitude even at `MIN` (where the
        // signed `abs` is the value that does not fit). It is a plain value, so the
        // executor labels the result unsigned.
        Intrinsic::UnsignedAbs => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            Outcome::Value(smt::truncate(unary_result(UnOp::Abs, x, w), result_w))
        }
        // The same-width signedness re-interpretation: the value is the operand
        // unchanged, and only the *result type* differs -- which the executor
        // reads from the call's destination type, not from this term. So the model
        // returns the operand at the destination width (a same-width cast is the
        // identity; `result_w == w` for every real call).
        Intrinsic::SignednessCast => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            Outcome::Value(smt::truncate(x, result_w))
        }
        // `abs_diff`: `|x - y|`, computed at one bit of headroom so the
        // subtraction cannot wrap, then narrowed back. The result is the *unsigned*
        // magnitude -- `i8::abs_diff(-128, 127)` is `255` -- so it is written as an
        // unsigned value whatever the operands' sign.
        Intrinsic::AbsDiff => {
            if w == 0 || w > 63 {
                return None;
            }
            // Both operands widen by their *own* sign to `w + 1` bits, which holds
            // the true difference: an unsigned `[0, 2^w)` and a signed
            // `[-2^(w-1), 2^(w-1))` both have a difference in `(-2^w, 2^w)`, and
            // that range is exactly a *signed* `w + 1`-bit value. So the sign test
            // is `slt` in both cases -- reading an unsigned difference as unsigned
            // would take the wrapped value for a negative one (`0 - 1` at eight
            // bits is `255`, not `-1`), which is the bug this comment prevents.
            let wide = w + 1;
            let diff = smt::sub(
                if signed { smt::sign_extend(x, wide) } else { smt::truncate(x, wide) },
                if signed { smt::sign_extend(y, wide) } else { smt::truncate(y, wide) },
            );
            let mag = smt::ite(
                smt::slt(diff, smt::word(0, wide)),
                smt::sub(smt::word(0, wide), diff),
                diff,
            );
            Outcome::Value(smt::truncate(mag, w))
        }
        // A rotation by a `u32` amount. `core` reduces the amount modulo the width,
        // so the model does the same: the two directions are each a shift by the
        // amount OR its complement shifted the other way, and the amount is masked
        // to `log2(w)` bits so `rotate_left(x, w)` is `x` rather than a shift by the
        // full width. The rotation is total, so there is no failure predicate.
        Intrinsic::Rotate(kind) => {
            if w == 0 || w > 64 {
                return None;
            }
            Outcome::Value(rotate(x, y, w, kind))
        }
        // The wrapping shifts: the same modulo-width amount a rotation reduces to,
        // then a shift. `wrapping_shr` fills from the sign bit on a signed type
        // (arithmetic) and with zeros on an unsigned one (logical), so the sign
        // decides the engine's shift kind.
        Intrinsic::WrappingShift(kind) => {
            if w == 0 || w > 64 {
                return None;
            }
            Outcome::Value(wrapping_shift(x, y, w, signed, kind))
        }
        // `signum`: `-1`, `0` or `1`. The two comparisons are the engine's signed
        // ones, so `MIN` is below zero; `-1` is the all-ones pattern at `w` bits.
        Intrinsic::Signum => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let zero = smt::word(0, w);
            let minus_one = smt::all_ones(w);
            let one = smt::word(1, w);
            let v = smt::ite(smt::slt(x, zero), minus_one, smt::ite(smt::sgt(x, zero), one, zero));
            Outcome::Value(smt::truncate(v, result_w))
        }
        // `div_euclid`: `q = a / b`, adjusted up when the remainder is negative.
        // The *value* is built from the signed divider; the panics (`b == 0`,
        // `MIN / -1`) are exactly the plain `/` failure predicate, so they are
        // reported the same way `abs`'s overflow is -- a reachable-failure
        // obligation -- rather than silently assumed away. On an *unsigned*
        // receiver the remainder is never negative, so the Euclidean quotient is
        // the truncating one -- the plain unsigned divider, whose only panic is a
        // zero divisor.
        Intrinsic::DivEuclid => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = failure(BinOp::Div, x, y, w, signed)?;
            let value = if signed { div_euclid_value(x, y, w) } else { smt::udiv(x, y) };
            Outcome::ValueOrPanic { value: smt::truncate(value, result_w), fails }
        }
        // `rem_euclid`: `r = a % b`, adjusted by `+ |b|` when negative. Same
        // totality note as `div_euclid`, and on an unsigned receiver the remainder
        // is already in `0..|b|`, so it is the plain unsigned remainder.
        Intrinsic::RemEuclid => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = failure(BinOp::Rem, x, y, w, signed)?;
            let value = if signed { rem_euclid_value(x, y, w) } else { smt::urem(x, y) };
            Outcome::ValueOrPanic { value: smt::truncate(value, result_w), fails }
        }
        // `div_ceil`: `q = a / b` rounded up when the remainder is nonzero.
        // Unsigned-only, so the plain unsigned divider is exact and the only panic
        // is a zero divisor.
        Intrinsic::DivCeil => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = failure(BinOp::Div, x, y, w, signed)?;
            Outcome::ValueOrPanic { value: smt::truncate(div_ceil_value(x, y, w), result_w), fails }
        }
        // `midpoint`: `(a + b) / 2` rounded toward zero, without the overflow the
        // sum would have. Total -- the whole point of the method -- so a plain
        // value, built by [`midpoint`] without ever forming `a + b` at `w` bits.
        Intrinsic::Midpoint => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            Outcome::Value(smt::truncate(midpoint(x, y, w, signed), result_w))
        }
        // `next_multiple_of`: the smallest multiple of `b` that is `>= a`. The
        // value is `a + (b - a % b) % b`; the *failure* is a zero divisor or an
        // overflow, both reported as a reachable-panic obligation. `a % b` and the
        // adjustment are built at `w` bits, and the addition is the wrapped one --
        // the wrap is exactly the overflow the panic predicate reports, so the
        // value the model carries on the failing path is the wrapped sum, which is
        // never read on a live path.
        Intrinsic::NextMultipleOf => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = next_multiple_fails(x, y);
            Outcome::ValueOrPanic {
                value: smt::truncate(next_multiple_value(x, y), result_w),
                fails,
            }
        }
        // `checked_next_multiple_of`: the same value and the same failure
        // condition as the plain method, as an `Option`. The tag is a *term* --
        // `1` where the value fits, `0` where the plain call would panic -- so the
        // `switchInt` that consumes it takes the right arm on each path, exactly
        // as the other `checked_*` tags do. The tag is built at the *operand*
        // width, not `result_w`, because the two-operand call path passes `result_w
        // == w` but the tag's own width must follow the operand regardless.
        Intrinsic::CheckedNextMultipleOf => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = next_multiple_fails(x, y);
            Outcome::Option {
                tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
                payload: smt::truncate(next_multiple_value(x, y), result_w),
            }
        }
        // `ilog2`/`ilog10`: the integer logarithm. The value is built at `w` bits
        // and zero-extended to `result_w` (the method returns a `u32`). Both panic
        // on a non-positive argument, so the outcome is a value-or-panic.
        Intrinsic::Ilog(kind) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = ilog_fails(x, signed);
            Outcome::ValueOrPanic { value: smt::truncate(ilog_value(kind, x, w), result_w), fails }
        }
        // `checked_ilog2`/`checked_ilog10`: the same value and the same failure
        // condition as the plain logarithm, as an `Option`. The tag is a *term*
        // -- `1` where the operand is positive, `0` where the plain call would
        // panic -- built at the *operand* width, exactly as the other `checked_*`
        // tags are. The payload is the `u32` index, zero-extended to `result_w`
        // like the plain form's value.
        Intrinsic::CheckedIlog(kind) => {
            if result_w == 0 || result_w > 64 {
                return None;
            }
            let fails = ilog_fails(x, signed);
            Outcome::Option {
                tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
                payload: smt::truncate(ilog_value(kind, x, w), result_w),
            }
        }
        // `next_power_of_two`: the smallest power of two `>= x`. Unsigned-only. The
        // value is the smear-and-add, which is total at `w` bits; the failure is a
        // rounding that wrapped to `0`, and `x == 0` is excluded because there the
        // value legitimately *is* the wrapped-looking `1` (the add carried, but the
        // answer fits). The result is the operand's own width, so `result_w` must
        // equal `w`.
        Intrinsic::NextPowerOfTwo => {
            if result_w != w {
                return None;
            }
            Outcome::ValueOrPanic {
                value: next_power_of_two_value(x, w),
                fails: next_power_of_two_fails(x, w),
            }
        }
        // `checked_next_power_of_two`: the same value and the same condition, as an
        // `Option`. The tag is a *term* -- `1` where the value fits, `0` where it
        // does not -- so the `switchInt` that consumes it takes the right arm on
        // each path, exactly as `checked_*`'s tag does.
        Intrinsic::CheckedNextPowerOfTwo => {
            if result_w != w {
                return None;
            }
            let fails = next_power_of_two_fails(x, w);
            Outcome::Option {
                tag: smt::ite(fails, smt::word(0, w), smt::word(1, w)),
                payload: next_power_of_two_value(x, w),
            }
        }
        // The byte permutations and orderings: pure moves, so the result has the
        // operand's own width and sign. Each is its own total expression.
        Intrinsic::BitReverse => Outcome::Value(smt::truncate(bit_reverse(x), result_w)),
        Intrinsic::ByteSwap => Outcome::Value(smt::truncate(byte_swap(x, w), result_w)),
        Intrinsic::ByteOrder(kind) => {
            Outcome::Value(smt::truncate(byte_order_value(x, w, kind), result_w))
        }
        Intrinsic::AsciiCase(kind) => {
            Outcome::Value(smt::truncate(ascii_case_value(x, kind), result_w))
        }
        // `Ord::clamp` is three-operand and is evaluated by [`clamp`] rather than
        // here, because `eval` reads exactly two operands. Reaching this arm means
        // a caller used `eval` for a shape it does not serve.
        Intrinsic::Clamp => return None,
    })
}
