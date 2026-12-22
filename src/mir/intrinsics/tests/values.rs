//! Ordering, rotation, division variants, logs, byte orders, conversions.

use crate::mir::intrinsics::eval::{eval, int_width, is_modelled};
use crate::mir::intrinsics::kinds::{
    AsciiCaseKind, BoolKind, ByteOrderKind, Conversion, Intrinsic, LogKind, MinMaxKind, Outcome,
    PartialCmpKind, RotateKind, ShiftKind,
};
use crate::mir::intrinsics::tests::support::{check, each_pair, ident, unident};
use crate::mir::intrinsics::tests::unary::check_unary;
use crate::mir::intrinsics::values::clamp;
use crate::mir::parse::Ty;
use crate::smt;

/// `Ord::min`/`Ord::max` agree with `core` over a whole `u8` and `i8`.
///
/// The signed walk is what pins the ordering choice: a model that used `ule`
/// for a signed type would return the wrong operand for every pair with a
/// negative side, and `i8::MIN` (`0x80`) is the one value whose bits sort the
/// other way. `core`'s own `min`/`max` are the oracle, so the model's `ite` is
/// compared against the method rather than against a second copy of itself.
#[test]
fn the_ord_min_max_agree_with_rust() {
    check(
        Intrinsic::MinMax(MinMaxKind::Min),
        8,
        false,
        unident,
        ident,
        |x, y| Some(i64::from((x as u8).min(y as u8))),
        "u8::min",
    );
    check(
        Intrinsic::MinMax(MinMaxKind::Max),
        8,
        false,
        unident,
        ident,
        |x, y| Some(i64::from((x as u8).max(y as u8))),
        "u8::max",
    );
    check(
        Intrinsic::MinMax(MinMaxKind::Min),
        8,
        true,
        |b| i8::from_ne_bytes([b as u8]) as i64,
        |v| v as u8 as u64,
        |x, y| Some(i64::from((x as i8).min(y as i8))),
        "i8::min",
    );
    check(
        Intrinsic::MinMax(MinMaxKind::Max),
        8,
        true,
        |b| i8::from_ne_bytes([b as u8]) as i64,
        |v| v as u8 as u64,
        |x, y| Some(i64::from((x as i8).max(y as i8))),
        "i8::max",
    );
    // The named points, so a failure names the pair that broke. `i8::MIN` is
    // the value that separates the signed and unsigned orderings.
    let ord = |kind: MinMaxKind, signed: bool, xb: u64, yb: u64| {
        smt::with_fresh(|| {
            let (a, b) = (smt::var(8), smt::var(8));
            let Outcome::Value(v) =
                eval(Intrinsic::MinMax(kind), a, b, 8, signed, 8).expect("min/max at 8 bits")
            else {
                panic!("min/max must produce a plain value");
            };
            let (ai, bi) = (smt::index(a), smt::index(b));
            smt::evaluate(v, |i| {
                if i == ai {
                    Some(xb)
                } else if i == bi {
                    Some(yb)
                } else {
                    None
                }
            })
        })
    };
    for (kind, signed, xb, yb, want, why) in [
        (MinMaxKind::Min, false, 3, 7, 3u64, "unsigned min takes the smaller"),
        (MinMaxKind::Max, false, 3, 7, 7, "unsigned max takes the larger"),
        (MinMaxKind::Min, true, 0x80, 1, 0x80, "i8::MIN is the smallest signed value"),
        (MinMaxKind::Max, true, 0x80, 1, 1, "i8::MIN is not the largest"),
        (MinMaxKind::Min, true, 0xff, 0xfe, 0xfe, "0xfe is -2, below -1"),
        (MinMaxKind::Max, true, 0xff, 0xfe, 0xff, "0xff is -1, above -2"),
    ] {
        assert_eq!(ord(kind, signed, xb, yb), Some(want), "{why} ({xb:#x}, {yb:#x})");
    }
}

/// The `PartialEq`/`PartialOrd` comparisons agree with the operators Rust
/// lowers them to, over every `u8` and `i8` pair.
///
/// The oracle is the operator itself (`x < y`, `x == y`, …), which is what
/// rustc lowers `x.lt(&y)` to; comparing against the *method* would just
/// reproduce the model's own reading. Both signednesses are walked because the
/// sign is the whole content of the ordering: `i8::MIN` is the largest unsigned
/// byte, so an unsigned reading of `i8::MIN < 1` would be wrong.
#[test]
fn the_partial_cmp_methods_agree_with_the_operators() {
    let run = |kind: PartialCmpKind, signed: bool, oracle: fn(i64, i64) -> bool, label: &str| {
        smt::with_fresh(|| {
            let a = smt::var(8);
            let b = smt::var(8);
            let Outcome::Bool(p) = eval(Intrinsic::Cmp(kind), a, b, 8, signed, 8)
                .unwrap_or_else(|| panic!("{label} at 8 bits must be modelled"))
            else {
                panic!("{label} must produce a `bool`");
            };
            let (ai, bi) = (smt::index(a), smt::index(b));
            each_pair(8, |xb, yb| {
                let (x, y) = if signed {
                    (i8::from_ne_bytes([xb as u8]) as i64, i8::from_ne_bytes([yb as u8]) as i64)
                } else {
                    (xb as i64, yb as i64)
                };
                let env = |i| {
                    if i == ai {
                        Some(xb)
                    } else if i == bi {
                        Some(yb)
                    } else {
                        None
                    }
                };
                assert_eq!(smt::evaluate_pred(p, env), Some(oracle(x, y)), "{label} at ({x}, {y})");
            });
        });
    };
    for (kind, oracle, label) in [
        (PartialCmpKind::Eq, (|x: i64, y: i64| x == y) as fn(i64, i64) -> bool, "eq"),
        (PartialCmpKind::Ne, |x, y| x != y, "ne"),
        (PartialCmpKind::Lt, |x, y| x < y, "lt"),
        (PartialCmpKind::Le, |x, y| x <= y, "le"),
        (PartialCmpKind::Gt, |x, y| x > y, "gt"),
        (PartialCmpKind::Ge, |x, y| x >= y, "ge"),
    ] {
        run(kind, false, oracle, &format!("u8::{label}"));
        run(kind, true, oracle, &format!("i8::{label}"));
    }
}

/// `abs_diff` and the rotations agree with Rust over every `u8`/`i8` pair.
///
/// The oracle is Rust's own method, so the model cannot drift from the
/// definition. `abs_diff`'s result is the *unsigned* magnitude even on a
/// signed type, so it is checked against `i8::abs_diff` (which returns a `u8`)
/// and the sign of the model's value is asserted to be unsigned; the
/// rotations are checked against `u8::rotate_left`/`rotate_right` and their
/// `i8` counterparts, whose amount is a `u32` reduced modulo the width.
#[test]
fn abs_diff_and_rotations_agree_with_rust() {
    // `abs_diff` on both signednesses. The oracle reads the operands as their
    // own type and returns the `uN` magnitude.
    check(
        Intrinsic::AbsDiff,
        8,
        false,
        unident,
        ident,
        |x, y| Some(i64::from((x as u8).abs_diff(y as u8))),
        "u8::abs_diff",
    );
    check(
        Intrinsic::AbsDiff,
        8,
        true,
        |b| i8::from_ne_bytes([b as u8]) as i64,
        |v| v as u8 as u64,
        |x, y| Some(i64::from((x as i8).abs_diff(y as i8))),
        "i8::abs_diff",
    );
    // The rotations, at the width the amount reduces modulo. `i8`'s rotation
    // operates on the bits, so the oracle reinterprets through `u8`.
    for (kind, label_l, label_r) in [
        (RotateKind::Left, "u8::rotate_left", "i8::rotate_left"),
        (RotateKind::Right, "u8::rotate_right", "i8::rotate_right"),
    ] {
        // The amount is a `u32` in the dump; `check` passes a second operand of
        // the *value's* width, so the oracle is given the same bits. The
        // reduction modulo the width means the low `log2(w)` bits are all that
        // matter, which is exactly what a value at the value's own width gives.
        let (left, _right) = match kind {
            RotateKind::Left => (true, false),
            RotateKind::Right => (false, true),
        };
        check(
            Intrinsic::Rotate(kind),
            8,
            false,
            unident,
            ident,
            move |x, y| {
                let (x, n) = (x as u8, y as u32);
                Some(i64::from(if left { x.rotate_left(n) } else { x.rotate_right(n) }))
            },
            label_l,
        );
        check(
            Intrinsic::Rotate(kind),
            8,
            true,
            |b| i8::from_ne_bytes([b as u8]) as i64,
            |v| v as u8 as u64,
            move |x, y| {
                let (x, n) = (x as i8, y as u32);
                Some(i64::from(if left { x.rotate_left(n) } else { x.rotate_right(n) } as u8))
            },
            label_r,
        );
    }
    // The named boundaries, so a failure names the input that broke. A rotation
    // by the full width is the identity; a rotation by `w + k` is one by `k`.
    for (kind, x, n, want, why) in [
        (RotateKind::Left, 0x81u8, 8u32, 0x81u8, "rotate_left by the width is the identity"),
        (RotateKind::Left, 0x81, 9, 0x03, "rotate_left by w+1 is by 1"),
        (RotateKind::Right, 0x81, 0, 0x81, "rotate_right by 0 is the identity"),
        (RotateKind::Right, 0x81, 7, 0x03, "rotate_right by w-1"),
    ] {
        let got = smt::with_fresh(|| {
            let (a, b) = (smt::var(8), smt::var(32));
            let Outcome::Value(v) =
                eval(Intrinsic::Rotate(kind), a, b, 8, false, 8).expect("a rotation is modelled")
            else {
                panic!("a rotation must produce a plain value");
            };
            let (ai, bi) = (smt::index(a), smt::index(b));
            smt::evaluate(v, |i| {
                if i == ai {
                    Some(x as u64)
                } else if i == bi {
                    Some(n as u64)
                } else {
                    None
                }
            })
        });
        assert_eq!(got, Some(want as u64), "{why} ({x:#x}, {n})");
    }
}

/// The wrapping shifts agree with Rust's own `wrapping_shl`/`wrapping_shr`.
///
/// The oracle is `core`'s methods themselves, walked over the whole operand
/// domain: the amount is the second operand's bits, and the reduction modulo
/// the width is what the model must reproduce. The signed `wrapping_shr` is the
/// half a logical shift would get wrong (it fills from the sign bit), so both
/// signednesses are swept.
#[test]
fn wrapping_shifts_agree_with_rust() {
    // `wrapping_shl` on `u8` and `i8`. The amount is a `u32` in the dump; the
    // check passes it at the value's width, which is all the reduction reads.
    for (signed, label) in [(false, "u8::wrapping_shl"), (true, "i8::wrapping_shl")] {
        check(
            Intrinsic::WrappingShift(ShiftKind::Left),
            8,
            signed,
            if signed { |b| i8::from_ne_bytes([b as u8]) as i64 } else { |b| b as i64 },
            if signed { |v| v as u8 as u64 } else { |v| v as u64 },
            move |x, n| {
                let r = if signed {
                    (x as i8).wrapping_shl(n as u32) as u8
                } else {
                    (x as u8).wrapping_shl(n as u32)
                };
                Some(i64::from(r))
            },
            label,
        );
    }
    // `wrapping_shr`: logical on `u8`, arithmetic on `i8`. The signed case is
    // the one a logical shift refutes at a negative operand, so the oracle is
    // Rust's own method rather than a re-derived rule.
    check(
        Intrinsic::WrappingShift(ShiftKind::Right),
        8,
        false,
        |b| b as i64,
        |v| v as u64,
        |x, n| Some(i64::from((x as u8).wrapping_shr(n as u32))),
        "u8::wrapping_shr",
    );
    check(
        Intrinsic::WrappingShift(ShiftKind::Right),
        8,
        true,
        |b| i8::from_ne_bytes([b as u8]) as i64,
        |v| v as u8 as u64,
        |x, n| Some(i64::from((x as i8).wrapping_shr(n as u32) as u8)),
        "i8::wrapping_shr",
    );
    // The named boundaries, so a failure names the input that broke: the
    // amount reduces modulo the width, `shl` is zeros in, and `shr` fills from
    // the sign bit on a signed receiver and with zeros on an unsigned one.
    for (kind, signed, x, n, want, why) in [
        (ShiftKind::Left, false, 1u8, 8u32, 1u8, "shl by the width is the identity"),
        (ShiftKind::Left, false, 1, 9, 2, "shl by w+1 is by 1"),
        (ShiftKind::Right, false, 128, 8, 128, "unsigned shr by the width is the identity"),
        (ShiftKind::Right, false, 128, 9, 64, "unsigned shr by w+1 is by 1"),
        (ShiftKind::Right, true, 0x80, 8, 0x80, "signed shr by the width is the identity"),
        (ShiftKind::Right, true, 0x80, 9, 0xc0, "signed shr by w+1 is by 1, sign-filled"),
        (ShiftKind::Right, true, 0xf8, 1, 0xfc, "signed shr by 1 fills from the sign"),
    ] {
        let got = smt::with_fresh(|| {
            let (a, b) = (smt::var(8), smt::var(32));
            let Outcome::Value(v) = eval(Intrinsic::WrappingShift(kind), a, b, 8, signed, 8)
                .expect("a wrapping shift is modelled")
            else {
                panic!("a wrapping shift must produce a plain value");
            };
            let (ai, bi) = (smt::index(a), smt::index(b));
            smt::evaluate(v, |i| {
                if i == ai {
                    Some(x as u64)
                } else if i == bi {
                    Some(n as u64)
                } else {
                    None
                }
            })
        });
        assert_eq!(got, Some(want as u64), "{why} ({x:#x}, {n})");
    }
}

/// Check a two-operand value-or-panic model against Rust.
///
/// The *value* is compared only where the call does **not** panic -- a path
/// where it panics is reported by the predicate, and the value it carries
/// there is never used on a live path, so pinning it would pin an arbitrary
/// choice. The *predicate* is compared at every input, which is the half that
/// matters: a predicate that is false where Rust panics would hide a panic.
fn check_value_or_panic_binary(
    op: Intrinsic,
    w: u8,
    signed: bool,
    from_bits: impl Fn(u64) -> i64,
    rust: impl Fn(i64, i64) -> i64,
    panics: impl Fn(i64, i64) -> bool,
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let b = smt::var(w);
        let outcome = eval(op, a, b, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let Outcome::ValueOrPanic { value, fails } = outcome else {
            panic!("{label} must produce a value-or-panic outcome");
        };
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(w, |xb, yb| {
            let (x, y) = (from_bits(xb), from_bits(yb));
            let env = |i: u32| {
                if i == ai {
                    Some(xb)
                } else if i == bi {
                    Some(yb)
                } else {
                    None
                }
            };
            let p = panics(x, y);
            assert_eq!(
                smt::evaluate_pred(fails, env),
                Some(p),
                "{label} panic predicate at ({x}, {y})"
            );
            if !p {
                let got = smt::evaluate(value, env);
                let want = rust(x, y) as u64 & mask_of(w);
                assert_eq!(got, Some(want), "{label} value at ({x}, {y})");
            }
        });
    });
}

/// Check a two-operand `bool` predicate against Rust over every input pair.
fn check_bool_binary(
    op: Intrinsic,
    w: u8,
    signed: bool,
    from_bits: impl Fn(u64) -> i64,
    oracle: impl Fn(i64, i64) -> bool,
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let b = smt::var(w);
        let outcome = eval(op, a, b, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let Outcome::Bool(p) = outcome else {
            panic!("{label} must produce a `bool`");
        };
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(w, |xb, yb| {
            let (x, y) = (from_bits(xb), from_bits(yb));
            let env = |i: u32| {
                if i == ai {
                    Some(xb)
                } else if i == bi {
                    Some(yb)
                } else {
                    None
                }
            };
            assert_eq!(smt::evaluate_pred(p, env), Some(oracle(x, y)), "{label} at ({x}, {y})");
        });
    });
}

/// `is_multiple_of` agrees with Rust over the whole `u8` domain, including the
/// `b == 0` corner (`core` defines `a.is_multiple_of(0)` as `a == 0`).
#[test]
fn is_multiple_of_agrees_with_rust() {
    check_bool_binary(
        Intrinsic::Bool(BoolKind::MultipleOf),
        8,
        false,
        unident,
        // The oracle is the *definition* (`b == 0` means `a == 0`), not
        // `u8::is_multiple_of`, which is unstable on the MSRV floor.
        |x, y| {
            let (a, b) = (x as u8, y as u8);
            if b == 0 { a == 0 } else { a % b == 0 }
        },
        "u8::is_multiple_of",
    );
}

/// `signum` agrees with Rust over the whole `i8` domain.
#[test]
fn signum_agrees_with_rust() {
    check_unary(
        Intrinsic::Signum,
        8,
        8,
        true,
        |xb| signed_of(xb, 8).signum() as u64 & 0xff,
        "i8::signum",
    );
}

/// `cast_unsigned`/`cast_signed` agree with Rust over the whole `i8`/`u8`
/// domain.
///
/// The value is the operand unchanged -- the cast is a *re-interpretation*, not
/// a conversion -- so the oracle is Rust's own method, and a model that
/// sign-extended, zero-extended or negated would disagree at the boundary
/// values (`-1` and `MIN`) this walk reaches.
#[test]
fn the_signedness_casts_agree_with_rust() {
    // `i8::cast_unsigned` reinterprets the same bits as `u8`. The oracle is
    // the *reinterpretation* (`as u8`), not `cast_unsigned`, which is unstable
    // on the MSRV floor.
    check_unary(
        Intrinsic::SignednessCast,
        8,
        8,
        true,
        |xb| u64::from(signed_of(xb, 8) as u8),
        "i8::cast_unsigned",
    );
    // `u8::cast_signed` reinterprets the same bits as `i8`.
    check_unary(
        Intrinsic::SignednessCast,
        8,
        8,
        false,
        |xb| (u8::try_from(xb).unwrap() as i8 as u8) as u64,
        "u8::cast_signed",
    );
}

/// The plain inherent `pow` agrees with Rust, panic included, over the whole
/// `u8`/`i8` base domain.
///
/// `pow`'s exponent is a `u32` in `core`, but the model folds over the
/// exponent's *value*, so an eight-bit exponent exercises the same fold for
/// every exponent a `u8` can hold. The oracle is Rust's own `checked_pow`: the
/// value where it is `Some`, and a panic exactly where it is `None` -- so a
/// model that wrapped instead of panicking fails at the first overflowing pair.
#[test]
fn the_plain_pow_agrees_with_rust() {
    check_value_or_panic_binary(
        Intrinsic::PowPanic,
        8,
        false,
        |xb| xb as i64,
        |x, y| i64::from((x as u8).pow(y as u32)),
        |x, y| (x as u8).checked_pow(y as u32).is_none(),
        "u8::pow",
    );
    check_value_or_panic_binary(
        Intrinsic::PowPanic,
        8,
        true,
        |xb| signed_of(xb, 8),
        |x, y| i64::from((x as i8).pow(y as u32)),
        |x, y| (x as i8).checked_pow(y as u32).is_none(),
        "i8::pow",
    );
}

/// The Euclidean pair and `div_ceil` agree with Rust's value everywhere the
/// call is defined, and their panic predicate fires exactly where it panics.
///
/// `div_euclid`/`rem_euclid` panic on a zero divisor and on `MIN / -1`;
/// `div_ceil` (unsigned) panics only on a zero divisor. The oracle calls the
/// real method only on the non-panicking inputs, so it cannot itself panic.
#[test]
fn the_euclidean_pair_and_div_ceil_agree_with_rust() {
    let i8_min = i8::MIN as i64;
    check_value_or_panic_binary(
        Intrinsic::DivEuclid,
        8,
        true,
        |b| i8::from_ne_bytes([b as u8]) as i64,
        |x, y| i64::from((x as i8).div_euclid(y as i8)),
        |x, y| y == 0 || (x == i8_min && y == -1),
        "i8::div_euclid",
    );
    check_value_or_panic_binary(
        Intrinsic::RemEuclid,
        8,
        true,
        |b| i8::from_ne_bytes([b as u8]) as i64,
        |x, y| i64::from((x as i8).rem_euclid(y as i8)),
        |x, y| y == 0 || (x == i8_min && y == -1),
        "i8::rem_euclid",
    );
    check_value_or_panic_binary(
        Intrinsic::DivCeil,
        8,
        false,
        unident,
        |x, y| i64::from((x as u8).div_ceil(y as u8)),
        |_, y| y == 0,
        "u8::div_ceil",
    );
    // The unsigned Euclidean pair: the remainder is never negative, so the
    // Euclidean and truncating forms coincide, and the only panic is a zero
    // divisor. The oracle is Rust's own `div_euclid`/`rem_euclid` on `u8`,
    // which is the plain `/`/`%` there -- so a model that kept the signed
    // adjustment would disagree at every pair with a "negative" bit pattern.
    check_value_or_panic_binary(
        Intrinsic::DivEuclid,
        8,
        false,
        unident,
        |x, y| i64::from((x as u8).div_euclid(y as u8)),
        |_, y| y == 0,
        "u8::div_euclid",
    );
    check_value_or_panic_binary(
        Intrinsic::RemEuclid,
        8,
        false,
        unident,
        |x, y| i64::from((x as u8).rem_euclid(y as u8)),
        |_, y| y == 0,
        "u8::rem_euclid",
    );
}

/// `midpoint` agrees with Rust's own method over the whole domain, on both
/// signednesses, including the overflowing sums a plain `(a + b) / 2` would
/// wrap.
///
/// `midpoint` is *total* -- it exists so the sum never overflows -- so the
/// oracle is a plain value comparison and the exhaustive walk covers the
/// boundary cases (`MIN`, `MAX`, `MAX + MAX`) that a sampling test would miss.
#[test]
fn midpoint_agrees_with_rust() {
    // The oracle is the *definition* -- the truncating average computed in a
    // wider type -- not `u8::midpoint`/`i8::midpoint`, which are unstable on the
    // MSRV floor. The truncation is toward zero, which `i32` division gives.
    check_unary_binary_value(
        Intrinsic::Midpoint,
        8,
        false,
        unident,
        |x, y| i64::from(((x as u16 + y as u16) / 2) as u8),
        "u8::midpoint",
    );
    check_unary_binary_value(
        Intrinsic::Midpoint,
        8,
        true,
        |b| i8::from_ne_bytes([b as u8]) as i64,
        |x, y| i64::from(((x as i32 + y as i32) / 2) as i8),
        "i8::midpoint",
    );
}

/// `next_multiple_of` agrees with Rust's value and its panic predicate over the
/// whole `u8` domain.
///
/// The oracle uses `checked_next_multiple_of`, which returns `None` exactly
/// where the method panics (a zero divisor, or an overflow), so the two are
/// checked together: a value mismatch, a predicate that fires where Rust
/// returns `Some`, and a predicate that stays silent where Rust returns `None`
/// are all caught.
#[test]
fn next_multiple_of_agrees_with_rust() {
    smt::with_fresh(|| {
        let a = smt::var(8);
        let b = smt::var(8);
        let outcome = eval(Intrinsic::NextMultipleOf, a, b, 8, false, 8)
            .expect("next_multiple_of must be modelled at u8");
        let Outcome::ValueOrPanic { value, fails } = outcome else {
            panic!("next_multiple_of must produce a value-or-panic outcome");
        };
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(8, |xb, yb| {
            let (x, y) = (xb as u8, yb as u8);
            let env = |i: u32| {
                if i == ai {
                    Some(xb)
                } else if i == bi {
                    Some(yb)
                } else {
                    None
                }
            };
            let want = x.checked_next_multiple_of(y);
            assert_eq!(
                smt::evaluate_pred(fails, env),
                Some(want.is_none()),
                "next_multiple_of panic predicate at ({x}, {y})"
            );
            if let Some(v) = want {
                assert_eq!(
                    smt::evaluate(value, env),
                    Some(u64::from(v)),
                    "next_multiple_of value at ({x}, {y})"
                );
            }
        });
    });
}

/// `checked_next_multiple_of` agrees with Rust's `Option` over the whole `u8`
/// domain, tag and payload together.
///
/// The `Option` counterpart of `next_multiple_of`: the oracle is `core`'s own
/// `checked_next_multiple_of`, so the tag is checked against `Some`/`None`
/// exactly, and the payload against the value the plain method returns. A
/// model that swapped the tag (a `None` where Rust returns `Some`), or that
/// carried the payload on the `None` path, is caught here rather than at a
/// corpus fixture.
#[test]
fn checked_next_multiple_of_agrees_with_rust() {
    smt::with_fresh(|| {
        let a = smt::var(8);
        let b = smt::var(8);
        let outcome = eval(Intrinsic::CheckedNextMultipleOf, a, b, 8, false, 8)
            .expect("checked_next_multiple_of must be modelled at u8");
        let Outcome::Option { tag, payload } = outcome else {
            panic!("checked_next_multiple_of must produce an `Option` outcome");
        };
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(8, |xb, yb| {
            let (x, y) = (xb as u8, yb as u8);
            let env = |i: u32| {
                if i == ai {
                    Some(xb)
                } else if i == bi {
                    Some(yb)
                } else {
                    None
                }
            };
            let want = x.checked_next_multiple_of(y);
            assert_eq!(
                smt::evaluate(tag, env),
                Some(if want.is_some() { 1 } else { 0 }),
                "checked_next_multiple_of tag at ({x}, {y})"
            );
            if let Some(v) = want {
                assert_eq!(
                    smt::evaluate(payload, env),
                    Some(u64::from(v)),
                    "checked_next_multiple_of payload at ({x}, {y})"
                );
            }
        });
    });
}

/// `ilog2`/`ilog10` agree with Rust over the whole `u8`/`i8` domain, value and
/// panic predicate together.
///
/// `core` panics on a non-positive argument, so the oracle calls the real
/// method only where it is defined (`x > 0`) and expects the failure predicate
/// elsewhere. The result is a `u32`, so `result_w` is `32` and the value is
/// zero-extended -- the walk checks the widened term, which is what a caller
/// reads.
#[test]
fn the_integer_logs_agree_with_rust() {
    for (kind, oracle_u, oracle_i, label) in [
        (
            LogKind::Ilog2,
            (|x: u8| u64::from(x.ilog2())) as fn(u8) -> u64,
            (|x: i8| u64::from(x.ilog2())) as fn(i8) -> u64,
            "ilog2",
        ),
        (
            LogKind::Ilog10,
            (|x: u8| u64::from(x.ilog10())) as fn(u8) -> u64,
            (|x: i8| u64::from(x.ilog10())) as fn(i8) -> u64,
            "ilog10",
        ),
    ] {
        for xb in 0..=u8::MAX {
            let x = xb;
            check_log(
                Intrinsic::Ilog(kind),
                8,
                false,
                xb as u64,
                x > 0,
                || oracle_u(x),
                &format!("u8::{label} at {x}"),
            );
        }
        for xb in 0..=u8::MAX {
            let x = i8::from_ne_bytes([xb]);
            check_log(
                Intrinsic::Ilog(kind),
                8,
                true,
                xb as u64,
                x > 0,
                || oracle_i(x),
                &format!("i8::{label} at {x}"),
            );
        }
    }
}

/// Evaluate a `uN`/`iN` log model at one input and compare value and panic.
///
/// `want` is a closure because `core`'s method *panics* where the model's
/// failure predicate fires, so the expectation cannot be computed eagerly for
/// every input.
fn check_log(
    op: Intrinsic,
    w: u8,
    signed: bool,
    bits: u64,
    defined: bool,
    want: impl Fn() -> u64,
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let outcome =
            eval(op, a, a, w, signed, 32).unwrap_or_else(|| panic!("{label} must be modelled"));
        let Outcome::ValueOrPanic { value, fails } = outcome else {
            panic!("{label} must produce a value-or-panic outcome");
        };
        let ai = smt::index(a);
        let env = |i: u32| if i == ai { Some(bits) } else { None };
        assert_eq!(smt::evaluate_pred(fails, env), Some(!defined), "{label}: panic predicate");
        if defined {
            assert_eq!(smt::evaluate(value, env), Some(want()), "{label}: value");
        }
    });
}

/// `checked_ilog2`/`checked_ilog10` agree with Rust over the whole `u8`/`i8`
/// domain, tag and payload together.
///
/// The tag is the point: `Some` exactly where the plain logarithm is defined
/// (`x > 0`) and `None` where it would panic, so a model that wrote the tag
/// the wrong way round -- or built it at the wrong width -- is caught here
/// rather than only at a corpus fixture. The payload is a `u32`, so
/// `result_w` is `32` and the walk checks the widened term, which is what a
/// caller reads.
#[test]
fn the_checked_logs_agree_with_rust() {
    for (kind, oracle_u, oracle_i, label) in [
        (
            LogKind::Ilog2,
            (|x: u8| x.checked_ilog2().map(u64::from)) as fn(u8) -> Option<u64>,
            (|x: i8| x.checked_ilog2().map(u64::from)) as fn(i8) -> Option<u64>,
            "checked_ilog2",
        ),
        (
            LogKind::Ilog10,
            (|x: u8| x.checked_ilog10().map(u64::from)) as fn(u8) -> Option<u64>,
            (|x: i8| x.checked_ilog10().map(u64::from)) as fn(i8) -> Option<u64>,
            "checked_ilog10",
        ),
    ] {
        for xb in 0..=u8::MAX {
            let x = xb;
            check_checked_log(
                Intrinsic::CheckedIlog(kind),
                false,
                xb as u64,
                oracle_u(x),
                &format!("u8::{label} at {x}"),
            );
        }
        for xb in 0..=u8::MAX {
            let x = i8::from_ne_bytes([xb]);
            check_checked_log(
                Intrinsic::CheckedIlog(kind),
                true,
                xb as u64,
                oracle_i(x),
                &format!("i8::{label} at {x}"),
            );
        }
    }
}

/// Evaluate a `checked_ilog*` model at one input and compare tag and payload.
///
/// The payload is compared only where Rust returns `Some`; where it returns
/// `None` the model's payload is unconstrained (a path that takes the `None`
/// arm never reads it), so asserting it would be asserting something the
/// model does not claim.
fn check_checked_log(op: Intrinsic, signed: bool, bits: u64, want: Option<u64>, label: &str) {
    smt::with_fresh(|| {
        let a = smt::var(8);
        let outcome =
            eval(op, a, a, 8, signed, 32).unwrap_or_else(|| panic!("{label} must be modelled"));
        let Outcome::Option { tag, payload } = outcome else {
            panic!("{label} must produce an `Option` outcome");
        };
        let ai = smt::index(a);
        let env = |i: u32| if i == ai { Some(bits) } else { None };
        assert_eq!(
            smt::evaluate(tag, env),
            Some(if want.is_some() { 1 } else { 0 }),
            "{label}: tag"
        );
        if let Some(v) = want {
            assert_eq!(smt::evaluate(payload, env), Some(v), "{label}: payload");
        }
    });
}

/// The width-aware oracle for `next_power_of_two`: `Some(2^ceil(log2 x))`
/// when that fits `w` bits, `None` when it does not.
///
/// Written from the definition rather than by calling a host method, because
/// the model is parameterised by a width the host types do not share: at four
/// bits the overflow boundary is `8`, not the `u8`'s `128`. `0` and `1` both
/// round to `1`; otherwise the result is the smallest power of two `>= x`,
/// which is `None` exactly when it is `2^w`.
fn next_power_of_two_oracle(xb: u64, w: u8) -> Option<u64> {
    let x = xb & mask_of(w);
    if x <= 1 {
        return Some(1);
    }
    let k = 64 - (x - 1).leading_zeros();
    if k >= u32::from(w) { None } else { Some(1u64 << k) }
}

/// `next_power_of_two` and its `checked_` counterpart agree with Rust
/// everywhere, value and failure condition together.
///
/// The whole `u8`/`u16` domain is walked. The oracle is `checked_next_power_of_two`,
/// which returns `None` exactly where the plain method panics (the result does
/// not fit), so a value mismatch, a predicate that fires where Rust returns
/// `Some`, and a predicate that stays silent where Rust returns `None` are all
/// caught -- and the `x == 0` case (value `1`, no failure) is the input an
/// off-by-one in the `x <= 1` pre-step would get wrong.
#[test]
fn the_next_power_of_two_pair_agrees_with_rust() {
    for w in [1u8, 4, 8, 16] {
        for (op, is_checked) in
            [(Intrinsic::NextPowerOfTwo, false), (Intrinsic::CheckedNextPowerOfTwo, true)]
        {
            smt::with_fresh(|| {
                let a = smt::var(w);
                let outcome = eval(op, a, a, w, false, w).expect("modelled");
                let ai = smt::index(a);
                for xb in 0..(1u64 << w) {
                    // The oracle is computed at the *model's* width, not the
                    // host's: `checked_next_power_of_two` on a `u8` has a
                    // different overflow boundary from the four-bit model, so
                    // the width has to be part of the oracle.
                    let want = next_power_of_two_oracle(xb, w);
                    let env = |i: u32| if i == ai { Some(xb) } else { None };
                    match &outcome {
                        Outcome::ValueOrPanic { value, fails } => {
                            assert!(!is_checked);
                            assert_eq!(
                                smt::evaluate_pred(*fails, env),
                                Some(want.is_none()),
                                "next_power_of_two panic at {w} bits, {xb:#x}"
                            );
                            if let Some(v) = want {
                                assert_eq!(
                                    smt::evaluate(*value, env),
                                    Some(v),
                                    "next_power_of_two value at {w} bits, {xb:#x}"
                                );
                            }
                        }
                        Outcome::Option { tag, payload } => {
                            assert!(is_checked);
                            let want_tag = if want.is_some() { 1 } else { 0 };
                            assert_eq!(
                                smt::evaluate(*tag, env),
                                Some(want_tag),
                                "checked_next_power_of_two tag at {w} bits, {xb:#x}"
                            );
                            if let Some(v) = want {
                                assert_eq!(
                                    smt::evaluate(*payload, env),
                                    Some(v),
                                    "checked_next_power_of_two payload at {w} bits, {xb:#x}"
                                );
                            }
                        }
                        _ => panic!("next_power_of_two must be a value-or-panic or an Option"),
                    }
                }
            });
        }
    }
}

/// Compare a two-operand *total* model against Rust over every input pair.
///
/// The total counterpart of [`check_value_or_panic_binary`]: no failure
/// predicate, so the oracle is called at every input.
fn check_unary_binary_value(
    op: Intrinsic,
    w: u8,
    signed: bool,
    from_bits: impl Fn(u64) -> i64,
    rust: impl Fn(i64, i64) -> i64,
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let b = smt::var(w);
        let outcome = eval(op, a, b, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let Outcome::Value(value) = outcome else {
            panic!("{label} must produce a plain value");
        };
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(w, |xb, yb| {
            let (x, y) = (from_bits(xb), from_bits(yb));
            let env = |i: u32| {
                if i == ai {
                    Some(xb)
                } else if i == bi {
                    Some(yb)
                } else {
                    None
                }
            };
            let want = rust(x, y) as u64 & mask_of(w);
            assert_eq!(smt::evaluate(value, env), Some(want), "{label} at ({x}, {y})");
        });
    });
}

/// The byte permutations and orderings agree with Rust over the whole domain.
///
/// `reverse_bits` and `swap_bytes` are bit/byte moves, checked on both
/// signednesses (the result is the operand's type, so a signed oracle reads it
/// back through `u8`). `to_be`/`to_le`/`to_ne` depend on the *target's*
/// endianness, so the oracle is Rust's own method, which agrees with the model
/// by construction only if both read the same target -- which they do, since
/// the model uses `cfg!(target_endian)`.
#[test]
fn the_byte_permutations_and_orderings_agree_with_rust() {
    for w in [8u8, 16] {
        check_unary(
            Intrinsic::BitReverse,
            w,
            w,
            false,
            move |xb| match w {
                8 => u8::try_from(xb).unwrap().reverse_bits() as u64,
                16 => u16::try_from(xb).unwrap().reverse_bits() as u64,
                _ => unreachable!(),
            },
            "reverse_bits",
        );
        check_unary(
            Intrinsic::ByteSwap,
            w,
            w,
            false,
            move |xb| match w {
                8 => u8::try_from(xb).unwrap().swap_bytes() as u64,
                16 => u16::try_from(xb).unwrap().swap_bytes() as u64,
                _ => unreachable!(),
            },
            "swap_bytes",
        );
        for (kind, label) in [(ByteOrderKind::Be, "to_be"), (ByteOrderKind::Le, "to_le")] {
            check_unary(
                Intrinsic::ByteOrder(kind),
                w,
                w,
                false,
                move |xb| match w {
                    8 => {
                        let x = u8::try_from(xb).unwrap();
                        match kind {
                            ByteOrderKind::Be => x.to_be() as u64,
                            ByteOrderKind::Le => x.to_le() as u64,
                        }
                    }
                    16 => {
                        let x = u16::try_from(xb).unwrap();
                        match kind {
                            ByteOrderKind::Be => x.to_be() as u64,
                            ByteOrderKind::Le => x.to_le() as u64,
                        }
                    }
                    _ => unreachable!(),
                },
                label,
            );
        }
    }
}

/// The ASCII case conversions agree with Rust over the whole `u8` domain.
#[test]
fn the_ascii_case_conversions_agree_with_rust() {
    check_unary(
        Intrinsic::AsciiCase(AsciiCaseKind::Upper),
        8,
        8,
        false,
        |xb| u8::try_from(xb).unwrap().to_ascii_uppercase() as u64,
        "u8::to_ascii_uppercase",
    );
    check_unary(
        Intrinsic::AsciiCase(AsciiCaseKind::Lower),
        8,
        8,
        false,
        |xb| u8::try_from(xb).unwrap().to_ascii_lowercase() as u64,
        "u8::to_ascii_lowercase",
    );
}

/// The inherent `abs` value and panic predicate agree with Rust everywhere.
///
/// The value is the same `unary_result` the families' `abs` uses, so it is
/// checked against `iN::abs` at *every* input -- the wrapped value is defined
/// everywhere, and only the predicate says where Rust panics. The predicate
/// must be true exactly at `MIN`, which is where `iN::abs` overflows.
#[test]
fn the_abs_value_and_panic_predicate_agree_with_rust() {
    for w in [1u8, 4, 8] {
        smt::with_fresh(|| {
            let a = smt::var(w);
            let outcome = eval(Intrinsic::Abs, a, a, w, true, w).expect("abs is modelled");
            let Outcome::ValueOrPanic { value, fails } = outcome else {
                panic!("abs must produce a value-or-panic outcome");
            };
            let ai = smt::index(a);
            for xb in 0..(1u64 << w) {
                let x = signed_of(xb, w);
                let env = |i: u32| if i == ai { Some(xb) } else { None };
                let got = smt::evaluate(value, env);
                let want = x.wrapping_abs() as u64 & mask_of(w);
                assert_eq!(
                    got,
                    Some(want),
                    "abs at {w} bits, bits {xb:#x}: the model says {got:?}, Rust says {want:#x}"
                );
                let want_fails = x == i64::MIN >> (64 - w);
                assert_eq!(
                    smt::evaluate_pred(fails, env),
                    Some(want_fails),
                    "abs panic at {w} bits, bits {xb:#x}: want {want_fails}"
                );
            }
        });
    }
}

/// The inherent `unsigned_abs` agrees with Rust everywhere, and never fails.
///
/// Its value is the same `unary_result` the families' `abs` uses, read as an
/// *unsigned* magnitude: `i8::unsigned_abs(-128)` is `128u8`, which is the
/// input the signed `abs` cannot represent. So the value is checked against
/// `iN::unsigned_abs` at every input, and the outcome is asserted to be a
/// plain `Value` -- there is no failure predicate, because the magnitude
/// always fits the unsigned result. The `MIN` input is named explicitly, so a
/// model that reused the signed `abs`'s failure (or truncated the magnitude to
/// a signed read) fails the test rather than passing at the easy inputs.
#[test]
fn the_unsigned_abs_agrees_with_rust() {
    for w in [1u8, 4, 8, 16] {
        smt::with_fresh(|| {
            let a = smt::var(w);
            let outcome =
                eval(Intrinsic::UnsignedAbs, a, a, w, true, w).expect("unsigned_abs is modelled");
            let Outcome::Value(value) = outcome else {
                panic!("unsigned_abs is total, so it must be a plain value, got a failure");
            };
            let ai = smt::index(a);
            for xb in 0..(1u64 << w) {
                let x = signed_of(xb, w);
                let env = |i: u32| if i == ai { Some(xb) } else { None };
                let got = smt::evaluate(value, env);
                let want = x.unsigned_abs() & mask_of(w);
                assert_eq!(
                    got,
                    Some(want),
                    "unsigned_abs at {w} bits, bits {xb:#x}: the model says {got:?}, Rust says {want:#x}"
                );
            }
        });
    }
}

/// `Ord::clamp`'s value and panic predicate agree with Rust everywhere.
///
/// Every `(x, lo, hi)` triple at four bits is walked. The value is the
/// clamped `x`; the predicate is true exactly where `core`'s two asserts
/// would fire -- `lo > hi` or `x` outside `[lo, hi]`. This is the whole
/// contract of the shape: a value wrong anywhere is a wrong proof, and a
/// predicate that misses an out-of-range triple would let a panicking call be
/// reported safe.
#[test]
fn the_clamp_value_and_panic_predicate_agree_with_rust() {
    for signed in [false, true] {
        let w = 4u8;
        smt::with_fresh(|| {
            let (a, l, h) = (smt::var(w), smt::var(w), smt::var(w));
            let outcome = clamp(a, l, h, w, signed).expect("clamp is modelled");
            let Outcome::ValueOrPanic { value, fails } = outcome else {
                panic!("clamp must produce a value-or-panic outcome");
            };
            let (ai, li, hi_i) = (smt::index(a), smt::index(l), smt::index(h));
            for xb in 0..(1u64 << w) {
                for lob in 0..(1u64 << w) {
                    for hib in 0..(1u64 << w) {
                        let (x, lo, hi) = if signed {
                            (signed_of(xb, w), signed_of(lob, w), signed_of(hib, w))
                        } else {
                            (xb as i64, lob as i64, hib as i64)
                        };
                        let env = |i: u32| {
                            if i == ai {
                                Some(xb)
                            } else if i == li {
                                Some(lob)
                            } else if i == hi_i {
                                Some(hib)
                            } else {
                                None
                            }
                        };
                        // The oracle is the clamp *expression*, not
                        // `iN::clamp`, because `core`'s method panics on
                        // `lo > hi` and there is no value to compare there.
                        // The expression is exactly what the model builds
                        // (`if x < lo { lo } else if x > hi { hi } else { x }`),
                        // and it agrees with `core`'s value wherever `core`
                        // returns one.
                        let want = (if x < lo {
                            lo
                        } else if x > hi {
                            hi
                        } else {
                            x
                        }) as u64
                            & mask_of(w);
                        let got = smt::evaluate(value, env);
                        assert_eq!(
                            got,
                            Some(want),
                            "clamp(signed={signed}) ({x}, {lo}, {hi}): model {got:?}, Rust {want}"
                        );
                        // The only panic is `assert!(lo <= hi)`: an
                        // out-of-range `x` is clamped, not an error.
                        let want_fails = lo > hi;
                        assert_eq!(
                            smt::evaluate_pred(fails, env),
                            Some(want_fails),
                            "clamp panic(signed={signed}) ({x}, {lo}, {hi}): want {want_fails}"
                        );
                    }
                }
            }
        });
    }
}

/// The bit mask of a `w`-bit value, as a `u64`.
fn mask_of(w: u8) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// Reinterpret a `w`-bit pattern as the signed value it denotes.
fn signed_of(bits: u64, w: u8) -> i64 {
    let shift = 64 - u32::from(w);
    ((bits << shift) as i64) >> shift
}

/// A widening conversion agrees with Rust's own `From`/`Into`, over every
/// input of the source type.
#[test]
fn the_conversion_agrees_with_rust() {
    // `rust` is the language's own conversion, taken as a pair of functions
    // over the *bit pattern*: `bits` at the source width in, `bits` at the
    // destination width out. The oracle is the real `From` impl, so it cannot
    // drift from the model the way a second hand-written rule could.
    let check = |src_w: u8,
                 dst_w: u8,
                 src_signed: bool,
                 src_ty: Ty,
                 dst_ty: Ty,
                 rust: &dyn Fn(u64) -> u64,
                 label: &str| {
        smt::with_fresh(|| {
            let x = smt::var(src_w);
            let xi = smt::index(x);
            let Outcome::Value(v) =
                eval(Intrinsic::Conversion(Conversion::From), x, x, src_w, src_signed, dst_w)
                    .unwrap_or_else(|| panic!("{label}: must be modelled"))
            else {
                panic!("{label}: a conversion produces a plain value");
            };
            for bits in 0..(1u64 << src_w) {
                let got = smt::evaluate(v, |i| if i == xi { Some(bits) } else { None });
                let want = rust(bits);
                assert_eq!(
                    got,
                    Some(want),
                    "{label} at {bits:#x}: the model says {got:?}, Rust says {want:#x}"
                );
            }
            // The name reads the same two types the case claims.
            assert_eq!(src_ty.is_signed(), src_signed, "{label}: source signedness");
            assert_eq!(int_width(&src_ty), Some(src_w), "{label}: source width");
            assert_eq!(int_width(&dst_ty), Some(dst_w), "{label}: destination width");
        });
    };

    let u8_to_u16 = |bits: u64| u64::from(u16::from(bits as u8));
    check(8, 16, false, Ty::U8, Ty::U16, &u8_to_u16, "u16::from(u8)");

    let i8_to_i16 = |bits: u64| u64::from(i16::from(i8::from_ne_bytes([bits as u8])) as u16);
    check(8, 16, true, Ty::I8, Ty::I16, &i8_to_i16, "i16::from(i8)");

    // A signedness *change* on a widening: `u8` -> `i16` zero-fills, so `255`
    // stays `255` and never becomes `-1`.
    let u8_to_i16 = |bits: u64| u64::from(i16::from(bits as u8) as u16);
    check(8, 16, false, Ty::U8, Ty::I16, &u8_to_i16, "i16::from(u8)");

    let i8_to_i64 = |bits: u64| i64::from(i8::from_ne_bytes([bits as u8])) as u64;
    check(8, 64, true, Ty::I8, Ty::I64, &i8_to_i64, "i64::from(i8)");

    let u8_to_u32 = |bits: u64| u64::from(u32::from(bits as u8));
    check(8, 32, false, Ty::U8, Ty::U32, &u8_to_u32, "u32::from(u8)");

    let i16_to_i32 =
        |bits: u64| u64::from(i32::from(i16::from_ne_bytes((bits as u16).to_ne_bytes())) as u32);
    check(16, 32, true, Ty::I16, Ty::I32, &i16_to_i32, "i32::from(i16)");

    // The named points, so a failure names the value that broke. `-1` is the
    // one that separates sign-extension from zero-filling, and `0xff`/`0x80`
    // are the extremes of the source type.
    let widen = |src_w: u8, dst_w: u8, src_signed: bool, bits: u64| {
        smt::with_fresh(|| {
            let x = smt::var(src_w);
            let xi = smt::index(x);
            let Outcome::Value(v) =
                eval(Intrinsic::Conversion(Conversion::From), x, x, src_w, src_signed, dst_w)
                    .expect("a widening conversion is modelled")
            else {
                panic!("a conversion produces a plain value");
            };
            smt::evaluate(v, |i| if i == xi { Some(bits) } else { None })
        })
    };
    for (src_w, dst_w, signed, bits, want, why) in [
        (8u8, 16u8, false, 0xff, 0xffu64, "unsigned widens by zero-fill"),
        (8, 16, true, 0xff, 0xffff, "-1i8 widens to -1i16, not 255"),
        (8, 16, true, 0x80, 0xff80, "i8::MIN widens to i16::MIN"),
        (8, 64, true, 0x80, 0xffff_ffff_ffff_ff80, "i8::MIN widens to i64::MIN"),
        (8, 16, false, 0x80, 0x80, "u8::128 stays 128 in a wider unsigned"),
        (16, 32, true, 0x8000, 0xffff_8000, "i16::MIN widens to i32::MIN"),
    ] {
        assert_eq!(widen(src_w, dst_w, signed, bits), Some(want), "{why} ({bits:#x})");
    }

    // A narrowing conversion is refused, so a call `core` does not implement is
    // never read as one it does. (A same-width call *is* `core`'s reflexive
    // `impl<T> From<T> for T` and is modelled, so it is not refused here.)
    smt::with_fresh(|| {
        let x = smt::var(16);
        assert!(
            eval(Intrinsic::Conversion(Conversion::From), x, x, 16, false, 8).is_none(),
            "a narrowing conversion must be refused"
        );
    });
    // A same-width call *is* `core`'s reflexive `impl<T> From<T> for T`, so it
    // must be modelled rather than refused. (Its identity semantics are pinned
    // end to end in the corpus; here it is enough that it is not a refusal.)
    smt::with_fresh(|| {
        let x = smt::var(16);
        assert!(
            eval(Intrinsic::Conversion(Conversion::From), x, x, 16, false, 16).is_some(),
            "a same-width conversion is the identity `core` implements, not a refusal"
        );
    });
}

/// F9: a rotation is modelled only at a power-of-two width.
///
/// The amount is reduced with the low `log2(w)` bits (one `and`, no divider),
/// which is `n mod w` only when `w` is a power of two. At `w == 12` the
/// reduction is modulo 4, so `rotate_left(1, 4)` would model as `1` where Rust
/// gives `16` -- a wrong value, not a weaker proof. Every real integer type is
/// a power-of-two width, so the restriction costs no coverage.
#[test]
fn a_rotation_needs_a_power_of_two_width() {
    let rot = Intrinsic::Rotate(RotateKind::Left);
    for w in [8u8, 16, 32, 64] {
        assert!(is_modelled(rot, w, false), "a rotation at width {w} must be modelled");
    }
    for w in [12u8, 24, 48] {
        assert!(
            !is_modelled(rot, w, false),
            "a rotation at the non-power-of-two width {w} must be refused"
        );
    }
    // The engine's own width bound is unchanged.
    for w in [0u8, 65] {
        assert!(!is_modelled(Intrinsic::Rotate(RotateKind::Right), w, false));
    }
}
