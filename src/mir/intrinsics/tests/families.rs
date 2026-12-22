//! `checked_*`, `saturating_*`, `wrapping_*`, `overflowing_*`, plain and mixed-sign.

use crate::mir::intrinsics::eval::{eval, is_modelled};
use crate::mir::intrinsics::kinds::{DIV_MAX_WIDTH, Family, Intrinsic, MUL_MAX_WIDTH};
use crate::mir::intrinsics::tests::support::{check, check_tuple, each_pair, ident, read, unident};
use crate::mir::parse::BinOp;
use crate::smt;

/// The `overflowing_*` family, two-operand, against `core` over all of `u8`
/// and `i8`.
///
/// This is the family whose flag is the shared overflow predicate read
/// directly. The value is the wrapped one and is defined at *every* input,
/// which the exhaustive walk checks rather than assumes; the flag is checked
/// at every input too, so a predicate that happened to agree on the boundary
/// but not in the interior would be caught.
#[test]
fn the_overflowing_family_agrees_with_rust() {
    check_tuple(
        Intrinsic::Overflowing(BinOp::Add),
        8,
        false,
        unident,
        ident,
        |x, y| {
            let (v, o) = u8::overflowing_add(x as u8, y as u8);
            (v as i64, o)
        },
        "overflowing_add u8",
    );
    check_tuple(
        Intrinsic::Overflowing(BinOp::Sub),
        8,
        false,
        unident,
        ident,
        |x, y| {
            let (v, o) = u8::overflowing_sub(x as u8, y as u8);
            (v as i64, o)
        },
        "overflowing_sub u8",
    );
    check_tuple(
        Intrinsic::Overflowing(BinOp::Mul),
        8,
        false,
        unident,
        ident,
        |x, y| {
            let (v, o) = u8::overflowing_mul(x as u8, y as u8);
            (v as i64, o)
        },
        "overflowing_mul u8",
    );
    check_tuple(
        Intrinsic::Overflowing(BinOp::Add),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| {
            let (v, o) = i8::overflowing_add(x as i8, y as i8);
            (v as i64, o)
        },
        "overflowing_add i8",
    );
    check_tuple(
        Intrinsic::Overflowing(BinOp::Sub),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| {
            let (v, o) = i8::overflowing_sub(x as i8, y as i8);
            (v as i64, o)
        },
        "overflowing_sub i8",
    );
    check_tuple(
        Intrinsic::Overflowing(BinOp::Mul),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| {
            let (v, o) = i8::overflowing_mul(x as i8, y as i8);
            (v as i64, o)
        },
        "overflowing_mul i8",
    );
}

/// `overflowing_div`/`overflowing_rem` are refused, like the rest of the
/// division families except `checked_*`.
///
/// This looks like a form of division that can report its failure as a value,
/// and the flag *does* report `MIN / -1`. But a zero divisor still panics --
/// the flag is not the whole failure predicate -- so modelling it as total
/// would hide a panic. The differential test against `core` is what exposed
/// this: `7u8.overflowing_div(0)` unwinds, it does not return `(_, true)`.
#[test]
fn overflowing_division_is_refused_like_the_other_panicking_families() {
    for w in [8u8, 16, 32] {
        for signed in [false, true] {
            assert!(
                !is_modelled(Intrinsic::Overflowing(BinOp::Div), w, signed),
                "overflowing_div must be refused at {w} bits (signed={signed})"
            );
            assert!(
                !is_modelled(Intrinsic::Overflowing(BinOp::Rem), w, signed),
                "overflowing_rem must be refused at {w} bits (signed={signed})"
            );
        }
    }
    // `checked_*` is still the one division family that is modelled, which is
    // what makes the refusal above a *narrowing* and not an accident.
    assert!(is_modelled(Intrinsic::Checked(BinOp::Div), 8, false));
    assert!(is_modelled(Intrinsic::Checked(BinOp::Rem), 8, false));
}

#[test]
fn checked_u8_agrees_with_rust() {
    check(
        Intrinsic::Checked(BinOp::Add),
        8,
        false,
        unident,
        ident,
        |x, y| u8::checked_add(x as u8, y as u8).map(|v| v as i64),
        "checked_add u8",
    );
    check(
        Intrinsic::Checked(BinOp::Sub),
        8,
        false,
        unident,
        ident,
        |x, y| u8::checked_sub(x as u8, y as u8).map(|v| v as i64),
        "checked_sub u8",
    );
    check(
        Intrinsic::Checked(BinOp::Mul),
        8,
        false,
        unident,
        ident,
        |x, y| u8::checked_mul(x as u8, y as u8).map(|v| v as i64),
        "checked_mul u8",
    );
}

#[test]
fn saturating_u8_agrees_with_rust() {
    check(
        Intrinsic::Saturating(BinOp::Add),
        8,
        false,
        unident,
        ident,
        |x, y| Some(u8::saturating_add(x as u8, y as u8) as i64),
        "saturating_add u8",
    );
    check(
        Intrinsic::Saturating(BinOp::Sub),
        8,
        false,
        unident,
        ident,
        |x, y| Some(u8::saturating_sub(x as u8, y as u8) as i64),
        "saturating_sub u8",
    );
    check(
        Intrinsic::Saturating(BinOp::Mul),
        8,
        false,
        unident,
        ident,
        |x, y| Some(u8::saturating_mul(x as u8, y as u8) as i64),
        "saturating_mul u8",
    );
}

#[test]
fn wrapping_u8_agrees_with_rust() {
    check(
        Intrinsic::Wrapping(BinOp::Add),
        8,
        false,
        unident,
        ident,
        |x, y| Some(u8::wrapping_add(x as u8, y as u8) as i64),
        "wrapping_add u8",
    );
    check(
        Intrinsic::Wrapping(BinOp::Sub),
        8,
        false,
        unident,
        ident,
        |x, y| Some(u8::wrapping_sub(x as u8, y as u8) as i64),
        "wrapping_sub u8",
    );
    check(
        Intrinsic::Wrapping(BinOp::Mul),
        8,
        false,
        unident,
        ident,
        |x, y| Some(u8::wrapping_mul(x as u8, y as u8) as i64),
        "wrapping_mul u8",
    );
}

#[test]
fn checked_div_and_rem_agree_with_rust() {
    check(
        Intrinsic::Checked(BinOp::Div),
        8,
        false,
        unident,
        ident,
        |x, y| u8::checked_div(x as u8, y as u8).map(|v| v as i64),
        "checked_div u8",
    );
    check(
        Intrinsic::Checked(BinOp::Rem),
        8,
        false,
        unident,
        ident,
        |x, y| u8::checked_rem(x as u8, y as u8).map(|v| v as i64),
        "checked_rem u8",
    );
}

/// Reinterpret a two's-complement bit pattern as `i8`, for the signed oracle.
pub(crate) fn to_i8(bits: u64) -> i64 {
    (bits as u8) as i8 as i64
}

/// The inverse, for comparing an `i8` result against the model's bits.
pub(crate) fn i8_bits(v: i64) -> u64 {
    (v as i8) as u8 as u64
}

#[test]
fn checked_i8_agrees_with_rust() {
    check(
        Intrinsic::Checked(BinOp::Add),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| i8::checked_add(x as i8, y as i8).map(|v| v as i64),
        "checked_add i8",
    );
    check(
        Intrinsic::Checked(BinOp::Sub),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| i8::checked_sub(x as i8, y as i8).map(|v| v as i64),
        "checked_sub i8",
    );
    check(
        Intrinsic::Checked(BinOp::Mul),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| i8::checked_mul(x as i8, y as i8).map(|v| v as i64),
        "checked_mul i8",
    );
    check(
        Intrinsic::Checked(BinOp::Div),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| i8::checked_div(x as i8, y as i8).map(|v| v as i64),
        "checked_div i8",
    );
    check(
        Intrinsic::Checked(BinOp::Rem),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| i8::checked_rem(x as i8, y as i8).map(|v| v as i64),
        "checked_rem i8",
    );
}

#[test]
fn saturating_and_wrapping_i8_agree_with_rust() {
    check(
        Intrinsic::Saturating(BinOp::Add),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| Some(i8::saturating_add(x as i8, y as i8) as i64),
        "saturating_add i8",
    );
    check(
        Intrinsic::Saturating(BinOp::Sub),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| Some(i8::saturating_sub(x as i8, y as i8) as i64),
        "saturating_sub i8",
    );
    check(
        Intrinsic::Saturating(BinOp::Mul),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| Some(i8::saturating_mul(x as i8, y as i8) as i64),
        "saturating_mul i8",
    );
    check(
        Intrinsic::Wrapping(BinOp::Add),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| Some(i8::wrapping_add(x as i8, y as i8) as i64),
        "wrapping_add i8",
    );
    check(
        Intrinsic::Wrapping(BinOp::Sub),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| Some(i8::wrapping_sub(x as i8, y as i8) as i64),
        "wrapping_sub i8",
    );
    check(
        Intrinsic::Wrapping(BinOp::Mul),
        8,
        true,
        to_i8,
        i8_bits,
        |x, y| Some(i8::wrapping_mul(x as i8, y as i8) as i64),
        "wrapping_mul i8",
    );
}

/// `u16`, so the width-dependence of the overflow test is exercised at a
/// second width rather than only at 8 bits. The full `u16` cross product is
/// 2^32, so this samples the boundaries plus a spread of interior values.
#[test]
fn saturating_u16_agrees_with_rust_at_the_boundaries() {
    let vals: [u16; 12] = [0, 1, 2, 15, 100, 255, 256, 32767, 32768, 65534, 65535, 12345];
    smt::with_fresh(|| {
        let a = smt::var(16);
        let b = smt::var(16);
        let op = Intrinsic::Saturating(BinOp::Add);
        let outcome = eval(op, a, b, 16, false, 16).expect("u16 is modelled");
        let (ai, bi) = (smt::index(a), smt::index(b));
        for &x in &vals {
            for &y in &vals {
                let (_, got) = read(outcome, ai, bi, x as u64, y as u64);
                assert_eq!(
                    got,
                    Some(u16::saturating_add(x, y) as u64),
                    "saturating_add u16 at ({x}, {y})"
                );
            }
        }
    });
}

/// The signed division trap: `i8::MIN / -1` has no representable quotient, and
/// the model must say `None` rather than hand back the wrapped value.
#[test]
fn signed_division_refuses_min_by_neg_one() {
    smt::with_fresh(|| {
        let a = smt::var(8);
        let b = smt::var(8);
        let op = Intrinsic::Checked(BinOp::Div);
        let outcome = eval(op, a, b, 8, true, 8).expect("i8 is modelled");
        let (ai, bi) = (smt::index(a), smt::index(b));
        let (got_some, _) = read(outcome, ai, bi, i8_bits(i8::MIN as i64), i8_bits(-1));
        assert_eq!(got_some, Some(false), "the model must not produce a quotient for i8::MIN / -1");
        assert_eq!(i8::checked_div(i8::MIN, -1), None, "the oracle must agree");
    });
}

/// A `u16` product is now inside the bound, and the widened test is still exact
/// there -- the width that used to be refused outright.
///
/// The oracle is `core`'s own `checked_mul`/`saturating_mul`, so this is not a
/// second copy of the model. The sweep is the boundary neighbourhood plus a few
/// strides: `2^16` pairs is too many to enumerate, and the cases a wrong bound
/// gets wrong are the ones where the product lands exactly on `MAX`, one past
/// it, or in the high half.
#[test]
fn a_u16_product_is_modelled_and_exact() {
    let vals: [u16; 16] =
        [0, 1, 2, 3, 255, 256, 257, 32767, 32768, 32769, 43690, 65534, 65535, 12345, 40000, 513];
    smt::with_fresh(|| {
        let a = smt::var(16);
        let b = smt::var(16);
        let (ai, bi) = (smt::index(a), smt::index(b));
        let checked = eval(Intrinsic::Checked(BinOp::Mul), a, b, 16, false, 16)
            .expect("checked_mul u16 must be modelled");
        let sat = eval(Intrinsic::Saturating(BinOp::Mul), a, b, 16, false, 16)
            .expect("saturating_mul u16 must be modelled");
        for &x in &vals {
            for &y in &vals {
                let (got_some, got_val) = read(checked, ai, bi, x as u64, y as u64);
                assert_eq!(
                    got_some,
                    Some(u16::checked_mul(x, y).is_some()),
                    "checked_mul u16 at ({x}, {y}): the tag must match `core`"
                );
                if let Some(want) = u16::checked_mul(x, y) {
                    assert_eq!(
                        got_val,
                        Some(want as u64),
                        "checked_mul u16 at ({x}, {y}): the payload must match `core`"
                    );
                }
                // The clamp is the predicate's other use, so a wrong `failure`
                // would show here as a value rather than only a tag.
                let (_, sat_val) = read(sat, ai, bi, x as u64, y as u64);
                assert_eq!(
                    sat_val,
                    Some(u16::saturating_mul(x, y) as u64),
                    "saturating_mul u16 at ({x}, {y})"
                );
            }
        }
    });
}

/// A `u32` product is modelled and exact, and a `u64` one is still refused.
///
/// The bound is 32, so the widened test builds a 64-bit multiply here. The
/// chosen values straddle the `u32` `MAX` boundary -- `65536` squares to
/// exactly `2^32`, one past `MAX`, and `65535 * 65537` is one below it -- so a
/// predicate that is off by one at the fencepost fails.
#[test]
fn a_u32_product_is_modelled_and_exact() {
    let vals: [u32; 14] = [
        0,
        1,
        2,
        255,
        65535,
        65536,
        65537,
        46341,
        0x8000_0000,
        0xffff_fffe,
        0xffff_ffff,
        12345,
        1_000_000,
        65_537,
    ];
    smt::with_fresh(|| {
        let a = smt::var(32);
        let b = smt::var(32);
        let (ai, bi) = (smt::index(a), smt::index(b));
        let checked = eval(Intrinsic::Checked(BinOp::Mul), a, b, 32, false, 32)
            .expect("checked_mul u32 must be modelled");
        let sat = eval(Intrinsic::Saturating(BinOp::Mul), a, b, 32, false, 32)
            .expect("saturating_mul u32 must be modelled");
        for &x in &vals {
            for &y in &vals {
                let (got_some, got_val) = read(checked, ai, bi, x as u64, y as u64);
                assert_eq!(
                    got_some,
                    Some(u32::checked_mul(x, y).is_some()),
                    "checked_mul u32 at ({x}, {y}): the tag must match `core`"
                );
                if let Some(want) = u32::checked_mul(x, y) {
                    assert_eq!(
                        got_val,
                        Some(want as u64),
                        "checked_mul u32 at ({x}, {y}): the payload must match `core`"
                    );
                }
                let (_, sat_val) = read(sat, ai, bi, x as u64, y as u64);
                assert_eq!(
                    sat_val,
                    Some(u32::saturating_mul(x, y) as u64),
                    "saturating_mul u32 at ({x}, {y})"
                );
            }
        }
    });
    // A `u64` product is past the widened test (`2w == 128` cannot be held), so
    // the model declines rather than building a term the blaster cannot take.
    assert!(
        eval(Intrinsic::Saturating(BinOp::Mul), smt::var(64), smt::var(64), 64, false, 64)
            .is_none()
    );
    assert!(!is_modelled(Intrinsic::Saturating(BinOp::Mul), 64, false));
}

/// Above the documented width limits the model declines rather than guessing.
/// A declined model leaves the path unknown, which is the safe answer.
#[test]
fn past_the_width_limits_the_model_declines() {
    // Multiplication needs a `2w`-bit product; past `MUL_MAX_WIDTH` it declines.
    let mw = MUL_MAX_WIDTH + 1;
    assert!(
        eval(Intrinsic::Saturating(BinOp::Mul), smt::var(mw), smt::var(mw), mw, false, mw)
            .is_none()
    );
    // Division past `DIV_MAX_WIDTH` declines too.
    let dw = DIV_MAX_WIDTH + 1;
    assert!(
        eval(Intrinsic::Checked(BinOp::Div), smt::var(dw), smt::var(dw), dw, false, dw).is_none()
    );
    // And the limits themselves are still modelled.
    assert!(
        eval(
            Intrinsic::Saturating(BinOp::Mul),
            smt::var(MUL_MAX_WIDTH),
            smt::var(MUL_MAX_WIDTH),
            MUL_MAX_WIDTH,
            false,
            MUL_MAX_WIDTH
        )
        .is_some()
    );
    assert!(
        eval(
            Intrinsic::Checked(BinOp::Div),
            smt::var(DIV_MAX_WIDTH),
            smt::var(DIV_MAX_WIDTH),
            DIV_MAX_WIDTH,
            false,
            DIV_MAX_WIDTH
        )
        .is_some()
    );
}

/// Walk every `u8`/`i8` pair of a mixed-signedness addition against `core`.
///
/// The two operands have opposite signedness, so the generic [`check`] and
/// [`check_tuple`] helpers do not fit: they read both operands at the same
/// width *and* the same signedness. Here the first operand is read at the
/// method's own sign and the second at the opposite, and `core`'s own method
/// is the oracle in both directions.
///
/// `self_is_unsigned` says which direction is under test, and it must agree
/// with the `signed` flag handed to `eval`: the flag is the sign of the
/// operand with the method's own type, so `u8::add_signed` passes `false` and
/// `i8::add_unsigned` passes `true`. Passing the other one is the bug the
/// whole `signed_operand` selection exists to prevent, so it is what the two
/// calls below vary.
fn check_mixed(
    op: Intrinsic,
    self_is_unsigned: bool,
    rust: impl Fn(u64, u64) -> (Option<bool>, Option<u64>),
    label: &str,
) {
    let w = 8u8;
    smt::with_fresh(|| {
        let a = smt::var(w);
        let b = smt::var(w);
        // `signed` is the *self* operand's sign, which is the opposite of the
        // addend's.
        let signed = !self_is_unsigned;
        let outcome = eval(op, a, b, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(w, |xb, yb| {
            let (want_tag, want_val) = rust(xb, yb);
            let (got_tag, got_val) = read(outcome, ai, bi, xb, yb);
            assert_eq!(
                (got_tag, got_val),
                (want_tag, want_val),
                "{label} at (self={xb}, addend={yb}): the model says \
                     ({got_tag:?}, {got_val:?}), Rust says ({want_tag:?}, {want_val:?})"
            );
        });
    });
}

/// `u8::wrapping_add_signed` and `i8::wrapping_add_unsigned` agree with `core`.
#[test]
fn the_wrapping_mixed_adds_agree_with_rust() {
    // `u8` self, `i8` addend: the addend's bits are its two's-complement
    // image, and the value is the plain wrapped sum.
    check_mixed(
        Intrinsic::MixedAdd(Family::Wrapping),
        true,
        |xb, yb| {
            let (x, r) = (xb as u8, yb as u8 as i8);
            (None, Some(u64::from(x.wrapping_add_signed(r))))
        },
        "wrapping_add_signed u8",
    );
    // `i8` self, `u8` addend.
    check_mixed(
        Intrinsic::MixedAdd(Family::Wrapping),
        false,
        |xb, yb| {
            let (x, r) = (xb as u8 as i8, yb as u8);
            (None, Some(x.wrapping_add_unsigned(r) as u8 as u64))
        },
        "wrapping_add_unsigned i8",
    );
}

/// The `overflowing` mixed additions agree with `core` on *both* the value and
/// the flag, over the whole `u8`/`i8` domain.
///
/// The flag is the sharp part: it is not the ordinary signed-addition rule, so
/// a model that reached for that rule would agree on the value everywhere and
/// disagree on the flag for half the domain. The oracle is `core`'s own
/// `overflowing_*`, so the expectation is never a copy of the model.
#[test]
fn the_overflowing_mixed_adds_agree_with_rust() {
    check_mixed(
        Intrinsic::MixedAdd(Family::Overflowing),
        true,
        |xb, yb| {
            let (x, r) = (xb as u8, yb as u8 as i8);
            let (v, o) = x.overflowing_add_signed(r);
            (Some(o), Some(u64::from(v)))
        },
        "overflowing_add_signed u8",
    );
    check_mixed(
        Intrinsic::MixedAdd(Family::Overflowing),
        false,
        |xb, yb| {
            let (x, r) = (xb as u8 as i8, yb as u8);
            let (v, o) = x.overflowing_add_unsigned(r);
            (Some(o), Some(v as u8 as u64))
        },
        "overflowing_add_unsigned i8",
    );
}

/// The `checked` mixed additions agree with `core`'s `Option`, so `None` is
/// exactly where the operation is undefined.
#[test]
fn the_checked_mixed_adds_agree_with_rust() {
    check_mixed(
        Intrinsic::MixedAdd(Family::Checked),
        true,
        |xb, yb| {
            let (x, r) = (xb as u8, yb as u8 as i8);
            match x.checked_add_signed(r) {
                Some(v) => (Some(true), Some(u64::from(v))),
                None => (Some(false), Some(u64::from(x.wrapping_add_signed(r)))),
            }
        },
        "checked_add_signed u8",
    );
    check_mixed(
        Intrinsic::MixedAdd(Family::Checked),
        false,
        |xb, yb| {
            let (x, r) = (xb as u8 as i8, yb as u8);
            match x.checked_add_unsigned(r) {
                Some(v) => (Some(true), Some(v as u8 as u64)),
                None => (Some(false), Some(x.wrapping_add_unsigned(r) as u8 as u64)),
            }
        },
        "checked_add_unsigned i8",
    );
}

/// The `saturating` mixed additions agree with `core`, including the two
/// *different* clamps the two directions use.
#[test]
fn the_saturating_mixed_adds_agree_with_rust() {
    // `u8` self: clamps to `0` for a negative addend and `MAX` for a
    // non-negative one, so both ends are exercised by the sweep.
    check_mixed(
        Intrinsic::MixedAdd(Family::Saturating),
        true,
        |xb, yb| {
            let (x, r) = (xb as u8, yb as u8 as i8);
            (None, Some(u64::from(x.saturating_add_signed(r))))
        },
        "saturating_add_signed u8",
    );
    // `i8` self: the addend is unsigned, so it can only run off the top and
    // the clamp is always `MAX`. A model that reused the `u8` clamp would
    // return `0` on the wrap and disagree here.
    check_mixed(
        Intrinsic::MixedAdd(Family::Saturating),
        false,
        |xb, yb| {
            let (x, r) = (xb as u8 as i8, yb as u8);
            (None, Some(x.saturating_add_unsigned(r) as u8 as u64))
        },
        "saturating_add_unsigned i8",
    );
}
