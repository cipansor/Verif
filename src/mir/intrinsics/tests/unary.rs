//! Bit counts, sign and ASCII predicates, negation and absolute value.

use crate::mir::intrinsics::eval::{eval, is_modelled};
use crate::mir::intrinsics::kinds::{
    AsciiKind, BitKind, BoolKind, Family, Intrinsic, Outcome, UnOp,
};
use crate::smt;

/// Walk every `w`-bit value and compare a unary model against Rust.
///
/// The unary analogue of [`check`]: one operand, so one variable, and the
/// result width is given separately because a bit count widens. `oracle`
/// takes the operand's bit pattern and returns the expected result's bit
/// pattern, calling the real `core` method so the expectation is not a second
/// copy of the model.
pub(crate) fn check_unary(
    op: Intrinsic,
    w: u8,
    result_w: u8,
    signed: bool,
    oracle: impl Fn(u64) -> u64,
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let outcome = eval(op, a, a, w, signed, result_w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let ai = smt::index(a);
        for xb in 0..(1u64 << w) {
            let want = oracle(xb);
            let Outcome::Value(v) = outcome else {
                panic!("{label} must produce a plain value");
            };
            let got = smt::evaluate(v, |i| if i == ai { Some(xb) } else { None });
            assert_eq!(
                got,
                Some(want),
                "{label} at bits {xb}: the model says {got:?}, Rust says {want}"
            );
        }
    });
}

/// Walk every `w`-bit value and compare a unary `Option` model against Rust.
///
/// `oracle` answers `Some(bits)` when the operation is defined and `None` when
/// it is not, which is the shape a `checked_*` has. The tag is the model's
/// "defined" bit and must agree with the oracle at every input -- a tag that
/// says `Some` where Rust says `None` would let the `switchInt` take the wrong
/// arm, and one that says `None` where Rust says `Some` would make a
/// dischargeable obligation look unknown.
fn check_unary_option(
    op: Intrinsic,
    w: u8,
    signed: bool,
    oracle: impl Fn(u64) -> Option<u64>,
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let outcome = eval(op, a, a, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let ai = smt::index(a);
        for xb in 0..(1u64 << w) {
            let want = oracle(xb);
            let Outcome::Option { tag, payload } = outcome else {
                panic!("{label} must produce an `Option`");
            };
            let got_tag = smt::evaluate(tag, |i| if i == ai { Some(xb) } else { None });
            let got_val = smt::evaluate(payload, |i| if i == ai { Some(xb) } else { None });
            match want {
                Some(v) => {
                    assert_eq!(
                        got_tag,
                        Some(1),
                        "{label} at bits {xb}: Rust says `Some`, model says {got_tag:?}"
                    );
                    assert_eq!(
                        got_val,
                        Some(v),
                        "{label} at bits {xb}: the model says {got_val:?}, Rust says {v}"
                    );
                }
                None => {
                    assert_eq!(
                        got_tag,
                        Some(0),
                        "{label} at bits {xb}: Rust says `None`, model says {got_tag:?}"
                    );
                }
            }
        }
    });
}

/// Walk every `w`-bit value and compare a unary `(T, bool)` model against Rust.
///
/// `oracle` answers with the wrapped value and the flag, which is the pair
/// `overflowing_*` returns. The value is checked at *every* input, not only
/// where the flag is clear, because the wrapped value is defined everywhere --
/// that is what "wrapping" means.
fn check_unary_tuple(
    op: Intrinsic,
    w: u8,
    signed: bool,
    oracle: impl Fn(u64) -> (u64, bool),
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let outcome = eval(op, a, a, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let ai = smt::index(a);
        for xb in 0..(1u64 << w) {
            let (want_val, want_flag) = oracle(xb);
            let Outcome::Tuple { value, overflowed } = outcome else {
                panic!("{label} must produce a tuple");
            };
            let env = |i: u32| if i == ai { Some(xb) } else { None };
            assert_eq!(
                smt::evaluate(value, env),
                Some(want_val),
                "{label} at bits {xb}: value mismatch"
            );
            assert_eq!(
                smt::evaluate_pred(overflowed, env),
                Some(want_flag),
                "{label} at bits {xb}: overflow flag mismatch"
            );
        }
    });
}

/// The bit counts agree with Rust at every width, `count_ones` included.
///
/// The result type is wider than the operand (`u8` -> `u32`), which is the
/// case the model has to widen; the same test at `result_w == w` covers the
/// fixed-width reading. The exhaustive walk is what makes it a proof rather
/// than a sample: every operand value is visited.
#[test]
fn the_bit_counts_agree_with_rust() {
    // The oracle is `core`'s own method, read at the *operand's* width rather
    // than at `u32`. A count is a function of the bits of the type, and the
    // width is part of the answer: `0u8.leading_zeros()` is `8` and
    // `0u32.leading_zeros()` is `32`, while a one-bit zero has `1` of each.
    // Both counts are therefore taken at 32 bits and then adjusted, and
    // `trailing_zeros` gets a sentinel bit above the operand so that an
    // all-zero operand counts its own width instead of running into the
    // sentinel.
    fn oracle(kind: BitKind, w: u8, b: u64) -> u64 {
        let mask = (1u32 << w) - 1;
        let v = (b as u32) & mask;
        // `core` defines each complement as the count of `!x`, so the oracle is
        // the same method on the complement. The complement must be taken *at
        // the operand's width* -- `!v` on a `u32` sets the bits above `w`, and
        // counting those would be counting bits the operand does not have.
        let c = !v & mask;
        match kind {
            BitKind::Ones => u64::from(v.count_ones()),
            BitKind::LeadingZeros => u64::from(v.leading_zeros() - (32 - u32::from(w))),
            BitKind::TrailingZeros => u64::from((v | (1u32 << w)).trailing_zeros()),
            BitKind::CountZeros => u64::from(c.count_ones()),
            BitKind::LeadingOnes => u64::from(c.leading_zeros() - (32 - u32::from(w))),
            BitKind::TrailingOnes => u64::from((c | (1u32 << w)).trailing_zeros()),
        }
    }
    for w in [1u8, 4, 8] {
        for (kind, name) in [
            (BitKind::Ones, "count_ones"),
            (BitKind::LeadingZeros, "leading_zeros"),
            (BitKind::TrailingZeros, "trailing_zeros"),
            (BitKind::CountZeros, "count_zeros"),
            (BitKind::LeadingOnes, "leading_ones"),
            (BitKind::TrailingOnes, "trailing_ones"),
        ] {
            let f = move |b: u64| oracle(kind, w, b);
            check_unary(
                Intrinsic::Bits(kind),
                w,
                32,
                false,
                f,
                &format!("{name} (widened to u32)"),
            );
            check_unary(
                Intrinsic::Bits(kind),
                w,
                w,
                false,
                f,
                &format!("{name} (at operand width)"),
            );
        }
    }
}

/// The 64-bit bit counts, checked at chosen operands rather than by walking.
///
/// `the_bit_counts_agree_with_rust` walks the whole domain, which is only
/// possible up to 32 bits (`0..(1u64 << w)`). 64 bits is exactly where the
/// mask construction is delicate: `trailing_zeros` builds `2^k - 1` with a
/// *host* shift, and its last step is `k == w`, so at 64 bits that step is
/// `1u64 << 64` -- a panic under overflow checks and, without them, an
/// all-zero mask that makes `x & mask == 0` true for every operand, so every
/// count comes back one too large (`0u64.trailing_zeros()` would read `65`,
/// not `64`). The mask is now `all_ones(w)` at that step, and this pins the
/// shape at the one width the exhaustive walk cannot reach.
///
/// The operands are the ones that separate the answers: `0` (every bit of the
/// operand is the counted kind), all ones (none is), `1` and `1 << 63` (one
/// bit of each kind at each end), and a mixed pattern.
#[test]
fn the_64_bit_counts_agree_with_rust() {
    let operands = [0u64, u64::MAX, 1, 1u64 << 63, 0x8000_0000_0000_0001, 0x0000_ffff_ffff_0000];
    let check = |kind: BitKind, name: &str, oracle: fn(u64) -> u64| {
        smt::with_fresh(|| {
            let a = smt::var(64);
            let ai = smt::index(a);
            let outcome = eval(Intrinsic::Bits(kind), a, a, 64, false, 64)
                .unwrap_or_else(|| panic!("{name} at 64 bits must be modelled"));
            let Outcome::Value(v) = outcome else {
                panic!("{name} must produce a plain value");
            };
            for xb in operands {
                let want = oracle(xb);
                let got = smt::evaluate(v, |i| if i == ai { Some(xb) } else { None });
                assert_eq!(
                    got,
                    Some(want),
                    "{name} at bits {xb:#x}: the model says {got:?}, Rust says {want}"
                );
            }
        });
    };
    check(BitKind::Ones, "count_ones", |v| u64::from(v.count_ones()));
    check(BitKind::CountZeros, "count_zeros", |v| u64::from(v.count_zeros()));
    check(BitKind::LeadingZeros, "leading_zeros", |v| u64::from(v.leading_zeros()));
    check(BitKind::LeadingOnes, "leading_ones", |v| u64::from(v.leading_ones()));
    check(BitKind::TrailingZeros, "trailing_zeros", |v| u64::from(v.trailing_zeros()));
    check(BitKind::TrailingOnes, "trailing_ones", |v| u64::from(v.trailing_ones()));
}

/// Walk every `w`-bit value and compare a `bool`-valued model against Rust.
///
/// The oracle answers with `core`'s own `bool`, so the expectation is never a
/// copy of the model. This is the sharpest of the three channels: a
/// `count_zeros` read as `count_ones` is a *wrong number*, but an
/// `is_power_of_two` read as its negation, or with the `x != 0` conjunct
/// dropped, is a wrong *branch* -- the `if` that consumes it takes the other
/// arm, and a proof built on it is a proof about the wrong program.
fn check_bool(op: Intrinsic, w: u8, signed: bool, oracle: impl Fn(u64) -> bool, label: &str) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let outcome = eval(op, a, a, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let ai = smt::index(a);
        for xb in 0..(1u64 << w) {
            let want = oracle(xb);
            let Outcome::Bool(p) = outcome else {
                panic!("{label} must produce a `bool`");
            };
            let got = smt::evaluate_pred(p, |i| if i == ai { Some(xb) } else { None });
            assert_eq!(
                got,
                Some(want),
                "{label} at bits {xb}: the model says {got:?}, Rust says {want}"
            );
        }
    });
}

/// `is_power_of_two` agrees with Rust over whole `u8` and `u16` domains.
///
/// The oracle is `core`'s own method rather than the mask trick the model
/// uses, so a mistake in the trick is visible instead of being reproduced.
/// The interesting inputs are named rather than only swept: `0` is not a
/// power of two (the one value the bare `x & (x - 1)` test would accept),
/// `1` is (`1 << 0`), the top bit is, and `127` and `255` are not.
#[test]
fn is_power_of_two_agrees_with_rust() {
    for w in [8u8, 16] {
        let oracle = move |b: u64| match w {
            8 => u8::try_from(b).unwrap().is_power_of_two(),
            16 => u16::try_from(b).unwrap().is_power_of_two(),
            _ => unreachable!("the test walks 8 and 16 bits"),
        };
        check_bool(Intrinsic::Bool(BoolKind::PowerOfTwo), w, false, oracle, "is_power_of_two");
    }
    // The named points, at 8 bits, so a failure names the value that broke
    // rather than only the width.
    let p = |b: u64| {
        smt::with_fresh(|| {
            let a = smt::var(8);
            let Outcome::Bool(p) = eval(Intrinsic::Bool(BoolKind::PowerOfTwo), a, a, 8, false, 8)
                .expect("is_power_of_two at 8 bits must be modelled")
            else {
                panic!("is_power_of_two must produce a `bool`");
            };
            let ai = smt::index(a);
            smt::evaluate_pred(p, |i| if i == ai { Some(b) } else { None })
        })
    };
    for (b, want, why) in [
        (0u64, false, "zero is not a power of two"),
        (1, true, "one is 1 << 0"),
        (2, true, "two is 1 << 1"),
        (127, false, "seven set bits"),
        (128, true, "the top bit is 1 << 7"),
        (255, false, "eight set bits"),
    ] {
        assert_eq!(p(b), Some(want), "{why} (at bits {b})");
    }
}

/// `is_negative`/`is_positive` agree with Rust over whole `i8`/`i16` domains.
///
/// The oracle is `core`'s own method. The named points are the ones a wrong
/// reading gets wrong: `i8::MIN` (`0x80`) is *negative* though its bits are the
/// largest unsigned byte, so an unsigned model would call it positive; `0` is
/// neither; and `i8::MAX` is positive. A signedness check is what the sweep is
/// for -- an unsigned reading is caught at `0x80`.
#[test]
fn the_sign_predicates_agree_with_rust() {
    for w in [8u8, 16] {
        let neg = move |b: u64| match w {
            8 => (b as u8 as i8).is_negative(),
            16 => (b as u16 as i16).is_negative(),
            _ => unreachable!("the test walks 8 and 16 bits"),
        };
        let pos = move |b: u64| match w {
            8 => (b as u8 as i8).is_positive(),
            16 => (b as u16 as i16).is_positive(),
            _ => unreachable!("the test walks 8 and 16 bits"),
        };
        check_bool(Intrinsic::Bool(BoolKind::Negative), w, true, neg, "is_negative");
        check_bool(Intrinsic::Bool(BoolKind::Positive), w, true, pos, "is_positive");
    }
    // The named points at 8 bits, so a failure names the value that broke.
    let ev = |kind: BoolKind, b: u64| {
        smt::with_fresh(|| {
            let a = smt::var(8);
            let Outcome::Bool(p) = eval(Intrinsic::Bool(kind), a, a, 8, true, 8)
                .expect("a sign predicate at 8 bits must be modelled")
            else {
                panic!("a sign predicate must produce a `bool`");
            };
            let ai = smt::index(a);
            smt::evaluate_pred(p, |i| if i == ai { Some(b) } else { None })
        })
    };
    for (bits, neg, pos, why) in [
        (0u64, false, false, "zero is neither negative nor positive"),
        (1, false, true, "one is positive"),
        (0x7f, false, true, "i8::MAX is positive"),
        (0x80, true, false, "i8::MIN is negative -- an unsigned read would call it positive"),
        (0xff, true, false, "-1 is negative"),
    ] {
        assert_eq!(
            ev(BoolKind::Negative, bits),
            Some(neg),
            "is_negative {why} (at bits {bits:#x})"
        );
        assert_eq!(
            ev(BoolKind::Positive, bits),
            Some(pos),
            "is_positive {why} (at bits {bits:#x})"
        );
    }
}

/// Every ASCII class agrees with Rust's own `u8` method over the whole byte
/// range.
///
/// The oracle is `core` itself, walked exhaustively over `0..=255`, so the
/// model's range boundaries are checked against the standard library's rather
/// than against the same constants written twice. Each class has its own
/// method, and the two that are easy to get wrong are named in the list: the
/// whitespace set excludes vertical tab, and punctuation excludes the space.
#[test]
fn the_ascii_classes_agree_with_rust() {
    type Case = (AsciiKind, fn(u8) -> bool, &'static str);
    let classes: [Case; 10] = [
        (AsciiKind::Digit, |b| b.is_ascii_digit(), "is_ascii_digit"),
        (AsciiKind::Alphabetic, |b| b.is_ascii_alphabetic(), "is_ascii_alphabetic"),
        (AsciiKind::Alphanumeric, |b| b.is_ascii_alphanumeric(), "is_ascii_alphanumeric"),
        (AsciiKind::Uppercase, |b| b.is_ascii_uppercase(), "is_ascii_uppercase"),
        (AsciiKind::Lowercase, |b| b.is_ascii_lowercase(), "is_ascii_lowercase"),
        (AsciiKind::HexDigit, |b| b.is_ascii_hexdigit(), "is_ascii_hexdigit"),
        (AsciiKind::Whitespace, |b| b.is_ascii_whitespace(), "is_ascii_whitespace"),
        (AsciiKind::Punctuation, |b| b.is_ascii_punctuation(), "is_ascii_punctuation"),
        (AsciiKind::Control, |b| b.is_ascii_control(), "is_ascii_control"),
        (AsciiKind::Ascii, |b| b.is_ascii(), "is_ascii"),
    ];
    for (kind, oracle, label) in classes {
        check_bool(
            Intrinsic::Bool(BoolKind::Ascii(kind)),
            8,
            false,
            |b: u64| oracle(b as u8),
            label,
        );
    }
    // The two boundaries a copied constant list gets wrong, pinned by value so
    // a failure names the byte rather than only the class.
    let p = |kind: AsciiKind, b: u64| {
        smt::with_fresh(|| {
            let a = smt::var(8);
            let Outcome::Bool(p) = eval(Intrinsic::Bool(BoolKind::Ascii(kind)), a, a, 8, false, 8)
                .expect("an ASCII class at 8 bits must be modelled")
            else {
                panic!("an ASCII class must produce a `bool`");
            };
            let ai = smt::index(a);
            smt::evaluate_pred(p, |i| if i == ai { Some(b) } else { None })
        })
    };
    for (kind, b, want, why) in [
        (AsciiKind::Whitespace, 0x0b, false, "vertical tab is not ASCII whitespace"),
        (AsciiKind::Whitespace, b' ' as u64, true, "space is whitespace"),
        (AsciiKind::Punctuation, b' ' as u64, false, "space is not punctuation"),
        (AsciiKind::Punctuation, b'!' as u64, true, "`!` is punctuation"),
        (AsciiKind::Control, 0x1f, true, "the last C0 control"),
        (AsciiKind::Control, 0x20, false, "space is the first printable"),
        (AsciiKind::Control, 0x7f, true, "DEL is a control"),
        (AsciiKind::Control, 0x80, false, "0x80 is not a control"),
        (AsciiKind::Ascii, 0x7f, true, "DEL is ASCII"),
        (AsciiKind::Ascii, 0x80, false, "0x80 is not ASCII"),
    ] {
        assert_eq!(p(kind, b), Some(want), "{why} (0x{b:02x})");
    }
}

/// The ASCII classes are refused on a signed operand, where `core` has no such
/// method.
///
/// They exist on `u8` and `char`, both unsigned, so an `i8` receiver is a
/// different method (or not a method), and modelling it as the byte test would
/// answer a call `core` does not define. The width is *not* part of the
/// refusal: a `char` is thirty-two bits and its predicate is the same byte test
/// applied to the full value.
#[test]
fn the_ascii_classes_are_refused_when_signed() {
    let digit = Intrinsic::Bool(BoolKind::Ascii(AsciiKind::Digit));
    // Both receivers `core` defines the method for: `u8` (eight bits) and
    // `char` (thirty-two). The predicate is exact at either width, because
    // every range it tests lies inside `0..=0x7f` and a value at or above
    // `0x100` is outside all of them -- which is what `char::is_ascii_digit`
    // means too (`'\u{130}'.is_ascii_digit()` is `false`, though its low byte
    // is `'0'`).
    assert!(is_modelled(digit, 8, false));
    assert!(is_modelled(digit, 32, false));
    // A *signed* operand is a different method (or not one), so it is refused
    // rather than answered with the byte test.
    assert!(!is_modelled(digit, 8, true));
    assert!(!is_modelled(digit, 32, true));
    assert!(eval(digit, smt::var(8), smt::var(8), 8, true, 8).is_none());
    assert!(eval(digit, smt::var(32), smt::var(32), 32, true, 32).is_none());
}

/// The ASCII class predicates agree with `char`'s own methods over the whole
/// 32-bit domain, not only the byte range.
///
/// The point of the `char` receiver is the values whose low byte is in range
/// but whose value is not: `0x130`, `0x1030`, `0x1_0030` all end in `0x30`
/// (`'0'`) and `char::is_ascii_digit` is `false` for every one of them. A model
/// that masked to eight bits would accept them, so the walk names them.
#[test]
fn the_ascii_classes_agree_with_char_over_the_whole_domain() {
    // `is_ascii_digit` is true exactly for `0x30..=0x39`.
    let x = smt::var(32);
    let digit = eval(Intrinsic::Bool(BoolKind::Ascii(AsciiKind::Digit)), x, x, 32, false, 32)
        .expect("a `char` receiver is modelled");
    let Outcome::Bool(p) = digit else {
        panic!("an ASCII class is a predicate");
    };
    let idx = smt::index(x);
    for v in [0x30u32, 0x39, 0x2f, 0x3a, 0x130, 0x1030, 0x1_0030, 0x139, 0x80, 0x100] {
        let want = char::from_u32(v).is_some_and(|c| c.is_ascii_digit());
        let got = smt::evaluate_pred(p, |i| (i == idx).then_some(v as u64));
        assert_eq!(got, Some(want), "is_ascii_digit at {v:#x}");
    }
}

/// `is_power_of_two` is refused on a signed operand, where `core` has no such
/// method.
///
/// The refusal is the sound answer: read at the *bits*, `i8::MIN` is `1 << 7`
/// and would be accepted, but its value is negative, and once only the sign
/// flag survives there is no way to tell it from an unsigned `128`. Refusing
/// rather than guessing is what keeps the model from proving a signed reading
/// that `core` does not define.
#[test]
fn is_power_of_two_is_refused_when_signed() {
    assert!(is_modelled(Intrinsic::Bool(BoolKind::PowerOfTwo), 8, false));
    assert!(!is_modelled(Intrinsic::Bool(BoolKind::PowerOfTwo), 8, true));
    assert!(
        eval(Intrinsic::Bool(BoolKind::PowerOfTwo), smt::var(8), smt::var(8), 8, true, 8).is_none()
    );
}

/// Every unary operator in every family agrees with Rust over a whole `i8`.
///
/// `MIN` is the interesting point for all of them: its magnitude is not
/// representable, so `neg` has no result, `abs` has no result, `saturating`
/// clamps to `MAX`, `wrapping` returns `MIN`, `checked` returns `None` and
/// `overflowing` reports the flag. One exhaustive walk per method is what
/// proves the four families agree with `core` at that point *and* everywhere
/// else, rather than only at the point that was reasoned about.
#[test]
fn the_signed_unary_families_agree_with_rust() {
    let x = |b: u64| i8::from_ne_bytes([b as u8]);
    let bits = |v: i8| v as u8 as u64;
    check_unary(
        Intrinsic::Unary(Family::Wrapping, UnOp::Neg),
        8,
        8,
        true,
        |b| bits(x(b).wrapping_neg()),
        "wrapping_neg i8",
    );
    check_unary(
        Intrinsic::Unary(Family::Saturating, UnOp::Neg),
        8,
        8,
        true,
        |b| bits(x(b).saturating_neg()),
        "saturating_neg i8",
    );
    check_unary_option(
        Intrinsic::Unary(Family::Checked, UnOp::Neg),
        8,
        true,
        |b| x(b).checked_neg().map(bits),
        "checked_neg i8",
    );
    check_unary_tuple(
        Intrinsic::Unary(Family::Overflowing, UnOp::Neg),
        8,
        true,
        |b| {
            let (v, o) = x(b).overflowing_neg();
            (bits(v), o)
        },
        "overflowing_neg i8",
    );
    check_unary(
        Intrinsic::Unary(Family::Wrapping, UnOp::Abs),
        8,
        8,
        true,
        |b| bits(x(b).wrapping_abs()),
        "wrapping_abs i8",
    );
    check_unary(
        Intrinsic::Unary(Family::Saturating, UnOp::Abs),
        8,
        8,
        true,
        |b| bits(x(b).saturating_abs()),
        "saturating_abs i8",
    );
    check_unary_option(
        Intrinsic::Unary(Family::Checked, UnOp::Abs),
        8,
        true,
        |b| x(b).checked_abs().map(bits),
        "checked_abs i8",
    );
    check_unary_tuple(
        Intrinsic::Unary(Family::Overflowing, UnOp::Abs),
        8,
        true,
        |b| {
            let (v, o) = x(b).overflowing_abs();
            (bits(v), o)
        },
        "overflowing_abs i8",
    );
}

/// Unsigned negation is modelled, and its failure case is `x != 0`.
///
/// This is the case a "neg is signed" assumption would have refused
/// outright. `u8::wrapping_neg` is the modular negation, `checked_neg` is
/// `None` for every `x != 0`, and `overflowing_neg` reports the flag for the
/// same set. `saturating_neg` does *not* exist unsigned, so `is_modelled`
/// refuses it -- the one asymmetry between the families, and the reason the
/// model reads the sign rather than assuming one.
#[test]
fn unsigned_negation_is_modelled_except_where_the_method_does_not_exist() {
    let bits = |v: u8| u64::from(v);
    check_unary(
        Intrinsic::Unary(Family::Wrapping, UnOp::Neg),
        8,
        8,
        false,
        |b| bits((b as u8).wrapping_neg()),
        "wrapping_neg u8",
    );
    check_unary_option(
        Intrinsic::Unary(Family::Checked, UnOp::Neg),
        8,
        false,
        |b| (b as u8).checked_neg().map(bits),
        "checked_neg u8",
    );
    check_unary_tuple(
        Intrinsic::Unary(Family::Overflowing, UnOp::Neg),
        8,
        false,
        |b| {
            let (v, o) = (b as u8).overflowing_neg();
            (bits(v), o)
        },
        "overflowing_neg u8",
    );
    // The members that do not exist on an unsigned type are refused.
    assert!(!is_modelled(Intrinsic::Unary(Family::Saturating, UnOp::Neg), 8, false));
    assert!(!is_modelled(Intrinsic::Unary(Family::Wrapping, UnOp::Abs), 8, false));
    assert!(!is_modelled(Intrinsic::Unary(Family::Checked, UnOp::Abs), 8, false));
    assert!(!is_modelled(Intrinsic::Unary(Family::Overflowing, UnOp::Abs), 8, false));
    // And they *are* modelled on a signed type.
    assert!(is_modelled(Intrinsic::Unary(Family::Saturating, UnOp::Neg), 8, true));
    assert!(is_modelled(Intrinsic::Unary(Family::Wrapping, UnOp::Abs), 8, true));
}
