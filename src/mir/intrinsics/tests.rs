//! Every model against Rust's own method: over all inputs of the 8-bit types, and over
//! the inputs where a definition can break at the wider ones.
//!
//! The method is called by name on both sides, so a line here cannot compare a model
//! with a method it does not stand for.

use super::{Outcome, classify, eval, eval::is_modelled, pow_exponent_fits};
use crate::smt::{self, Var};

/// What a call did, as bits.
#[derive(Debug, PartialEq)]
enum Did {
    Value(u128),
    Option(Option<u128>),
    Pair(u128, bool),
    Bool(bool),
    /// Panicked, and in a build without overflow checks would have returned this, when it
    /// is an overflow at all: a division by zero returns in no build.
    Panic(Option<u128>),
}

/// A primitive number as the model sees it.
trait Num: Copy {
    const WIDTH: u8;
    const SIGNED: bool;
    fn bits(self) -> u128;
    fn of(bits: u128) -> Self;
}

macro_rules! num {
    ($($t:ty = $u:ty, $w:literal, $s:literal;)*) => {$(
        impl Num for $t {
            const WIDTH: u8 = $w;
            const SIGNED: bool = $s;
            fn bits(self) -> u128 { self as $u as u128 }
            fn of(bits: u128) -> Self { bits as $t }
        }
        impl From<$t> for Did { fn from(v: $t) -> Did { Did::Value(v.bits()) } }
        impl From<Option<$t>> for Did {
            fn from(v: Option<$t>) -> Did { Did::Option(v.map(Num::bits)) }
        }
        impl From<($t, bool)> for Did { fn from(v: ($t, bool)) -> Did { Did::Pair(v.0.bits(), v.1) } }
    )*};
}
num! {
    u8 = u8, 8, false; u16 = u16, 16, false; u32 = u32, 32, false; u64 = u64, 64, false;
    u128 = u128, 128, false;
    i8 = u8, 8, true; i16 = u16, 16, true; i32 = u32, 32, true; i64 = u64, 64, true;
    i128 = u128, 128, true;
}
impl From<bool> for Did {
    fn from(v: bool) -> Did {
        Did::Bool(v)
    }
}

/// The inputs a method is tried on: all of them at 8 bits, and otherwise the powers of
/// two with their neighbours, their negations, and some patterns with distinct bytes.
fn inputs<T: Num>() -> Vec<T> {
    if T::WIDTH == 8 {
        return (0..256).map(T::of).collect();
    }
    let mut v = vec![0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 10, 99, 1000, 65_521];
    v.extend([
        0x0011_2233_4455_6677_8899_aabb_ccdd_eeff,
        u128::MAX / 10,
        10u128.pow(20),
        10u128.pow(38),
    ]);
    for k in 0..T::WIDTH {
        // Every power up to a byte, then those around a byte's edge.
        if k <= 8 || (k % 8 <= 1 || k % 8 == 7) && (k <= 64 || k % 16 >= 7) {
            let p = 1u128 << k;
            v.extend([p, p - 1, p + 1, p.wrapping_neg()]);
        }
    }
    let mut v: Vec<u128> = v.into_iter().map(|b| T::of(b).bits()).collect();
    v.sort_unstable();
    v.dedup();
    v.into_iter().map(T::of).collect()
}

/// Check one method on every pair of inputs. A method without an argument is given one
/// arbitrary `y`.
fn agree<T: Num, A: Num>(method: &str, ys: &[A], ret_w: u8, rust: impl Fn(T, A) -> Did) {
    let op = classify(method).unwrap_or_else(|| panic!("`{method}` is not classified"));
    if !is_modelled(op, T::WIDTH, T::SIGNED) {
        return;
    }
    smt::with_fresh(|| {
        let (a, b) = (smt::var(T::WIDTH), smt::var(A::WIDTH));
        let got = eval(op, a, b, T::WIDTH, T::SIGNED, ret_w)
            .unwrap_or_else(|| panic!("`{method}` at {} bits is not evaluated", T::WIDTH));
        let (ai, bi) = (smt::index(a), smt::index(b));
        for x in inputs::<T>() {
            for &y in ys {
                let env = |i: u32| match i {
                    i if i == ai => Some(x.bits()),
                    i if i == bi => Some(y.bits()),
                    _ => None,
                };
                let word = |v: Var| smt::evaluate(v, env).expect("a closed term");
                let truth = |p| smt::evaluate_pred(p, env).expect("a closed predicate");
                let want = rust(x, y);
                let got = match got {
                    Outcome::Value(v) => Did::Value(word(v)),
                    Outcome::Bool(p) => Did::Bool(truth(p)),
                    Outcome::Option { tag, payload } => {
                        Did::Option((word(tag) == 1).then(|| word(payload)))
                    }
                    Outcome::Tuple { value, overflowed } => {
                        Did::Pair(word(value), truth(overflowed))
                    }
                    Outcome::ValueOrPanic { value, fails } if truth(fails) => {
                        let defined = !matches!(want, Did::Panic(None));
                        Did::Panic(defined.then(|| word(value)))
                    }
                    Outcome::ValueOrPanic { value, .. } => Did::Value(word(value)),
                };
                let (sign, w) = (if T::SIGNED { 'i' } else { 'u' }, T::WIDTH);
                assert_eq!(got, want, "{sign}{w}::{method} of {:#x} and {:#x}", x.bits(), y.bits());
            }
        }
    });
}

/// [`agree`] for a method that panics where its checked form has no answer. `wraps` is
/// what a build without overflow checks returns there, if it returns.
fn panics<T: Num, A: Num, R: Num + Into<Did>>(
    method: &str,
    ys: &[A],
    checked: impl Fn(T, A) -> Option<R>,
    wraps: impl Fn(T, A) -> Option<R>,
) {
    agree::<T, A>(method, ys, R::WIDTH, |x, y| match checked(x, y) {
        Some(v) => v.into(),
        None => Did::Panic(wraps(x, y).map(Num::bits)),
    });
}

/// Run a block once per type, with `T` as its name.
macro_rules! each {
    ($($t:ty)* => $body:block) => {$({ type T = $t; $body })*};
}

/// `x.method(y)` for each named method, with `y` of the receiver's type or the one given.
macro_rules! binary {
    ($a:ty; $($m:ident)*) => {$(
        agree::<T, $a>(stringify!($m), &inputs::<$a>(), T::WIDTH, |x, y| x.$m(y).into());
    )*};
}

/// `x.method()` for each named method, which returns a number as wide as `$r`.
macro_rules! unary {
    ($r:ty; $($m:ident)*) => {$(
        agree::<T, u8>(stringify!($m), &[0], <$r>::WIDTH, |x, _| x.$m().into());
    )*};
}

#[test]
fn addition_and_subtraction() {
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => {
        binary!(T; wrapping_add saturating_add checked_add overflowing_add
                   wrapping_sub saturating_sub checked_sub overflowing_sub);
    });
}

#[test]
fn addition_of_the_other_signedness() {
    macro_rules! mixed {
        ($($u:ty, $i:ty;)*) => {$({
            { type T = $u; binary!($i; wrapping_add_signed saturating_add_signed
                                       checked_add_signed overflowing_add_signed); }
            { type T = $i; binary!($u; wrapping_add_unsigned saturating_add_unsigned
                                       checked_add_unsigned overflowing_add_unsigned); }
        })*};
    }
    mixed! { u8, i8; u16, i16; u32, i32; u64, i64; u128, i128; }
}

#[test]
fn multiplication() {
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => {
        binary!(T; wrapping_mul saturating_mul checked_mul overflowing_mul);
    });
}

#[test]
fn division() {
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => { binary!(T; checked_div checked_rem); });
}

/// The families that wrap or clamp still panic on a zero divisor, in every build.
#[test]
fn a_family_does_not_make_division_total() {
    each!(u8 u16 u64 u128 i8 i16 i64 i128 => {
        let ys = inputs::<T>();
        panics::<T, T, T>("wrapping_div", &ys, |x, y| (y != 0).then(|| x.wrapping_div(y)), |_, _| None);
        panics::<T, T, T>("wrapping_rem", &ys, |x, y| (y != 0).then(|| x.wrapping_rem(y)), |_, _| None);
        panics::<T, T, T>("saturating_div", &ys, |x, y| (y != 0).then(|| x.saturating_div(y)), |_, _| None);
    });
}

/// `MIN / -1` overflows, and `/` panics on it even where overflow checks are off.
#[test]
fn euclidean_division() {
    each!(u8 u16 u64 u128 i8 i16 i64 i128 => {
        let ys = inputs::<T>();
        panics::<T, T, T>("div_euclid", &ys, T::checked_div_euclid, |_, _| None);
        panics::<T, T, T>("rem_euclid", &ys, T::checked_rem_euclid, |_, _| None);
    });
    each!(u8 u16 u64 u128 => {
        let up = |x: T, y: T| (y != 0).then(|| x.div_ceil(y));
        panics::<T, T, T>("div_ceil", &inputs(), up, |_, _| None);
    });
}

#[test]
fn negation_and_magnitude() {
    each!(i8 i16 i32 i64 i128 => {
        unary!(T; wrapping_neg saturating_neg checked_neg overflowing_neg
                  wrapping_abs saturating_abs checked_abs overflowing_abs
                  unsigned_abs signum is_negative is_positive);
        panics::<T, u8, T>("abs", &[0], |x, _| x.checked_abs(), |x, _| Some(x.wrapping_abs()));
    });
    each!(u8 u16 u32 u64 u128 => { unary!(T; wrapping_neg checked_neg overflowing_neg); });
}

#[test]
fn distance_and_midpoint() {
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => { binary!(T; abs_diff); });
    each!(u8 u16 u32 => { binary!(T; midpoint); });
    // `midpoint` of the signed types is newer than this crate's oldest compiler, so its
    // definition stands in: the exact sum, halved toward zero.
    agree::<i8, i8>("midpoint", &inputs(), 8, |x, y| (((x as i32 + y as i32) / 2) as i8).into());
    agree::<i32, i32>("midpoint", &inputs(), 32, |x, y| {
        (((x as i64 + y as i64) / 2) as i32).into()
    });
}

/// `cast_signed`, `cast_unsigned` and `is_multiple_of` are newer than the oldest compiler
/// too, and each documents what it is short for.
#[test]
fn methods_newer_than_the_oldest_compiler() {
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => {
        let name = if T::SIGNED { "cast_unsigned" } else { "cast_signed" };
        agree::<T, u8>(name, &[0], T::WIDTH, |x, _| Did::Value(x.bits()));
    });
    each!(u8 u16 u64 u128 => {
        agree::<T, T>("is_multiple_of", &inputs(), T::WIDTH, |x, y| {
            Did::Bool(if y == 0 { x == 0 } else { x % y == 0 })
        });
    });
}

#[test]
fn shifts_and_rotations() {
    // The amount is a `u32` whatever the receiver, and is not reduced by the caller.
    let ns: Vec<u32> =
        (0..=70).chain([126, 127, 128, 129, 255, 256, 257, 1 << 31, u32::MAX]).collect();
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => {
        macro_rules! by {
            ($($m:ident)*) => {$(
                agree::<T, u32>(stringify!($m), &ns, T::WIDTH, |x, n| x.$m(n).into());
            )*};
        }
        by!(wrapping_shl wrapping_shr checked_shl checked_shr overflowing_shl overflowing_shr
            rotate_left rotate_right);
    });
}

#[test]
fn counts_and_byte_orders() {
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => {
        unary!(u32; count_ones count_zeros leading_zeros leading_ones trailing_zeros
                    trailing_ones);
        unary!(T; reverse_bits swap_bytes to_be to_le);
        for m in ["from_be", "from_le"] {
            let f = if m == "from_be" { T::from_be } else { T::from_le };
            agree::<T, u8>(m, &[0], T::WIDTH, |x, _| f(x).into());
        }
    });
}

#[test]
fn logarithms() {
    each!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 => {
        unary!(u32; checked_ilog2 checked_ilog10);
        panics::<T, u8, u32>("ilog2", &[0], |x, _| x.checked_ilog2(), |_, _| None);
        panics::<T, u8, u32>("ilog10", &[0], |x, _| x.checked_ilog10(), |_, _| None);
    });
}

#[test]
fn powers_of_two_and_multiples() {
    each!(u8 u16 u32 u64 u128 => {
        unary!(T; is_power_of_two checked_next_power_of_two);
        let up = |x: T, _| x.checked_next_power_of_two();
        panics::<T, u8, T>("next_power_of_two", &[0], up, |_, _| Some(0));
    });
    each!(u8 u16 => {
        binary!(T; checked_next_multiple_of);
        let wraps = |x: T, y: T| match x.checked_rem(y)? {
            0 => Some(x),
            r => Some(x.wrapping_add(y - r)),
        };
        let up = |x: T, y: T| x.checked_next_multiple_of(y);
        panics::<T, T, T>("next_multiple_of", &inputs(), up, wraps);
    });
}

#[test]
fn ascii() {
    macro_rules! classes {
        ($($m:ident)*) => {$(
            agree::<u8, u8>(stringify!($m), &[0], 8, |x, _| x.$m().into());
            // `char` has the same methods, on any code point.
            smt::with_fresh(|| {
                let c = smt::var(32);
                let op = classify(stringify!($m)).expect("a class");
                let Some(Outcome::Bool(p)) = eval(op, c, c, 32, false, 32) else { panic!() };
                for x in (0..0x300).chain([0x1_f600, 0x10_ffff]) {
                    let want = char::from_u32(x).expect("a code point").$m();
                    let got = smt::evaluate_pred(p, |_| Some(u128::from(x)));
                    assert_eq!(got, Some(want), "char::{} of {x:#x}", stringify!($m));
                }
            });
        )*};
    }
    classes!(is_ascii is_ascii_digit is_ascii_alphabetic is_ascii_alphanumeric
             is_ascii_uppercase is_ascii_lowercase is_ascii_hexdigit is_ascii_whitespace
             is_ascii_punctuation is_ascii_graphic is_ascii_control);
    {
        type T = u8;
        unary!(u8; to_ascii_uppercase to_ascii_lowercase);
    }
}

/// Exponents where the fold's control flow can differ: every small one, and the powers
/// of two with their neighbours up to the last bit.
fn exponents() -> Vec<u32> {
    let around = (0..32).flat_map(|k| [(1u32 << k) - 1, 1 << k, (1 << k) + 1]);
    (0..=20).chain(around).chain([u32::MAX, u32::MAX - 1]).collect()
}

#[test]
fn powers() {
    each!(u8 i8 => {
        let es = exponents();
        agree::<T, u32>("wrapping_pow", &es, T::WIDTH, |x, e| x.wrapping_pow(e).into());
        agree::<T, u32>("saturating_pow", &es, T::WIDTH, |x, e| x.saturating_pow(e).into());
        agree::<T, u32>("checked_pow", &es, T::WIDTH, |x, e| x.checked_pow(e).into());
        agree::<T, u32>("overflowing_pow", &es, T::WIDTH, |x, e| x.overflowing_pow(e).into());
        let wraps = |x: T, e: u32| Some(x.wrapping_pow(e));
        panics::<T, u32, T>("pow", &es, |x, e| x.checked_pow(e), wraps);
    });
}

/// A constant exponent builds only the steps that run, so it reaches wider bases. The two
/// folds are separate code, so this compares each with Rust rather than with the other.
#[test]
fn a_constant_exponent_reaches_wider_bases() {
    each!(u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 => {
        for e in [0u32, 1, 2, 3, 4, 7, 8, 13, 31, 32, 255] {
            smt::with_fresh(|| {
                let x = smt::var(T::WIDTH);
                let op = classify("overflowing_pow").expect("a power");
                let got = eval(op, x, smt::word(e.into(), 32), T::WIDTH, T::SIGNED, T::WIDTH);
                let Some(Outcome::Tuple { value, overflowed }) = got else {
                    panic!("a constant exponent is modelled at {} bits", T::WIDTH)
                };
                for v in inputs::<T>() {
                    let env = |_| Some(v.bits());
                    let got = (smt::evaluate(value, env), smt::evaluate_pred(overflowed, env));
                    let (want, over) = v.overflowing_pow(e);
                    assert_eq!(got, (Some(want.bits()), Some(over)), "{v} to the {e}");
                }
            });
        }
    });
    let (x, e) = (smt::var(16), smt::var(32));
    let op = classify("wrapping_pow").expect("a power");
    assert!(eval(op, x, e, 16, false, 16).is_none(), "a symbolic exponent stays narrow");
    // The fold runs 32 steps, so a wider exponent would lose its top bits.
    assert!(pow_exponent_fits(32) && !pow_exponent_fits(33));
}

/// The fold is a graph with heavy sharing. A walk that revisits a shared term once per
/// path to it never returns, so reaching the assertion is most of the test.
#[test]
fn a_symbolic_power_returns_a_verdict() {
    for w in [4u8, 6, 8] {
        smt::with_fresh(|| {
            let op = classify("wrapping_pow").expect("a power");
            let Some(Outcome::Value(v)) = eval(op, smt::var(w), smt::var(32), w, false, w) else {
                panic!("a small power is modelled")
            };
            let verdict = smt::prove(smt::eq(v, v));
            assert!(matches!(verdict, smt::Verdict::Valid | smt::Verdict::Unknown), "{verdict:?}");
        });
    }
}

/// A name that denotes nothing here, and an operation on a type without it.
#[test]
fn what_is_not_defined_is_refused() {
    for m in [
        "unchecked_add",
        "unchecked_pow",
        "wrapping",
        "wrapping_",
        "checked_shl_thing",
        "count_ones_signed",
        "is_ascii_",
        "is_ascii_digits",
        "powf",
        "add",
        "neg",
        "div_floor",
        "isqrt",
        "",
    ] {
        assert_eq!(classify(m), None, "`{m}` has no definition here");
    }
    for (m, w, signed) in [
        // The flag reports `MIN / -1`, but a zero divisor still panics, and a `(T, bool)`
        // has nowhere to say so.
        ("overflowing_div", 8, true),
        ("overflowing_rem", 8, false),
        ("saturating_rem", 8, false),
        ("saturating_shl", 8, false),
        ("saturating_neg", 8, false),
        ("abs", 8, false),
        ("signum", 8, false),
        ("is_negative", 8, false),
        ("is_power_of_two", 8, true),
        ("next_power_of_two", 8, true),
        ("is_ascii_digit", 8, true),
        ("to_ascii_uppercase", 32, false),
        ("div_ceil", 8, true),
        // An amount reduced by masking is the remainder only at a power of two.
        ("rotate_left", 12, false),
        ("wrapping_shl", 24, false),
    ] {
        let op = classify(m).unwrap_or_else(|| panic!("`{m}` is a name"));
        assert!(!is_modelled(op, w, signed), "`{m}` at {w} bits, signed: {signed}");
    }
}
