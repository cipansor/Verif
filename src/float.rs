//! Floating point, as Rust computes it: IEEE 754 with the nearest number, and the even one of
//! two that are as near.
//!
//! A number is a word with the bits that `f32::to_bits` gives. The width says the format: 32
//! bits are an `f32`, 64 an `f64`, 16 the half that machines have, and 8 one with four bits of
//! exponent, whose numbers can all be tried.
//!
//! ```
//! use verif::{float, smt};
//!
//! smt::with_fresh(|| {
//!     let x = smt::var(32);
//!     let of = |x: f32| smt::word(x.to_bits().into(), 32);
//!     let within = |x| smt::and(float::le(of(0.0), x), float::le(x, of(1.0)));
//!     let scaled = float::mul(x, of(0.5));
//!     assert!(smt::prove_implies(within(x), within(scaled)).is_proved());
//!     // Half of a number is less, but not of 0, of the least there is, or of what is none.
//!     assert!(!smt::prove(float::lt(scaled, x)).is_proved());
//! });
//! ```
//!
//! Rust leaves open which NaN an operation gives. Here it is always [the same](nan), so a
//! statement about the bits of one is about this module and not about a processor.
//!
//! # Panics
//!
//! Every function here does when a number has a width that is no format, or two numbers have
//! different ones.

use crate::smt::{self, Pred, Shift, Var, truncate, word};

/// The width in which exponents are computed. Those of an `f64` are within 3000 of zero.
const E: u8 = 16;

/// How the bits of a number are divided: a sign, the exponent and the fraction.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Format {
    width: u8,
    fraction: u8,
}

impl Format {
    fn of_width(width: u8) -> Format {
        let fraction = match width {
            8 => 3,
            16 => 10,
            32 => 23,
            64 => 52,
            _ => panic!("no floating point number has {width} bits"),
        };
        Format { width, fraction }
    }

    fn of(x: Var) -> Format {
        // What has no meaning, or no room, has no width either, and what is made of it is
        // the same.
        Format::of_width(if smt::has_meaning(x) { smt::bits(x) } else { 8 })
    }

    fn of_both(x: Var, y: Var) -> Format {
        let f = Format::of(x);
        let have_meaning = smt::has_meaning(x) && smt::has_meaning(y);
        assert!(f == Format::of(y) || !have_meaning, "two numbers of different formats");
        f
    }

    /// The largest exponent, which infinity and NaN have.
    fn top(self) -> i32 {
        (1 << (self.width - 1 - self.fraction)) - 1
    }

    fn bias(self) -> i32 {
        self.top() / 2
    }

    /// How far the unit of the last place of a number is from its exponent, which is what a
    /// significand counts.
    fn unit(self) -> i32 {
        self.bias() + i32::from(self.fraction)
    }

    fn number(self, bits: u128) -> Var {
        word(bits, self.width)
    }

    fn infinity(self) -> u128 {
        (self.top() as u128) << self.fraction
    }

    fn one(self) -> u128 {
        (self.bias() as u128) << self.fraction
    }

    fn nan(self) -> Var {
        self.number(self.infinity() | 1 << (self.fraction - 1))
    }

    /// The exponent as it is written, and the fraction.
    fn fields(self, x: Var) -> (Var, Var) {
        let exponent = smt::lshr(self.magnitude(x), self.fraction.into());
        (truncate(exponent, E), truncate(x, self.fraction))
    }

    /// The bits without the sign.
    fn magnitude(self, x: Var) -> Var {
        smt::band(x, word(smt::mask(self.width - 1), self.width))
    }

    fn with_sign(self, negative: Pred, x: Var) -> Var {
        let sign = self.number(1 << (self.width - 1));
        smt::bor(x, smt::ite(negative, sign, self.number(0)))
    }

    /// A finite number as `significand * 2^(exponent - unit)`.
    fn finite(self, x: Var) -> (Var, Var) {
        let (exponent, fraction) = self.fields(x);
        let wide = self.fraction + 1;
        let small = smt::eq_const(exponent, 0);
        let hidden = smt::ite(small, word(0, wide), word(1 << self.fraction, wide));
        (smt::ite(small, int(1), exponent), smt::bor(truncate(fraction, wide), hidden))
    }
}

fn int(k: i32) -> Var {
    word(k as u128 & smt::mask(E), E)
}

fn plus(x: Var, k: i32) -> Var {
    smt::add(x, int(k))
}

/// The bit `p` in `width` bits.
fn bit(p: Pred, width: u8) -> Var {
    smt::ite(p, word(1, width), word(0, width))
}

/// `x` shifted until its highest bit is set, and by how much. Zero stays zero.
fn normalized(mut x: Var) -> (Var, Var) {
    let w = smt::bits(x);
    let mut by = int(0);
    for k in (0..7).rev().map(|i| 1u8 << i).filter(|k| *k < w) {
        let clear = smt::ult_const(x, 1 << (w - k));
        x = smt::ite(clear, smt::shl(x, k.into()), x);
        by = smt::bor(by, smt::ite(clear, int(k.into()), int(0)));
    }
    (x, by)
}

/// `x >> by`, with the lowest bit set where one was lost.
fn shifted(x: Var, by: Var) -> Var {
    let w = smt::bits(x);
    let out = smt::shift_var(Shift::LogicalRight, x, by);
    let back = smt::shift_var(Shift::Left, out, by);
    smt::bor(out, bit(smt::not(smt::eq(back, x)), w))
}

/// The number of a format nearest to `significand * 2^(exponent - unit)`. The lowest bit of
/// the significand may stand for something that is less than it and not zero, if there are
/// two bits between it and the fraction when the highest is set.
fn rounded(f: Format, negative: Pred, exponent: Var, significand: Var) -> Var {
    let w = smt::bits(significand).max(f.fraction + 3);
    let (x, by) = normalized(truncate(significand, w));
    // What is below the fraction.
    let below = w - 1 - f.fraction;
    let exponent = plus(smt::sub(exponent, by), below.into());
    let small = smt::sle(exponent, int(0));
    let x = smt::ite(small, shifted(x, smt::sub(int(1), exponent)), x);
    let exponent = smt::ite(small, int(1), exponent);
    let (kept, lost) = (smt::lshr(x, below.into()), truncate(x, below));
    let half = word(1 << (below - 1), below);
    let up = smt::or(smt::ult(half, lost), smt::and(smt::eq(half, lost), smt::bit_set(kept, 0)));
    // The highest bit adds one to the exponent, and so does rounding up to a power of two.
    let field = smt::shl(truncate(plus(exponent, -1), f.width), f.fraction.into());
    let sum = smt::add(smt::add(field, truncate(kept, f.width)), bit(up, f.width));
    let large = smt::sle(int(f.top()), exponent);
    let out = smt::ite(large, f.number(f.infinity()), sum);
    let zero = smt::eq_const(significand, 0);
    f.with_sign(negative, smt::ite(zero, f.number(0), out))
}

/// The NaN that the operations here give: quiet, positive, and with nothing else set.
pub fn nan(width: u8) -> Var {
    Format::of_width(width).nan()
}

/// `x.is_nan()`
pub fn is_nan(x: Var) -> Pred {
    let f = Format::of(x);
    smt::ugt_const(f.magnitude(x), f.infinity())
}

/// `x.is_infinite()`
pub fn is_infinite(x: Var) -> Pred {
    let f = Format::of(x);
    smt::eq_const(f.magnitude(x), f.infinity())
}

/// `x.is_finite()`
pub fn is_finite(x: Var) -> Pred {
    let f = Format::of(x);
    smt::ult_const(f.magnitude(x), f.infinity())
}

/// `x == 0.0`, of either sign.
pub fn is_zero(x: Var) -> Pred {
    smt::eq_const(Format::of(x).magnitude(x), 0)
}

/// `x.is_sign_negative()`
pub fn is_sign_negative(x: Var) -> Pred {
    smt::bit_set(x, u32::from(Format::of(x).width) - 1)
}

/// `x == y`
pub fn eq(x: Var, y: Var) -> Pred {
    Format::of_both(x, y);
    let same = smt::or(smt::eq(x, y), smt::and(is_zero(x), is_zero(y)));
    smt::and(same, smt::not(is_nan(x)))
}

/// `x < y`
pub fn lt(x: Var, y: Var) -> Pred {
    smt::and(are_numbers(x, y), below(x, y, smt::ult))
}

/// `x <= y`
pub fn le(x: Var, y: Var) -> Pred {
    let zeros = smt::and(is_zero(x), is_zero(y));
    smt::and(are_numbers(x, y), smt::or(zeros, below(x, y, smt::ule)))
}

fn are_numbers(x: Var, y: Var) -> Pred {
    smt::not(smt::or(is_nan(x), is_nan(y)))
}

/// Whether `x` is below `y` where neither is NaN, by how two numbers without a sign are
/// compared.
fn below(x: Var, y: Var, compare: fn(Var, Var) -> Pred) -> Pred {
    let f = Format::of_both(x, y);
    let (minus_x, minus_y) = (is_sign_negative(x), is_sign_negative(y));
    let (a, b) = (f.magnitude(x), f.magnitude(y));
    let zeros = smt::and(is_zero(x), is_zero(y));
    let across = smt::and(minus_x, smt::not(zeros));
    let same =
        smt::or(smt::and(minus_x, compare(b, a)), smt::and(smt::not(minus_x), compare(a, b)));
    let differ = smt::xor(minus_x, minus_y);
    smt::or(smt::and(differ, across), smt::and(smt::not(differ), same))
}

/// `-x`
pub fn neg(x: Var) -> Var {
    smt::bxor(x, Format::of(x).with_sign(smt::truth(true), word(0, smt::bits(x))))
}

/// `x.abs()`
pub fn abs(x: Var) -> Var {
    Format::of(x).magnitude(x)
}

/// `x.copysign(y)`
pub fn copysign(x: Var, y: Var) -> Var {
    let f = Format::of_both(x, y);
    f.with_sign(is_sign_negative(y), f.magnitude(x))
}

/// `x + y`
pub fn add(x: Var, y: Var) -> Var {
    let f = Format::of_both(x, y);
    // The same either way, and so it is one term.
    let (x, y) = if y.0.id() < x.0.id() { (y, x) } else { (x, y) };
    let swap = smt::ult(f.magnitude(x), f.magnitude(y));
    let (large, small) = (smt::ite(swap, y, x), smt::ite(swap, x, y));
    let ((ea, a), (eb, b)) = (f.finite(large), f.finite(small));
    // Three bits below the last place: one is taken by a difference of two numbers whose
    // exponents are not the same, one says what the nearest is, and one whether it is half.
    let wide = f.fraction + 5;
    let [a, b] = [a, b].map(|x| smt::shl(truncate(x, wide), 3));
    let b = shifted(b, smt::sub(ea, eb));
    let (minus, minus_small) = (is_sign_negative(large), is_sign_negative(small));
    let sum = smt::ite(smt::xor(minus, minus_small), smt::sub(a, b), smt::add(a, b));
    // Nothing is left of `x - x`, and it is positive.
    let sign = smt::and(minus, smt::or(minus_small, smt::not(smt::eq_const(sum, 0))));
    let out = rounded(f, sign, plus(ea, -3), sum);
    let undone = smt::and(smt::and(is_infinite(x), is_infinite(y)), smt::xor(minus, minus_small));
    let none = smt::or(smt::not(are_numbers(x, y)), undone);
    smt::ite(none, f.nan(), smt::ite(is_infinite(large), large, out))
}

/// `x - y`
pub fn sub(x: Var, y: Var) -> Var {
    add(x, neg(y))
}

/// `x * y`
pub fn mul(x: Var, y: Var) -> Var {
    let f = Format::of_both(x, y);
    let ((ea, a), (eb, b)) = (f.finite(x), f.finite(y));
    let wide = 2 * (f.fraction + 1);
    let product = smt::mul(truncate(a, wide), truncate(b, wide));
    let sign = smt::xor(is_sign_negative(x), is_sign_negative(y));
    let out = rounded(f, sign, plus(smt::add(ea, eb), -f.unit()), product);
    let infinite = smt::or(is_infinite(x), is_infinite(y));
    let none = smt::and(infinite, smt::or(is_zero(x), is_zero(y)));
    let none = smt::or(smt::not(are_numbers(x, y)), none);
    let infinity = f.with_sign(sign, f.number(f.infinity()));
    smt::ite(none, f.nan(), smt::ite(infinite, infinity, out))
}

/// `x / y`
pub fn div(x: Var, y: Var) -> Var {
    let f = Format::of_both(x, y);
    let ((ea, a), (eb, b)) = (f.finite(x), f.finite(y));
    let ((a, by_a), (b, by_b)) = (normalized(a), normalized(b));
    // The quotient is more than a half and less than two, so it has one bit more than the
    // fraction and the highest, or two.
    let wide = 2 * f.fraction + 3;
    let (q, r) =
        smt::divmod(smt::shl(truncate(a, wide), u32::from(f.fraction) + 2), truncate(b, wide));
    let q = smt::shl(truncate(q, f.fraction + 4), 1);
    let q = smt::bor(q, bit(smt::not(smt::eq_const(r, 0)), f.fraction + 4));
    let exponent = smt::sub(smt::sub(ea, by_a), smt::sub(eb, by_b));
    let sign = smt::xor(is_sign_negative(x), is_sign_negative(y));
    let out = rounded(f, sign, plus(exponent, f.bias() - 3), q);
    let (no_x, no_y) = (is_zero(x), is_zero(y));
    let (all_x, all_y) = (is_infinite(x), is_infinite(y));
    let none = smt::or(smt::and(no_x, no_y), smt::and(all_x, all_y));
    let none = smt::or(smt::not(are_numbers(x, y)), none);
    let large = f.with_sign(sign, f.number(f.infinity()));
    let zero = f.with_sign(sign, f.number(0));
    let out = smt::ite(smt::or(no_x, all_y), zero, out);
    smt::ite(none, f.nan(), smt::ite(smt::or(all_x, no_y), large, out))
}

/// `x % y`: what is left of `x` when `y` is taken from it as often as it fits, which is exact
/// and has the sign of `x`.
pub fn rem(x: Var, y: Var) -> Var {
    let f = Format::of_both(x, y);
    let ((ea, a), (eb, b)) = (f.finite(x), f.finite(y));
    // `x` is `a * 2^n` of what the last place of `y` counts, so with `2^n % b` this is a
    // product of two numbers below `b`. That is squared for every bit of `n`, from the first.
    let n = smt::sub(ea, eb);
    let wide = 2 * (f.fraction + 1);
    let [a, b] = [a, b].map(|x| truncate(x, wide));
    let digits = 128 - (f.top() as u128).leading_zeros();
    let mut power = smt::urem(word(1, wide), b);
    for k in (0..digits).rev() {
        power = smt::urem(smt::mul(power, power), b);
        let twice = smt::shl(power, 1);
        let twice = smt::ite(smt::ule(b, twice), smt::sub(twice, b), twice);
        power = smt::ite(smt::bit_set(n, k), twice, power);
    }
    let left = smt::urem(smt::mul(smt::urem(a, b), power), b);
    let out = rounded(f, is_sign_negative(x), eb, left);
    let less = smt::ult(f.magnitude(x), f.magnitude(y));
    let none = smt::or(is_infinite(x), is_zero(y));
    let none = smt::or(smt::not(are_numbers(x, y)), none);
    smt::ite(none, f.nan(), smt::ite(less, x, out))
}

/// `x.sqrt()`
pub fn sqrt(x: Var) -> Var {
    let f = Format::of(x);
    let (e, a) = f.finite(x);
    let (a, by) = normalized(a);
    let e = plus(smt::sub(e, by), -f.unit());
    // `a * 2^e` with an exponent that is even.
    let odd = smt::bit_set(e, 0);
    let half = smt::ashr(e, 1);
    let wide = f.fraction + 5;
    let a = truncate(a, wide);
    let a = smt::ite(odd, smt::shl(a, 1), a);
    // The root by the way it is done on paper, two bits of `a` at a time and then zeros.
    let digits = f.fraction / 2 + 2;
    let places = f.fraction + 4;
    let (mut root, mut rest) = (word(0, wide), word(0, wide));
    for k in 0..places {
        let two = match digits.checked_sub(k + 1) {
            Some(at) => smt::band(smt::lshr(a, 2 * u32::from(at)), word(3, wide)),
            None => word(0, wide),
        };
        rest = smt::bor(smt::shl(rest, 2), two);
        let next = smt::bor(smt::shl(root, 2), word(1, wide));
        let fits = smt::ule(next, rest);
        rest = smt::ite(fits, smt::sub(rest, next), rest);
        root = smt::bor(smt::shl(root, 1), bit(fits, wide));
    }
    let below = i32::from(places) - i32::from(digits);
    let exact = smt::bor(smt::shl(root, 1), bit(smt::not(smt::eq_const(rest, 0)), wide));
    let out = rounded(f, smt::truth(false), plus(half, f.unit() - below - 1), exact);
    let none = smt::or(is_nan(x), smt::and(is_sign_negative(x), smt::not(is_zero(x))));
    let same = smt::or(is_zero(x), is_infinite(x));
    smt::ite(none, f.nan(), smt::ite(same, x, out))
}

/// How [`round`] leaves out what is behind the point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rounding {
    /// `x.trunc()`
    ToZero,
    /// `x.floor()`
    Down,
    /// `x.ceil()`
    Up,
    /// `x.round()`, which takes a half away from zero.
    Nearest,
    /// `x.round_ties_even()`
    NearestEven,
}

/// `x` without what is behind its point.
pub fn round(how: Rounding, x: Var) -> Var {
    let f = Format::of(x);
    let (exponent, fraction) = f.fields(x);
    let a = f.magnitude(x);
    let minus = is_sign_negative(x);
    let of_exponent = |e: i32| smt::ult(exponent, int(e));
    let whole = smt::not(of_exponent(f.unit()));
    let below_one = of_exponent(f.bias());
    // The bits behind the point, where there are both.
    let behind = smt::shift_var(
        Shift::LogicalRight,
        word(smt::mask(f.fraction), f.width),
        plus(exponent, -f.bias()),
    );
    let lost = smt::band(a, behind);
    let point = smt::add(behind, f.number(1));
    let half = smt::lshr(point, 1);
    let cut = smt::sub(a, lost);
    let (one, zero) = (f.number(f.one()), f.number(0));
    let next = |if_: Pred, if_less: Pred| {
        let more = smt::ite(if_, smt::add(cut, point), cut);
        smt::ite(below_one, smt::ite(if_less, one, zero), more)
    };
    let is_half_below = smt::eq_const(exponent, (f.bias() - 1) as u128);
    let some = smt::not(smt::eq_const(lost, 0));
    let some_below = smt::not(smt::eq_const(a, 0));
    let out = match how {
        Rounding::ToZero => next(smt::truth(false), smt::truth(false)),
        Rounding::Down => next(smt::and(minus, some), smt::and(minus, some_below)),
        Rounding::Up => {
            let plus = smt::not(minus);
            next(smt::and(plus, some), smt::and(plus, some_below))
        }
        Rounding::Nearest => next(smt::and(some, smt::ule(half, lost)), is_half_below),
        Rounding::NearestEven => {
            let odd = smt::not(smt::eq_const(smt::band(a, point), 0));
            // The lowest bit of the exponent of a number from one to two is set, which is
            // where the bit of its one is not written.
            let tie = smt::and(smt::eq(half, lost), odd);
            let up = smt::and(some, smt::or(smt::ult(half, lost), tie));
            next(up, smt::and(is_half_below, smt::not(smt::eq_const(fraction, 0))))
        }
    };
    smt::ite(is_nan(x), f.nan(), smt::ite(whole, x, f.with_sign(minus, out)))
}

/// The number of another format that is nearest to `x`, which is `x as f32` or `x as f64`.
pub fn convert(x: Var, width: u8) -> Var {
    let (from, f) = (Format::of(x), Format::of_width(width));
    let (exponent, a) = from.finite(x);
    let minus = is_sign_negative(x);
    let out = rounded(f, minus, plus(exponent, f.unit() - from.unit()), a);
    let infinity = f.with_sign(minus, f.number(f.infinity()));
    smt::ite(is_nan(x), f.nan(), smt::ite(is_infinite(x), infinity, out))
}

/// The number nearest to an integer of any width, which is `n as f32` or `n as f64`.
pub fn from_int(n: Var, signed: bool, width: u8) -> Var {
    let f = Format::of_width(width);
    let minus = match signed {
        true => smt::negative(n),
        false => smt::truth(false),
    };
    let size = smt::ite(minus, smt::sub(word(0, smt::bits(n)), n), n);
    rounded(f, minus, int(f.unit()), size)
}

/// `x` as an integer of `width` bits: what is behind the point is left out, a number that is
/// too large becomes the largest, one that is too small the smallest, and NaN is 0.
///
/// # Panics
///
/// When `width` is not 1 to 128.
pub fn to_int(x: Var, signed: bool, width: u8) -> Var {
    let f = Format::of(x);
    let (exponent, a) = f.finite(x);
    let minus = is_sign_negative(x);
    let wide = width.max(f.fraction + 1);
    let a = truncate(a, wide);
    let by = plus(exponent, -f.unit());
    let size = smt::ite(
        smt::negative(by),
        smt::shift_var(Shift::LogicalRight, a, smt::sub(int(0), by)),
        smt::shift_var(Shift::Left, a, by),
    );
    let size = truncate(size, width);
    // From `2^width` on nothing of it would be left.
    let too_large = smt::sle(int(f.bias() + i32::from(width)), exponent);
    let (least, most) = match signed {
        true => (1 << (width - 1), smt::mask(width) >> 1),
        false => (0, smt::mask(width)),
    };
    let fits = |k: u128| smt::and(smt::not(too_large), smt::ule_const(size, k));
    let up = smt::ite(fits(most), size, word(most, width));
    let down = smt::ite(fits(least), smt::sub(word(0, width), size), word(least, width));
    smt::ite(is_nan(x), word(0, width), smt::ite(minus, down, up))
}
