//! Facts about fixed-width arithmetic, shown by trying every input.
//!
//! Each function answers for words of some width: [`Verdict::Valid`] when the fact holds
//! for all of them, and otherwise the first input for which it does not. Nothing else is
//! needed for that, so a program can check them where it runs. It is slow: two words of 16
//! bits are 2^32 inputs, a few seconds, and that is where it stops ([`ENUM_BUDGET`]).
//!
//! The facts are about the arithmetic. That the functions of this crate, which work on 32
//! bits, do what their documentation says is shown by
//! [`verif`](https://docs.rs/verif), from their source and for every input
//! (`tests/arithmetic.rs` in the same repository).

/// The most inputs that are tried.
pub const ENUM_BUDGET: u64 = 1 << 32;

/// What trying every input said.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub enum Verdict {
    /// It holds for each of them.
    Valid,
    /// It does not hold for this one.
    Counterexample(Witness),
    /// There are too many, or none: a width of 0, a bound that does not fit, a range with
    /// nothing in it.
    Unknown,
}

impl Verdict {
    /// Whether it holds for every input.
    pub const fn is_proved(&self) -> bool {
        matches!(self, Verdict::Valid)
    }

    /// Whether every input was tried, or one was found.
    pub const fn is_decided(&self) -> bool {
        !matches!(self, Verdict::Unknown)
    }
}

/// An input for which a fact does not hold.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Witness {
    /// The first word.
    pub a: u64,
    /// The second, or 0 when there is only one.
    pub b: u64,
    /// How many there are.
    pub len: u8,
}

/// The largest word of `w` bits.
const fn max(w: u8) -> u64 {
    if w >= 64 { u64::MAX } else { (1 << w) - 1 }
}

/// Try every word from `lo` to `hi`, which have to fit `w` bits.
fn each(w: u8, lo: u64, hi: u64, p: impl Fn(u64) -> bool) -> Verdict {
    if w == 0 || lo > hi || hi > max(w) || hi - lo >= ENUM_BUDGET {
        return Verdict::Unknown;
    }
    match (lo..=hi).find(|a| !p(*a)) {
        Some(a) => Verdict::Counterexample(Witness { a, b: 0, len: 1 }),
        None => Verdict::Valid,
    }
}

/// Try every pair of words from `lo` to `hi`, which have to fit `w` bits.
fn pairs(w: u8, lo: u64, hi: u64, p: impl Fn(u64, u64) -> bool) -> Verdict {
    if w == 0 || lo > hi || hi > max(w) || hi - lo >= 1 << 16 {
        return Verdict::Unknown;
    }
    for a in lo..=hi {
        if let Some(b) = (lo..=hi).find(|b| !p(a, *b)) {
            return Verdict::Counterexample(Witness { a, b, len: 2 });
        }
    }
    Verdict::Valid
}

/// [`safe_add_is_exact`] for 8 bits.
pub fn checked_add_is_total() -> Verdict {
    safe_add_is_exact(8)
}

/// A sum of two `w`-bit words is too large for `w` bits exactly when what is left of it is
/// smaller than the first word, and exactly when it is smaller than the second.
pub fn safe_add_is_exact(w: u8) -> Verdict {
    pairs(w, 0, max(w), |a, b| {
        let (sum, over) = ((a + b) & max(w), a + b > max(w));
        (sum < a) == over && (sum < b) == over
    })
}

/// A sum that stops at the largest word is never smaller than either word.
pub fn saturating_add_bounds() -> Verdict {
    pairs(8, 0, 0xff, |a, b| {
        let sum = saturating(8, a, b);
        sum >= a && sum >= b
    })
}

/// The larger of two words has the larger sum with `k`, or the same.
pub fn saturating_add_monotone(w: u8, k: u64) -> Verdict {
    if k > max(w) {
        return Verdict::Unknown;
    }
    pairs(w, 0, max(w), |a, b| a > b || saturating(w, a, k) <= saturating(w, b, k))
}

/// The sum, from what is left of it in `w` bits.
fn saturating(w: u8, a: u64, b: u64) -> u64 {
    let sum = a.wrapping_add(b) & max(w);
    if sum < a { max(w) } else { sum }
}

/// Two words that are at most `most` have a sum that fits.
pub fn accumulator_no_overflow(w: u8, most: u64) -> Verdict {
    pairs(w, 0, most, |a, b| a + b <= max(w))
}

/// For 8-bit words from `min` to `max`, a difference is in that range exactly when it does
/// not go below 0 and is not less than `min`.
pub fn bounded_sub_is_total(min: u64, max: u64) -> Verdict {
    pairs(8, min, max, |a, b| {
        let in_range = a.checked_sub(b).is_some_and(|d| min <= d && d <= max);
        in_range == (b <= a && a - b >= min)
    })
}

/// A word less itself is 0.
#[allow(clippy::eq_op)]
pub fn sub_self_is_zero(w: u8) -> Verdict {
    each(w, 0, max(w), |x| x - x == 0)
}

/// How many of ten laws hold at 8 and at 16 bits; 20 when all do.
#[allow(clippy::identity_op, clippy::eq_op, clippy::erasing_op)]
pub fn algebraic_identities() -> usize {
    let holds = |w: u8| {
        let ones = max(w);
        let laws: [&dyn Fn(u64) -> bool; 10] = [
            &|x| (x + 0) & ones == x,
            &|x| (x * 1) & ones == x,
            &|x| (x * 0) & ones == 0,
            &|x| x | 0 == x,
            &|x| x & ones == x,
            &|x| x ^ x == 0,
            &|x| x ^ ones == ones - x,
            &|x| x >> w == 0,
            &|x| x | ones == ones,
            &|x| (x ^ ones).wrapping_add(1) & ones == x.wrapping_neg() & ones,
        ];
        laws.into_iter().filter(|law| each(w, 0, ones, law).is_proved()).count()
    };
    holds(8) + holds(16)
}

/// Two words of 8 bits have a product of at most 16.
pub fn product_of_bounded_fits() -> Verdict {
    pairs(8, 0, 0xff, |a, b| a * b <= max(16))
}

/// Two words below 2^14 have a sum that is not negative as a signed 16-bit number.
pub fn fixed_add_no_overflow() -> Verdict {
    pairs(16, 0, max(14), |a, b| ((a + b) as u16 as i16) >= 0)
}

/// A number that is given `16` fractional bits and then loses them is the same, if it had
/// 16 bits to begin with.
pub fn fixed_roundtrip() -> Verdict {
    each(16, 0, max(16), |k| (k as u32) << 16 >> 16 == k as u32)
}

/// The same when it is multiplied by 2^16 and divided by it.
pub fn scale_identity() -> Verdict {
    each(16, 0, max(16), |k| k as u32 * (1 << 16) / (1 << 16) == k as u32)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn witness(v: Verdict) -> (u64, u64) {
        let Verdict::Counterexample(w) = v else { panic!("{v:?}") };
        (w.a, w.b)
    }

    /// The first and the last input are among those tried, and no other is.
    #[test]
    fn every_input_is_tried() {
        for (lo, hi) in [(0, 0), (0, 15), (3, 9), (15, 15)] {
            for a in lo..=hi {
                assert_eq!(witness(each(4, lo, hi, |x| x != a)), (a, 0));
                for b in lo..=hi {
                    assert_eq!(witness(pairs(4, lo, hi, |x, y| (x, y) != (a, b))), (a, b));
                }
            }
            assert!(each(4, lo, hi, |x| lo <= x && x <= hi).is_proved());
            let inside = |x| lo <= x && x <= hi;
            assert!(pairs(4, lo, hi, |x, y| inside(x) && inside(y)).is_proved());
        }
    }

    #[test]
    fn a_question_about_nothing_has_no_answer() {
        for (w, lo, hi) in [(0, 0, 0), (4, 0, 16), (4, 5, 4)] {
            assert_eq!(each(w, lo, hi, |_| true), Verdict::Unknown);
            assert_eq!(pairs(w, lo, hi, |_, _| true), Verdict::Unknown);
        }
        assert_eq!(each(33, 0, max(33), |_| true), Verdict::Unknown);
        assert_eq!(pairs(17, 0, max(17), |_, _| true), Verdict::Unknown);
        assert_eq!(each(64, 0, u64::MAX, |_| true), Verdict::Unknown);
        for (min, max) in [(5, 1), (300, 400), (0, 256)] {
            assert_eq!(bounded_sub_is_total(min, max), Verdict::Unknown, "{min}..={max}");
        }
        assert_eq!(accumulator_no_overflow(8, 256), Verdict::Unknown);
        assert_eq!(saturating_add_monotone(8, 256), Verdict::Unknown);
    }
}
