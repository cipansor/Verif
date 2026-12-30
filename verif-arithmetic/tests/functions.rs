//! The functions, against the same computed with more bits.

use verif_arithmetic::prove::{self, Verdict};
use verif_arithmetic::*;

const WORDS: [u32; 12] =
    [0, 1, 2, 3, 200, 65535, 65536, 100_000, 1 << 31, (1 << 31) + 1, u32::MAX - 1, u32::MAX];

#[test]
fn a_result_is_given_when_it_fits() {
    let fits = |v: i128| u32::try_from(v).ok();
    for a in WORDS {
        for b in WORDS {
            let (x, y) = (i128::from(a), i128::from(b));
            assert_eq!(checked_add(a, b), fits(x + y), "{a} + {b}");
            assert_eq!(checked_sub(a, b), fits(x - y), "{a} - {b}");
            assert_eq!(checked_mul(a, b), fits(x * y), "{a} * {b}");
            assert_eq!(checked_div(a, b), x.checked_div(y).and_then(fits), "{a} / {b}");
            assert_eq!(checked_rem(a, b), x.checked_rem(y).and_then(fits), "{a} % {b}");
            assert_eq!(i128::from(saturating_add(a, b)), (x + y).min(u32::MAX.into()));
            assert_eq!(i128::from(saturating_sub(a, b)), (x - y).max(0));
            for d in WORDS {
                let q = (x * y).checked_div(d.into()).and_then(fits);
                assert_eq!(mul_div(a, b, d), q, "{a} * {b} / {d}");
            }
        }
    }
}

#[test]
#[allow(deprecated)]
fn the_old_names_still_work() {
    assert_eq!((safe_add(1, 2), safe_sub(1, 2), safe_mul(3, 4)), (Some(3), None, Some(12)));
    assert_eq!((safe_div(7, 2), safe_rem(7, 2), safe_rem(7, 0)), (Some(3), Some(1), None));
}

const BITS: [i32; 13] =
    [i32::MIN, -70000, -65537, -65536, -32768, -1, 0, 1, 32768, 65535, 65536, 70000, i32::MAX];

#[test]
fn fixed_to_int_truncates_toward_zero() {
    for bits in BITS {
        let exact = f64::from(bits) / 65536.0;
        assert_eq!(f64::from(Fixed::from_bits(bits).to_int()), exact.trunc(), "{bits}");
    }
}

#[test]
fn fixed_from_int_saturates_instead_of_wrapping() {
    for v in [-32768, -5, -1, 0, 1, 32767] {
        assert_eq!(Fixed::from_int(v).to_int(), v);
        assert_eq!(Fixed::from_int(v).to_bits(), v * 65536);
    }
    assert_eq!([32768, i32::MAX].map(Fixed::from_int), [Fixed::MAX; 2]);
    assert_eq!([-32769, i32::MIN].map(Fixed::from_int), [Fixed::MIN; 2]);
}

#[test]
fn fixed_arithmetic_stops_at_the_ends() {
    let near = |v: i64| v.clamp(i32::MIN.into(), i32::MAX.into()) as i32;
    for a in BITS {
        for b in BITS {
            let (x, y) = (i64::from(a), i64::from(b));
            let (fa, fb) = (Fixed(a), Fixed(b));
            assert_eq!(fa.saturating_add(fb).to_bits(), near(x + y), "{a} + {b}");
            assert_eq!(fa.saturating_sub(fb).to_bits(), near(x - y), "{a} - {b}");
            assert_eq!(fa.saturating_mul_int(b).to_bits(), near(x * y), "{a} * {b}");
            let q = x.checked_div(y).and_then(|q| i32::try_from(q).ok());
            assert_eq!(fa.checked_div_int(b).map(Fixed::to_bits), q, "{a} / {b}");
        }
    }
}

fn in_range<const MIN: u64, const MAX: u64>() {
    let values = [0, 1, 9, 10, 11, 90, 91, 99, 100, 101, u64::MAX - 1, u64::MAX];
    let make = Bounded::<MIN, MAX>::new;
    for v in values {
        let inside = MIN <= v && v <= MAX;
        assert_eq!(make(v).map(Bounded::get), inside.then_some(v), "{v} in {MIN}..={MAX}");
        let near = (MIN <= MAX).then(|| v.clamp(MIN, MAX));
        assert_eq!(Bounded::<MIN, MAX>::clamp(v).map(Bounded::get), near);
        let Some(a) = make(v) else { continue };
        for b in values.into_iter().filter_map(make) {
            assert_eq!(a.add(b), v.checked_add(b.get()).and_then(make));
            assert_eq!(a.sub(b), v.checked_sub(b.get()).and_then(make));
        }
    }
}

#[test]
fn a_bounded_number_is_in_its_range() {
    in_range::<0, 100>();
    in_range::<10, 100>();
    in_range::<0, { u64::MAX }>();
    in_range::<{ u64::MAX }, { u64::MAX }>();
    // Nothing is in this one.
    in_range::<100, 10>();
}

#[test]
fn what_the_functions_rely_on_holds() {
    for v in [
        prove::checked_add_is_total(),
        prove::saturating_add_bounds(),
        prove::product_of_bounded_fits(),
        prove::fixed_add_no_overflow(),
        prove::fixed_roundtrip(),
        prove::scale_identity(),
    ] {
        assert_eq!(v, Verdict::Valid);
    }
    assert_eq!(prove::algebraic_identities(), 20);
}
