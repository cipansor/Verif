//! `f32` and `f64`.

use crate::random::{self, Program};
use crate::support::{none_is_proved, told_apart};
use std::fmt::Write;

#[test]
fn a_bound_of_a_calculation_is_proved_with_its_rounding() {
    told_apart(
        r#"
spec! { requires: c >= -273.15 && c <= 1000.0, ensures: ret >= -459.68 && ret <= 1832.1 }
pub fn fahrenheit(c: f64) -> f64 { c * 9.0 / 5.0 + 32.0 }

spec! { requires: c >= -273.15 && c <= 1000.0, ensures: ret < 1832.0 }
pub fn fahrenheit_cannot_prove_this(c: f64) -> f64 { c * 9.0 / 5.0 + 32.0 }

spec! { requires: x >= 0.0 && x <= 1.0, ensures: ret >= 1.0 && ret <= 2.0 }
pub fn one_more(x: f32) -> f32 { x + 1.0 }

spec! { requires: x > 0.0 && x <= 1.0, ensures: ret > 1.0 }
pub fn one_more_cannot_prove_this(x: f32) -> f32 { x + 1.0 }

spec! { requires: true, ensures: ret == 0.30000000000000004 }
pub fn tenths() -> f64 { 0.1 + 0.2 }

spec! { requires: true, ensures: ret == 0.3 }
pub fn tenths_cannot_prove_this() -> f64 { 0.1 + 0.2 }

spec! { requires: x >= 0.0 && x < 100.0, ensures: ret <= x && x - ret < 1.0 }
pub fn whole(x: f32) -> f32 { x.floor() }

spec! { requires: x > -100.0 && x < 100.0, ensures: ret <= x }
pub fn whole_cannot_prove_this(x: f32) -> f32 { x.trunc() }

spec! { requires: x.is_finite(), ensures: ret >= 0.0 && ret <= 360.0 }
pub fn angle(x: f32) -> f32 { x.rem_euclid(360.0) }

spec! { requires: x.is_finite(), ensures: ret >= 0.0 && ret < 360.0 }
pub fn angle_cannot_prove_this(x: f32) -> f32 { x.rem_euclid(360.0) }
"#,
    );
}

/// Three roundings one after another, which only the solver can follow. It needs a few seconds.
#[test]
fn the_middle_of_two_numbers_is_between_them() {
    told_apart(
        "spec! {
    requires: -1.0e6 <= a && a <= b && b <= 1.0e6,
    ensures: a <= ret && ret <= b,
}
pub fn middle(a: f32, b: f32) -> f32 { a + (b - a) * 0.5 }
spec! {
    requires: -1.0e6 <= a && a <= b && b <= 1.0e6,
    ensures: a <= ret && ret < b,
}
pub fn middle_cannot_prove_this(a: f32, b: f32) -> f32 { a + (b - a) * 0.5 }
",
    );
}

#[test]
fn nan_is_no_number() {
    told_apart(
        r#"
spec! { requires: !x.is_nan(), ensures: ret == x }
pub fn itself(x: f64) -> f64 { x }

spec! { requires: true, ensures: ret == x }
pub fn itself_cannot_prove_this(x: f64) -> f64 { x }

spec! { requires: true, ensures: ret <= 5.0 }
pub fn at_most(x: f64) -> f64 { x.min(5.0) }

spec! { requires: true, ensures: ret <= 5.0 }
pub fn at_most_cannot_prove_this(x: f64) -> f64 { if x > 5.0 { 5.0 } else { x } }

spec! { requires: true, ensures: ret.is_nan() == x.is_nan() && (x.is_nan() || ret >= -1.0 && ret <= 1.0) }
pub fn unit(x: f32) -> f32 { x.clamp(-1.0, 1.0) }

spec! { requires: true, ensures: ret >= -1.0 && ret <= 1.0 }
pub fn unit_cannot_prove_this(x: f32) -> f32 { x.clamp(-1.0, 1.0) }

spec! { requires: low <= high, ensures: true }
pub fn within(x: f32, low: f32, high: f32) -> f32 { x.clamp(low, high) }

spec! { requires: !(low > high), ensures: true }
pub fn within_cannot_prove_this(x: f32, low: f32, high: f32) -> f32 { x.clamp(low, high) }

spec! { requires: true, ensures: ret == (if x.is_nan() { None } else { Some(core::cmp::Ordering::Equal) }) }
pub fn compared(x: f32) -> Option<core::cmp::Ordering> { x.partial_cmp(&x) }

spec! { requires: true, ensures: ret == Some(core::cmp::Ordering::Equal) }
pub fn compared_cannot_prove_this(x: f32) -> Option<core::cmp::Ordering> { x.partial_cmp(&x) }

spec! { requires: x == 0.0 || x.is_infinite(), ensures: ret.is_nan() }
pub fn none(x: f32) -> f32 { x / x }

spec! { requires: x == 0.0, ensures: ret.is_nan() }
pub fn none_cannot_prove_this(x: f32, y: f32) -> f32 { y / x }

spec! { requires: true, ensures: ret == a }
pub fn array_cannot_prove_this(a: [f32; 2]) -> [f32; 2] { a }

spec! { requires: a.iter().all(|x| !x.is_nan()), ensures: ret == a }
pub fn array(a: [f32; 2]) -> [f32; 2] { a }

spec! { requires: true, ensures: !v.contains(&x) || !x.is_nan() }
pub fn held(v: &[f32], x: f32) {}

spec! { requires: v.len() > 0 && x == v[0], ensures: v.contains(&x) }
pub fn first(v: &[f32], x: f32) {}

spec! { requires: v.len() > 0, ensures: v.contains(&v[0]) }
pub fn first_cannot_prove_this(v: &[f32]) {}
"#,
    );
}

/// Which NaN an operation gives is not said, nor which of two zeros `max` does. So a claim
/// about it holds only if it does for each of them.
#[test]
fn what_rust_leaves_open_is_left_open() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret.is_nan() }
pub fn nan(x: f32) -> f32 { if x == 0.0 { x / x } else { f32::NAN } }

spec! { requires: true, ensures: ret.to_bits() == 0x7fc0_0000 }
pub fn nan_cannot_prove_this(x: f32) -> f32 { if x == 0.0 { x / x } else { f32::NAN } }

spec! { requires: true, ensures: ret == ret && ret != 0 }
pub fn bits(x: f32) -> u32 { (x - x).to_bits() | 1 }

spec! { requires: true, ensures: ret }
pub fn sign_cannot_prove_this(x: f32) -> bool { (f32::INFINITY - f32::INFINITY).is_sign_positive() }

spec! { requires: true, ensures: ret }
pub fn sign_of_bits(x: u32) -> bool { f32::from_bits(x & 0x7fff_ffff).is_sign_positive() }

spec! { requires: true, ensures: ret.to_bits() == x.to_bits() }
pub fn kept(x: f32) -> f32 { let mut a = [0.0; 3]; a[1] = x; -(-a[1]) }

spec! { requires: true, ensures: ret.to_bits() == x.to_bits() }
pub fn kept_cannot_prove_this(x: f32) -> f32 { x + -0.0 }

spec! { requires: x == 0.0 && y == 0.0, ensures: ret == 0.0 }
pub fn zero(x: f32, y: f32) -> f32 { x.max(y) }

spec! { requires: x == 0.0 && y == 0.0, ensures: 1.0 / ret > 0.0 || x.is_sign_negative() && y.is_sign_negative() }
pub fn zero_cannot_prove_this(x: f32, y: f32) -> f32 { x.max(y) }

spec! { requires: x == 0.0, ensures: ret.is_sign_positive() }
pub fn positive_zero(x: f32) -> f32 { x + 0.0 }

spec! { requires: x == 0.0, ensures: ret.is_sign_positive() }
pub fn positive_zero_cannot_prove_this(x: f32) -> f32 { x - 0.0 }

fn no_number(x: f32) -> f32 { x - x }

spec! { requires: x == f32::INFINITY, ensures: ret.is_nan() && no_number(x).is_nan() && ret != no_number(x) }
pub fn called(x: f32) -> f32 { no_number(x) }
"#,
    );
    // In a contract there is no run whose NaN it could be.
    none_is_proved(
        r#"
fn no_number(x: f32) -> f32 { x - x }

spec! { requires: true, ensures: ret.to_bits() == no_number(x).to_bits() }
pub fn called(x: f32) -> f32 { no_number(x) }

spec! { requires: true, ensures: (x - x).to_bits() == (x - x).to_bits() }
pub fn twice(x: f32) {}

spec! { requires: true, ensures: ret.to_bits() == x.max(y).to_bits() }
pub fn larger(x: f32, y: f32) -> f32 { x.max(y) }

spec! { requires: v.iter().all(|x| (*x - *x).is_sign_positive()), ensures: false }
pub fn each(v: &[f32]) {}
"#,
    );
}

#[test]
fn a_number_becomes_another_as_rust_says() {
    told_apart(
        r#"
spec! { requires: true, ensures: if x.is_nan() { ret == 0 } else if x >= 256.0 { ret == 255 } else { x >= 0.0 || ret == 0 } }
pub fn byte(x: f32) -> u8 { x as u8 }

spec! { requires: x >= -0.5, ensures: ret as f32 <= x }
pub fn byte_cannot_prove_this(x: f32) -> u8 { x as u8 }

spec! { requires: x > -1e9 && x < 1e9, ensures: x - (ret as f64) < 1.0 && ret as f64 - x < 1.0 }
pub fn int(x: f64) -> i32 { x as i32 }

spec! { requires: x > -1e10 && x < 1e10, ensures: x - (ret as f64) < 1.0 }
pub fn int_cannot_prove_this(x: f64) -> i32 { x as i32 }

spec! { requires: true, ensures: ret as i64 == n as i64 }
pub fn exact(n: i32) -> f64 { n.into() }

spec! { requires: true, ensures: ret as i64 == n as i64 }
pub fn exact_cannot_prove_this(n: i32) -> f32 { n as f32 }

spec! { requires: !x.is_nan(), ensures: ret as f32 == x && ret == x as f64 }
pub fn wide(x: f32) -> f64 { f64::from(x) }

spec! { requires: !x.is_nan(), ensures: ret as f64 == x }
pub fn wide_cannot_prove_this(x: f64) -> f32 { x as f32 }

spec! { requires: true, ensures: ret == x.to_bits() }
pub fn bytes(x: f64) -> u64 { u64::from_be_bytes(x.to_be_bytes()) }

spec! { requires: true, ensures: ret == x.to_bits() }
pub fn bytes_cannot_prove_this(x: f64) -> u64 { u64::from_be_bytes(x.to_le_bytes()) }

spec! { requires: true, ensures: ret == 0.0 || ret == 1.0 }
pub fn truth(b: bool) -> f32 { b.into() }
"#,
    );
}

#[test]
fn a_constant_is_the_one_of_the_library() {
    told_apart(
        r#"
use std::f32;
use std::f64::consts::{self, PI};

const HALF: f64 = consts::PI / 2.0;
const MOST: f32 = 100.0;

spec! { requires: true, ensures: ret == PI && ret == consts::PI && ret == HALF * 2.0 && ret == std::f64::consts::PI }
pub fn pi() -> f64 { PI }

spec! { requires: true, ensures: ret == 3.14159265 }
pub fn pi_cannot_prove_this() -> f64 { PI }

spec! { requires: true, ensures: ret <= MOST && ret < f32::MAX && ret != f32::consts::PI || ret == f32::consts::PI }
pub fn limited(x: f32) -> f32 { if x < MOST { x } else { MOST } }

spec! { requires: x > 0.0, ensures: ret >= f32::MIN_POSITIVE }
pub fn least_cannot_prove_this(x: f32) -> f32 { x }

spec! { requires: x > 0.0 && x.is_normal(), ensures: ret >= f32::MIN_POSITIVE }
pub fn least(x: f32) -> f32 { x }

spec! { requires: true, ensures: ret == (f32::MANTISSA_DIGITS, 2.220446049250313e-16, f32::INFINITY) }
pub fn of_the_type() -> (u32, f64, f32) { (f32::MANTISSA_DIGITS, f64::EPSILON, 1.0 / 0.0) }
"#,
    );
}

/// The type of a literal is the one that it has in Rust.
#[test]
fn a_literal_of_a_contract_is_read_as_rust_reads_it() {
    told_apart(
        r#"
spec! { requires: true, ensures: 1. == 1.0 && 1e3 == 1000.0 && 2.5e-1 == 0.25 && 1_0.0_f32 == 10f32 && -1.5 < 0.0 }
pub fn written() {}

spec! { requires: true, ensures: 0.1f32 + 0.2 == 0.3 }
pub fn single() {}

spec! { requires: true, ensures: 0.1 + 0.2 == 0.3 }
pub fn double_cannot_prove_this() {}

spec! { requires: true, ensures: 7.9 as u8 == 7 && -1.5 as u8 == 0 && 1e10 as i32 == i32::MAX && (3 as f32) == 3.0 }
pub fn cast() {}

spec! { requires: true, ensures: ret == t.0.1 && (1..5).all(|i| i > 0) }
pub fn field(t: ((u8, u8), u8)) -> u8 { t.0.1 }

spec! { requires: true, ensures: match ret { Some(x) if x > 1.0 => x == 2.0, Some(1.0) => true, _ => false } }
pub fn pattern(b: bool) -> Option<f64> { Some(if b { 2.0 } else { 1.0 }) }

spec! { requires: true, ensures: ret == (1.5, 2.5) && ret.0 == 1.5f32 && ret.1 == 2.5f64 }
pub fn pair() -> (f32, f64) { (1.5, 2.5) }
"#,
    );
    // What `rustc` refuses.
    none_is_proved(
        r#"
spec! { requires: x == 1, ensures: true }
pub fn integer(x: f32) {}

spec! { requires: true, ensures: x == x as f64 || true }
pub fn two_types(x: f32) {}

spec! { requires: true, ensures: x + n == x + n || true }
pub fn a_number_and_an_integer(x: f32, n: u32) {}

spec! { requires: true, ensures: x & x == x || true }
pub fn bits_of_a_number(x: f32) {}

spec! { requires: true, ensures: 1.0 == 1 || true }
pub fn two_literals() {}

spec! { requires: true, ensures: f32::PI > 0.0 }
pub fn no_such_constant() {}
"#,
    );
}

#[test]
fn a_struct_of_numbers_is_compared_as_the_derive_does() {
    told_apart(
        r#"
#[derive(Clone, Copy, PartialEq, PartialOrd, Default)]
pub struct P { pub x: f32, pub y: f32 }

spec! { requires: true, ensures: ret == (p.x == q.x && p.y == q.y) }
pub fn eq(p: P, q: P) -> bool { p == q }

spec! { requires: true, ensures: ret }
pub fn eq_cannot_prove_this(p: P) -> bool { p == p }

spec! { requires: true, ensures: ret == (p.x < q.x || p.x == q.x && p.y < q.y) }
pub fn lt(p: P, q: P) -> bool { p < q }

spec! { requires: true, ensures: ret == (p.x <= q.x) }
pub fn le_cannot_prove_this(p: P, q: P) -> bool { p <= q }

spec! { requires: true, ensures: ret.x == 0.0 && ret.y.is_sign_positive() }
pub fn default() -> P { P::default() }

pub trait Shape { fn area(&self) -> f32; }
pub struct Square(f32);
impl Shape for Square { fn area(&self) -> f32 { self.0 * self.0 } }

spec! { requires: !s.0.is_nan(), ensures: ret >= 0.0 }
pub fn area(s: &Square) -> f32 { s.area() }

spec! { requires: true, ensures: ret >= 0.0 }
pub fn area_cannot_prove_this(s: &Square) -> f32 { s.area() }

pub struct Pid { sum: f32 }
impl Pid {
    spec! { requires: !e.is_nan() && self.sum >= -10.0 && self.sum <= 10.0, ensures: self.sum >= -10.0 && self.sum <= 10.0 }
    pub fn step(&mut self, e: f32) { self.sum = (self.sum + e).clamp(-10.0, 10.0); }

    spec! { requires: self.sum >= -10.0 && self.sum <= 10.0, ensures: self.sum >= -10.0 && self.sum <= 10.0 }
    pub fn step_cannot_prove_this(&mut self, e: f32) { self.sum = (self.sum + e).clamp(-10.0, 10.0); }
}
"#,
    );
}

#[test]
fn numbers_are_folded_in_their_order() {
    told_apart(
        r#"
spec! { requires: a.iter().all(|x| *x >= 0.0 && *x <= 10.0), ensures: ret >= 0.0 && ret <= 40.0 }
pub fn sum(a: [f32; 4]) -> f32 { a.iter().sum() }

spec! { requires: a.iter().all(|x| *x >= 0.0 && *x <= 10.0), ensures: ret >= 0.0 && ret < 40.0 }
pub fn sum_cannot_prove_this(a: [f32; 4]) -> f32 { a.iter().sum() }

spec! { requires: true, ensures: ret == 0.0 && ret.is_sign_negative() }
pub fn sum_of_none() -> f32 { [0f32; 0].iter().sum() }

spec! { requires: true, ensures: ret == 0.0 }
pub fn in_order() -> f32 { [1e30f32, 1.0, -1e30].iter().sum() }

spec! { requires: true, ensures: ret == 1.0 }
pub fn in_order_cannot_prove_this() -> f32 { [1e30f32, 1.0, -1e30].iter().sum() }

spec! { requires: true, ensures: ret == 0.75 }
pub fn product() -> f64 { [1.5, 0.5].iter().product() }

spec! { requires: v.iter().all(|x| x.is_finite()), ensures: v.iter().all(|x| *x <= ret) }
pub fn largest(v: &[f32; 4]) -> f32 { v.iter().copied().fold(f32::NEG_INFINITY, f32::max) }

spec! { requires: true, ensures: v.iter().all(|x| *x <= ret) }
pub fn largest_cannot_prove_this(v: &[f32; 4]) -> f32 { v.iter().copied().fold(f32::NEG_INFINITY, f32::max) }

spec! { requires: v.iter().all(|x| *x >= 0.0), invariant: total >= 0.0, ensures: ret >= 0.0 }
pub fn any_number(v: &[f32]) -> f32 {
    let mut total = 0.0;
    for x in v { total += x; }
    total
}

spec! { requires: v.iter().all(|x| *x >= 0.0), invariant: total >= 0.0, ensures: ret < f32::INFINITY }
pub fn any_number_cannot_prove_this(v: &[f32]) -> f32 {
    let mut total = 0.0;
    for x in v { total += x; }
    total
}

spec! { requires: true, ensures: ret == v.iter().all(|x| x.is_finite()) }
pub fn finite(v: &[f32]) -> bool { v.iter().copied().all(f32::is_finite) }

spec! { requires: true, ensures: ret == v.iter().any(|x| x.is_finite()) }
pub fn finite_cannot_prove_this(v: &[f32]) -> bool { v.iter().copied().all(f32::is_finite) }
"#,
    );
}

/// `a.partial_cmp(b).unwrap()` panics where there is a NaN, `total_cmp` does not.
#[test]
fn a_closure_says_in_what_order_a_sort_puts_things() {
    told_apart(
        r#"
use core::cmp::{Ordering, Reverse};

spec! { requires: v.iter().all(|x| !x.is_nan()), ensures: (0..7).all(|i| ret[i] <= ret[i + 1]) }
pub fn eight(mut v: [f64; 8]) -> [f64; 8] { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v }

spec! { requires: v.iter().all(|x| !x.is_nan()), ensures: ret[0] < ret[1] }
pub fn strictly_cannot_prove_this(mut v: [f64; 3]) -> [f64; 3] { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v }

spec! { requires: true, ensures: true }
pub fn with_nan_cannot_prove_this(mut v: [f64; 3]) -> [f64; 3] { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v }

spec! { requires: true, ensures: ret[0].to_bits() == v[0].to_bits() }
pub fn alone(v: [f64; 1]) -> [f64; 1] { let mut v = v; v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v }

spec! { requires: true, ensures: ret[0].is_nan() || ret[1].is_nan() || ret[0] <= ret[1] }
pub fn with_nan(mut v: [f64; 4]) -> [f64; 4] { v.sort_by(f64::total_cmp); v }

spec! { requires: v.iter().all(|x| !x.is_nan()), ensures: v.contains(&ret) && ret >= v[0].min(v[1]).min(v[2]) }
pub fn median(v: [f64; 3]) -> f64 {
    let mut v = v;
    v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(Ordering::Equal));
    v[1]
}

spec! { requires: true, ensures: ret == [(0, 2), (1, 1), (1, 3)] }
pub fn stable() -> [(u8, u8); 3] { let mut v = [(1, 1), (0, 2), (1, 3)]; v.sort_by(|a, b| a.0.cmp(&b.0)); v }

spec! { requires: true, ensures: ret == [(0, 2), (1, 1), (1, 3)] }
pub fn stable_key() -> [(u8, u8); 3] { let mut v = [(1, 1), (0, 2), (1, 3)]; v.sort_by_key(|a| a.0); v }

spec! { requires: true, ensures: ret == [(0, 2), (1, 1), (1, 3)] || ret == [(0, 2), (1, 3), (1, 1)] }
pub fn unstable() -> [(u8, u8); 3] { let mut v = [(1, 1), (0, 2), (1, 3)]; v.sort_unstable_by_key(|a| a.0); v }

spec! { requires: true, ensures: ret == [(0, 2), (1, 1), (1, 3)] }
pub fn unstable_cannot_prove_this() -> [(u8, u8); 3] {
    let mut v = [(1, 1), (0, 2), (1, 3)];
    v.sort_unstable_by_key(|a| a.0);
    v
}

spec! { requires: v.len() == 3, ensures: v[0] >= v[1] && v[1] >= v[2] }
pub fn down(v: &mut Vec<u32>) { v.sort_by_key(|x| Reverse(*x)); }

spec! { requires: v.len() == 3, ensures: v[0] >= v[1] && v[1] >= v[2] }
pub fn down_cannot_prove_this(v: &mut Vec<u32>) { v.sort_by(|a, b| a.cmp(b)); }

spec! { requires: v.iter().all(|x| !x.is_nan()), ensures: v.iter().all(|x| *x <= ret.unwrap()) }
pub fn largest(v: &[f32; 3]) -> Option<f32> { v.iter().copied().max_by(|a, b| a.partial_cmp(b).unwrap()) }

spec! { requires: true, ensures: true }
pub fn largest_cannot_prove_this(v: &[f32; 3]) -> Option<f32> { v.iter().copied().max_by(|a, b| a.partial_cmp(b).unwrap()) }

spec! { requires: true, ensures: ret == (Some((1, 5)), Some((0, 4))) }
pub fn of_equal_ones() -> (Option<(u8, u8)>, Option<(u8, u8)>) {
    let all = [(1, 3), (0, 4), (1, 5), (0, 6)];
    (all.into_iter().max_by(|a, b| a.0.cmp(&b.0)), all.into_iter().min_by(|a, b| a.0.cmp(&b.0)))
}
"#,
    );
    // The order that comes out is not said, or a sort can panic or not.
    none_is_proved(
        r#"
use core::cmp::Ordering;

spec! { requires: true, ensures: ret[0] <= ret[1] }
pub fn never_equal(mut v: [u32; 2]) -> [u32; 2] {
    v.sort_by(|a, b| if a < b { Ordering::Less } else { Ordering::Greater });
    v
}

spec! { requires: true, ensures: true }
pub fn nan_equals_all(mut v: [f64; 3]) -> [f64; 3] {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(Ordering::Equal));
    v
}

spec! { requires: true, ensures: true }
pub fn some_pair(mut v: [u8; 3]) -> [u8; 3] {
    v.sort_by(|a, b| { assert!(*a != 3 || *b != 7); a.cmp(b) });
    v
}

spec! { requires: v.len() == 2, ensures: true }
pub fn counts(v: &mut [u8], n: &mut u32) { v.sort_by(|a, b| { *n += 1; a.cmp(b) }); }
"#,
    );
}

struct Writer {
    seed: u64,
    vars: Vec<(String, &'static str)>,
    out: String,
}

/// What a program does not look at: the bits of a NaN that was calculated. `-0.0` and `0.0`
/// are told apart after everything but `max`, `min` and `clamp`.
const KNOWN: &str = "    macro_rules! known { ($x:expr) => { { let x = $x; if x.is_nan() { 1.5 } else { x } } } }\n";

impl Writer {
    fn roll(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.seed >> 33) % n as u64) as usize
    }

    fn pick<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[self.roll(of.len())]
    }

    fn ty(&mut self) -> &'static str {
        ["f32", "f64"][self.roll(2)]
    }

    fn literal(&mut self, ty: &str) -> String {
        match self.roll(8) {
            0 => {
                let what = self.pick(&["MAX", "MIN", "EPSILON", "MIN_POSITIVE", "INFINITY", "NAN"]);
                format!("{ty}::{what}")
            }
            // Any bits at all, half of them of a number that is not far from 1.
            1 | 2 => {
                let mut bits = 0u64;
                (0..3).for_each(|_| bits = bits << 31 | self.roll(1 << 31) as u64);
                let near = self.roll(2) == 0;
                match ty {
                    "f32" if near => format!("f32::from_bits({:#x})", bits >> 41 | 0x3f00_0000),
                    "f32" => format!("f32::from_bits({:#x})", bits >> 32),
                    _ if near => format!("f64::from_bits({:#x})", bits >> 12 | 0x3fe << 52),
                    _ => format!("f64::from_bits({bits:#x})"),
                }
            }
            _ => {
                let all = [
                    "0.0",
                    "-0.0",
                    "1.0",
                    "0.1",
                    "-0.7",
                    "2.5",
                    "3.5",
                    "-1.5",
                    "1e-45",
                    "7.0",
                    "16777217.0",
                    "4503599627370497.5",
                    "1e30",
                    "0.49999997",
                    "-2147483649.0",
                ];
                format!("({}{ty})", self.pick(&all))
            }
        }
    }

    fn leaf(&mut self, ty: &str) -> String {
        let k = self.roll(self.vars.len());
        let same = self.vars.iter().skip(k).chain(&self.vars).find(|v| v.1 == ty).cloned();
        match (self.roll(4), same) {
            (0, _) => self.literal(ty),
            (1..3, Some((name, _))) => name,
            _ => format!("({} as {ty})", self.vars[k].0),
        }
    }

    fn number(&mut self, ty: &str, depth: usize) -> String {
        if depth == 0 {
            return self.leaf(ty);
        }
        let (a, b) = (self.number(ty, depth - 1), self.number(ty, depth - 1));
        match self.roll(20) {
            0..=4 => format!("({a} {} {b})", self.pick(&["+", "-", "*", "/"])),
            5 => format!("({a} % {b})"),
            6 => {
                let m = self.pick(&["floor", "ceil", "trunc", "round", "round_ties_even", "fract"]);
                format!("{a}.{m}()")
            }
            7 => format!("{a}.{}()", self.pick(&["sqrt", "abs", "recip", "signum"])),
            8 => format!("(-{a})"),
            // Which of two zeros it gives is open, and `+ 0.0` makes them one.
            9 => format!("({a}.{}({b}) + 0.0)", self.pick(&["min", "max"])),
            10 => format!("({a}.clamp(-1.0, 2.5) + 0.0)"),
            11 => format!("{a}.copysign(known!({b}))"),
            12 => {
                let other = if ty == "f32" { "f64" } else { "f32" };
                format!("({} as {ty})", self.number(other, depth - 1))
            }
            13 => {
                let int = self.pick(&["u8", "i8", "u16", "i32", "u32", "i64", "u64", "i128"]);
                format!("({a} as {int} as {ty})")
            }
            14 => {
                let n = self.roll(4);
                format!("{ty}::from_bits(known!({a}).to_bits() {} {n})", self.pick(&["^", "|"]))
            }
            15 => format!("[{a}, {b}, {}].iter().sum::<{ty}>()", self.leaf(ty)),
            16 => format!("{a}.rem_euclid({})", self.literal(ty)),
            17 => format!("{ty}::from_be_bytes(known!({a}).to_be_bytes())"),
            _ => format!("(if {} {{ {a} }} else {{ {b} }})", self.truth()),
        }
    }

    fn truth(&mut self) -> String {
        let ty = self.ty();
        let (a, b) = (self.leaf(ty), self.leaf(ty));
        match self.roll(6) {
            0 => {
                let m = self.pick(&["nan", "finite", "infinite", "normal", "subnormal"]);
                format!("{a}.is_{m}()")
            }
            1 => format!("known!({a}).is_sign_negative()"),
            2 => format!("known!({a}).total_cmp(&known!({b})).is_lt()"),
            3 => format!("{a}.partial_cmp(&{b}).is_some_and(|o| o.is_ge())"),
            _ => format!("{a} {} {b}", self.pick(&["<", "<=", ">", ">=", "==", "!="])),
        }
    }

    fn program(seed: u64) -> Program {
        let mut w = Writer {
            seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15),
            vars: vec![("a".into(), "u8"), ("b".into(), "u8")],
            out: KNOWN.into(),
        };
        (0..5).for_each(|_| _ = w.roll(2));
        for k in 0..4 {
            let ty = w.ty();
            let depth = 1 + w.roll(2);
            let is = w.number(ty, depth);
            let _ = writeln!(w.out, "    let mut v{k}: {ty} = {is};");
            w.vars.push((format!("v{k}"), ty));
        }
        let changed = 2 + w.roll(4);
        let (name, ty) = w.vars[changed].clone();
        let (when, is) = (w.truth(), w.number(ty, 1));
        let _ = writeln!(w.out, "    if {when} {{ {name} = {is}; }}");
        let loops = usize::from(w.roll(5) == 0);
        if loops == 1 {
            let is = w.number(ty, 1);
            let _ = writeln!(
                w.out,
                "    let mut i = 0u8;\n    // loop\n    while i < 2 {{ {name} = {is}; i += 1; }}"
            );
        }
        let all =
            (0..4).map(|k| format!("(known!(v{k}).to_bits() as u64).rotate_left({})", 11 * k));
        let _ = writeln!(w.out, "    let h = {};", all.collect::<Vec<_>>().join(" ^ "));
        w.out += "    let h = h ^ h >> 32; let h = h ^ h >> 16;\n    (h ^ h >> 8) as u8\n";
        Program { text: w.out, loops, outside: false }
    }
}

#[test]
fn random_floats_are_what_rust_computes() {
    random::sweep("floats", 120, Writer::program);
}
