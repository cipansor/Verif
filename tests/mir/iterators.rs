//! Iterators over any number of items.
//!
//! Nothing here says how long a slice is, so no consumer can be followed item by item: `any`
//! and `find` are answered with quantifiers, and `count` and `sum` with what is known of
//! sums (`src/mir/exec/models/open.rs`, `src/mir/exec/sums.rs`).

use crate::support::{none_is_proved, told_apart};
use std::fmt::Write as _;

/// `any`, `all`, `find` and `position` give what the first item that passes makes of them.
#[test]
fn a_search_ends_at_the_first_item_that_passes() {
    told_apart(
        r#"
spec! { ensures: ret == xs.iter().any(|x| *x == 0) }
pub fn has_zero(xs: &[u8]) -> bool { xs.iter().any(|x| *x == 0) }
spec! { ensures: ret == (0..xs.len()).all(|k| xs[k] < 10) }
pub fn small(xs: &[u8]) -> bool { xs.iter().all(|x| *x < 10) }
spec! { ensures: ret == (0..xs.len()).all(|k| xs[k] <= 10) }
pub fn small_cannot_prove_this(xs: &[u8]) -> bool { xs.iter().all(|x| *x < 10) }
spec! { ensures: match ret { Some(i) => xs[i] == v && xs[..i].iter().all(|x| *x != v), None => !xs.contains(&v) } }
pub fn first_at(xs: &[u8], v: u8) -> Option<usize> { xs.iter().position(|x| *x == v) }
spec! { ensures: match ret { Some(i) => xs[i] == v && xs[i + 1..].iter().all(|x| *x != v), None => !xs.contains(&v) } }
pub fn first_at_cannot_prove_this(xs: &[u8], v: u8) -> Option<usize> { xs.iter().position(|x| *x == v) }
spec! { ensures: match ret { Some(x) => x > t && xs.contains(&x), None => xs.iter().all(|x| *x <= t) } }
pub fn first_above(xs: &[u8], t: u8) -> Option<u8> { xs.iter().copied().find(|x| *x > t) }
spec! { requires: a.len() == b.len(), ensures: ret == (a == b) }
pub fn same(a: &[u8], b: &[u8]) -> bool { a.iter().zip(b).all(|(x, y)| x == y) }
spec! { ensures: ret == (0..xs.len()).any(|k| xs[k] as usize == k) }
pub fn fixed_point(xs: &[u8]) -> bool { xs.iter().enumerate().any(|(i, x)| *x as usize == i) }
spec! { ensures: ret == xs.windows(2).any(|w| w[0] == w[1]) }
pub fn doubles(xs: &[u8]) -> bool { xs.windows(2).any(|w| w[0] == w[1]) }
pub struct P { pub x: i32, pub y: i32 }
spec! { ensures: ret == (0..ps.len()).any(|k| ps[k].x == ps[k].y) }
pub fn diagonal(ps: &[P]) -> bool { ps.iter().any(|p| p.x == p.y) }
"#,
    );
}

/// `max`, `min`, `last` and those by a key give an item, and none where there is none.
#[test]
fn the_largest_item_is_one_of_them() {
    told_apart(
        r#"
spec! { ensures: match ret { Some(m) => xs.contains(&m) && xs.iter().all(|x| *x <= m), None => xs.is_empty() } }
pub fn largest(xs: &[i16]) -> Option<i16> { xs.iter().copied().max() }
spec! { requires: xs.len() > 0, ensures: xs.iter().all(|x| *x >= ret) }
pub fn smallest(xs: &[i16]) -> i16 { *xs.iter().min().unwrap() }
spec! { requires: xs.len() > 0, ensures: xs.iter().all(|x| *x > ret) }
pub fn smallest_cannot_prove_this(xs: &[i16]) -> i16 { *xs.iter().min().unwrap() }
spec! { ensures: ret.is_none_or(|x| x % 2 == 0) }
pub fn largest_even(xs: &[u8]) -> Option<u8> { xs.iter().copied().filter(|x| x % 2 == 0).max() }
pub struct P { pub a: u8, pub b: u16 }
spec! { ensures: ret.is_none() == ps.is_empty() && (ret.is_none() || ps.iter().all(|p| p.b <= ret.unwrap().b)) }
pub fn widest(ps: &[P]) -> Option<&P> { ps.iter().max_by_key(|p| p.b) }
spec! { ensures: ret.is_none() || ps.iter().all(|p| p.a <= ret.unwrap().a) }
pub fn widest_cannot_prove_this(ps: &[P]) -> Option<&P> { ps.iter().max_by_key(|p| p.b) }
spec! { ensures: ret.is_none() || ret.unwrap() < xs.len() && xs[ret.unwrap()] == k }
pub fn at(xs: &[u8], k: u8) -> Option<usize> { xs.iter().enumerate().filter(|(_, x)| **x == k).map(|(i, _)| i).last() }
spec! { ensures: ret.is_none() || ret.unwrap() != 0 }
pub fn first_other(xs: &[u8]) -> Option<u8> { xs.iter().copied().skip_while(|x| *x == 0).last().and(xs.iter().copied().skip_while(|x| *x == 0).find(|_| true)) }
spec! { ensures: ret.is_some() }
pub fn of_none_cannot_prove_this(xs: &[u8]) -> Option<&u8> { xs.iter().max() }
"#,
    );
}

/// `collect` makes a `Vec` whose elements are worked out when they are read.
#[test]
fn a_collected_vec_has_each_item_at_its_place() {
    told_apart(
        r#"
spec! { ensures: ret.len() == xs.len() && (0..xs.len()).all(|k| ret[k] == xs[k] as u16 * 2) }
pub fn doubled(xs: &[u8]) -> Vec<u16> { xs.iter().map(|x| *x as u16 * 2).collect() }
spec! { ensures: ret.len() == xs.len() && (0..xs.len()).all(|k| ret[k] == xs[k] as u16 * 3) }
pub fn doubled_cannot_prove_this(xs: &[u8]) -> Vec<u16> { xs.iter().map(|x| *x as u16 * 2).collect() }
spec! { requires: xs.iter().all(|x| *x < 200), ensures: ret.iter().all(|x| *x > 0) }
pub fn increased(xs: &[u8]) -> Vec<u8> { xs.iter().map(|x| *x + 1).collect() }
spec! { ensures: true }
pub fn panics_cannot_prove_this(xs: &[u8]) -> Vec<u8> { xs.iter().map(|x| *x + 1).collect() }
spec! { ensures: ret.len() == n as usize && (0..n as usize).all(|k| ret[k] == k as u32 * 2) }
pub fn table(n: u16) -> Vec<u32> { (0..n as u32).map(|i| i * 2).collect() }
spec! { ensures: ret.len() == xs.len() && (0..xs.len()).all(|k| ret[k] == xs[xs.len() - 1 - k]) }
pub fn backwards(xs: &[u8]) -> Vec<u8> { xs.iter().rev().copied().collect() }
"#,
    );
}

/// The item at `k` of what a `filter` leaves is the one with `k` in front of it.
#[test]
fn what_a_filter_leaves_is_found_by_counting() {
    told_apart(
        r#"
spec! { ensures: ret.len() <= xs.len() && ret.iter().all(|x| x % 2 == 0) }
pub fn evens(xs: &[u8]) -> Vec<u8> { xs.iter().copied().filter(|x| x % 2 == 0).collect() }
spec! { ensures: ret.iter().all(|x| xs.contains(x)) }
pub fn evens2(xs: &[u8]) -> Vec<u8> { xs.iter().copied().filter(|x| x % 2 == 0).collect() }
spec! { ensures: ret.len() == xs.iter().filter(|x| **x % 2 == 0).count() }
pub fn evens3(xs: &[u8]) -> Vec<u8> { xs.iter().copied().filter(|x| x % 2 == 0).collect() }
spec! { ensures: ret.len() == xs.len() }
pub fn evens_cannot_prove_this(xs: &[u8]) -> Vec<u8> { xs.iter().copied().filter(|x| x % 2 == 0).collect() }
spec! { requires: xs.is_sorted(), ensures: ret.is_sorted() }
pub fn still_sorted(xs: &[u8]) -> Vec<u8> { xs.iter().copied().filter(|x| *x != 7).collect() }
spec! { ensures: ret.iter().all(|x| x % 2 == 0) && ret.len() <= xs.len() }
pub fn halves(xs: &[u8]) -> Vec<u8> { xs.iter().filter_map(|x| if x % 4 == 0 { Some(x / 2) } else { None }).collect() }
spec! { ensures: ret.iter().all(|x| x % 4 == 0) }
pub fn halves_cannot_prove_this(xs: &[u8]) -> Vec<u8> { xs.iter().filter_map(|x| if x % 4 == 0 { Some(x / 2) } else { None }).collect() }
spec! { ensures: ret.len() <= n && ret.iter().all(|x| *x > 3) }
pub fn firsts(xs: &[u8], n: usize) -> Vec<u8> { xs.iter().copied().filter(|x| *x > 3).take(n).collect() }
spec! { ensures: ret.len() == n }
pub fn firsts_cannot_prove_this(xs: &[u8], n: usize) -> Vec<u8> { xs.iter().copied().filter(|x| *x > 3).take(n).collect() }
spec! { ensures: v.iter().all(|x| *x != 0) && v.len() <= old(v.len()) && v.len() == old(v.iter().filter(|x| **x != 0).count()) }
pub fn drop_zeros(v: &mut Vec<u8>) { v.retain(|x| *x != 0) }
spec! { ensures: v.len() == old(v.len()) }
pub fn drop_zeros_cannot_prove_this(v: &mut Vec<u8>) { v.retain(|x| *x != 0) }
spec! { ensures: ret.iter().all(|x| *x < 100) }
pub fn d(xs: &[Option<u8>]) -> Vec<u8> { xs.iter().copied().filter_map(|x| x).map(|x| x % 100).collect() }
"#,
    );
}

/// Counted by an iterator or by a loop, it is one number.
#[test]
fn a_count_is_the_same_in_the_code_and_in_the_contract() {
    told_apart(
        r#"
spec! { ensures: ret == xs.iter().filter(|x| **x > t).count() }
pub fn above(xs: &[u8], t: u8) -> usize { xs.iter().filter(|x| **x > t).count() }
spec! { ensures: ret == xs.iter().filter(|x| **x >= t).count() }
pub fn above_cannot_prove_this(xs: &[u8], t: u8) -> usize { xs.iter().filter(|x| **x > t).count() }
spec! { ensures: ret == xs.iter().filter(|x| **x > t).count() }
pub fn above_loop(xs: &[u8], t: u8) -> usize {
    let mut n = 0;
    spec! { invariant: n == xs[..i].iter().filter(|x| **x > t).count() }
    for (i, x) in xs.iter().enumerate() { if *x > t { n += 1; } }
    n
}
spec! { ensures: ret == xs.iter().filter(|x| **x >= t).count() }
pub fn above_loop_cannot_prove_this(xs: &[u8], t: u8) -> usize {
    let mut n = 0;
    spec! { invariant: n == xs[..i].iter().filter(|x| **x > t).count() }
    for (i, x) in xs.iter().enumerate() { if *x > t { n += 1; } }
    n
}
spec! { ensures: ret == xs.len() }
pub fn counted(xs: &[u8]) -> usize { xs.iter().map(|x| *x as u32).count() }
"#,
    );
}

/// A sum grows by one term at either end, and does not fit where it does not.
#[test]
fn a_sum_is_what_the_terms_add_up_to() {
    told_apart(
        r#"
spec! { requires: xs.len() <= 1_000_000, ensures: ret == xs.iter().map(|x| *x as u32).sum::<u32>() }
pub fn total(xs: &[u8]) -> u32 {
    let mut s = 0;
    spec! { invariant: s == xs[..i].iter().map(|x| *x as u32).sum::<u32>() }
    for (i, x) in xs.iter().enumerate() { s += *x as u32; }
    s
}
spec! { requires: xs.len() <= 1_000_000, ensures: ret == xs.iter().map(|x| *x as u32).sum::<u32>() }
pub fn total_iter(xs: &[u8]) -> u32 { xs.iter().map(|x| *x as u32).sum() }
spec! { ensures: true }
pub fn total_u8_cannot_prove_this(xs: &[u8]) -> u8 { xs.iter().sum() }
spec! { requires: xs.len() <= 1_000_000, ensures: ret == xs.iter().map(|x| *x as u32).sum::<u32>() }
pub fn total_back(xs: &[u8]) -> u32 {
    let mut s = 0;
    let mut i = xs.len();
    spec! { invariant: i <= xs.len() && s == xs[i..].iter().map(|x| *x as u32).sum::<u32>(), variant: i }
    while i > 0 { i -= 1; s += xs[i] as u32; }
    s
}
spec! { requires: n <= 1000, ensures: ret == (1..=n).sum::<u32>() }
pub fn gauss(n: u32) -> u32 { let mut s = 0; spec! { invariant: s == (1..i).sum::<u32>() && i >= 1 && i <= n + 1 && 2 * s == i * (i - 1) } for i in 1..=n { s += i; } s }
spec! { requires: a.len() == b.len() && a.len() < 1000, ensures: ret == (0..a.len()).map(|k| a[k] as u32 * b[k] as u32).sum::<u32>() }
pub fn dot(a: &[u8], b: &[u8]) -> u32 { a.iter().zip(b).map(|(x, y)| *x as u32 * *y as u32).sum() }
"#,
    );
}

/// Where a `take_while` or a `skip_while` ends depends on the items.
#[test]
fn an_iterator_can_end_at_an_item() {
    told_apart(
        r#"
spec! { ensures: xs[..ret].iter().all(|x| *x == 0) && (ret == xs.len() || xs[ret] != 0) }
pub fn leading(xs: &[u8]) -> usize { xs.iter().take_while(|x| **x == 0).count() }
spec! { ensures: xs[..ret].iter().all(|x| *x == 0) && (ret == xs.len() || xs[ret] == 0) }
pub fn leading_cannot_prove_this(xs: &[u8]) -> usize { xs.iter().take_while(|x| **x == 0).count() }
spec! { ensures: ret.is_none() || ret.unwrap() != 0 }
pub fn next_other(xs: &[u8]) -> Option<u8> { xs.iter().copied().skip_while(|x| *x == 0).max() }
spec! { ensures: ret.is_none() || ret.unwrap() != 0 }
pub fn last_other_cannot_prove_this(xs: &[u8]) -> Option<u8> { xs.iter().copied().skip_while(|x| *x == 0).last() }
"#,
    );
}

/// `zip` asks its first iterator once more than the second has items, and a closure that is
/// not reached does not panic.
#[test]
fn a_closure_runs_for_the_items_it_is_asked_for() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn zipped_cannot_prove_this(a: &[u8], b: &[u8]) -> usize { a.iter().map(|x| 100 / x).zip(b).count() }
spec! { requires: a.len() <= b.len(), ensures: ret == a.len() }
pub fn zipped(a: &[u8], b: &[u8]) -> usize { a.iter().zip(b.iter().map(|x| *x as u16 + 1)).count() }
spec! { requires: xs[2] == 0 && n < 3, ensures: ret == n }
pub fn few2(xs: [u8; 3], n: usize) -> usize { xs.iter().take(2).map(|x| *x as u16 + 1).chain(xs.iter().skip(2).map(|x| *x as u16)).take(n).count() }
spec! { ensures: true }
pub fn not_reached(xs: &[u8]) -> usize { xs.iter().take(0).map(|x| 100 / x).count() }
spec! { requires: a.len() <= 1, ensures: true }
pub fn asked_twice(a: &[u8], b: &[u8; 1]) -> usize { a.iter().zip(b.iter().map(|x| 100 / (*x as u16 + 1))).count() }
spec! { requires: b[1] == 0, ensures: ret == a.len() }
pub fn second_not_asked(a: &[u8; 1], b: &[u8; 2]) -> usize { a.iter().zip(b.iter().map(|x| 100 / (*x as u16 + 1))).count() }
spec! { requires: b[0] != 0 && b[1] == 0, ensures: ret == 1 }
pub fn second_not_asked_either(a: &[u8; 1], b: &[u8; 2]) -> usize { a.iter().zip(b.iter().map(|x| 100 / x)).count() }
"#,
    );
}

/// `==`, `contains`, `starts_with` and `is_sorted`.
#[test]
fn slices_of_any_length_compare_as_wholes() {
    told_apart(
        r#"
spec! { ensures: ret == xs.contains(&k) }
pub fn has(xs: &[u8], k: u8) -> bool { xs.contains(&k) }
spec! { ensures: ret == xs.iter().any(|x| *x > k) }
pub fn has_cannot_prove_this(xs: &[u8], k: u8) -> bool { xs.contains(&k) }
spec! { ensures: ret == (a == b) }
pub fn same(a: &[u8], b: &[u8]) -> bool { a == b }
spec! { ensures: !ret || a.len() == b.len() && (0..a.len()).all(|i| a[i] == b[i]) }
pub fn same2(a: &[u8], b: &[u8]) -> bool { a == b }
spec! { ensures: ret == (a.len() == b.len()) }
pub fn same_cannot_prove_this(a: &[u8], b: &[u8]) -> bool { a == b }
spec! { ensures: ret == xs.is_sorted() }
pub fn up(xs: &[u8]) -> bool { xs.is_sorted() }
spec! { ensures: ret == xs.is_sorted() }
pub fn up2(xs: &[u8]) -> bool { xs.windows(2).all(|w| w[0] <= w[1]) }
spec! { ensures: ret == (a.len() >= b.len() && a[..b.len()] == b[..]) }
pub fn begins(a: &[u8], b: &[u8]) -> bool { a.starts_with(b) }
spec! { requires: xs.is_sorted() && i <= j && j < xs.len(), ensures: xs[i] <= xs[j] }
pub fn far_apart(xs: &[u8], i: usize, j: usize) {}
spec! { requires: xs.is_sorted() && i <= j && j < xs.len(), ensures: xs[i] < xs[j] }
pub fn far_apart_cannot_prove_this(xs: &[u8], i: usize, j: usize) {}
"#,
    );
}

/// The invariant says what has been pushed so far.
#[test]
fn a_loop_can_build_a_vec() {
    told_apart(
        r#"
spec! { ensures: ret.len() == xs.len() && (0..xs.len()).all(|k| ret[k] == xs[k].wrapping_add(1)) }
pub fn add_one(xs: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(xs.len());
    spec! { invariant: out.len() == i && (0..i).all(|k| out[k] == xs[k].wrapping_add(1)) }
    for i in 0..xs.len() { out.push(xs[i].wrapping_add(1)); }
    out
}
spec! { ensures: ret.iter().all(|x| *x > t) && ret.len() <= xs.len() }
pub fn above(xs: &[u8], t: u8) -> Vec<u8> {
    let mut out = vec![];
    spec! { invariant: out.len() <= i && out.iter().all(|x| *x > t) }
    for (i, &x) in xs.iter().enumerate() { if x > t { out.push(x); } }
    out
}
spec! { ensures: ret.len() == xs.len(), ensures: (0..xs.len()).all(|k| ret[k] == xs[xs.len() - 1 - k]) }
pub fn reversed(xs: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = xs.len();
    spec! { invariant: i <= xs.len() && out.len() == xs.len() - i && (0..out.len()).all(|k| out[k] == xs[xs.len() - 1 - k]), variant: i }
    while i > 0 { i -= 1; out.push(xs[i]); }
    out
}
spec! { requires: a.len() < 1000 && b.len() < 1000, ensures: ret.len() == a.len() + b.len() && ret[..a.len()] == a[..] && ret[a.len()..] == b[..] }
pub fn concat(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = a.to_vec();
    out.extend_from_slice(b);
    out
}
spec! { requires: xs.len() < 1000, ensures: ret.len() == xs.len() }
pub fn prefix_sums(xs: &[u8]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut sum = 0u32;
    spec! { invariant: out.len() == i && sum <= 255 * i as u32 }
    for (i, x) in xs.iter().enumerate() { sum += *x as u32; out.push(sum); }
    out
}
"#,
    );
}

/// Two indices, one `Vec`, and an order that has to hold all along.
#[test]
fn two_sorted_slices_merge_into_one() {
    told_apart(
        r#"
spec! { requires: a.is_sorted() && b.is_sorted() && a.len() < 1000 && b.len() < 1000, ensures: ret.is_sorted() && ret.len() == a.len() + b.len() }
pub fn merge(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let (mut i, mut j) = (0, 0);
    spec! {
        invariant: i <= a.len() && j <= b.len() && out.len() == i + j && out.is_sorted(),
        invariant: out.is_empty() || i == a.len() || out[out.len() - 1] <= a[i],
        invariant: out.is_empty() || j == b.len() || out[out.len() - 1] <= b[j],
        variant: a.len() - i + (b.len() - j),
    }
    while i < a.len() || j < b.len() {
        if j == b.len() || (i < a.len() && a[i] <= b[j]) { out.push(a[i]); i += 1; }
        else { out.push(b[j]); j += 1; }
    }
    out
}
spec! { requires: a.is_sorted() && b.is_sorted() && a.len() < 1000 && b.len() < 1000, ensures: ret.is_sorted() && ret.len() == a.len() + b.len() }
pub fn merge_cannot_prove_this(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let (mut i, mut j) = (0, 0);
    spec! {
        invariant: i <= a.len() && j <= b.len() && out.len() == i + j && out.is_sorted(),
        invariant: out.is_empty() || i == a.len() || out[out.len() - 1] <= a[i],
        invariant: out.is_empty() || j == b.len() || out[out.len() - 1] <= b[j],
        variant: a.len() - i + (b.len() - j),
    }
    while i < a.len() || j < b.len() {
        if j == b.len() || (i < a.len() && a[i] >= b[j]) { out.push(a[i]); i += 1; }
        else { out.push(b[j]); j += 1; }
    }
    out
}
"#,
    );
}

/// A clause that is not reached where there is no element says nothing of one.
#[test]
fn an_index_past_the_end_can_be_guarded() {
    told_apart(
        r#"
spec! { ensures: ret.is_empty() || ret[ret.len() - 1] == 1 }
pub fn none() -> Vec<u8> { Vec::new() }
spec! { requires: xs.is_empty(), ensures: xs.is_empty() || xs[0] == 1 }
pub fn slice(xs: &[u8]) {}
"#,
    );
}

/// Without a guard it means nothing, whatever the rest says.
#[test]
fn what_a_clause_names_has_to_be_there() {
    none_is_proved(
        r#"
spec! { ensures: ret[ret.len() - 1] == 1 }
pub fn none_cannot_prove_this() -> Vec<u8> { Vec::new() }
spec! { ensures: ret[0] == ret[0] }
pub fn none2_cannot_prove_this() -> Vec<u8> { Vec::new() }
spec! { requires: xs.is_empty(), ensures: xs[0] == 1 }
pub fn slice_cannot_prove_this(xs: &[u8]) {}
"#,
    );
}

/// A closure that changes something has to run for each item in turn, so nothing is said of
/// any number of them.
#[test]
fn a_closure_that_writes_is_not_run_out_of_turn() {
    none_is_proved(
        r#"
spec! { ensures: ret == 0 }
pub fn calls_cannot_prove_this(xs: &[u8]) -> usize {
    let mut n = 0;
    let _ = xs.iter().all(|_| { n += 1; true });
    n
}
spec! { ensures: ret.iter().all(|x| *x == 1) }
pub fn numbers_cannot_prove_this(xs: &[u8]) -> Vec<u32> {
    let mut n = 0;
    xs.iter().map(|_| { n += 1; n }).collect()
}
spec! { ensures: old(v.len()) == v.len() }
pub fn retained_cannot_prove_this(v: &mut Vec<u8>) { let mut n = 0u8; v.retain(|_| { n ^= 1; n == 1 }) }
use std::cell::Cell;
spec! { ensures: ret == 0 }
pub fn cell_cannot_prove_this(xs: &[u8]) -> usize {
    let n = Cell::new(0);
    let _ = xs.iter().any(|_| { n.set(n.get() + 1); false });
    n.get()
}
spec! { ensures: true }
pub fn may_not_fit_cannot_prove_this(xs: &[u8]) -> u32 { xs.iter().map(|x| *x as u32).sum() }
"#,
    );
}

/// `&mut I` is an iterator, and what is taken of it is gone from the one behind it.
#[test]
fn an_iterator_that_is_borrowed_goes_on_where_it_was_left() {
    told_apart(
        r#"
spec! { ensures: ret == 2 }
pub fn first_two(xs: &[u8; 4]) -> usize {
    let mut it = xs.iter();
    let _ = it.by_ref().take(2).count();
    it.count()
}
spec! { ensures: ret == 4 }
pub fn first_two_cannot_prove_this(xs: &[u8; 4]) -> usize {
    let mut it = xs.iter();
    let _ = (&mut it).take(2).count();
    it.count()
}
spec! { requires: xs.len() > 20, ensures: ret == xs.len() - 20 }
pub fn many(xs: &[u8]) -> usize {
    let mut it = xs.iter();
    let _ = it.by_ref().take(20).count();
    it.count()
}
spec! { requires: xs.len() > 20, ensures: ret == xs.len() }
pub fn many_cannot_prove_this(xs: &[u8]) -> usize {
    let mut it = xs.iter();
    let _ = it.by_ref().take(20).count();
    it.count()
}
spec! { ensures: ret == 0 }
pub fn all_of_it(xs: &[u8]) -> usize {
    let mut it = xs.iter();
    let _ = it.by_ref().map(|x| *x / 2).max();
    it.count()
}
spec! { ensures: ret == 4 }
pub fn one_cannot_prove_this(xs: &[u8; 4]) -> usize {
    let mut it = xs.iter();
    let mut two = it.by_ref().enumerate().take(2);
    two.next();
    it.count()
}
spec! { ensures: ret == 4 }
pub fn passed_on_cannot_prove_this(xs: &[u8; 4]) -> usize {
    let mut it = xs.iter();
    two_of(&mut it);
    it.count()
}
fn two_of<'a, I: Iterator<Item = &'a u8>>(it: I) { it.take(2).count(); }
spec! { requires: xs[1] == 0 && xs[0] != 0, ensures: ret == 2 }
pub fn broken_off(xs: &[u8; 4]) -> usize {
    let mut it = xs.iter();
    for x in &mut it { if *x == 0 { break; } }
    it.count()
}
spec! { ensures: ret == 4 }
pub fn broken_off_cannot_prove_this(xs: &[u8; 4]) -> usize {
    let mut it = xs.iter();
    for x in it.by_ref() { if *x == 0 { break; } }
    it.count()
}
"#,
    );
}

/// After the item that a search ends at, no closure is run, and the rest is still there.
#[test]
fn nothing_is_asked_for_after_a_search_ended() {
    told_apart(
        r#"
spec! { requires: xs[0] == 1 || xs[0] != 0 && xs[1] != 0, ensures: true }
pub fn no_panic(xs: &[u8; 2]) -> bool { xs.iter().map(|x| 100 / x).any(|y| y == 100) }
spec! { requires: xs[0] == 2 || xs[0] != 0 && xs[1] != 0, ensures: true }
pub fn a_panic_cannot_prove_this(xs: &[u8; 2]) -> bool {
    xs.iter().map(|x| 100 / x).any(|y| y == 100)
}
spec! { requires: xs[0] == 1 || xs[1] == 1, ensures: ret == if xs[0] == 1 { 1 } else { 2 } }
pub fn runs(xs: &[u8; 3]) -> u32 {
    let mut n = 0;
    let _ = xs.iter().map(|x| { n += 1; *x }).any(|x| x == 1);
    n
}
spec! { requires: xs[0] == 1 || xs[1] == 1, ensures: ret == 3 }
pub fn runs_cannot_prove_this(xs: &[u8; 3]) -> u32 {
    let mut n = 0;
    let _ = xs.iter().map(|x| { n += 1; *x }).any(|x| x == 1);
    n
}
spec! { requires: xs[0] == 1 || xs[1] == 1, ensures: ret == if xs[0] == 1 { 2 } else { 1 } }
pub fn rest(xs: &[u8; 3]) -> usize {
    let mut it = xs.iter();
    let _ = it.any(|x| *x == 1);
    it.count()
}
spec! { requires: xs[0] == 1 || xs[1] == 1, ensures: ret == 1 }
pub fn rest_cannot_prove_this(xs: &[u8; 3]) -> usize {
    let mut it = xs.iter();
    let _ = it.by_ref().map(|x| *x).any(|x| x == 1);
    it.count()
}
"#,
    );
}

/// From the back, a longer iterator is made as short as it has to be by asking it for items
/// that nobody gets, and those that are skipped in front are not asked for.
#[test]
fn from_the_back_other_items_are_asked_for() {
    none_is_proved(
        r#"
spec! { requires: ys[2] == 0 && ys[0] != 0 && ys[1] != 0, ensures: true }
pub fn zip_cannot_prove_this(xs: &[u8; 2], ys: &[u8; 3]) -> usize {
    xs.iter().zip(ys.iter().map(|y| 100 / y)).rev().count()
}
spec! { requires: ys[2] == 0 && ys[0] != 0 && ys[1] != 0, ensures: true }
pub fn last_cannot_prove_this(xs: &[u8; 2], ys: &[u8; 3]) -> bool {
    xs.iter().zip(ys.iter().map(|y| 100 / y)).next_back().is_some()
}
spec! {
    requires: xs.len() > 20 && ys.len() == xs.len() + 1 && ys[ys.len() - 1] == 0,
    requires: (0..xs.len()).all(|i| ys[i] != 0),
    ensures: true,
}
pub fn many_cannot_prove_this(xs: &[u8], ys: &[u8]) -> usize {
    xs.iter().zip(ys.iter().map(|y| 100 / y)).rev().count()
}
spec! { requires: ys[2] == 0 && ys[0] != 0 && ys[1] != 0, ensures: true }
pub fn take_cannot_prove_this(ys: &[u8; 3]) -> usize {
    ys.iter().map(|y| 100 / y).take(2).rev().count()
}
spec! { requires: ys.len() > 20 && ys[20] == 0 && (0..20).all(|i| ys[i] != 0), ensures: true }
pub fn take_many_cannot_prove_this(ys: &[u8]) -> usize {
    ys.iter().map(|y| 100 / y).take(20).rev().count()
}
spec! { ensures: ret == 3 }
pub fn skip_cannot_prove_this(ys: &[u8; 3]) -> u32 {
    let mut n = 0;
    let _ = ys.iter().map(|y| { n += 1; *y }).skip(2).rev().count();
    n
}
"#,
    );
}

/// Whether a `zip` asks its first iterator again when the second has ended is different from
/// one version of `std` to the next, so nothing may depend on it.
#[test]
fn how_often_a_zip_asks_its_first_iterator_is_not_known() {
    for n in [2, 3] {
        none_is_proved(&format!(
            r#"
spec! {{ ensures: ret == {n} }}
pub fn counted_cannot_prove_this(xs: &[u8; 3], ys: &[u8; 2]) -> u32 {{
    let mut n = 0;
    let _ = xs.iter().map(|x| {{ n += 1; *x }}).zip(ys).count();
    n
}}
spec! {{ ensures: ret == {n} }}
pub fn looped_cannot_prove_this(xs: &[u8; 3], ys: &[u8; 2]) -> u32 {{
    let mut n = 0;
    for _ in xs.iter().map(|x| {{ n += 1; *x }}).zip(ys) {{}}
    n
}}
"#
        ));
    }
    told_apart(
        r#"
spec! { ensures: ret == 2 }
pub fn both(xs: &[u8; 2], ys: &[u8; 2]) -> u32 {
    let mut n = 0;
    let _ = xs.iter().map(|x| { n += 1; *x }).zip(ys).count();
    n
}
spec! { ensures: ret == 2 }
pub fn both_cannot_prove_this(xs: &[u8; 2], ys: &[u8; 1]) -> u32 {
    let mut n = 0;
    let _ = ys.iter().map(|x| { n += 1; *x }).zip(xs).count();
    n
}
"#,
    );
}

/// One that has none left may drop some before it finds that out, or be known to have none and
/// not be asked. `std` does the one here and the other there, so nothing may depend on it.
#[test]
fn what_is_dropped_at_the_end_is_not_known() {
    let consumers = [
        ("xs: &[u8; 3]", "xs.iter().map(F).skip(5).zip(xs).fold(0, |a, _| a)"),
        ("xs: &[u8; 3]", "xs.iter().map(F).skip(1).step_by(2).zip(xs).fold(0, |a, _| a)"),
        ("xs: &[u8; 4]", "xs.iter().map(F).step_by(2).zip([0u8; 2]).fold(0, |a, _| a)"),
        ("xs: &[u8; 4]", "[0u8; 3].iter().zip(xs.iter().map(F).step_by(2)).fold(0, |a, _| a)"),
        ("xs: &[u8; 3]", "xs.iter().map(F).skip(5).take(2).fold(0, |a, _| a)"),
        ("xs: Vec<u8>", "xs.into_iter().map(F).skip(5).collect::<Vec<_>>().len()"),
    ];
    let mut source = String::new();
    for (i, (argument, items)) in consumers.iter().enumerate() {
        let items = items.replace('F', "|x| { n += 1; x }");
        let len = if argument.ends_with("4]") { 4 } else { 3 };
        for n in 0..5 {
            write!(
                source,
                "spec! {{ requires: xs.len() == {len}, ensures: ret == {n} }}
pub fn f{i}_{n}({argument}) -> u32 {{ let mut n = 0; let _: usize = {items}; n }}
"
            )
            .unwrap();
        }
    }
    none_is_proved(&source);
    told_apart(
        r#"
spec! { requires: xs.len() > 1, ensures: ret == 3 }
pub fn enough(xs: &[u8; 3]) -> u32 {
    let mut n = 0;
    let _ = xs.iter().map(|x| { n += 1; *x }).skip(1).take(2).count();
    n
}
spec! { requires: xs.len() > 1, ensures: ret == 2 }
pub fn enough_cannot_prove_this(xs: &[u8; 3]) -> u32 {
    let mut n = 0;
    let _ = xs.iter().map(|x| { n += 1; *x }).skip(1).take(2).count();
    n
}
"#,
    );
}

/// Where a search ended is known for any number of items, and so is what comes after it.
#[test]
fn a_search_leaves_what_comes_after() {
    told_apart(
        r#"
spec! {
    ensures: ret.0.is_none_or(|i| ret.1 == xs.len() - i - 1),
    ensures: ret.0.is_some() || ret.1 == 0,
}
pub fn word(xs: &[u8]) -> (Option<usize>, usize) {
    let mut it = xs.iter();
    let end = it.position(|x| *x == b' ');
    (end, it.count())
}
spec! { ensures: ret.0.is_none_or(|i| ret.1 == xs.len() - i) }
pub fn word_cannot_prove_this(xs: &[u8]) -> (Option<usize>, usize) {
    let mut it = xs.iter();
    let end = it.position(|x| *x == b' ');
    (end, it.count())
}
spec! { ensures: ret.is_none_or(|i| i > 0 && i < xs.len() && xs[i] == 7) }
pub fn second(xs: &[u8]) -> Option<usize> {
    let mut it = xs.iter().enumerate();
    let _ = it.any(|(_, x)| *x == 7);
    it.find(|(_, x)| **x == 7).map(|(i, _)| i)
}
spec! { ensures: ret.is_none_or(|i| i > 1) }
pub fn second_cannot_prove_this(xs: &[u8]) -> Option<usize> {
    let mut it = xs.iter().enumerate();
    let _ = it.any(|(_, x)| *x == 7);
    it.find(|(_, x)| **x == 7).map(|(i, _)| i)
}
spec! {
    ensures: ret.0.len() + ret.1.len() <= xs.len(),
    ensures: ret.0.iter().all(|x| *x != b' ') && ret.1.iter().all(|x| *x != b' '),
}
pub fn two_words(xs: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let mut it = xs.iter().copied();
    let a = it.by_ref().take_while(|x| *x != b' ').collect();
    let b = it.by_ref().take_while(|x| *x != b' ').collect();
    (a, b)
}
spec! { requires: xs.len() > 0, ensures: ret.0.len() + ret.1.len() < xs.len() }
pub fn two_words_cannot_prove_this(xs: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let mut it = xs.iter().copied();
    let a = it.by_ref().take_while(|x| *x != b' ').collect();
    let b = it.by_ref().take_while(|x| *x != b' ').collect();
    (a, b)
}
spec! { ensures: xs.len() < 2 || xs[0] != b' ' || ret == Some(xs[1]) }
pub fn after(xs: &[u8]) -> Option<u8> {
    let mut it = xs.iter();
    let _ = it.by_ref().take_while(|x| **x != b' ').last();
    it.next().copied()
}
spec! { ensures: xs.len() < 2 || xs[0] != b' ' || ret == Some(xs[0]) }
pub fn after_cannot_prove_this(xs: &[u8]) -> Option<u8> {
    let mut it = xs.iter();
    let _ = it.by_ref().take_while(|x| **x != b' ').last();
    it.next().copied()
}
spec! { ensures: ret.is_none_or(|x| x > 3) }
pub fn halves(xs: &[u8]) -> Option<u8> {
    let mut it = xs.iter().map(|x| x / 2).filter(|x| *x > 3);
    let _ = it.find(|x| *x == 9);
    it.max()
}
spec! { ensures: ret.is_none_or(|x| x > 4) }
pub fn halves_cannot_prove_this(xs: &[u8]) -> Option<u8> {
    let mut it = xs.iter().map(|x| x / 2).filter(|x| *x > 3);
    let _ = it.find(|x| *x == 9);
    it.max()
}
"#,
    );
}

/// A round of a loop moves an iterator on, or puts another one in its place. Then the items
/// that are left are not those of the first one.
#[test]
fn a_loop_can_put_another_iterator_there() {
    told_apart(
        r#"
pub struct Reader<'a> { it: std::slice::Iter<'a, u8>, n: u32 }

spec! { requires: xs.iter().all(|x| *x == 1), ensures: ret.is_none_or(|x| x == 1) }
pub fn moved_on(xs: &[u8], n: usize) -> Option<u8> {
    let mut r = Reader { it: xs.iter(), n: 0 };
    let mut i = 0;
    spec! { invariant: true }
    while i < n { r.it.next(); r.n = 4; i += 1; }
    r.it.next().copied()
}
spec! { requires: xs.iter().all(|x| *x == 1), ensures: ret.is_none_or(|x| x == 2) }
pub fn moved_on_cannot_prove_this(xs: &[u8], n: usize) -> Option<u8> {
    let mut r = Reader { it: xs.iter(), n: 0 };
    let mut i = 0;
    spec! { invariant: true }
    while i < n { r.it.next(); r.n = 4; i += 1; }
    r.it.next().copied()
}
"#,
    );
    none_is_proved(
        r#"
pub struct Reader<'a> { it: std::slice::Iter<'a, u8>, n: u32 }

spec! { requires: xs.iter().all(|x| *x == 1), ensures: ret.is_none_or(|x| x == 1) }
pub fn another(xs: &[u8], ys: &[u8], n: usize) -> Option<u8> {
    let mut it = xs.iter();
    let mut i = 0;
    spec! { invariant: true }
    while i < n { it = ys.iter(); i += 1; }
    it.next().copied()
}
spec! { requires: xs.iter().all(|x| *x == 1), ensures: ret.is_none_or(|x| x == 1) }
pub fn swapped(xs: &[u8], ys: &[u8], n: usize) -> Option<u8> {
    let mut it = xs.iter().copied().enumerate();
    let mut other = ys.iter().copied().enumerate();
    let mut i = 0;
    spec! { invariant: true }
    while i < n { std::mem::swap(&mut it, &mut other); i += 1; }
    it.next().map(|x| x.1)
}
spec! { requires: xs.iter().all(|x| *x == 1), ensures: ret.is_none_or(|x| x == 1) }
pub fn in_a_field(xs: &[u8], ys: &[u8], n: usize) -> Option<u8> {
    let mut r = Reader { it: xs.iter(), n: 0 };
    let mut i = 0;
    spec! { invariant: true }
    while i < n { r = Reader { it: ys.iter(), n: 1 }; i += 1; }
    r.it.next().copied()
}
"#,
    );
}

/// Nor is it the same one after a call that only a contract is known of.
#[test]
fn a_callee_can_put_another_iterator_there() {
    none_is_proved(
        r#"
pub trait Source {
    /// ensures: true
    fn refill<'a>(&self, it: &mut std::slice::Iter<'a, u8>, ys: &'a [u8]);
}
/// requires: xs.iter().all(|x| *x == 1)
/// ensures: ret.is_none_or(|x| x == 1)
pub fn another<S: Source>(s: &S, xs: &[u8], ys: &[u8]) -> Option<u8> {
    let mut it = xs.iter();
    s.refill(&mut it, ys);
    it.next().copied()
}
"#,
    );
}

/// An `Option` is an iterator of what is in it.
#[test]
fn what_is_in_an_option_is_an_item() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret == match x { Some(a) => a as u32 + 1, None => 1 } }
pub fn chained(x: Option<u8>) -> u32 { [1u8].into_iter().chain(x).map(|a| a as u32).sum() }

spec! { requires: true, ensures: ret == match x { Some(a) => a as u32 + 1, None => 1 } }
pub fn borrowed(x: Option<u8>) -> u32 { [1u8].iter().chain(x.iter()).map(|a| *a as u32).sum() }

spec! { requires: true, ensures: ret == match x { Some(a) => a as u32 + 1, None => 1 } }
pub fn borrowed_cannot_prove_this(x: Option<u8>) -> u32 { [2u8].iter().chain(&x).map(|a| *a as u32).sum() }

spec! { requires: true, ensures: ret == x.is_some() }
pub fn looped(x: Option<u8>) -> bool { let mut n = false; for _ in x { n = true; } n }

spec! { requires: true, ensures: ret == x.is_ok() as usize }
pub fn of_a_result(x: Result<u8, u8>) -> usize { x.into_iter().count() }

spec! { requires: true, ensures: ret.len() == if x.is_some() { 2 } else { 1 } }
pub fn extended(x: Option<u8>) -> Vec<u8> { let mut v = vec![1]; v.extend(x); v }

spec! { requires: true, ensures: ret.len() == 2 }
pub fn extended_cannot_prove_this(x: Option<u8>) -> Vec<u8> { let mut v = vec![1]; v.extend(x); v }

spec! { requires: true, ensures: ret == Some(x) }
pub fn once(x: u8) -> Option<u8> { std::iter::once(x).next() }

spec! { requires: true, ensures: ret == [1, 5, 5, 2] }
pub fn repeated() -> Vec<u8> {
    std::iter::once(1).chain(std::iter::repeat_n(5, 2)).chain(std::iter::once(2)).collect()
}

spec! { requires: true, ensures: ret == [1, 5, 2] }
pub fn repeated_cannot_prove_this() -> Vec<u8> {
    std::iter::once(1).chain(std::iter::repeat_n(5, 2)).chain(std::iter::once(2)).collect()
}
"#,
    );
}

/// How many items are left is asked of an iterator behind a `&`, and nothing is written there.
#[test]
fn an_iterator_behind_a_reference_says_how_many_are_left() {
    told_apart(
        r#"
pub struct Pieces<'a> { bytes: core::slice::Iter<'a, u8> }
impl<'a> Pieces<'a> {
    /// ensures: ret.0 <= ret.1.unwrap()
    pub fn size(&self) -> (usize, Option<usize>) {
        let n = self.bytes.len();
        (n.div_ceil(3), Some(n))
    }
    /// ensures: ret.0 < ret.1.unwrap()
    pub fn size_cannot_prove_this(&self) -> (usize, Option<usize>) {
        let n = self.bytes.len();
        (n.div_ceil(3), Some(n))
    }
}
"#,
    );
}

/// `cloned` runs the `clone` of its items, and what one of the crate gives back is its own.
#[test]
fn an_item_that_is_cloned_is_the_same_where_nothing_else_is_written() {
    told_apart(
        r#"
#[derive(Clone)]
pub struct Point { pub x: u8, pub at: Option<u16> }
spec! { ensures: ret == v.first().is_some_and(|p| p.x == 1) }
pub fn first(v: &[Point]) -> bool { v.iter().cloned().next().is_some_and(|p| p.x == 1) }
spec! { ensures: ret.len() == v.len() && (0..v.len()).all(|k| ret[k].x == v[k].x) }
pub fn all(v: &[Point]) -> Vec<Point> { v.iter().cloned().collect() }
spec! { ensures: ret.is_some() == (v.len() > 0) }
pub fn of_any_type<T: Clone>(v: &[T]) -> Option<T> { v.iter().cloned().next() }

spec! { ensures: ret }
pub fn first_cannot_prove_this(v: &[Point]) -> bool {
    v.iter().cloned().next().is_some_and(|p| p.x == 1)
}
spec! { ensures: (0..v.len()).all(|k| ret[k].x == 3) }
pub fn all_cannot_prove_this(v: &[Point]) -> Vec<Point> { v.iter().cloned().collect() }
spec! { ensures: ret.is_some() }
pub fn of_any_type_cannot_prove_this<T: Clone>(v: &[T]) -> Option<T> { v.iter().cloned().next() }
"#,
    );
    none_is_proved(
        r#"
pub struct Other { pub x: u8 }
impl Clone for Other { fn clone(&self) -> Self { Other { x: 0 } } }
spec! { ensures: ret == v.first().is_some_and(|p| p.x == 1) }
pub fn first_cannot_prove_this(v: &[Other]) -> bool {
    v.iter().cloned().next().is_some_and(|p| p.x == 1)
}
spec! { ensures: ret == v.first().is_some_and(|p| p.x == 1) }
pub fn kept_cannot_prove_this(v: &[Other]) -> bool {
    let all = v.iter().filter((|_| true) as fn(&&Other) -> bool);
    all.cloned().next().is_some_and(|p| p.x == 1)
}
"#,
    );
}

/// A loop over a type of the crate that is an iterator asks that type, by itself, by `by_ref` and
/// behind a `&mut`, and one over a type that only makes an iterator asks what it made.
#[test]
fn a_type_of_the_crate_can_be_gone_over() {
    let types = r#"
pub struct Down { left: u8 }
impl Iterator for Down {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.left == 0 { return None; }
        self.left -= 1;
        Some(self.left)
    }
    fn size_hint(&self) -> (usize, Option<usize>) { (self.left as usize, None) }
}
pub struct Two;
impl<'a> IntoIterator for &'a mut Two {
    type Item = u8;
    type IntoIter = std::vec::IntoIter<u8>;
    fn into_iter(self) -> Self::IntoIter { vec![1, 2].into_iter() }
}
pub struct Half<I> { of: I }
impl<I: Iterator<Item = u8>> Iterator for Half<I> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { self.of.next().map(|x| x / 2) }
}
"#;
    told_apart(&format!(
        "{types}{}",
        r#"
/// ensures: ret == it.left
pub fn taken(it: Down) -> u8 { let mut n = 0; for _ in it { n += 1; } n }
/// ensures: ret < 3
pub fn taken_cannot_prove_this(it: Down) -> u8 { let mut n = 0; for _ in it { n += 1; } n }
/// ensures: ret == old(it.left) && it.left == 0
pub fn lent(it: &mut Down) -> u8 { let mut n = 0; for _ in it { n += 1; } n }
/// ensures: it.left == old(it.left)
pub fn lent_cannot_prove_this(it: &mut Down) { for _ in it {} }
/// ensures: it.left == 0
pub fn by_ref(it: &mut Down) { for _ in it.by_ref() {} }
/// ensures: it.left == 0
pub fn by_ref_cannot_prove_this(it: &mut Down) { for _ in it.by_ref() { break; } }
/// ensures: ret == it.left as usize
pub fn hint(it: &mut Down) -> usize { let i = it; Iterator::size_hint(&i).0 }
/// ensures: ret == 0
pub fn hint_cannot_prove_this(it: &mut Down) -> usize { let i = it; Iterator::size_hint(&i).0 }
/// ensures: ret == 2
pub fn made(it: &mut Two) -> u8 { let mut n = 0; for _ in it { n += 1; } n }
/// ensures: ret == 0
pub fn made_cannot_prove_this(it: &mut Two) -> u8 { let mut n = 0; for _ in it { n += 1; } n }
/// ensures: old(it.left) > 0 || ret == 0
pub fn around(it: Down) -> u8 { let mut n = 0; for x in (Half { of: it }) { n |= x; } n }
/// ensures: ret == 0
pub fn around_cannot_prove_this(it: Down) -> u8 {
    let mut n = 0;
    for x in (Half { of: it }) { n |= x; }
    n
}
"#
    ));
    // With a trait of the crate that is called like the one of the library, `into_iter` is not
    // the type itself.
    told_apart(
        r#"
pub trait Iterator { type Item; fn next(&mut self) -> Option<Self::Item>; }
pub struct Two;
impl Iterator for Two { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
impl IntoIterator for Two {
    type Item = u8;
    type IntoIter = std::vec::IntoIter<u8>;
    fn into_iter(self) -> Self::IntoIter { vec![1, 2].into_iter() }
}
/// ensures: ret == 2
pub fn made(it: Two) -> u8 { let mut n = 0; for _ in it { n += 1; } n }
/// ensures: ret == 0
pub fn made_cannot_prove_this(it: Two) -> u8 { let mut n = 0; for _ in it { n += 1; } n }
"#,
    );
}

/// `iter::from_fn` calls the function for each item, which goes on where it was.
#[test]
fn a_function_can_give_the_items() {
    told_apart(
        r#"
use std::iter;
/// ensures: ret == 3
pub fn few() -> u8 {
    let mut n = 0u8;
    let mut last = 0;
    let mut it = iter::from_fn(move || { n += 1; if n <= 3 { Some(n) } else { None } });
    while let Some(x) = it.next() { last = x; }
    last
}
/// ensures: ret == k
pub fn many(k: u8) -> u8 {
    let (mut n, mut count) = (0u8, 0);
    for _ in iter::from_fn(move || { if n < k { n += 1; Some(n) } else { None } }) { count += 1; }
    count
}
/// ensures: ret == 4
pub fn many_cannot_prove_this(k: u8) -> u8 {
    let (mut n, mut count) = (0u8, 0);
    for _ in iter::from_fn(move || { if n < k { n += 1; Some(n) } else { None } }) { count += 1; }
    count
}
fn steps(by: u8) -> impl Iterator<Item = u8> {
    let mut n = 0u8;
    iter::from_fn(move || { n = n.checked_add(by)?; Some(n) })
}
/// ensures: ret == Some(200)
pub fn asked() -> Option<u8> { let mut it = steps(100); it.next(); it.next() }
/// ensures: ret.is_none()
pub fn asked_too_often() -> Option<u8> { let mut it = steps(100); it.next(); it.next(); it.next() }
/// ensures: ret == Some(100)
pub fn asked_cannot_prove_this() -> Option<u8> { let mut it = steps(100); it.next(); it.next() }
/// ensures: true
pub fn panics_cannot_prove_this() -> Option<u8> {
    let mut n = 0u8;
    let mut it = iter::from_fn(|| { n += 100; Some(n) });
    it.next(); it.next(); it.next()
}
/// ensures: ret == if a.len() < b.len() { a.len() } else { b.len() }
pub fn both(a: &[u8], b: &[u8]) -> usize { iter::zip(a, b).count() }
/// ensures: ret == a.len()
pub fn both_cannot_prove_this(a: &[u8], b: &[u8]) -> usize { iter::zip(a, b).count() }
/// ensures: ret == 7
pub fn none() -> u16 { let mut s = 7u16; for x in iter::empty::<u8>() { s += x as u16; } s }
/// ensures: ret == 0
pub fn none_cannot_prove_this() -> u16 { let mut s = 7; for x in iter::empty::<u16>() { s = x; } s }
"#,
    );
}
