//! Iterators over any number of items.
//!
//! Nothing here says how long a slice is, so no consumer can be followed item by item: `any`
//! and `find` are answered with quantifiers, and `count` and `sum` with what is known of
//! sums (`src/mir/exec/models/open.rs`, `src/mir/exec/sums.rs`).

use crate::support::{none_is_proved, told_apart};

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
