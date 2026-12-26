//! Loops over the adapters of iterators, with nothing written over them.
//!
//! At the head of such a loop the iterator is the one before the loop after some number of
//! items, and all that is in it went on together. The random ones are in `laps.rs`.

use crate::support::{SPEC, none_is_proved, told_apart};

#[test]
fn both_sides_of_a_zip_go_on_together() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn dot(a: &[u32], b: &[u32]) -> u32 {
    let mut s = 0u32;
    for (x, y) in a.iter().zip(b) { s = s.wrapping_add(x.wrapping_mul(*y)); }
    s
}
spec! { ensures: ret <= a.len() && ret <= b.len() }
pub fn same(a: &[u32], b: &[u32]) -> usize {
    let mut n = 0;
    for (x, y) in a.iter().zip(b) { if x == y { n += 1; } }
    n
}
spec! { ensures: true }
pub fn at_one_place(a: &[u32], b: &[u32]) {
    for ((i, x), y) in a.iter().enumerate().zip(b) { assert!(a[i] == *x && b[i] == *y); }
}
spec! { ensures: true }
pub fn from_both_ends(a: &[u32], b: &[u32]) {
    for (i, (x, y)) in a.iter().zip(b.iter().rev()).enumerate() {
        assert!(a[i] == *x && b[b.len() - 1 - i] == *y);
    }
}
spec! { ensures: true }
pub fn from_behind(a: &[u32], b: &[u32]) {
    for (i, (x, y)) in a.iter().zip(b).rev().enumerate() {
        let n = a.len().min(b.len());
        assert!(a[n - 1 - i] == *x && b[n - 1 - i] == *y);
    }
}

spec! { ensures: ret < a.len() || ret < b.len() || a.is_empty() }
pub fn same_cannot_prove_this(a: &[u32], b: &[u32]) -> usize {
    let mut n = 0;
    for (x, y) in a.iter().zip(b) { if x == y { n += 1; } }
    n
}
spec! { ensures: true }
pub fn at_one_place_cannot_prove_this(a: &[u32], b: &[u32]) {
    for ((i, x), y) in a.iter().enumerate().zip(b.iter().skip(1)) {
        assert!(a[i] == *x && b[i] == *y);
    }
}
spec! { ensures: true }
pub fn from_both_ends_cannot_prove_this(a: &[u32], b: &[u32]) {
    for (i, (_, y)) in a.iter().zip(b.iter().rev()).enumerate() {
        assert!(b[a.len() - 1 - i] == *y);
    }
}
spec! { ensures: true }
pub fn from_behind_cannot_prove_this(a: &[u32], b: &[u32]) {
    for (i, (x, _)) in a.iter().zip(b).rev().enumerate() { assert!(a[a.len() - 1 - i] == *x); }
}
"#,
    );
}

#[test]
fn what_is_skipped_or_taken_is_counted() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn a_part(a: &[u32]) {
    for (i, x) in a.iter().enumerate().skip(2).take(5) {
        assert!(i >= 2 && i < 7 && a[i] == *x);
    }
}
spec! { ensures: true }
pub fn from(a: &[u32], k: usize) {
    for (i, x) in a.iter().enumerate().skip(k) { assert!(i >= k && a[i] == *x); }
}
spec! { ensures: true }
pub fn in_steps(n: usize) {
    for i in (0..n).step_by(4) { assert!(i < n && i % 4 == 0); }
}
spec! { ensures: true }
pub fn one_after_the_other(a: &[u32], b: &[u32]) {
    for (i, x) in a.iter().chain(b).enumerate() {
        if i < a.len() { assert!(a[i] == *x); } else { assert!(b[i - a.len()] == *x); }
    }
}
spec! { ensures: true }
pub fn with_the_last(n: u32) {
    let mut m = 0;
    for i in (0..=n as usize).rev() { assert!(i == n as usize - m); m += 1; }
}

spec! { ensures: true }
pub fn a_part_cannot_prove_this(a: &[u32]) {
    for (i, _) in a.iter().enumerate().skip(2).take(5) { assert!(i < 6); }
}
spec! { ensures: true }
pub fn from_cannot_prove_this(a: &[u32], k: usize) {
    for (i, _) in a.iter().enumerate().skip(k) { assert!(i > k); }
}
spec! { ensures: true }
pub fn in_steps_cannot_prove_this(n: usize) {
    for i in (0..n).step_by(4) { assert!(i + 3 < n); }
}
spec! { ensures: true }
pub fn one_after_the_other_cannot_prove_this(a: &[u32], b: &[u32]) {
    for (i, _) in a.iter().chain(b).enumerate() { assert!(i < a.len()); }
}
spec! { ensures: true }
pub fn with_the_last_cannot_prove_this(n: usize) {
    for i in (0..=n).rev() { assert!(i < n); }
}
"#,
    );
}

#[test]
fn a_filter_gives_what_passes_and_no_more_than_there_was() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn large(a: &[u32]) {
    let mut n = 0;
    for x in a.iter().filter(|x| **x > 3) { assert!(*x > 3); n += 1; }
    assert!(n <= a.len());
}
spec! { ensures: true }
pub fn numbered(a: &[u32]) {
    for (i, x) in a.iter().filter(|x| **x > 3).enumerate() { assert!(i < a.len() && *x != 0); }
}
spec! { ensures: true }
pub fn less_three(a: &[u32]) {
    for x in a.iter().filter_map(|x| x.checked_sub(3)) { assert!(x <= u32::MAX - 3); }
}
spec! { ensures: true }
pub fn before_zero(a: &[u32]) {
    for (i, x) in a.iter().take_while(|x| **x != 0).enumerate() { assert!(a[i] != 0 && *x != 0); }
}
spec! { ensures: true }
pub fn after_zeros(a: &[u32]) {
    let mut n = 0;
    for (i, x) in a.iter().enumerate().skip_while(|x| *x.1 == 0) { assert!(a[i] == *x); n += 1; }
    assert!(n <= a.len());
}
spec! { ensures: true }
pub fn letters(s: &str) {
    for (i, c) in s.chars().enumerate() { assert!(i < s.len() && c <= char::MAX); }
}

spec! { ensures: true }
pub fn large_cannot_prove_this(a: &[u32]) {
    for x in a.iter().filter(|x| **x > 3) { assert!(*x > 4); }
}
spec! { ensures: true }
pub fn numbered_cannot_prove_this(a: &[u32]) {
    for (i, x) in a.iter().filter(|x| **x > 3).enumerate() { assert!(a[i] == *x); }
}
spec! { ensures: true }
pub fn less_three_cannot_prove_this(a: &[u32]) {
    for x in a.iter().filter_map(|x| x.checked_sub(3)) { assert!(x > 0); }
}
spec! { ensures: true }
pub fn before_zero_cannot_prove_this(a: &[u32]) {
    for x in a.iter().take_while(|x| **x != 0) { assert!(*x != 1); }
}
spec! { ensures: true }
pub fn after_zeros_cannot_prove_this(a: &[u32]) {
    for x in a.iter().skip_while(|x| **x == 0) { assert!(*x != 0); }
}
spec! { ensures: true }
pub fn letters_cannot_prove_this(s: &str) {
    for (i, c) in s.chars().enumerate() { assert!(i + c.len_utf8() < s.len()); }
}
"#,
    );
}

/// A loop can take more than one in a round, or some after another loop did.
#[test]
fn a_loop_can_ask_for_more_than_one() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn two(a: &[u32]) {
    let mut it = a.iter().enumerate();
    while let Some((i, x)) = it.next() {
        if *x == 3 { it.next(); }
        assert!(a[i] == *x);
    }
}
spec! { ensures: true }
pub fn the_rest(a: &[u32]) {
    let mut it = a.iter();
    for x in it.by_ref() { if *x == 0 { break; } }
    if it.next().is_some() { assert!(a.len() > 1); }
}
spec! { ensures: true }
pub fn towards_each_other(a: &[u32]) {
    let mut it = a.iter().enumerate();
    while let (Some((i, _)), Some((j, _))) = (it.next(), it.next_back()) { assert!(i < j); }
}

spec! { ensures: true }
pub fn two_cannot_prove_this(a: &[u32]) {
    let (mut it, mut n) = (a.iter().enumerate(), 0);
    while let Some((i, x)) = it.next() {
        if *x == 3 { it.next(); }
        assert!(i == n);
        n += 1;
    }
}
spec! { ensures: true }
pub fn the_rest_cannot_prove_this(a: &[u32]) {
    let mut it = a.iter();
    for x in it.by_ref() { if *x == 0 { break; } }
    if it.next().is_some() { assert!(a.len() > 2); }
}
spec! { ensures: true }
pub fn towards_each_other_cannot_prove_this(a: &[u32]) {
    let mut it = a.iter().enumerate();
    while let (Some((i, _)), Some((j, _))) = (it.next(), it.next_back()) { assert!(i + 1 < j); }
}
"#,
    );
}

/// An iterator that the loop puts there is not the one before it after some items.
#[test]
fn another_iterator_is_not_a_later_one() {
    none_is_proved(&format!(
        "{SPEC}{}",
        r#"
spec! { ensures: true }
pub fn begun_again_cannot_prove_this(a: &[u32]) {
    let (mut it, mut n) = (a.iter().zip(a), 0u32);
    while let Some((x, _)) = it.next() {
        if *x == 3 && n < 5 { it = a.iter().zip(a); n += 1; }
        assert!(n < 5);
    }
}
spec! { ensures: true }
pub fn of_another_cannot_prove_this(a: &[u32], b: &[u32]) {
    let mut it = a.iter().enumerate().skip(1);
    let mut k = 0;
    while let Some((i, x)) = it.next() {
        assert!(a[i] == *x);
        k += 1;
        if k == 12 { it = b.iter().enumerate().skip(1); }
    }
}
spec! { ensures: true }
pub fn one_side_only_cannot_prove_this(a: &[u32], b: &[u32]) {
    let (mut x, mut y) = (a.iter().enumerate(), b.iter().enumerate());
    while let (Some((i, _)), Some((j, w))) = (x.next(), y.next()) {
        assert!(i == j);
        if *w == 7 { y.next(); }
    }
}
"#
    ));
}
