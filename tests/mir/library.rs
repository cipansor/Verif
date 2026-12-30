//! Functions of the standard library, each with a contract that says what it does and with
//! one that it does not keep.

use crate::support::{none_is_proved, sorted, told_apart, verify_all_src};
use verif::mir::verify::FnOutcome;

/// `Vec` operations that move elements: each says where every element went.
#[test]
fn a_vec_can_be_built_and_changed_in_the_middle() {
    told_apart(
        r#"
spec! {
    requires: a.len() <= 1000 && b.len() <= 1000,
    ensures: ret.len() == a.len() + b.len(),
    ensures: (0..a.len()).all(|k| ret[k] == a[k]),
    ensures: (0..b.len()).all(|k| ret[a.len() + k] == b[k]),
}
pub fn concat(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut v = a.to_vec();
    v.extend_from_slice(b);
    v
}
spec! {
    requires: a.len() <= 1000 && b.len() <= 1000 && a.len() > 0 && b.len() > 0,
    ensures: ret[0] == b[0],
}
pub fn concat_cannot_prove_this(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut v = a.to_vec();
    v.extend_from_slice(b);
    v
}
spec! {
    requires: i <= v.len() && v.len() < 1000,
    ensures: ret.len() == v.len() + 1 && ret[i] == x,
    ensures: (0..i).all(|k| ret[k] == v[k]),
    ensures: (i..v.len()).all(|k| ret[k + 1] == v[k]),
}
pub fn insert(v: &Vec<u8>, i: usize, x: u8) -> Vec<u8> {
    let mut w = v.clone();
    w.insert(i, x);
    w
}
spec! { requires: v.len() < 1000, ensures: true }
pub fn insert_cannot_prove_this(v: &Vec<u8>, i: usize, x: u8) -> Vec<u8> {
    let mut w = v.clone();
    w.insert(i, x);
    w
}
spec! {
    requires: i < v.len(),
    ensures: ret.1 == v[i] && ret.0.len() == v.len() - 1,
    ensures: (0..i).all(|k| ret.0[k] == v[k]),
    ensures: (i..v.len() - 1).all(|k| ret.0[k] == v[k + 1]),
}
pub fn remove(v: Vec<u8>, i: usize) -> (Vec<u8>, u8) {
    let mut w = v;
    let x = w.remove(i);
    (w, x)
}
spec! {
    requires: i < v.len(),
    ensures: i + 1 == v.len() || ret.0[i] == v[v.len() - 1],
    ensures: ret.1 == v[i],
}
pub fn swap_remove(v: Vec<u8>, i: usize) -> (Vec<u8>, u8) {
    let mut w = v;
    let x = w.swap_remove(i);
    (w, x)
}
spec! { requires: i < v.len(), ensures: i + 1 == v.len() || ret.0[i] == v[i] }
pub fn swap_remove_cannot_prove_this(v: Vec<u8>, i: usize) -> (Vec<u8>, u8) {
    let mut w = v;
    let x = w.swap_remove(i);
    (w, x)
}
spec! { requires: n <= v.len(), ensures: ret.len() == n }
pub fn truncate(v: Vec<u8>, n: usize) -> Vec<u8> { let mut v = v; v.truncate(n); v }
spec! { ensures: ret.len() == old(a.len()) && a.len() == 0 }
pub fn take_vec(a: &mut Vec<u8>) -> Vec<u8> { std::mem::take(a) }
spec! { requires: n < 100, ensures: ret.len() == n && (0..n).all(|k| ret[k] == x) }
pub fn vec_fill(x: u8, n: usize) -> Vec<u8> { vec![x; n] }
"#,
    );
}

/// `vec![..]` goes through functions that are hidden and that differ between compilers.
#[test]
fn vec_is_what_was_written_in_it() {
    told_apart(
        r#"
spec! { ensures: ret[2] == (x, true) && ret.len() == 3 }
pub fn vec_macro(x: u8) -> Vec<(u8, bool)> { vec![(1, false), (2, false), (x, true)] }
spec! { ensures: ret.len() == 0 }
pub fn vec_macro_cannot_prove_this(x: u8) -> Vec<u8> { vec![1, x] }
spec! { ensures: ret == v.len() }
pub fn vec_of_vec(v: &[u8]) -> usize { let w = vec![0u8; v.len()]; w.len() }
"#,
    );
}

#[test]
fn a_slice_can_be_cut_copied_and_compared() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn split_cannot_prove_this(xs: &[u8], n: usize) -> usize {
    let (a, _) = xs.split_at(n);
    a.len()
}
spec! { ensures: ret == (xs.len() > 0 && xs[0] == 1) }
pub fn first(xs: &[u8]) -> bool {
    match xs.split_first() { Some((1, rest)) => rest.len() + 1 == xs.len(), _ => false }
}
spec! {
    requires: xs.len() >= 4,
    ensures: xs[1] == a && xs[2] == b && xs[0] == old(xs[0]) && xs[3] == old(xs[3]),
}
pub fn copy(xs: &mut [u8], a: u8, b: u8) { xs[1..3].copy_from_slice(&[a, b]); }
spec! { ensures: true }
pub fn copy_cannot_prove_this(xs: &mut [u8], ys: &[u8]) { xs.copy_from_slice(ys); }
spec! { ensures: (0..xs.len()).all(|k| xs[k] == v) }
pub fn fill(xs: &mut [u8], v: u8) { xs.fill(v) }
spec! { ensures: ret == (xs.len() >= 2 && xs[0] == 1 && xs[1] == 2) }
pub fn starts(xs: &[u8]) -> bool { xs.starts_with(&[1, 2]) }
spec! {
    ensures: ret == (xs.len() >= 2 && xs[xs.len() - 2] == 1 && xs[xs.len() - 1] == 2),
}
pub fn ends(xs: &[u8]) -> bool { xs.ends_with(&[1, 2]) }
spec! { ensures: ret == (xs.len() == 2 && xs[0] == 1 && xs[1] == 2) }
pub fn equal(xs: &[u8]) -> bool { xs == [1, 2] }
spec! { ensures: ret == if a <= b && b <= xs.len() { b - a } else { 99 } }
pub fn get_range(xs: &[u8], a: usize, b: usize) -> usize {
    match xs.get(a..b) { Some(r) => r.len(), None => 99 }
}
spec! { ensures: ret == if b < xs.len() { b + 1 } else { 0 } }
pub fn get_incl(xs: &[u8], b: usize) -> usize {
    match xs.get(..=b) { Some(r) => r.len(), None => 0 }
}
"#,
    );
}

#[test]
fn a_slice_has_chunks_and_windows() {
    told_apart(
        r#"
spec! { ensures: ret == xs.len() / 2 }
pub fn exact(xs: &[u8]) -> usize { xs.chunks_exact(2).count() }
spec! { ensures: ret == xs.len() / 3 + (if xs.len() % 3 == 0 { 0 } else { 1 }) }
pub fn chunks(xs: &[u8]) -> usize { xs.chunks(3).len() }
spec! { ensures: ret == (if xs.len() < 2 { 0 } else { xs.len() - 1 }) }
pub fn windows(xs: &[u8]) -> usize { xs.windows(2).count() }
spec! { requires: xs.len() == 5, ensures: ret == xs[4] }
pub fn last_chunk(xs: &[u8]) -> u8 {
    let c = xs.chunks(2).last().unwrap();
    if c.len() == 1 { c[0] } else { 0 }
}
spec! {
    requires: xs.len() <= 4,
    ensures: ret == ((1..xs.len()).all(|i| xs[i - 1] <= xs[i])),
}
pub fn sorted(xs: &[u8]) -> bool { xs.windows(2).all(|w| w[0] <= w[1]) }
spec! {
    requires: xs.len() <= 4,
    ensures: ret == ((1..xs.len()).all(|i| xs[i - 1] < xs[i])),
}
pub fn sorted_cannot_prove_this(xs: &[u8]) -> bool { xs.windows(2).all(|w| w[0] <= w[1]) }
spec! {
    requires: xs.len() == 4,
    ensures: xs[0] == old(xs[1]) && xs[1] == old(xs[0]) && xs[2] == old(xs[3]),
}
pub fn swap_pairs(xs: &mut [u8]) { for c in xs.chunks_exact_mut(2) { c.swap(0, 1); } }
"#,
    );
}

#[test]
fn iterators_are_paired_and_joined() {
    told_apart(
        r#"
spec! {
    requires: a.len() <= 3 && b.len() <= 3,
    ensures: ret == (a.len() == b.len() && (0..a.len()).all(|i| a[i] == b[i])),
}
pub fn eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
}
spec! { ensures: ret == a.len().min(b.len()) }
pub fn zip_len(a: &[u8], b: &[u8]) -> usize { a.iter().zip(b).count() }
spec! { ensures: ret == a.len().min(b.len()), requires: a.len() <= 3 && b.len() <= 3 }
pub fn zip_len_loop(a: &[u8], b: &[u8]) -> usize {
    let mut n = 0;
    for _ in a.iter().zip(b) { n += 1; } n
}
spec! { requires: a.len() <= 3 && b.len() <= 3, ensures: ret == a.len() + b.len() }
pub fn chain_len(a: &[u8], b: &[u8]) -> usize {
    let mut n = 0;
    for _ in a.iter().chain(b) { n += 1; } n
}
spec! { requires: a.len() == 2, ensures: ret == a[1] }
pub fn chain_last(a: &[u8; 2]) -> u8 {
    let mut l = 0;
    for x in [7].iter().chain(a) { l = *x; } l
}
spec! { requires: a.len() == 2, ensures: ret == a[0] }
pub fn chain_last_cannot_prove_this(a: &[u8; 2]) -> u8 {
    let mut l = 0;
    for x in [7].iter().chain(a) { l = *x; } l
}
"#,
    );
}

/// Going over a slice twice reads each of its elements twice, each time at another index.
/// That these are equal is not said for all of the many pairs at once, but for those that an input
/// has wrong, and an input that was found before is one of these too.
#[test]
fn an_element_that_is_read_twice_is_the_same_one() {
    told_apart(
        r#"
/// requires: ys.len() < 7
/// unwind: 40
pub fn over_it_and_again(ys: &[u8]) {
    let mut it = ys.iter().enumerate().chain(ys.iter().enumerate());
    while let Some((i, x)) = it.next_back() {
        assert!(ys[i] == *x);
    }
}
/// requires: ys.len() < 7
/// unwind: 40
pub fn over_it_and_again_cannot_prove_this(ys: &[u8]) {
    let mut it = ys.iter().enumerate().chain(ys.iter().enumerate());
    while let Some((i, x)) = it.next_back() {
        assert!(ys[i] == *x && (i < 5 || *x < 200));
    }
}
"#,
    );
}

/// `chain` does not ask its first part again after that gave nothing, so what `take_while` runs for
/// the item that it ends at is run once.
#[test]
fn what_is_run_for_the_end_of_a_part_is_run_once() {
    told_apart(
        r#"
/// requires: xs.len() == 4 && xs[0] == 7 && xs[1] == 7 && xs[2] == 5 && ys.len() == 2
/// ensures: ret == 3
pub fn asked(xs: &[u8], ys: &[u8]) -> u32 {
    let mut n = 0;
    for _ in xs.iter().take_while(|x| { n += 1; **x != 5 }).chain(ys) {}
    n
}
/// requires: xs.len() == 4 && xs[0] == 7 && xs[1] == 7 && xs[2] == 5 && ys.len() == 1
/// ensures: ret == 4
pub fn asked_cannot_prove_this(xs: &[u8], ys: &[u8]) -> u32 {
    let mut n = 0;
    xs.iter().take_while(|x| { n += 1; **x != 5 }).chain(ys).count();
    n
}
/// requires: xs.len() < 4 && ys.len() < 4
/// ensures: ret <= xs.len()
pub fn no_more_than_there_are(xs: &[u8], ys: &[u8]) -> usize {
    let mut n = 0;
    for _ in xs.iter().take_while(|x| { n += 1; **x != 5 }).chain(ys) {}
    n
}
/// requires: xs.len() < 4 && ys.len() < 4
/// ensures: ret == xs.len() + ys.len()
pub fn from_behind(xs: &[u8], ys: &[u8]) -> usize {
    let (mut n, mut m) = (0, 0);
    let mut it = xs.iter().map(|x| { n += 1; *x }).chain(ys.iter().map(|y| { m += 1; *y }));
    while let Some(_) = it.next_back() {}
    drop(it);
    n + m
}
"#,
    );
}

/// What is left of an iterator that a function is given is any slice.
#[test]
fn an_iterator_can_be_an_input() {
    told_apart(
        r#"
pub struct It<'a> { pub inner: std::slice::Iter<'a, u8> }
spec! { ensures: ret.is_none() || ret.Some <= 255 }
pub fn step(it: &mut It) -> Option<u8> { it.inner.next().copied() }
spec! { ensures: true }
pub fn step_cannot_prove_this(it: &mut It) -> u8 { *it.inner.next().unwrap() }
spec! { requires: n < 1000 }
pub fn both_ends(it: std::slice::Iter<'_, u8>, n: usize) -> usize {
    let mut it = it;
    let before = it.len();
    let took = it.next().is_some() as usize + it.next_back().is_some() as usize;
    assert!(it.len() + took == before);
    took + n
}
"#,
    );
}

/// Tuples and options by their parts, and a type of the crate by the one method that it has to write.
#[test]
fn values_are_ordered_as_rust_orders_them() {
    told_apart(
        r#"
spec! { ensures: ret == (a.0 < b.0 || a.0 == b.0 && a.1 < b.1) }
pub fn tuple_less(a: (u8, u8), b: (u8, u8)) -> bool { a < b }
spec! { ensures: ret.0 == a.0.max(b.0) }
pub fn tuple_max(a: (u8, u8), b: (u8, u8)) -> (u8, u8) { a.max(b) }
spec! {
    ensures: ret == (a.is_none() && b.is_some() || a.is_some() && b.is_some() && a.Some < b.Some),
}
pub fn option_less(a: Option<u8>, b: Option<u8>) -> bool { a < b }
spec! { ensures: ret == (a.is_none() || a.Some != 3) }
pub fn option_ref(a: Option<&u8>) -> bool { a != Some(&3) }
spec! {
    ensures: ret[0] <= ret[1] && ret[1] <= ret[2],
    ensures: ret[0] == a.min(b).min(c) && ret[2] == a.max(b).max(c),
}
pub fn sort3(a: i8, b: i8, c: i8) -> [i8; 3] { let mut v = [a, b, c]; v.sort(); v }
spec! { ensures: ret[0] == a }
pub fn sort_cannot_prove_this(a: i8, b: i8, c: i8) -> [i8; 3] {
    let mut v = [a, b, c];
    v.sort();
    v
}
#[derive(PartialEq, Eq, Clone, Copy)] pub struct V(pub u8);
impl PartialOrd for V { fn partial_cmp(&self, o: &V) -> Option<std::cmp::Ordering> { o.0.partial_cmp(&self.0) } }
spec! { ensures: ret == (a.0 > b.0) }
pub fn lt(a: V, b: V) -> bool { a < b }
spec! { ensures: ret == (a.0 >= b.0) }
pub fn lt_cannot_prove_this(a: V, b: V) -> bool { a < b }
spec! { ensures: ret == (a.0 <= b.0) }
pub fn ge(a: V, b: V) -> bool { a >= b }
pub struct W(pub u8);
impl PartialEq for W { fn eq(&self, o: &W) -> bool { self.0 / 2 == o.0 / 2 } }
spec! { ensures: ret == (a.0 / 2 != b.0 / 2) }
pub fn ne(a: &W, b: &W) -> bool { a != b }
"#,
    );
}

#[test]
fn numbers_and_flags_have_their_other_methods() {
    told_apart(
        r#"
spec! { requires: xs.len() == 8, ensures: ret == xs[0] as u16 + 256 * xs[1] as u16 }
pub fn words(xs: &[u8]) -> u16 {
    let mut r = 0;
    for (i, c) in xs.chunks_exact(2).enumerate() { if i == 0 { r = u16::from_le_bytes([c[0], c[1]]); } } r
}
spec! { ensures: ret == x }
pub fn round(x: u32) -> u32 { u32::from_be_bytes(x.to_be_bytes()) }
spec! { ensures: ret == x.swap_bytes() }
pub fn crossed(x: u32) -> u32 { u32::from_be_bytes(x.to_le_bytes()) }
spec! { ensures: ret == x }
pub fn crossed_cannot_prove_this(x: u32) -> u32 { u32::from_be_bytes(x.to_le_bytes()) }
spec! { ensures: ret == b[0] as i16 * 256 + b[1] as i16 || b[0] > 127 }
pub fn be(b: [u8; 2]) -> i16 { i16::from_be_bytes(b) }
spec! {
    ensures: ret.is_some() == (x < 100),
    ensures: ret.is_none() || ret.Some == x + 1,
}
pub fn then(x: u8) -> Option<u8> { (x < 100).then(|| x + 1) }
spec! { ensures: ret.is_some() }
pub fn then_cannot_prove_this(x: u8) -> Option<u8> { (x < 100).then_some(x) }
spec! { ensures: true }
pub fn then_adds_cannot_prove_this(x: u8) -> Option<u8> { (x > 100).then(|| x + 1) }
spec! { ensures: true }
pub fn misaligned_cannot_prove_this(b: &[u8; 8]) -> u32 {
    let p = &b[1] as *const u8 as *const u32;
    unsafe { *p }
}
"#,
    );
}

#[test]
fn a_type_has_the_size_that_rust_fixes() {
    told_apart(
        r#"
spec! { ensures: ret == 31 }
pub fn size() -> usize {
    std::mem::size_of::<u64>() + std::mem::size_of::<[u16; 3]>() + std::mem::size_of::<bool>() + std::mem::size_of::<&[u8]>()
}
spec! { ensures: ret == 8 }
pub fn align() -> usize { std::mem::align_of::<u64>() }
spec! { ensures: *a == 0 && ret == old(*a) }
pub fn take(a: &mut u32) -> u32 { std::mem::take(a) }
"#,
    );
}

/// Text that is written runs the `fmt` of what is in it, so only the library's own is allowed.
#[test]
fn formatting_changes_nothing_a_contract_can_see() {
    told_apart(
        r#"
use std::fmt;
pub struct Few(pub u8);
impl fmt::Display for Few {
    spec! { ensures: true }
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 > 3 {
            return f.write_str("many");
        }
        write!(f, "{}", self.0)
    }
}
pub struct Part(pub u8);
impl Part {
    spec! { ensures: true }
    pub fn show_cannot_prove_this(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("x")?;
        write!(f, "{:?}", 1 / self.0)
    }
}
"#,
    );
}

/// `vec![..]` of anything: rustc writes the elements to a box by a pointer whose alignment
/// it checks, and a wide element is as aligned there as a byte.
#[test]
fn a_vec_is_made_of_elements_of_any_type() {
    told_apart(
        r#"
spec! { ensures: ret == 2 }
pub fn wide(x: u32) -> u32 { let v = vec![x, 2]; v[1] }
spec! { ensures: ret == 2 }
pub fn wide_cannot_prove_this(x: u32) -> u32 { let v = vec![x, 2]; v[0] }
spec! { ensures: ret == x }
pub fn boxes(x: u8) -> u8 { let v = vec![Box::new(x), Box::new(1)]; *v[0] }
spec! { ensures: ret == x }
pub fn boxes_cannot_prove_this(x: u8) -> u8 { let v = vec![Box::new(x), Box::new(1)]; *v[1] }
spec! { ensures: ret == x }
pub fn shared(x: u8) -> u8 { let v = vec![&x]; *v[0] }
spec! { ensures: ret == 4 && x[0] == old(x[0]) ^ 1 }
pub fn exclusive(x: &mut [u8; 3], mut y: u8) -> u8 {
    let mut v = vec![&mut x[0], &mut y];
    let q = v.pop().unwrap();
    *q = 4;
    *v[0] ^= 1;
    y
}
spec! { ensures: ret == y }
pub fn exclusive_cannot_prove_this(x: &mut [u8; 3], mut y: u8) -> u8 {
    let mut v = vec![&mut x[0], &mut y];
    let q = v.pop().unwrap();
    *q = 4;
    *v[0] ^= 1;
    y
}
spec! { ensures: ret == s.len() }
pub fn texts(s: &str) -> usize { let v = vec![s, "ab"]; v[0].len() }
"#,
    );
}

/// `Vec::with_capacity(n)` and what else makes a buffer for a number of elements panics where no
/// buffer can be that large, which has nothing to do with how much memory there is.
/// A loop is run nine times, or as often as there are items where these are few.
#[test]
fn a_loop_over_few_items_is_run_to_its_end() {
    sorted(
        r#"
/// requires: (xs.len() == 20 && xs.iter().all(|x| *x == 1)) || (xs.len() == 2 && xs[0] == 3 && xs[1] == 5)
/// ensures: ret == xs.len() as u8
pub fn each(xs: &[u8]) -> u8 { let mut n = 0; for x in xs { if x % 2 == 1 { n += 1; } } n }
/// requires: (xs.len() == 20 && xs.iter().all(|x| *x == 1)) || (xs.len() == 2 && xs[0] == 3 && xs[1] == 5)
/// ensures: ret == 20
pub fn each_cannot_prove_this(xs: &[u8]) -> u8 { let mut n = 0; for x in xs { if x % 2 == 1 { n += 1; } } n }

/// requires: (xs.len() == 20 && xs.iter().all(|x| *x == 1)) || (xs.len() == 2 && xs[0] == 3 && xs[1] == 5)
/// ensures: ret
pub fn is_in_order(xs: &[u8]) -> bool { xs.iter().map(|x| x ^ 1).is_sorted() }
/// requires: (xs.len() == 20 && xs.iter().all(|x| *x == 1)) || (xs.len() == 2 && xs[0] == 3 && xs[1] == 5)
/// ensures: ret
pub fn is_in_order_cannot_prove_this(xs: &[u8]) -> bool { xs.iter().map(|x| x ^ 7).is_sorted() }

/// requires: xs.len() == 30 && xs.iter().all(|x| *x > 0)
/// ensures: ret.len() == 30
pub fn collected(xs: &[u8]) -> Vec<u8> {
    xs.iter().map(|x| x.checked_sub(1)).collect::<Option<Vec<u8>>>().unwrap_or_default()
}
/// requires: xs.len() == 30 && xs[1..].iter().all(|x| *x > 0)
/// ensures: ret.len() == 30
pub fn collected_cannot_prove_this(xs: &[u8]) -> Vec<u8> {
    xs.iter().map(|x| x.checked_sub(1)).collect::<Option<Vec<u8>>>().unwrap_or_default()
}
"#,
    );
}

#[test]
fn a_buffer_can_be_too_large_for_any_memory() {
    none_is_proved(
        r#"
spec! { ensures: ret.len() == 0 }
pub fn with_capacity(n: usize) -> Vec<u8> { Vec::with_capacity(n) }
spec! { ensures: ret.len() == 0 }
pub fn a_string(n: usize) -> String { String::with_capacity(n) }
spec! { ensures: ret.len() == xs.len() }
pub fn reserve(xs: Vec<u8>, n: usize) -> Vec<u8> { let mut v = xs; v.reserve(n); v }
spec! { ensures: ret.len() == n }
pub fn of_one(n: usize) -> Vec<u32> { vec![0; n] }
spec! { requires: n <= 1 << 61, ensures: ret.len() == n }
pub fn of_large_ones(n: usize) -> Vec<u32> { vec![0; n] }
spec! { ensures: ret.len() == n }
pub fn collected(n: usize) -> Vec<u8> { (0..n).map(|_| 0).collect() }
spec! { ensures: ret.len() > 0 }
pub fn one_more(n: u64) -> Vec<u8> { (0..=n).map(|_| 0).collect() }
spec! { ensures: ret.len() >= n }
pub fn chained(xs: &[u8], n: usize) -> Vec<u8> { xs.iter().copied().chain((0..n).map(|_| 0)).collect() }
spec! { ensures: ret.len() == 0 }
pub fn of_any_type<T>(n: usize) -> Vec<T> { Vec::with_capacity(n) }
"#,
    );
    // There is room for as many as there are already, and for few of any type.
    told_apart(
        r#"
spec! { requires: n < 1 << 61, ensures: ret.len() == n }
pub fn of_one(n: usize) -> Vec<u32> { vec![0; n] }
spec! { requires: n < 1 << 61, ensures: ret.len() == n + 1 }
pub fn of_one_cannot_prove_this(n: usize) -> Vec<u32> { vec![0; n] }
spec! { ensures: ret.len() == 0 }
pub fn as_many<T>(xs: &[T]) -> Vec<T> { Vec::with_capacity(xs.len()) }
spec! { ensures: ret.len() == xs.len() }
pub fn wider(xs: &[u8]) -> Vec<u64> { xs.iter().map(|x| *x as u64).collect() }
spec! { ensures: ret.len() == 0 }
pub fn few_of_any_type<T>() -> Vec<T> { Vec::with_capacity(16) }
spec! { ensures: ret.len() <= n }
pub fn not_all_are_kept(n: usize) -> Vec<usize> { (0..n).filter(|x| *x < 3).collect() }
spec! { ensures: ret.len() == n }
pub fn of_what_takes_no_space(n: usize) -> Vec<()> { vec![(); n] }
spec! { ensures: ret.len() == n as usize }
pub fn a_small_number(n: u16) -> Vec<u64> { (0..n).map(|x| x as u64).collect() }
"#,
    );
}

#[test]
fn a_char_is_a_digit_in_a_radix() {
    told_apart(
        r#"
/// requires: c >= '0' && c <= '9'
/// ensures: ret == c as u32 - 48
pub fn decimal(c: char) -> u32 { c.to_digit(10).unwrap() }
/// ensures: ret.is_none() || ret.unwrap() < 16
/// ensures: ret.is_some() == ((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'))
pub fn hex(c: char) -> Option<u32> { c.to_digit(16) }
/// ensures: ret == 11
pub fn small() -> u32 { 'b'.to_digit(16).unwrap() }
/// ensures: ret == 11
pub fn large() -> u32 { 'B'.to_digit(36).unwrap() }
/// ensures: ret < 16
pub fn hex_cannot_prove_this(c: char) -> u32 { c.to_digit(16).unwrap() }
/// ensures: ret == (c >= '0' && c <= '7')
pub fn octal(c: char) -> bool { c.is_digit(8) }
/// ensures: ret == (c >= '0' && c <= '8')
pub fn octal_cannot_prove_this(c: char) -> bool { c.is_digit(8) }
/// requires: n < 36
/// ensures: ret.is_ascii_digit() || ret.is_ascii_lowercase()
/// ensures: n != 10 || ret == 'a'
pub fn letter(n: u32) -> char { char::from_digit(n, 36).unwrap() }
/// requires: n <= 36
/// ensures: ret == ret
pub fn letter_cannot_prove_this(n: u32) -> char { std::char::from_digit(n, 36).unwrap() }
/// requires: n < 36
/// ensures: ret == Some(n)
pub fn back(n: u32) -> Option<u32> { char::from_digit(n, 36)?.to_digit(36) }
/// requires: n < 36
/// ensures: ret == Some(n)
pub fn back_cannot_prove_this(n: u32) -> Option<u32> { char::from_digit(n, 36)?.to_digit(16) }
"#,
    );
    // Each of these panics for a radix that is too large.
    none_is_proved(
        r#"
/// ensures: true
pub fn radix(c: char, r: u32) -> bool { c.is_digit(r) }
/// ensures: true
pub fn too_many(c: char) -> bool { c.to_digit(37).is_some() }
"#,
    );
}

/// `is_x86_feature_detected!` says the same each time, and nobody knows what.
#[test]
#[cfg(target_arch = "x86_64")]
fn what_the_machine_has_can_be_either() {
    told_apart(
        r#"
/// ensures: ret == 1 || ret == 2
pub fn either() -> u8 { if std::is_x86_feature_detected!("avx2") { 2 } else { 1 } }
/// ensures: ret == 1
pub fn either_cannot_prove_this() -> u8 { if std::is_x86_feature_detected!("avx2") { 2 } else { 1 } }
/// ensures: ret == 2
pub fn either_way_cannot_prove_this() -> u8 { if std::is_x86_feature_detected!("avx2") { 2 } else { 1 } }
/// ensures: ret
pub fn both() -> bool {
    std::is_x86_feature_detected!("avx2") == std::is_x86_feature_detected!("avx2")
}
"#,
    );
}

/// What an iterator has left, asked of itself.
#[test]
fn an_iterator_shows_what_is_left() {
    told_apart(
        r#"
spec! { ensures: ret.len() < 4 && ret.len() == s.len() % 4 }
pub fn rest(s: &[u8]) -> &[u8] {
    let mut c = s.chunks_exact(4);
    while let Some(x) = c.next() { assert!(x.len() == 4); }
    c.remainder()
}
// It is known before the first one is taken.
spec! { requires: s.len() == 6, ensures: ret == s[4] }
pub fn rest_at_once(s: &[u8]) -> u8 { s.chunks_exact(4).remainder()[0] }
spec! { ensures: ret.len() < 3 }
pub fn rest_cannot_prove_this(s: &[u8]) -> &[u8] { s.chunks_exact(4).remainder() }

spec! { requires: s.len() > 2, ensures: ret.len() == s.len() - 2 && ret[0] == s[1] }
pub fn between(s: &[u8]) -> &[u8] {
    let mut i = s.iter();
    i.next();
    i.next_back();
    i.as_slice()
}
spec! { requires: s.len() > 2, ensures: ret[0] == s[2] }
pub fn between_cannot_prove_this(s: &[u8]) -> &[u8] {
    let mut i = s.iter();
    i.next();
    i.next_back();
    i.as_slice()
}

spec! { ensures: ret.len() <= s.len() && (s.is_empty() || ret.len() < s.len()) }
pub fn behind_the_first(s: &str) -> &str {
    let mut c = s.chars();
    c.next();
    c.as_str()
}
spec! { ensures: ret.len() + 1 == s.len() || s.is_empty() }
pub fn behind_the_first_cannot_prove_this(s: &str) -> &str {
    let mut c = s.chars();
    c.next();
    c.as_str()
}

spec! { ensures: ret == (s.len(), Some(s.len())) }
pub fn hint(s: &[u8]) -> (usize, Option<usize>) { s.iter().map(|x| x ^ 1).size_hint() }
spec! { ensures: ret.1.is_some() }
pub fn hint_cannot_prove_this(r: std::ops::RangeInclusive<usize>) -> (usize, Option<usize>) {
    r.size_hint()
}
spec! { ensures: ret.1.is_some() || ret.0 == usize::MAX }
pub fn hint_of_all(r: std::ops::RangeInclusive<usize>) -> (usize, Option<usize>) { r.size_hint() }
"#,
    );
}

/// `str::Chars` in a struct is where it stands in a text.
#[test]
fn characters_can_be_an_input() {
    told_apart(
        r#"
pub struct Reader<'a> { pub left: std::str::Chars<'a>, pub read: u32 }
spec! { ensures: r.left.as_str().len() <= old(r.left.as_str().len()) }
pub fn one(r: &mut Reader) -> Option<char> { r.left.next() }
spec! { ensures: ret != Some('x') }
pub fn one_cannot_prove_this(r: &mut Reader) -> Option<char> { r.left.next() }

spec! { ensures: true }
pub fn all(r: &mut Reader) -> usize {
    let mut n = 0;
    while let Some(c) = r.left.next() {
        if c == 'a' { n += 1; }
    }
    n
}
spec! { ensures: ret < 9 }
pub fn all_cannot_prove_this(r: &mut Reader) -> usize { r.left.by_ref().count() }
"#,
    );
}

/// What `mem::take` leaves is what the `Default` of the crate makes, and that can panic.
#[test]
fn what_is_taken_leaves_the_default() {
    told_apart(
        r#"
#[derive(Default)]
pub struct Made { pub a: u8, pub b: Vec<u8> }
spec! { ensures: m.a == 0 && m.b.is_empty() && ret.a == old(m.a) }
pub fn derived(m: &mut Made) -> Made { std::mem::take(m) }
spec! { ensures: m.a == old(m.a) }
pub fn derived_cannot_prove_this(m: &mut Made) -> Made { std::mem::take(m) }

pub struct Seven(pub u8);
impl Default for Seven { fn default() -> Self { Seven(7) } }
spec! { ensures: m.0 == 7 }
pub fn own(m: &mut Seven) -> Seven { std::mem::take(m) }
spec! { ensures: m.0 == 0 }
pub fn own_cannot_prove_this(m: &mut Seven) -> Seven { std::mem::take(m) }

pub struct None_(pub u8);
impl Default for None_ { fn default() -> Self { panic!() } }
spec! { ensures: true }
pub fn panics_cannot_prove_this(m: &mut None_) -> None_ { std::mem::take(m) }

spec! { ensures: ret[1] == n[1] }
pub fn boxed(n: [u16; 4]) -> Box<[u16; 4]> { Box::from(n) }
spec! { ensures: ret[1] == n[0] }
pub fn boxed_cannot_prove_this(n: [u16; 4]) -> Box<[u16; 4]> { Box::from(n) }
"#,
    );
}

/// The types of the library that nothing else is known of still print themselves.
#[test]
fn a_type_of_the_library_prints_itself() {
    told_apart(
        r#"
use std::{fmt, num::ParseIntError, time::SystemTime};
spec! { ensures: true }
pub fn alone(t: &SystemTime, f: &mut fmt::Formatter) -> fmt::Result { fmt::Debug::fmt(t, f) }
#[derive(Debug)]
pub struct Entry { pub at: SystemTime, pub why: Option<ParseIntError> }
spec! { ensures: true }
pub fn within(e: &Entry) -> String { format!("{e:?}") }

pub struct Instant(u8);
impl fmt::Debug for Instant {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { f.write_str(["a", "b"][self.0 as usize]) }
}
spec! { ensures: true }
pub fn own_cannot_prove_this(t: &Instant, f: &mut fmt::Formatter) -> fmt::Result {
    fmt::Debug::fmt(t, f)
}
"#,
    );
}

/// The bounds of a range, by which the methods of the library that take one go: `a..=b` that was
/// gone through is without its end.
#[test]
fn a_range_says_where_it_begins_and_ends() {
    told_apart(
        r#"
use std::ops::{
    Bound, Range, RangeBounds, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive,
};
fn ends<R: RangeBounds<usize>>(r: R, len: usize) -> (usize, usize) {
    let from = match r.start_bound() {
        Bound::Included(&n) => n,
        Bound::Excluded(&n) => n + 1,
        Bound::Unbounded => 0,
    };
    let to = match r.end_bound() {
        Bound::Included(n) => *n + 1,
        Bound::Excluded(n) => *n,
        Bound::Unbounded => len,
    };
    (from, to)
}
spec! { requires: true, ensures: ret == (r.start, r.end) }
pub fn half_open(r: Range<usize>) -> (usize, usize) { ends(r, 7) }
spec! { requires: true, ensures: ret == (r.start, r.end + 1) }
pub fn half_open_cannot_prove_this(r: Range<usize>) -> (usize, usize) { ends(r, 7) }
spec! { requires: b < 100, ensures: ret == (a, b + 1) }
pub fn closed(a: usize, b: usize) -> (usize, usize) { ends(a..=b, 7) }
spec! { requires: b < 100, ensures: ret == (a, b) }
pub fn closed_cannot_prove_this(a: usize, b: usize) -> (usize, usize) { ends(a..=b, 7) }
spec! { requires: a <= b && b < 100, ensures: ret == (a, b + 1) }
pub fn gone_through_cannot_prove_this(a: usize, b: usize) -> (usize, usize) {
    let mut r = a..=b;
    for _ in r.by_ref().take(200) {}
    ends(r, 7)
}
spec! { requires: true, ensures: ret == (r.start, 7) }
pub fn from(r: RangeFrom<usize>) -> (usize, usize) { ends(r, 7) }
spec! { requires: true, ensures: ret == (0, r.end) }
pub fn to(r: RangeTo<usize>) -> (usize, usize) { ends(r, 7) }
spec! { requires: r.end < 9, ensures: ret == (0, r.end + 1) }
pub fn up_to(r: RangeToInclusive<usize>) -> (usize, usize) { ends(r, 7) }
spec! { requires: true, ensures: ret == (0, 7) }
pub fn full(r: RangeFull) -> (usize, usize) { ends(r, 7) }
spec! { requires: a < 9, ensures: ret == (a + 1, b) }
pub fn two(a: usize, b: usize) -> (usize, usize) { ends((Bound::Excluded(a), Bound::Excluded(b)), 7) }
spec! { requires: a < 9, ensures: ret == (a, b) }
pub fn two_cannot_prove_this(a: usize, b: usize) -> (usize, usize) { ends((Bound::Excluded(a), Bound::Excluded(b)), 7) }
spec! { requires: true, ensures: ret == (r.start <= x && x < r.end) }
pub fn holds(r: Range<u8>, x: u8) -> bool { RangeBounds::contains(&r, &x) }
spec! { requires: true, ensures: ret == (a <= x && x <= b) }
pub fn holds_too(a: u8, b: u8, x: u8) -> bool { RangeBounds::contains(&(a..=b), &x) }
spec! { requires: true, ensures: ret == (a <= x && x < b) }
pub fn holds_cannot_prove_this(a: u8, b: u8, x: u8) -> bool { RangeBounds::contains(&(a..=b), &x) }
spec! { requires: x < 10, ensures: ret == 2 * x }
pub fn mapped(x: u8) -> u8 {
    match Bound::Included(x).map(|x| x * 2) { Bound::Included(y) => y, _ => 0 }
}
spec! { requires: true, ensures: ret == x }
pub fn copied(x: u8) -> u8 {
    match Bound::Excluded(&x).cloned() { Bound::Excluded(y) => y, _ => unreachable!() }
}
spec! { requires: x < 10, ensures: ret == x }
pub fn mapped_cannot_prove_this(x: u8) -> u8 {
    match Bound::Included(x).map(|x| x * 2) { Bound::Included(y) => y, _ => 0 }
}
spec! { requires: true, ensures: ret == match b { Bound::Included(x) => x, _ => 0 } }
pub fn seen(b: Bound<u8>) -> u8 {
    match b.as_ref() { Bound::Included(x) => *x, _ => 0 }
}
spec! { requires: true, ensures: ret == n }
pub fn inner(n: &usize, r: Range<&usize>) -> usize {
    match RangeBounds::<usize>::end_bound(&r) { Bound::Excluded(e) if e == n => *e, _ => *n }
}
"#,
    );
}

/// What is in a value of a type that is not modelled is left open. It can still be compared, asked
/// which variant it is, and dropped, and nothing is refuted or proved that hangs on what comes of it.
#[test]
fn what_is_not_known_of_a_type_of_the_library_is_left_open() {
    let source = r#"
        use std::io::{self, ErrorKind};
        use std::net::IpAddr;
        use std::path::Path;
        /// ensures: ret <= 2
        pub fn kind(e: &io::Error) -> u8 {
            match e.kind() { ErrorKind::NotFound => 0, ErrorKind::Interrupted => 1, _ => 2 }
        }
        /// ensures: ret != 0
        pub fn kind_is_open(e: &io::Error) -> u8 {
            match e.kind() { ErrorKind::NotFound => 0, ErrorKind::Interrupted => 1, _ => 2 }
        }
        /// ensures: true
        pub fn made(x: u8) -> io::Error {
            if x > 3 { io::Error::new(ErrorKind::Other, "no") } else { io::Error::other(String::new()) }
        }
        /// ensures: true
        pub fn same(a: &Path, b: &Path) -> bool { a == b }
        /// ensures: true
        pub fn same_twice_is_open(k: ErrorKind) {
            if k == ErrorKind::NotFound && k != ErrorKind::NotFound { panic!() }
        }
        /// ensures: true
        pub fn which(a: IpAddr) -> bool { matches!(a, IpAddr::V4(_)) }
        /// ensures: ret
        pub fn which_is_open(a: IpAddr) -> bool { matches!(a, IpAddr::V4(_)) }
        #[derive(Debug)]
        pub struct Odd;
        impl std::fmt::Display for Odd {
            fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { panic!() }
        }
        impl std::error::Error for Odd {}
        /// ensures: true
        pub fn made_of_ours_is_open(o: Odd) -> io::Error { io::Error::other(o) }
    "#;
    let Some(all) = verify_all_src(source) else { return };
    for (name, o) in &all {
        match name.ends_with("_is_open") {
            true => assert!(matches!(o, FnOutcome::Incomplete { .. }), "{name}: {o}"),
            false => assert!(o.is_verified(), "{name}: {o}"),
        }
    }
    assert_eq!(all.len(), 8);
}
