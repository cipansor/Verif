//! Loops with nothing written over them, and a contract that says something of all elements.
//!
//! What it says is guessed of the elements that the loop is done with. The random ones are in
//! `sofar.rs`.

use crate::support::{told_apart, verify_src};
use verif::mir::verify::FnOutcome;

#[test]
fn what_is_put_into_each_element() {
    told_apart(
        r#"
/// ensures: (0..a.len()).all(|k| a[k] == v)
pub fn fill(a: &mut [u8], v: u8) { for x in a.iter_mut() { *x = v; } }
/// requires: n <= a.len()
/// ensures: (0..n).all(|k| a[k] == 0) && (n..a.len()).all(|k| a[k] == old(a[k]))
pub fn zero_from_behind(a: &mut [u8], n: usize) { for i in (0..n).rev() { a[i] = 0; } }
/// requires: from <= to && to <= a.len()
/// ensures: (from..to).all(|k| a[k] == v) && a[..from] == old(a)[..from] && a[to..] == old(a)[to..]
pub fn fill_a_part(a: &mut [u8], from: usize, to: usize, v: u8) { for i in from..to { a[i] = v; } }
/// requires: from <= to && to <= a.len()
/// ensures: (from..to).all(|k| a[k] == v) && a[..from] == old(a)[..from] && a[to..] == old(a)[to..]
pub fn fill_a_slice_of_it(a: &mut [u8], from: usize, to: usize, v: u8) {
    for x in &mut a[from..to] { *x = v; }
}
/// ensures: (0..a.len()).all(|k| a[k] == k)
pub fn number(a: &mut [usize]) { for (i, x) in a.iter_mut().enumerate() { *x = i; } }
/// ensures: (0..a.len()).all(|k| a[k] == old(a[k]) ^ 1)
pub fn change(a: &mut [u8]) { for x in a.iter_mut() { *x ^= 1; } }
/// ensures: a.iter().all(|x| *x <= 9)
pub fn limit(a: &mut [u8]) { let mut i = 0; while i < a.len() { if a[i] > 9 { a[i] = 9; } i += 1; } }

/// ensures: (0..a.len()).all(|k| a[k] == v)
pub fn fill_cannot_prove_this(a: &mut [u8], v: u8) { for i in 1..a.len() { a[i] = v; } }
/// requires: n <= a.len()
/// ensures: (0..n).all(|k| a[k] == 0) && (n..a.len()).all(|k| a[k] == old(a[k]))
pub fn zero_from_behind_cannot_prove_this(a: &mut [u8], n: usize) {
    for i in (1..n).rev() { a[i] = 0; }
}
/// requires: from <= to && to < a.len()
/// ensures: (from..to).all(|k| a[k] == v) && a[..from] == old(a)[..from] && a[to..] == old(a)[to..]
pub fn fill_a_part_cannot_prove_this(a: &mut [u8], from: usize, to: usize, v: u8) {
    for i in from..=to { a[i] = v; }
}
/// ensures: (0..a.len()).all(|k| a[k] == k)
pub fn number_cannot_prove_this(a: &mut [usize]) {
    for (i, x) in a.iter_mut().enumerate().skip(1) { *x = i; }
}
/// ensures: (0..a.len()).all(|k| a[k] == old(a[k]) ^ 1)
pub fn change_cannot_prove_this(a: &mut [u8]) {
    for i in 0..a.len() { a[i] ^= 1; if i > 0 { a[i - 1] ^= 1; } }
}
"#,
    );
}

#[test]
fn what_is_copied() {
    told_apart(
        r#"
/// requires: a.len() == b.len()
/// ensures: (0..a.len()).all(|k| a[k] == b[k])
pub fn copy(a: &mut [u8], b: &[u8]) { for (x, y) in a.iter_mut().zip(b) { *x = *y; } }
/// requires: n <= a.len() && n <= b.len()
/// ensures: a[..n] == b[..n] && a[n..] == old(a)[n..]
pub fn copy_some(a: &mut [u8], b: &[u8], n: usize) { for i in 0..n { a[i] = b[i]; } }
/// requires: n <= a.len() && n <= b.len()
/// ensures: a[..n] == b[..n] && a[n..] == old(a)[n..]
pub fn copy_from_behind(a: &mut [u8], b: &[u8], n: usize) {
    let mut i = n;
    while i > 0 { i -= 1; a[i] = b[i]; }
}
/// ensures: ret == a
pub fn collect(a: &[u8]) -> Vec<u8> { let mut v = Vec::new(); for x in a { v.push(*x); } v }
/// ensures: ret.len() == a.len() && (0..a.len()).all(|k| ret[k] == a[k] ^ 1)
pub fn change(a: &[u8]) -> Vec<u8> { let mut v = Vec::new(); for x in a { v.push(*x ^ 1); } v }
/// ensures: ret.iter().all(|x| *x > 9)
pub fn choose(a: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for x in a { if *x > 9 { v.push(*x); } }
    v
}
/// ensures: ret.len() == n && (0..n).all(|k| ret[k] == k)
pub fn count_up(n: usize) -> Vec<usize> { let mut v = Vec::new(); for i in 0..n { v.push(i); } v }

/// requires: a.len() == b.len()
/// ensures: (0..a.len()).all(|k| a[k] == b[k])
pub fn copy_cannot_prove_this(a: &mut [u8], b: &[u8]) {
    for i in 0..a.len() { if i != 3 { a[i] = b[i]; } }
}
/// requires: n <= a.len() && n <= b.len()
/// ensures: a[..n] == b[..n]
pub fn copy_some_cannot_prove_this(a: &mut [u8], b: &[u8], n: usize) {
    for i in 1..n { a[i] = b[i]; }
}
/// ensures: ret == a
pub fn collect_cannot_prove_this(a: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for x in a.iter().rev() { v.push(*x); }
    v
}
/// ensures: ret.len() == a.len() && (0..a.len()).all(|k| ret[k] == a[k] ^ 1)
pub fn change_cannot_prove_this(a: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for x in a { v.push(if *x == 200 { 0 } else { *x ^ 1 }); }
    v
}
"#,
    );
}

#[test]
fn what_is_looked_for_and_not_there() {
    told_apart(
        r#"
/// ensures: ret.is_none() || (0..ret.unwrap()).all(|k| a[k] != v)
/// ensures: ret.is_some() || a.iter().all(|x| *x != v)
pub fn first(a: &[u32], v: u32) -> Option<usize> {
    let mut i = 0;
    while i < a.len() { if a[i] == v { return Some(i); } i += 1; }
    None
}
/// ensures: ret.is_none() || (ret.unwrap() + 1..a.len()).all(|k| a[k] != v)
/// ensures: ret.is_some() || !a.contains(&v)
pub fn last(a: &[u32], v: u32) -> Option<usize> {
    for i in (0..a.len()).rev() { if a[i] == v { return Some(i); } }
    None
}
/// ensures: ret == (0..a.len()).any(|k| a[k] == v)
pub fn has(a: &[u8], v: u8) -> bool { for x in a { if *x == v { return true; } } false }
/// ensures: ret == a.contains(&0)
pub fn has_been_seen(a: &[u8]) -> bool { let mut seen = false; for x in a { seen |= *x == 0; } seen }
/// ensures: ret == a.contains(&v)
pub fn has_in_the_rest(mut a: &[u8], v: u8) -> bool {
    while let Some((x, rest)) = a.split_first() { if *x == v { return true; } a = rest; }
    false
}
/// ensures: ret <= a.len() && (0..ret).all(|k| a[k] == b' ') && (ret == a.len() || a[ret] != b' ')
pub fn spaces(a: &[u8]) -> usize { let mut i = 0; while i < a.len() && a[i] == b' ' { i += 1; } i }
/// ensures: ret == a.iter().all(|x| x.is_ascii())
pub fn is_ascii(a: &[u8]) -> bool {
    for c in a.chunks(4) { for x in c { if *x >= 128 { return false; } } }
    true
}

/// ensures: ret.is_some() || (0..a.len()).all(|k| a[k] != v)
pub fn first_cannot_prove_this(a: &[u8], v: u8) -> Option<usize> {
    let mut i = 0;
    while i + 1 < a.len() { if a[i] == v { return Some(i); } i += 1; }
    None
}
/// ensures: ret.is_none() || (ret.unwrap() + 1..a.len()).all(|k| a[k] != v)
pub fn last_cannot_prove_this(a: &[u32], v: u32) -> Option<usize> {
    for i in 0..a.len() { if a[i] == v { return Some(i); } }
    None
}
/// ensures: ret == a.contains(&0)
pub fn has_been_seen_cannot_prove_this(a: &[u8]) -> bool {
    let mut seen = false;
    for x in a { seen = *x == 0; }
    seen
}
/// ensures: ret == a.contains(&v)
pub fn has_in_the_rest_cannot_prove_this(mut a: &[u8], v: u8) -> bool {
    while a.len() > 1 { if a[0] == v { return true; } a = &a[1..]; }
    false
}
"#,
    );
}

#[test]
fn the_greatest_and_where_it_is() {
    told_apart(
        r#"
/// ensures: (0..a.len()).all(|k| a[k] <= ret)
pub fn greatest(a: &[u8]) -> u8 { let mut m = 0; for x in a { if *x > m { m = *x; } } m }
/// requires: a.len() > 0
/// ensures: a.contains(&ret) && a.iter().all(|x| *x <= ret)
pub fn greatest_of_it(a: &[i32]) -> i32 { let mut m = a[0]; for &x in a { if x > m { m = x; } } m }
/// requires: a.len() > 0
/// ensures: ret < a.len() && (0..a.len()).all(|k| a[k] <= a[ret])
pub fn place(a: &[i32]) -> usize { let mut m = 0; for i in 1..a.len() { if a[i] > a[m] { m = i; } } m }
/// ensures: a.is_empty() || ret < a.len() && a.iter().all(|x| *x >= a[ret])
pub fn place_from_behind(a: &[i32]) -> usize {
    let mut m = 0;
    for i in (0..a.len()).rev() { if a[i] < a[m] { m = i; } }
    m
}
/// ensures: a.iter().all(|x| *x >= ret.0 && *x <= ret.1)
pub fn both(a: &[i32]) -> (i32, i32) {
    let (mut lo, mut hi) = (i32::MAX, i32::MIN);
    for &x in a { lo = lo.min(x); hi = hi.max(x); }
    (lo, hi)
}

/// ensures: (0..a.len()).all(|k| a[k] < ret)
pub fn greatest_cannot_prove_this(a: &[u8]) -> u8 {
    let mut m = 0;
    for x in a { if *x > m { m = *x; } }
    m
}
/// requires: a.len() > 0
/// ensures: a.contains(&ret) && a.iter().all(|x| *x <= ret)
pub fn greatest_of_it_cannot_prove_this(a: &[i32]) -> i32 {
    let mut m = 0;
    for &x in a { if x > m { m = x; } }
    m
}
/// ensures: a.is_empty() || ret < a.len() && a.iter().all(|x| *x >= a[ret])
pub fn place_from_behind_cannot_prove_this(a: &[i32]) -> usize {
    let mut m = 0;
    for i in (1..a.len()).rev() { if a[i] < a[m] { m = a.len() - i; } }
    m
}
"#,
    );
}

/// The element that comes next is not one that the loop is done with, and the ones at the other
/// end are.
#[test]
fn neighbours_and_the_other_end() {
    told_apart(
        r#"
/// ensures: ret == a.is_sorted()
pub fn is_sorted(a: &[i32]) -> bool {
    for i in 1..a.len() { if a[i - 1] > a[i] { return false; } }
    true
}
/// ensures: ret == a.is_sorted()
pub fn is_sorted_by_two(a: &[i32]) -> bool {
    for w in a.windows(2) { if w[0] > w[1] { return false; } }
    true
}
/// ensures: ret == (1..a.len()).all(|k| a[k - 1] < a[k])
pub fn is_rising(a: &[u8]) -> bool {
    let mut i = 0;
    while i + 1 < a.len() { if a[i] >= a[i + 1] { return false; } i += 1; }
    true
}
/// ensures: ret == (0..a.len()).all(|k| a[k] == a[a.len() - 1 - k])
pub fn is_the_same_from_behind(a: &[u8]) -> bool {
    let n = a.len();
    let mut i = 0;
    while i < n / 2 { if a[i] != a[n - 1 - i] { return false; } i += 1; }
    true
}
/// ensures: (0..a.len()).all(|k| a[k] == old(a[a.len() - 1 - k]))
pub fn reverse(a: &mut [u8]) {
    let n = a.len();
    let mut i = 0;
    while i < n / 2 { a.swap(i, n - 1 - i); i += 1; }
}

/// ensures: ret == a.is_sorted()
pub fn is_sorted_cannot_prove_this(a: &[i32]) -> bool {
    let mut i = 2;
    while i < a.len() { if a[i - 1] > a[i] { return false; } i += 1; }
    true
}
/// ensures: ret == a.is_sorted()
pub fn is_sorted_by_two_cannot_prove_this(a: &[u8]) -> bool {
    for w in a.windows(3) { if w[0] > w[1] { return false; } }
    true
}
/// ensures: ret == (0..a.len()).all(|k| a[k] == a[a.len() - 1 - k])
pub fn is_the_same_from_behind_cannot_prove_this(a: &[u8]) -> bool {
    let n = a.len();
    let mut i = 1;
    while i < n / 2 { if a[i] != a[n - 1 - i] { return false; } i += 1; }
    true
}
/// ensures: (0..a.len()).all(|k| a[k] == old(a[a.len() - 1 - k]))
pub fn reverse_cannot_prove_this(a: &mut [u8]) {
    let n = a.len();
    let mut i = 0;
    while i + 1 < n / 2 { a.swap(i, n - 1 - i); i += 1; }
}
"#,
    );
}

#[test]
fn what_is_on_either_side_of_a_place() {
    told_apart(
        r#"
/// requires: a.is_sorted()
/// ensures: ret <= a.len() && (0..ret).all(|k| a[k] < v) && (ret..a.len()).all(|k| a[k] >= v)
pub fn lower_bound(a: &[u32], v: u32) -> usize {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi { let m = lo + (hi - lo) / 2; if a[m] < v { lo = m + 1; } else { hi = m; } }
    lo
}
/// requires: a.is_sorted()
/// ensures: match ret { Some(i) => i < a.len() && a[i] == v, None => !a.contains(&v) }
pub fn search(a: &[u32], v: u32) -> Option<usize> {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let m = lo + (hi - lo) / 2;
        if a[m] == v { return Some(m); }
        if a[m] < v { lo = m + 1; } else { hi = m; }
    }
    None
}
/// requires: a.is_sorted()
/// ensures: match ret {
///     Ok(i) => i < a.len() && a[i] == v,
///     Err(i) => i <= a.len() && (0..i).all(|k| a[k] < v) && (i..a.len()).all(|k| a[k] > v),
/// }
pub fn binary_search(a: &[u32], v: u32) -> Result<usize, usize> {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let m = lo + (hi - lo) / 2;
        if a[m] == v { return Ok(m); }
        if a[m] < v { lo = m + 1; } else { hi = m; }
    }
    Err(lo)
}
/// ensures: ret <= a.len() && (0..ret).all(|k| a[k] < p) && (ret..a.len()).all(|k| a[k] >= p)
pub fn partition(a: &mut [u32], p: u32) -> usize {
    let mut m = 0;
    for i in 0..a.len() { if a[i] < p { a.swap(i, m); m += 1; } }
    m
}

/// ensures: ret <= a.len() && (0..ret).all(|k| a[k] < v) && (ret..a.len()).all(|k| a[k] >= v)
pub fn lower_bound_cannot_prove_this(a: &[u32], v: u32) -> usize {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi { let m = lo + (hi - lo) / 2; if a[m] < v { lo = m + 1; } else { hi = m; } }
    lo
}
/// requires: a.is_sorted()
/// ensures: match ret { Some(i) => i < a.len() && a[i] == v, None => !a.contains(&v) }
pub fn search_cannot_prove_this(a: &[u32], v: u32) -> Option<usize> {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let m = lo + (hi - lo) / 2;
        if a[m] == v { return Some(m); }
        if a[m] < v { lo = m + 1; } else { hi = m.saturating_sub(1); }
    }
    None
}
/// requires: a.is_sorted()
/// ensures: match ret {
///     Ok(i) => i < a.len() && a[i] == v,
///     Err(i) => i <= a.len() && (0..i).all(|k| a[k] < v) && (i..a.len()).all(|k| a[k] > v),
/// }
pub fn binary_search_cannot_prove_this(a: &[u32], v: u32) -> Result<usize, usize> {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let m = lo + (hi - lo) / 2;
        if a[m] == v { return Ok(m); }
        if a[m] < v { lo = m + 1; } else { hi = m; }
    }
    Err(hi + 1)
}
/// ensures: ret <= a.len() && (0..ret).all(|k| a[k] < p) && (ret..a.len()).all(|k| a[k] >= p)
pub fn partition_cannot_prove_this(a: &mut [u32], p: u32) -> usize {
    let mut m = 0;
    for i in 0..a.len() { if a[i] <= p { a.swap(i, m); m += 1; } }
    m
}
"#,
    );
}

#[test]
fn two_that_are_compared() {
    told_apart(
        r#"
/// ensures: ret == (a == b)
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for (x, y) in a.iter().zip(b) { if x != y { return false; } }
    true
}
/// ensures: ret == a.starts_with(b)
pub fn begins_with(a: &[u8], b: &[u8]) -> bool {
    if a.len() < b.len() { return false; }
    let mut i = 0;
    while i < b.len() { if a[i] != b[i] { return false; } i += 1; }
    true
}
/// requires: a.len() == b.len()
/// ensures: ret == (0..a.len()).all(|k| a[k] <= b[k])
pub fn is_below(a: &[u8], b: &[u8]) -> bool {
    for i in 0..a.len() { if a[i] > b[i] { return false; } }
    true
}

/// ensures: ret == (a == b)
pub fn same_cannot_prove_this(a: &[u8], b: &[u8]) -> bool {
    for (x, y) in a.iter().zip(b) { if x != y { return false; } }
    true
}
/// ensures: ret == a.starts_with(b)
pub fn begins_with_cannot_prove_this(a: &[u8], b: &[u8]) -> bool {
    if a.len() < b.len() { return false; }
    let mut i = 1;
    while i < b.len() { if a[i] != b[i] { return false; } i += 1; }
    true
}
"#,
    );
}

/// There are more ways through such a loop than there is time for, and what is wrong is wrong
/// for a short input.
#[test]
fn what_is_wrong_is_shown_with_a_short_input() {
    let source = r#"
/// requires: a.len() > 0
/// ensures: a.contains(&ret)
pub fn greatest(a: &[i32]) -> i32 { let mut m = 0; for &x in a { if x > m { m = x; } } m }
/// ensures: ret == a.is_sorted()
pub fn is_sorted(a: &[i32]) -> bool {
    let mut i = 2;
    while i < a.len() { if a[i - 1] > a[i] { return false; } i += 1; }
    true
}
/// requires: a.is_sorted()
/// ensures: ret <= a.len()
pub fn search(a: &[u32], v: u32) -> usize {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi { let m = lo + (hi - lo) / 2; if a[m] < v { lo = m + 1; } else { hi = m; } }
    lo + 1
}
"#;
    for (name, len) in [("greatest", 1), ("is_sorted", 2), ("search", 0)] {
        let Some(o) = verify_src(name, source) else { return };
        let said = o.to_string();
        let is_so =
            matches!(o, FnOutcome::Failed { .. }) && said.contains(&format!("a.len() = {len}"));
        assert!(is_so, "{name}: {said}");
    }
}

/// A loop with many ways through it has more paths of a few rounds than are looked at, so nothing is
/// said of how often it goes round. It is one of a function that is called, whose own invariant is
/// guessed only then.
#[test]
fn a_loop_with_many_ways_in_what_is_called() {
    told_apart(
        r#"
/// ensures: ret.is_none_or(|v| v < 16)
fn digit(c: u8) -> Option<u8> {
    match c {
        b'A'..=b'F' => Some(c - b'A' + 10),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'0'..=b'9' => Some(c - b'0'),
        _ => None,
    }
}
fn decode(data: &[u8], out: &mut [u8], more: usize) -> Option<()> {
    if data.len() % 2 != 0 || data.len() / 2 != out.len() {
        return None;
    }
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = digit(data[2 * i])? << 4 | digit(data[2 * i + more])?;
    }
    Some(())
}
/// ensures: ret.is_none() || data.len() == 100
pub fn fifty(data: &[u8]) -> Option<[u8; 50]> {
    let mut out = [0; 50];
    decode(data, &mut out, 1)?;
    Some(out)
}
/// ensures: ret.is_none() || data.len() == 8
pub fn one_beyond_cannot_prove_this(data: &[u8]) -> Option<[u8; 4]> {
    let mut out = [0; 4];
    decode(data, &mut out, 2)?;
    Some(out)
}
"#,
    );
}
