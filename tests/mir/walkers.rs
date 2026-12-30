//! Iterators that the crate wrote, and any number of items of those of the library.
//!
//! A method that comes with `Iterator`, such as `count` or `fold`, and an adapter over an iterator
//! of the crate are run: what they do is written down in `src/mir/link/library.mir`. What a loop
//! there leaves behind is found the same way as for one in the crate, with nothing written.

use crate::support::{Files, probe_opts, rustc, sorted};
use verif::mir::verify::MirOptions;

/// The iterators that the functions here go over.
const ITERATORS: &str = r#"
pub struct Down(pub u32);
impl Iterator for Down {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.0 == 0 { return None; }
        self.0 -= 1;
        Some(self.0)
    }
}
pub struct Span { pub a: u32, pub b: u32 }
impl Iterator for Span {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.a >= self.b { None } else { self.a += 1; Some(self.a - 1) }
    }
}
impl DoubleEndedIterator for Span {
    fn next_back(&mut self) -> Option<u32> {
        if self.a >= self.b { None } else { self.b -= 1; Some(self.b) }
    }
}
pub struct Rest<'a>(pub &'a [u8]);
impl<'a> Iterator for Rest<'a> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        let (x, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*x)
    }
}
"#;

/// [`sorted`] for functions over [`ITERATORS`].
fn over_them(functions: &str) {
    sorted(&format!("{ITERATORS}{functions}"));
}

#[test]
fn an_iterator_of_the_crate_is_gone_over_to_its_end() {
    over_them(
        r#"
/// ensures: ret == n as usize
pub fn count(n: u32) -> usize { Down(n).count() }
/// ensures: ret == 0
pub fn count_cannot_prove_this(n: u32) -> usize { Down(n).count() }
/// ensures: ret.is_none() || ret.unwrap() < n
pub fn largest(n: u32) -> Option<u32> { Down(n).max() }
/// ensures: ret.is_none()
pub fn largest_cannot_prove_this(n: u32) -> Option<u32> { Down(n).max() }
/// ensures: ret <= 7
pub fn fold(n: u32) -> u32 { Down(n).fold(0, |a, x| (a ^ x) & 7) }
/// ensures: ret <= 6
pub fn fold_cannot_prove_this(n: u32) -> u32 { Down(n).fold(0, |a, x| (a ^ x) & 7) }
/// ensures: ret.is_none() || ret == Some(5)
pub fn find(n: u32) -> Option<u32> { Down(n).find(|x| *x == 5) }
/// ensures: ret.is_none()
pub fn find_cannot_prove_this(n: u32) -> Option<u32> { Down(n).find(|x| *x == 5) }
pub fn any(n: u32) -> bool { Down(n).any(|x| x == 5) }
pub fn last(n: u32) -> Option<u32> { Down(n).last() }
pub fn nth(n: u32, k: usize) -> Option<u32> { Down(n).nth(k) }
pub fn for_each(n: u32) -> u32 { let mut t = 0u32; Down(n).for_each(|x| t ^= x); t }
pub fn sum_cannot_prove_this(n: u32) -> u32 { Down(n).sum() }
"#,
    );
}

#[test]
fn what_an_adapter_over_one_gives_is_known() {
    over_them(
        r#"
pub fn map(n: u32) -> u32 { let mut t = 0; for x in Down(n).map(|x| x % 8) { t = 100 / (x + 1); } t }
pub fn map_cannot_prove_this(n: u32) -> u32 {
    let mut t = 0;
    for x in Down(n).map(|x| x % 8) { t = 100 / x; }
    t
}
pub fn filter(n: u32) -> u32 { let mut t = 0; for x in Down(n).filter(|x| *x != 0) { t = 100 / x; } t }
pub fn filter_cannot_prove_this(n: u32) -> u32 {
    let mut t = 0;
    for x in Down(n).filter(|x| *x != 1) { t = 100 / x; }
    t
}
pub fn rev(a: u32, b: u32) -> u32 {
    let mut t = 0;
    for x in (Span { a, b }).rev() { t = b - x; }
    t
}
/// ensures: ret == 0 || ret == b
pub fn rev_cannot_prove_this(a: u32, b: u32) -> u32 {
    let mut t = 0;
    for x in (Span { a, b }).rev() { t = x; }
    t
}
pub fn some(n: u32) -> u32 {
    Down(n).take(10).skip(2).enumerate().map(|(i, x)| x % 10 + (i as u32 % 5)).fold(0, |a, b| (a + b) % 100)
}
pub fn chain_zip(n: u32, s: &[u8]) -> u32 {
    let mut t = 0;
    for (x, y) in Down(n).chain(Down(5)).zip(s.iter()) { t = (x % 100) + *y as u32; }
    t
}
/// requires: k > 0
pub fn every(n: u32, k: usize) -> u32 { let mut t = 0; for x in Down(n).step_by(k) { t = x; } t }
pub fn every_cannot_prove_this(n: u32, k: usize) -> u32 {
    let mut t = 0;
    for x in Down(n).step_by(k) { t = x; }
    t
}
pub fn whiles(n: u32) -> u32 {
    let mut t = 0;
    for x in Down(n).skip_while(|x| *x > 100).take_while(|x| *x > 3).inspect(|x| assert!(*x > 3)) {
        t = 100 / x;
    }
    t
}
"#,
    );
}

#[test]
fn an_adapter_that_keeps_something_goes_over_any_number_of_items() {
    over_them(
        r#"
pub fn peek(s: &[u8]) -> usize {
    let (mut n, mut it) = (0usize, s.iter().peekable());
    while let Some(x) = it.next() {
        if let Some(y) = it.peek() { if **y == *x { n = n.wrapping_add(1); } }
    }
    n
}
pub fn peek_cannot_prove_this(s: &[u8]) -> bool {
    let (mut n, mut it) = (true, s.iter().peekable());
    while let Some(x) = it.next() { n = *x == **it.peek().unwrap(); }
    n
}
pub fn number(s: &[u8]) -> u32 {
    let (mut n, mut it) = (0u32, s.iter().copied().peekable());
    while let Some(d) = it.next_if(|b| b.is_ascii_digit()) {
        n = n.wrapping_mul(10).wrapping_add((d - b'0') as u32);
    }
    n
}
/// ensures: ret < 1000
pub fn scan(s: &[u8]) -> u32 {
    let mut t = 0;
    for x in s.iter().scan(0u32, |a, x| { *a = (*a + *x as u32) % 1000; Some(*a) }) { t = x; }
    t
}
/// ensures: ret < 999
pub fn scan_cannot_prove_this(s: &[u8]) -> u32 {
    let mut t = 0;
    for x in s.iter().scan(990u32, |a, x| { *a = (*a + *x as u32) % 1000; Some(*a) }) { t = x; }
    t
}
pub fn powers() -> u32 {
    let mut t = 0;
    for x in std::iter::successors(Some(1u32), |x| x.checked_mul(3)) { t = x; }
    t
}
pub fn digits(s: &[u8]) -> u32 {
    s.iter().map_while(|b| (*b as char).to_digit(10)).fold(0u32, |a, d| (a * 10 + d) % 1000)
}
pub fn cycle(s: &[u8]) -> u8 { let mut t = 0; for x in s.iter().cycle().take(100) { t = *x; } t }
pub fn repeated(n: u8) -> u8 {
    let mut k = 0u8;
    for i in std::iter::repeat(3u8) { if k > n || k > 200 { break; } k += i / 3; }
    k
}
"#,
    );
}

/// How many items there are in all is known where each of the first iterator brings a row whose
/// type says how long it is.
#[test]
fn the_items_of_a_few_lists_are_counted() {
    over_them(
        r#"
/// ensures: ret == 2 * s.len()
pub fn pairs(s: &[u8]) -> usize { s.iter().flat_map(|x| [*x, 1]).count() }
/// ensures: ret == 2 * s.len() + 1
pub fn pairs_cannot_prove_this(s: &[u8]) -> usize { s.iter().flat_map(|x| [*x, 1]).count() }
/// ensures: ret.len() == 2 * s.len()
pub fn doubled(s: &[u8]) -> Vec<u8> { s.iter().flat_map(|x| [*x, 1]).collect() }
/// ensures: ret.len() <= s.len()
pub fn fewer(s: &[u8]) -> Vec<u8> { s.iter().flat_map(|x| x.checked_sub(1)).collect() }
/// ensures: ret.len() < s.len()
pub fn fewer_cannot_prove_this(s: &[u8]) -> Vec<u8> {
    s.iter().flat_map(|x| x.checked_sub(1)).collect()
}
/// ensures: ret.len() <= s.len()
pub fn there(s: &[Option<u8>]) -> Vec<u8> { s.iter().copied().flatten().collect() }
pub fn of_lists(s: &[Vec<u8>]) -> u8 { let mut t = 0; for x in s.iter().flatten() { t = *x; } t }
pub fn one_in_another(n: u32) -> u32 {
    let mut t = 0;
    for x in Down(n).flat_map(|x| Down(x % 7)) { t ^= x; }
    t
}
pub fn one_in_another_cannot_prove_this(n: u32) -> u32 {
    let mut t = 0;
    for x in Down(n).flat_map(|x| Down(x % 7)) { t = 10 / (5 - x); }
    t
}
"#,
    );
}

#[test]
fn a_vec_of_them_has_each_at_its_place() {
    over_them(
        r#"
/// ensures: ret.len() == s.len() && s.iter().enumerate().all(|(i, x)| ret[i] == *x)
pub fn same(s: &[u8]) -> Vec<u8> { Rest(s).collect() }
/// ensures: ret.len() == s.len() && s.iter().enumerate().all(|(i, x)| ret[i] == *x / 2)
pub fn halves(s: &[u8]) -> Vec<u8> { Rest(s).map(|x| x / 2).collect() }
/// ensures: ret.iter().all(|x| *x > 3)
pub fn large(s: &[u8]) -> Vec<u8> { Rest(s).filter(|x| *x > 3).collect() }
/// ensures: ret.len() < s.len()
pub fn all_cannot_prove_this(s: &[u8]) -> Vec<u8> { Rest(s).collect() }
"#,
    );
}

/// Those that stop early, that go from behind, and that make several rows or another kind of one.
#[test]
fn whatever_goes_over_the_items_is_a_loop() {
    over_them(
        r#"
/// ensures: ret.is_none() || ret.unwrap() <= 100
pub fn try_fold(n: u32) -> Option<u32> {
    Down(n).try_fold(0u32, |a, x| if x > 50 { None } else { Some((a + x) % 101) })
}
/// ensures: ret.is_some()
pub fn try_fold_cannot_prove_this(n: u32) -> Option<u32> {
    Down(n).try_fold(0u32, |a, x| a.checked_add(x))
}
/// ensures: ret.is_ok() || ret == Err(9)
pub fn try_for_each(n: u32) -> Result<(), u32> {
    Down(n).try_for_each(|x| if x == 9 { Err(x) } else { Ok(()) })
}
/// ensures: ret.is_ok()
pub fn try_for_each_cannot_prove_this(n: u32) -> Result<(), u32> {
    Down(n).try_for_each(|x| if x == 9 { Err(x) } else { Ok(()) })
}
/// ensures: matches!(ret, ControlFlow::Continue(_))
pub fn flow_cannot_prove_this(n: u32) -> ControlFlow<u32, u32> {
    Down(n).try_fold(0, |a, x| if x == 3 { ControlFlow::Break(a) } else { ControlFlow::Continue(a ^ x) })
}
/// ensures: ret.0.len() + ret.1.len() == s.len() && ret.0.iter().all(|x| *x < 9)
pub fn partition(s: &[u8]) -> (Vec<u8>, Vec<u8>) { Rest(s).partition(|x| *x < 9) }
/// ensures: ret.0.len() == s.len()
pub fn partition_cannot_prove_this(s: &[u8]) -> (Vec<u8>, Vec<u8>) { Rest(s).partition(|x| *x < 9) }
/// ensures: ret.0.len() == s.len() && ret.1.len() == s.len()
pub fn unzip(s: &[u8]) -> (Vec<u8>, Vec<u32>) { Rest(s).map(|x| (x, x as u32)).unzip() }
/// ensures: ret.0.len() > 0
pub fn unzip_cannot_prove_this(s: &[u8]) -> (Vec<u8>, Vec<u32>) {
    Rest(s).map(|x| (x, x as u32)).unzip()
}
/// ensures: ret <= 7
pub fn rfold(a: u32, b: u32) -> u32 { Span { a, b }.rfold(0, |a, x| (a ^ x) & 7) }
/// ensures: ret <= 6
pub fn rfold_cannot_prove_this(a: u32, b: u32) -> u32 { Span { a, b }.rfold(0, |a, x| (a ^ x) & 7) }
/// ensures: ret.is_none() || ret == Some(3)
pub fn rfind(a: u32, b: u32) -> Option<u32> { Span { a, b }.rfind(|x| *x == 3) }
/// ensures: ret.is_none()
pub fn rfind_cannot_prove_this(a: u32, b: u32) -> Option<u32> { Span { a, b }.rfind(|x| *x == 3) }
/// requires: v.len() < 100 && s.len() < 100
/// ensures: v.len() == old(v.len()) + s.len()
pub fn extend(v: &mut Vec<u8>, s: &[u8]) { v.extend(Rest(s)) }
/// ensures: v.len() > old(v.len())
pub fn extend_cannot_prove_this(v: &mut Vec<u8>, s: &[u8]) { v.extend(Rest(s)) }
/// ensures: ret.is_err() || ret.unwrap().len() == s.len()
pub fn results(s: &[u8]) -> Result<Vec<u8>, u8> {
    Rest(s).map(|x| if x == 9 { Err(x) } else { Ok(x) }).collect()
}
/// ensures: ret.is_ok()
pub fn results_cannot_prove_this(s: &[u8]) -> Result<Vec<u8>, u8> {
    Rest(s).map(|x| if x == 9 { Err(x) } else { Ok(x) }).collect()
}
/// ensures: ret.is_none() || ret.unwrap().len() == s.len()
pub fn options(s: &[u8]) -> Option<Vec<u8>> { Rest(s).map(|x| x.checked_sub(1)).collect() }
/// ensures: ret.len() == s.len()
pub fn letters(s: &[u8]) -> String { Rest(s).map(|x| (b'a' + x % 26) as char).collect() }
/// ensures: ret.len() == s.len()
pub fn letters_cannot_prove_this(s: &[u8]) -> String { Rest(s).map(char::from).collect() }
pub fn same(n: u32, m: u32) -> bool { Down(n).eq(Down(m)) }
/// ensures: ret
pub fn same_cannot_prove_this(n: u32, m: u32) -> bool { Down(n).eq(Down(m)) }
/// ensures: ret
pub fn sorted_cannot_prove_this(n: u32) -> bool { Down(n).is_sorted() }
use std::ops::ControlFlow;
"#,
    );
}

/// The next number is there before anybody sees the last one, so what goes on until it is told to
/// stop needs one more than it looks at.
#[test]
fn numbers_without_an_end_are_gone_over_until_somebody_stops() {
    sorted(
        r#"
/// ensures: ret == n as u64
pub fn until(n: u32) -> u64 { let mut t = 0; for i in 0u64.. { if i >= n as u64 { break; } t = i + 1; } t }
/// ensures: ret <= n
/// requires: n < 200
pub fn small(n: u8) -> u8 { let mut t = 0; for i in 0u8.. { if i >= n { break; } t = i; } t }
/// requires: n > 250
pub fn small_cannot_prove_this(n: u8) -> u8 { let mut t = 0; for i in 250u8.. { if i >= n { break; } t = i; } t }
pub fn numbered(s: &[u8]) -> usize {
    let mut t = 0;
    for (i, x) in (0usize..).zip(s) { t = i % 7 + *x as usize; }
    t
}
/// requires: n < 200
/// ensures: ret == n as usize
pub fn counted(n: u8) -> usize { (0u8..).take_while(|x| *x < n).count() }
/// requires: n < 200
/// ensures: ret == Some(n)
pub fn searched(n: u8) -> Option<u8> { (0u8..).find(|x| *x >= n) }
/// ensures: ret == Some(n)
pub fn searched_cannot_prove_this(n: u8) -> Option<u8> { (250u8..).find(|x| *x >= n) }
/// ensures: ret == Some(k + 3)
/// requires: k < 100
pub fn third(k: u8) -> Option<u8> { (k..).nth(3) }
/// ensures: ret == Some(k + n as i16)
/// requires: k < 100 && n < 32000
pub fn far(k: i16, n: usize) -> Option<i16> { (k..).nth(n) }
/// requires: k < 100 && n < 70000
pub fn far_cannot_prove_this(k: i16, n: usize) -> Option<i16> { (k..).nth(n) }
/// requires: n < 1000
/// ensures: ret == Some(n * 7)
pub fn in_steps(n: usize) -> Option<usize> { (0usize..).step_by(7).nth(n) }
"#,
    );
}

/// `size_hint` is what each one says of the one before it, and `collect` makes room for as many.
#[test]
fn how_many_there_are_is_what_the_iterator_says() {
    over_them(
        r#"
pub struct Each<'a> { of: &'a [u8], at: usize }
impl<'a> Iterator for Each<'a> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { let x = *self.of.get(self.at)?; self.at += 1; Some(x) }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.of.len() - self.at;
        (n, Some(n))
    }
}
impl<'a> ExactSizeIterator for Each<'a> {}
pub struct Bad(u8);
impl Iterator for Bad {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { self.0 = self.0.checked_sub(1)?; Some(self.0) }
    fn size_hint(&self) -> (usize, Option<usize>) { (usize::MAX, None) }
}
impl ExactSizeIterator for Bad {}
/// ensures: ret.len() == s.len()
pub fn all(s: &[u8]) -> Vec<u8> { Each { of: s, at: 0 }.collect() }
/// ensures: ret == s.len()
pub fn len(s: &[u8]) -> usize { Each { of: s, at: 0 }.map(|x| x / 2).enumerate().len() }
pub fn made_room_cannot_prove_this(n: u8) -> Vec<u8> { Bad(n).collect() }
pub fn len_cannot_prove_this(n: u8) -> usize { Bad(n).len() }
/// ensures: ret == (s.len().min(n), Some(s.len().min(n)))
pub fn of_take(s: &[u8], n: usize) -> (usize, Option<usize>) {
    Each { of: s, at: 0 }.take(n).size_hint()
}
/// ensures: ret.0 == s.len().saturating_sub(n)
pub fn of_skip(s: &[u8], n: usize) -> (usize, Option<usize>) {
    Each { of: s, at: 0 }.skip(n).size_hint()
}
/// ensures: ret == (0, Some(s.len()))
pub fn of_filter(s: &[u8], n: u8) -> (usize, Option<usize>) {
    Each { of: s, at: 0 }.filter(|x| *x > n).size_hint()
}
/// ensures: ret.0 == s.len()
pub fn after_a_look(s: &[u8]) -> (usize, Option<usize>) {
    let mut it = Each { of: s, at: 0 }.peekable();
    it.peek();
    it.size_hint()
}
/// ensures: ret.0 == s.len()
pub fn after_one_cannot_prove_this(s: &[u8]) -> (usize, Option<usize>) {
    let mut it = Each { of: s, at: 0 }.peekable();
    it.next();
    it.size_hint()
}
/// ensures: ret == (0, Some(s.len()))
pub fn of_the_library(s: &[u8]) -> (usize, Option<usize>) {
    s.iter().filter(|x| **x > 3).size_hint()
}
/// ensures: ret.0 == 0 && ret.1.unwrap() <= s.len()
pub fn while_it_passes(s: &[u8]) -> (usize, Option<usize>) {
    let mut it = s.iter().take_while(|x| **x > 3);
    it.next();
    it.size_hint()
}
/// ensures: ret.1.is_none()
pub fn of_the_library_cannot_prove_this(s: &[u8]) -> (usize, Option<usize>) {
    s.iter().copied().filter(|x| *x > 3).size_hint()
}
/// requires: n < 1000
/// ensures: ret.len() == n
pub fn repeated(n: usize) -> Vec<u8> { std::iter::repeat(4u8).take(n).collect() }
pub fn repeated_cannot_prove_this(n: usize) -> Vec<u8> { std::iter::repeat(4u8).take(n).collect() }
"#,
    );
}

/// Two iterators of different lengths are not equal, and whether `eq` looks at an item to say so
/// depends on the version of the library. What is left of one that was only lent tells.
#[test]
fn how_far_a_comparison_goes_is_open() {
    sorted(
        r#"
/// requires: xs.len() == 2 && ys.len() == 3 && xs[0] == ys[0]
/// ensures: ret.1.is_none()
pub fn all_of_it_is_not_known(xs: &[u8], ys: &[u8]) -> (bool, Option<u8>) {
    let mut it = xs.iter().copied();
    let same = it.by_ref().eq(ys.iter().copied());
    (same, it.next())
}
/// requires: xs.len() == 3 && ys.len() == 1 && xs[0] == ys[0]
/// ensures: ret.1.is_some()
pub fn none_of_it_is_not_known(xs: &[u8], ys: &[u8]) -> (bool, Option<u8>) {
    let mut it = ys.iter().copied();
    let same = xs.iter().copied().eq(it.by_ref());
    (same, it.next())
}
/// requires: xs.len() < ys.len()
/// ensures: !ret
pub fn of_other_lengths(xs: &[u8], ys: &[u8]) -> bool { xs.iter().copied().eq(ys.iter().copied()) }
/// requires: xs.len() < ys.len()
/// ensures: ret
pub fn of_other_lengths_cannot_prove_this(xs: &[u8], ys: &[u8]) -> bool {
    xs.iter().copied().eq(ys.iter().copied())
}
"#,
    );
}

/// Where each gives one at most there are no more than there are of them, and `flat_map` says so for
/// the types of the library that are known to.
#[test]
fn a_few_of_one_at_most_are_no_more_than_those() {
    sorted(
        r#"
pub struct Down(u8);
impl Iterator for Down {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { if self.0 == 0 { None } else { self.0 -= 1; Some(self.0) } }
    fn size_hint(&self) -> (usize, Option<usize>) { (self.0 as usize, Some(self.0 as usize)) }
}
/// ensures: ret == (0, Some(n as usize))
pub fn of_some_or_none(n: u8) -> (usize, Option<usize>) { Down(n).flat_map(|x| (x > 2).then_some(x)).size_hint() }
/// ensures: ret == (0, Some(n as usize))
pub fn flattened(n: u8) -> (usize, Option<usize>) { Down(n).map(|x| x.checked_sub(3)).flatten().size_hint() }
/// ensures: ret == (0, Some(n as usize))
pub fn of_one_each(n: u8) -> (usize, Option<usize>) { Down(n).flat_map(|x| std::iter::once(x)).size_hint() }
/// ensures: ret == (0, None) || n == 0
pub fn of_any_number_each(n: u8) -> (usize, Option<usize>) { Down(n).flat_map(|x| Down(x)).size_hint() }
/// ensures: ret == (0, None) || n == 0
pub fn of_a_vec_each(n: u8) -> (usize, Option<usize>) { Down(n).flat_map(|x| vec![x]).size_hint() }
/// ensures: ret == (0, Some(n as usize))
pub fn of_an_array_of_one(n: u8) -> (usize, Option<usize>) { Down(n).flat_map(|x| [x].into_iter()).size_hint() }
/// ensures: ret == (0, None) || n == 0
pub fn of_some_cannot_prove_this(n: u8) -> (usize, Option<usize>) { Down(n).flat_map(|x| Some(x)).size_hint() }
/// ensures: n == 0 || ret == (0, Some(n as usize - 1))
pub fn after_the_first(n: u8) -> (usize, Option<usize>) { let mut it = Down(n).flat_map(|x| Some(x).into_iter().filter(|x| *x < 3)); if n <= 3 { it.next(); it.size_hint() } else { (0, Some(n as usize - 1)) } }
/// ensures: ret.0 == 0
pub fn of_an_array_of_two(n: u8) -> (usize, Option<usize>) { Down(n).flat_map(|x| [x, 1].into_iter()).size_hint() }
"#,
    );
}

/// The library may ask an iterator for its `fold` where it could ask for one item after the other,
/// so nothing is said where there is one that does something else.
#[test]
fn a_method_of_its_own_is_run_or_nothing_is_said() {
    sorted(
        r#"
pub struct Own(u32);
impl Iterator for Own {
    type Item = u32;
    fn next(&mut self) -> Option<u32> { if self.0 == 0 { None } else { self.0 -= 1; Some(self.0) } }
    fn fold<B, G: FnMut(B, u32) -> B>(self, a: B, mut f: G) -> B { f(a, 77) }
    fn nth(&mut self, n: usize) -> Option<u32> { self.0 = 0; Some(n as u32) }
}
/// ensures: ret == 77
pub fn its_fold(n: u32) -> u32 { Own(n).fold(0, |a, x| a + x) }
/// ensures: ret == 78
pub fn its_fold_cannot_prove_this(n: u32) -> u32 { Own(n).fold(0, |a, x| a + x) }
/// ensures: ret == Some(4)
pub fn its_nth(n: u32) -> Option<u32> { Own(n).nth(4) }
/// ensures: ret == 77
pub fn through_another_is_not_known(n: u32) -> u32 { Own(n).map(|x| x).fold(0, |a, x| a + x) }
/// ensures: ret == n as usize
pub fn counted_is_not_known(n: u32) -> usize { Own(n).count() }
/// ensures: ret == n
pub fn by_items(n: u32) -> u32 { let mut k = 0; let mut it = Own(n); while let Some(_) = it.next() { k += 1; } k }
"#,
    );
}

/// An iterator can go on after it gave nothing, and what `take` or `enumerate` counted until then
/// depends on which method of it the library asks for. `skip_while` asks for `find`, which does not
/// count the end.
#[test]
fn what_is_counted_at_an_end_that_is_none_is_open() {
    sorted(
        r#"
/// Gives nothing at each third number, and goes on.
#[derive(Clone)]
pub struct Again(u8);
impl Iterator for Again {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.0 > 6 { return None; }
        self.0 += 1;
        if self.0 % 3 == 0 { None } else { Some(self.0) }
    }
}
#[derive(Clone)]
pub struct Down(u8);
impl Iterator for Down {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { if self.0 == 0 { None } else { self.0 -= 1; Some(self.0) } }
}
impl std::iter::FusedIterator for Down {}
/// ensures: ret == 0
pub fn asked_again_is_not_known() -> usize {
    let mut it = Again(2).take(1).skip_while(|x| *x < 3);
    let _ = it.next();
    it.count()
}
/// ensures: ret == 1
pub fn asked_again_is_not_known_either_is_not_known() -> usize {
    let mut it = Again(2).take(1).skip_while(|x| *x < 3);
    let _ = it.next();
    it.count()
}
/// ensures: ret <= 1
pub fn no_more_than_there_are() -> usize {
    let mut it = Again(2).take(1).skip_while(|x| *x < 3);
    let _ = it.next();
    it.count()
}
/// ensures: ret == Some((2, 4))
pub fn counted_is_not_known() -> Option<(usize, u8)> {
    let mut it = Again(0).enumerate();
    let _ = it.nth(5);
    it.next()
}
/// ensures: ret.unwrap().1 == 4
pub fn what_comes_then() -> Option<(usize, u8)> {
    let mut it = Again(0).enumerate();
    let _ = it.nth(5);
    it.next()
}
/// ensures: ret == Some((2, 5))
pub fn counted_on() -> Option<(usize, u8)> {
    let mut it = Again(3).enumerate();
    let _ = it.nth(1);
    it.by_ref().next();
    let mut it = Down(8).enumerate();
    let _ = it.nth(1);
    it.next()
}
/// ensures: ret.is_none()
pub fn in_steps_is_not_known() -> Option<u8> {
    Again(2).step_by(2).nth(1)
}
/// ensures: ret == Some(5)
pub fn in_steps_too_is_not_known() -> Option<u8> {
    Again(2).step_by(2).nth(1)
}
/// ensures: ret == Some(3)
pub fn in_steps() -> Option<u8> {
    let mut it = Down(6).step_by(2);
    it.next();
    it.next()
}
/// ensures: ret.0.is_none() && ret.1.is_none()
pub fn over_is_over(n: u8) -> (Option<u8>, Option<u8>) {
    let mut it = Down(n % 4).take(4);
    while let Some(_) = it.next() {}
    (it.next(), it.next())
}
/// ensures: ret == 2
pub fn over_cannot_prove_this(n: u8) -> usize {
    let mut it = Down(n % 4).take(4);
    it.next();
    it.count()
}
"#,
    );
}

/// What a loop in the library takes is counted like one in the crate: a step for each round and
/// for each call of a function of the crate.
#[test]
fn the_steps_of_the_library_are_linear_or_not() {
    if rustc().is_none() {
        return;
    }
    let functions = r#"
pub fn count(s: &[u8]) -> usize { Rest(s).count() }
pub fn adapted(s: &[u8]) -> u8 {
    Rest(s).map(|x| x / 2).filter(|x| *x > 3).fold(0, |a, x| a ^ x)
}
pub fn collected(s: &[u8]) -> Vec<u8> { Rest(s).collect() }
pub fn few(s: &[u8]) -> u8 { let mut t = 0; for x in Rest(s).step_by(3).take(9) { t ^= x; } t }
pub fn pairs(s: &[u8]) -> usize { s.iter().flat_map(|x| [*x, 1]).count() }
pub fn by_hand(n: u32) -> u32 {
    let (mut i, mut j, mut t) = (0, 0, 0u32);
    while i < n { if j < 4 { j += 1; t ^= i; } else { j = 0; i += 1; } }
    t
}
pub fn slow_each(s: &[u8]) -> u8 {
    Rest(s).map(|x| Rest(s).fold(x, |a, x| a ^ x)).fold(0, |a, x| a ^ x)
}
pub fn slow_pairs(s: &[u8]) -> usize { s.iter().flat_map(|_| s.iter()).count() }
"#;
    let files = Files::new(&[("f.rs", &format!("{ITERATORS}{functions}"))]);
    let opts = MirOptions { linear: true, all_functions: true, jobs: 4, ..probe_opts() };
    let report = files.verify("f.rs", &opts);
    for (name, o) in &report.outcomes {
        assert_eq!(o.is_verified(), !name.starts_with("slow"), "{name}: {o}");
    }
    assert!(report.outcomes.iter().filter(|(n, _)| n.starts_with("slow")).count() == 2, "{report}");
}
