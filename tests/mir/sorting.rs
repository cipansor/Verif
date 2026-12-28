//! Sorting any number of elements, and functions of the library that compare what a caller brings.
//!
//! The random ones sort what they are given, once or twice, and change it in between. They are run
//! on every short input and on some that are longer than a sort is followed for element by element.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, none_is_proved, rustc, sorted, sweep};

#[test]
fn a_sort_of_any_length_puts_its_elements_in_order() {
    sorted(
        r#"
/// ensures: (1..s.len()).all(|i| s[i - 1] <= s[i])
pub fn plain(s: &mut [u8]) { s.sort(); }
/// ensures: (1..s.len()).all(|i| s[i - 1] < s[i])
pub fn plain_cannot_prove_this(s: &mut [u8]) { s.sort(); }
/// ensures: s.is_sorted() && s.len() == old(s.len())
pub fn by_name(s: &mut Vec<char>) { s.sort_unstable(); }
/// ensures: old(s).iter().all(|x| s[0] <= *x)
pub fn least(s: &mut Vec<u32>) { s.sort(); }
/// ensures: old(s).iter().all(|x| s[0] < *x)
pub fn least_cannot_prove_this(s: &mut Vec<u32>) { s.sort(); }
/// requires: s.len() > 0
/// ensures: old(s).iter().all(|x| *x <= ret)
pub fn most(s: &mut [i16]) -> i16 { s.sort_unstable(); s[s.len() - 1] }
/// requires: s.len() > 0
/// ensures: old(s).iter().all(|x| *x <= ret)
pub fn most_cannot_prove_this(s: &mut [i16]) -> i16 { s.sort_unstable(); s[0] }
/// ensures: ret.is_none() || s.iter().any(|x| Some(*x) == ret)
pub fn second(s: &[u32]) -> Option<u32> { let mut v = s.to_vec(); v.sort(); v.get(1).copied() }
/// ensures: ret.is_none() || s.iter().any(|x| Some(*x) == ret)
pub fn second_cannot_prove_this(s: &[u32]) -> Option<u32> {
    let mut v = s.to_vec(); v.sort(); v.get(1).map(|x| x / 2)
}
/// requires: s.iter().all(|x| *x < 10)
/// ensures: s.iter().all(|x| *x < 10)
pub fn stays_small(s: &mut [i64]) { s.sort(); }
/// requires: s.iter().all(|x| *x < 10)
/// ensures: s.iter().all(|x| *x < 9)
pub fn stays_small_cannot_prove_this(s: &mut [i64]) { s.sort(); }
/// requires: s.iter().any(|x| *x == 7)
/// ensures: s.iter().any(|x| *x == 7)
pub fn is_still_there(s: &mut [u8]) { s.sort(); }
/// requires: s.iter().any(|x| *x == 7)
/// ensures: s.iter().any(|x| *x == 8)
pub fn is_still_there_cannot_prove_this(s: &mut [u8]) { s.sort(); }
/// ensures: true
pub fn widest_gap(s: &mut [u32]) -> u32 {
    s.sort();
    let mut most = 0;
    for i in 1..s.len() { most = most.max(s[i] - s[i - 1]); }
    most
}
/// ensures: true
pub fn widest_gap_cannot_prove_this(s: &mut [u32]) -> u32 {
    let mut most = 0;
    for i in 1..s.len() { most = most.max(s[i] - s[i - 1]); }
    most
}
/// ensures: match ret { Ok(i) => s[i] == x, Err(i) => i <= s.len() }
pub fn finds(s: &mut [u8], x: u8) -> Result<usize, usize> { s.sort(); s.binary_search(&x) }
/// ensures: match ret { Ok(i) => s[i] == x, Err(i) => i < s.len() }
pub fn finds_cannot_prove_this(s: &mut [u8], x: u8) -> Result<usize, usize> {
    s.sort(); s.binary_search(&x)
}
/// ensures: s[..s.len() / 2].is_sorted() && (s.is_empty() || s[s.len() - 1] == old(s[s.len() - 1]))
pub fn half(s: &mut Vec<u8>) { let n = s.len() / 2; s[..n].sort(); }
/// ensures: s.is_sorted()
pub fn half_cannot_prove_this(s: &mut Vec<u8>) { let n = s.len() / 2; s[..n].sort(); }
/// requires: s.len() >= 9
/// ensures: s[0] <= s[8]
pub fn long(s: &mut [u8]) { s.sort(); }
/// requires: s.len() == 9
/// ensures: s[0] < s[8]
pub fn long_is_not_known(s: &mut [u8]) { s.sort(); }
/// ensures: steps() <= 100 * s.len() + 100
pub fn how_long_is_not_known(s: &mut [u32]) { s.sort(); }
"#,
    );
}

#[test]
fn a_sort_of_any_length_goes_by_what_it_is_given() {
    sorted(
        r#"
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct P { pub a: u8, pub b: i32 }
/// ensures: (1..s.len()).all(|i| s[i - 1] <= s[i])
pub fn derived(s: &mut Vec<P>) { s.sort(); }
/// ensures: (1..s.len()).all(|i| s[i - 1].b <= s[i].b)
pub fn derived_cannot_prove_this(s: &mut Vec<P>) { s.sort(); }
/// ensures: (1..s.len()).all(|i| s[i - 1] >= s[i])
pub fn down(s: &mut [u8]) { s.sort_by(|a, b| b.cmp(a)); }
/// ensures: (1..s.len()).all(|i| s[i - 1] <= s[i])
pub fn down_cannot_prove_this(s: &mut [u8]) { s.sort_by(|a, b| b.cmp(a)); }
/// ensures: (1..s.len()).all(|i| s[i - 1].1 <= s[i].1)
pub fn by_key(s: &mut [(u8, u32)]) { s.sort_by_key(|x| x.1); }
/// ensures: (1..s.len()).all(|i| s[i - 1].0 <= s[i].0)
pub fn by_key_cannot_prove_this(s: &mut [(u8, u32)]) { s.sort_by_key(|x| x.1); }
/// requires: s.iter().all(|x| !x.is_nan())
/// ensures: (1..s.len()).all(|i| s[i - 1] <= s[i])
pub fn floats(s: &mut [f64]) { s.sort_by(|a, b| a.partial_cmp(b).unwrap()); }
/// requires: s.iter().all(|x| !x.is_nan())
/// ensures: (1..s.len()).all(|i| s[i - 1] < s[i])
pub fn floats_cannot_prove_this(s: &mut [f64]) { s.sort_by(|a, b| a.partial_cmp(b).unwrap()); }
/// ensures: true
pub fn with_nan_cannot_prove_this(s: &mut [f32]) { s.sort_by(|a, b| a.partial_cmp(b).unwrap()); }
/// ensures: s.len() == old(s.len())
pub fn in_their_total_order(s: &mut [f32]) { s.sort_by(|a, b| a.total_cmp(b)); }
/// ensures: true
pub fn in_no_order_is_not_known(s: &mut [f32]) {
    s.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
}
/// requires: s.iter().all(|x| *x != 0)
/// ensures: s.len() == old(s.len())
pub fn never_divides_by_zero(s: &mut [u8]) { s.sort_by_key(|x| 100 / *x); }
/// ensures: s.len() == old(s.len())
pub fn divides_by_zero_cannot_prove_this(s: &mut [u8]) { s.sort_by_key(|x| 100 / *x); }
/// ensures: s.len() == old(s.len())
pub fn texts(s: &mut Vec<String>) { s.sort(); }
/// ensures: true
pub fn what_was_in_a_box(mut s: Vec<Box<u8>>) -> Option<Box<u8>> { s.sort(); s.pop() }
"#,
    );
}

/// What two `&mut` lead to that a sort puts in another order is still two things.
#[test]
fn references_that_are_sorted_lead_to_where_they_did() {
    none_is_proved(
        r#"
/// ensures: ret == 5
pub fn first_cannot_prove_this(n: usize) -> u8 {
    let (mut a, mut b) = (5, 4);
    let mut t: Vec<&mut u8> = vec![&mut a, &mut b];
    t.truncate(n);
    t.sort();
    for x in t.iter_mut() { **x = 6; }
    a
}
/// ensures: ret == 6
pub fn either_cannot_prove_this(n: usize) -> u8 {
    let (mut a, mut b) = (5, 4);
    {
        let mut t: [&mut u8; 2] = [&mut a, &mut b];
        t[..n.min(2)].sort();
        **t.first_mut().unwrap() = 6;
    }
    a
}
/// ensures: ret == 1
pub fn counted_cannot_prove_this(mut s: Vec<std::rc::Rc<u8>>) -> usize {
    let r = std::rc::Rc::new(1);
    s.push(r.clone());
    s.sort();
    std::rc::Rc::strong_count(&r)
}
"#,
    );
}

/// How the elements compare is for whoever calls to say, and so nothing is said of the order.
#[test]
fn what_a_caller_compares_is_sorted_and_searched() {
    sorted(
        r#"
use std::cmp::Ordering;
/// ensures: true
pub fn greater<T: Ord>(a: T, b: T) -> T { std::cmp::max(a, b) }
/// ensures: true
pub fn less<T: Ord>(a: T, b: T) -> T { core::cmp::min(a, b) }
/// ensures: !ret || s.len() > 0
pub fn has<T: PartialEq>(s: &[T], x: &T) -> bool { s.contains(x) }
/// ensures: steps() <= 2 * s.len()
pub fn has_in_time<T: PartialEq>(s: &[T], x: &T) -> bool { s.contains(x) }
/// ensures: steps() < 2 * s.len()
pub fn has_in_time_cannot_prove_this<T: PartialEq>(s: &[T], x: &T) -> bool { s.contains(x) }
/// ensures: ret || s.len() > 0
pub fn has_is_not_known<T: PartialEq>(s: &[T], x: &T) -> bool { s.contains(x) }
/// ensures: (!ret || p.len() <= s.len()) && (ret || p.len() > 0)
pub fn starts<T: PartialEq>(s: &[T], p: &[T]) -> bool { s.starts_with(p) }
/// ensures: !ret || p.len() < s.len()
pub fn starts_is_not_known<T: PartialEq>(s: &[T], p: &[T]) -> bool { s.starts_with(p) }
/// ensures: ret || s.len() > 1
pub fn in_order<T: PartialOrd>(s: &[T]) -> bool { s.is_sorted() }
/// ensures: s.len() == old(s.len())
pub fn sort<T: Ord>(s: &mut Vec<T>) { s.sort(); }
/// ensures: s.len() != old(s.len())
pub fn sort_cannot_prove_this<T: Ord>(s: &mut Vec<T>) { s.sort(); }
/// requires: s.len() > 0
/// ensures: true
pub fn first<T: Ord + Clone>(s: &mut Vec<T>) -> T { s.sort_unstable(); s[0].clone() }
/// ensures: true
pub fn first_cannot_prove_this<T: Ord + Clone>(s: &mut Vec<T>) -> T { s.sort_unstable(); s[0].clone() }
/// ensures: s.len() == old(s.len())
pub fn sort_by<T, F: FnMut(&T, &T) -> Ordering>(s: &mut [T], f: F) { s.sort_by(f); }
/// ensures: s.len() == old(s.len())
pub fn sort_by_key<T, K: Ord, F: FnMut(&T) -> K>(s: &mut [T], f: F) { s.sort_by_key(f); }
/// ensures: s.len() == 0 || s[0] == old(s[0])
pub fn numbers_is_not_known(s: &mut [u8], f: impl FnMut(&u8, &u8) -> Ordering) { s.sort_by(f); }
/// ensures: steps() <= 18
pub fn sort_of_three<T: Ord>(s: &mut [T; 3]) { s.sort(); }
/// ensures: steps() <= 9
pub fn sort_of_three_is_not_known<T: Ord>(s: &mut [T; 3]) { s.sort(); }
/// ensures: steps() <= 2
pub fn sort_of_three_cannot_prove_this<T: Ord>(s: &mut [T; 3]) { s.sort(); }
/// ensures: steps() <= 54
pub fn by_key_of_three<K: Ord>(s: &mut [u8; 3], f: impl FnMut(&u8) -> K) { s.sort_by_key(f); }
/// ensures: steps() <= 27
pub fn by_key_of_three_is_not_known<K: Ord>(s: &mut [u8; 3], f: impl FnMut(&u8) -> K) {
    s.sort_by_key(f);
}
/// ensures: steps() <= 256
pub fn search_by_key<K: Ord>(s: &[u8], k: &K, f: impl FnMut(&u8) -> K) -> bool {
    s.binary_search_by_key(k, f).is_ok()
}
/// ensures: steps() <= 128
pub fn search_by_key_cannot_prove_this<K: Ord>(s: &[u8], k: &K, f: impl FnMut(&u8) -> K) -> bool {
    s.binary_search_by_key(k, f).is_ok()
}
/// ensures: steps() <= s.len()
pub fn sort_of_any_is_not_known<T: Ord>(s: &mut [T]) { s.sort(); }
/// ensures: true
pub fn search<T: Ord>(s: &[T], x: &T) -> bool { s.binary_search(x).is_ok() }
/// ensures: match ret { Ok(i) => i < s.len(), Err(i) => i <= s.len() }
pub fn search_is_not_known<T: Ord>(s: &[T], x: &T) -> Result<usize, usize> { s.binary_search(x) }
/// ensures: true
pub fn pairs<T: Ord>(s: &mut [(u32, Option<T>)]) { s.sort(); }
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct W<T>(pub T, pub u8);
/// ensures: true
pub fn derived<T: Ord>(s: &mut Vec<W<T>>) { s.sort(); }
pub struct Own<T>(pub T);
impl<T: Ord> PartialEq for Own<T> { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }
impl<T: Ord> Eq for Own<T> {}
impl<T: Ord> PartialOrd for Own<T> { fn partial_cmp(&self, o: &Self) -> Option<Ordering> { Some(self.cmp(o)) } }
impl<T: Ord> Ord for Own<T> { fn cmp(&self, o: &Self) -> Ordering { o.0.cmp(&self.0) } }
/// ensures: true
pub fn by_code_of_the_crate_is_not_known<T: Ord>(s: &mut Vec<Own<T>>) { s.sort(); }
/// ensures: true
pub fn the_most<T: Ord + Copy>(s: &[T]) -> Option<T> { s.iter().copied().max() }
/// ensures: ret.is_some() == (s.len() > 0)
pub fn the_most_of_some<T: Ord>(s: &[T]) -> Option<&T> { s.iter().max() }
/// ensures: ret.is_some()
pub fn the_most_of_some_is_not_known<T: Ord>(s: &[T]) -> Option<&T> { s.iter().max() }
"#,
    );
}

/// What compares the elements gets each of them, and a cell can be written through a `&`.
#[test]
fn what_compares_elements_can_change_what_is_in_them() {
    sorted(
        r#"
use std::{cell::Cell, cmp::Ordering};
/// ensures: ret == 5
pub fn key_is_not_known<K: Ord>(f: impl FnMut(&&Cell<u8>) -> K) -> u8 {
    let c = Cell::new(5);
    { let mut v = vec![&c]; v.push(&c); v.sort_by_key(f); }
    c.get()
}
/// ensures: ret == 5
pub fn by_is_not_known(f: impl FnMut(&&Cell<u8>, &&Cell<u8>) -> Ordering) -> u8 {
    let (c, d) = (Cell::new(5), Cell::new(1));
    { let mut v = vec![&c, &d]; v.sort_by(f); }
    c.get()
}
/// ensures: ret == 5
pub fn point_is_not_known(f: impl FnMut(&&Cell<u8>) -> bool) -> u8 {
    let c = Cell::new(5);
    { let v = vec![&c]; v.partition_point(f); }
    c.get()
}
/// ensures: ret == 5
pub fn search_is_not_known(f: impl FnMut(&&Cell<u8>) -> Ordering) -> u8 {
    let c = Cell::new(5);
    { let v = vec![&c]; let _ = v.binary_search_by(f); }
    c.get()
}
/// ensures: ret == 5
pub fn another(f: impl FnMut(&u8) -> u8) -> u8 {
    let c = Cell::new(5);
    { let mut v = vec![1u8, 2]; v.sort_by_key(f); }
    c.get()
}
/// ensures: s.len() == old(s.len())
pub fn of_the_caller(s: &mut [Cell<u8>], f: impl FnMut(&Cell<u8>) -> u8) { s.sort_by_key(f); }
"#,
    );
}

const DO: [&str; 18] = [
    "v.sort();",
    "v.sort();",
    "v.sort_unstable();",
    "v.sort_by(|a, b| b.cmp(a));",
    "v.sort_unstable_by(|a, b| b.cmp(a));",
    "v.sort_by_key(|x| *x % 2);",
    "v.sort_by_key(|x| 2 - *x);",
    "v.sort_unstable_by_key(|x| *x ^ 1);",
    "v.sort_by(|a, b| (a / 2).cmp(&(b / 2)).then(b.cmp(a)));",
    "v.push(1);",
    "v.pop();",
    "v.reverse();",
    "v.truncate(3);",
    "{ let n = v.len() / 2; v[..n].sort(); }",
    "{ let n = v.len() / 2; v[n..].sort(); }",
    "if let Some(x) = v.first_mut() { *x = 2 - *x; }",
    "if let [.., x] = &mut v[..] { *x = 0; }",
    "if v.len() > 9 { v.sort(); }",
];

const SAYS: [&str; 26] = [
    "ret.len() == s.len()",
    "ret.len() >= s.len()",
    "ret.is_sorted()",
    "(1..ret.len()).all(|i| ret[i - 1] <= ret[i])",
    "(1..ret.len()).all(|i| ret[i - 1] < ret[i])",
    "(1..ret.len()).all(|i| ret[i - 1] >= ret[i])",
    "(1..ret.len()).all(|i| ret[i - 1] % 2 <= ret[i] % 2)",
    "(1..ret.len()).all(|i| ret[i - 1] / 2 <= ret[i] / 2)",
    "ret.is_empty() || s.iter().all(|x| ret[0] <= *x)",
    "ret.is_empty() || s.iter().all(|x| *x <= ret[ret.len() - 1])",
    "ret.is_empty() || s.iter().all(|x| ret[0] < *x)",
    "ret.is_empty() || s.iter().any(|x| *x == ret[0])",
    "ret.is_empty() || s.iter().any(|x| *x == ret[ret.len() - 1])",
    "s.is_empty() || ret.iter().any(|x| *x == s[0])",
    "s.is_empty() || ret.iter().any(|x| *x == s[s.len() - 1])",
    "ret.iter().all(|x| *x <= 2)",
    "ret.iter().all(|x| *x != 1)",
    "ret.is_empty() || ret[0] == s[0]",
    "ret.len() < 2 || ret[0] <= ret[1]",
    "ret.len() < 2 || ret[0] >= ret[ret.len() - 1]",
    "ret.len() < 10 || ret[3] <= ret[8]",
    "ret.len() < 10 || ret[4] == ret[9]",
    "s.iter().any(|x| *x == 1) || !ret.iter().any(|x| *x == 1)",
    "!s.iter().any(|x| *x == 2) || ret.iter().any(|x| *x == 2)",
    "ret.binary_search(&1).is_ok() == ret.contains(&1)",
    "ret.len() <= 18",
];

/// The inputs: everything that is short, and some that are longer than is followed one by one.
const INPUTS: &str = "fn holds(f: fn(&[u8]) -> Vec<u8>, says: fn(&[u8], &[u8]) -> bool) -> bool {
    let mut all: Vec<Vec<u8>> = vec![vec![]];
    let mut i = 0;
    while all[i].len() < 5 {
        for x in 0..3 { let mut v = all[i].clone(); v.push(x); all.push(v); }
        i += 1;
    }
    let mut x = 1u32;
    for n in 0..1500 {
        let v = (0..6 + n % 13).map(|_| {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            match (n / 13 % 4, x >> 24) { (k, 0..200) => (k % 3) as u8, (_, y) => (y % 3) as u8 }
        });
        all.push(v.collect());
    }
    all.iter().all(|s| std::panic::catch_unwind(|| says(s, &f(s))).unwrap_or(false))
}
";

struct Program {
    body: String,
    says: &'static str,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let mut body = String::from("let mut v = s.to_vec();");
        for _ in 0..1 + dice.roll(3) {
            body += &format!(" {}", dice.pick(&DO));
        }
        Program { body: body + " v", says: dice.pick(&SAYS) }
    }

    fn text(&self, i: usize) -> String {
        format!("pub fn f{i}(s: &[u8]) -> Vec<u8> {{ {} }}\n", self.body)
    }

    fn checked(&self, i: usize) -> String {
        let what = "s.len() < 19 && s.iter().all(|x| *x < 3)";
        format!("/// requires: {what}\n/// ensures: {}\n{}", self.says, self.text(i))
    }
}

#[test]
fn random_elements_are_sorted_as_they_are() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-sorting-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run: Vec<String> = programs.iter().enumerate().map(|(i, p)| p.text(i)).collect();
    let rows = compile_and_run(&rustc, &dir, INPUTS, &run, |i| {
        format!("print!(\"{{}}\", holds(f{i}, |s, ret| {}));\n", programs[i].says)
    });
    assert_eq!(rows.len(), programs.len(), "all of them compile");

    let (mut text, mut wanted) = (String::new(), Vec::new());
    for (&i, row) in &rows {
        text += &programs[i].checked(i);
        wanted.push((format!("f{i}"), i, row == "true"));
    }
    agrees(&dir, &text, &wanted, |i| programs[i].checked(i));
}
