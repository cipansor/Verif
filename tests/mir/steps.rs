//! `steps:`, a bound on how long a function runs, and what is found out about loops that
//! nothing is written over.
//!
//! What must not be proved is as much of this as what must: time is easily hidden, in a call
//! of the library, in a closure, or in what happens at the end of a scope.

use crate::support::{Files, SPEC, none_is_proved, probe_opts, rustc, sorted, told_apart};
use verif::mir::verify::{FnOutcome, MirOptions};

/// What verif says of each function of a source, or nothing without a compiler.
fn said(source: &str) -> Vec<(String, FnOutcome)> {
    if rustc().is_none() {
        return Vec::new();
    }
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    // Some of these would be followed for minutes.
    let time_budget = Some(std::time::Duration::from_secs(10));
    files.verify("f.rs", &MirOptions { jobs: 4, time_budget, ..probe_opts() }).outcomes
}

/// Every one of these is said to be linear, or less, and none is.
fn none_is_linear(source: &str) {
    for (name, o) in said(source) {
        assert!(!name.starts_with("slow") || !o.is_verified(), "`{name}` is not so fast: {o}");
    }
}

#[test]
fn a_bound_on_the_steps_is_proved_and_a_lower_one_is_not() {
    told_apart(
        r#"
spec! { steps: s.len() + 3 }
pub fn total(s: &[u32]) -> u32 {
    let mut t = 0u32;
    spec! { invariant: i <= s.len(), variant: s.len() - i }
    for i in 0..s.len() { t = t.wrapping_add(s[i]); }
    t
}

spec! { steps: s.len() - 1 }
pub fn total_cannot_prove_this(s: &[u32]) -> u32 {
    let mut t = 0u32;
    spec! { invariant: i <= s.len(), variant: s.len() - i }
    for i in 0..s.len() { t = t.wrapping_add(s[i]); }
    t
}

spec! { steps: 2 * s.len() + 10 }
pub fn pairs_cannot_prove_this(s: &[u32]) -> u32 {
    let mut t = 0u32;
    spec! { invariant: true }
    for x in s {
        spec! { invariant: true }
        for y in s { t = t.wrapping_add(*x ^ *y); }
    }
    t
}

// One loop in another, and each element is still looked at once.
spec! { steps: 2 * s.len() }
pub fn runs(s: &[u8]) -> usize {
    let (mut i, mut n) = (0, 0usize);
    spec! { invariant: i <= s.len(), variant: s.len() - i }
    while i < s.len() {
        let x = s[i];
        i += 1;
        spec! { invariant: i <= s.len(), variant: s.len() - i }
        while i < s.len() && s[i] == x { i += 1; }
        n = n.wrapping_add(1);
    }
    n
}

spec! { requires: a.len() <= 1000000, steps: a.len() + b.len() }
pub fn merged(a: &[u32], b: &[u32]) -> usize {
    let (mut i, mut j) = (0, 0);
    spec! {
        invariant: i <= a.len() && j <= b.len(),
        invariant: steps() <= i + j,
        variant: a.len() - i + (b.len() - j),
    }
    while i < a.len() && j < b.len() { if a[i] < b[j] { i += 1; } else { j += 1; } }
    i
}

spec! { requires: s.len() <= 1000, steps: s.len() * s.len() + 3 * s.len() + 4 }
pub fn unique(s: &[u32]) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::new();
    spec! {
        invariant: i <= s.len() && v.len() <= i,
        invariant: steps() <= i * s.len() + i,
    }
    for i in 0..s.len() { if !v.contains(&s[i]) { v.push(s[i]); } }
    v
}

spec! { decreases: n, steps: n as usize + 1, ensures: ret == 0 }
pub fn down(n: u32) -> u32 { if n == 0 { 0 } else { down(n - 1) } }

spec! { decreases: n, steps: 5, ensures: ret == 0 }
pub fn down_cannot_prove_this(n: u32) -> u32 {
    if n == 0 { 0 } else { down_cannot_prove_this(n - 1) }
}

spec! { steps: 32 }
pub fn log2(n: u32) -> u32 {
    let (mut n, mut k) = (n, 0u32);
    spec! {
        invariant: k <= 32 && (n as u64) < (1u64 << (32 - k)),
        invariant: steps() <= k as usize,
        variant: n,
    }
    while n > 0 { n /= 2; k += 1; }
    k
}

spec! { requires: n <= 40, steps: 3 * n as usize + 3 }
pub fn fib_cannot_prove_this(n: u32) -> u64 {
    if n < 2 { n as u64 } else { fib_cannot_prove_this(n - 1) + fib_cannot_prove_this(n - 2) }
}

spec! { ensures: steps() == s.len() }
pub fn exactly(s: &[u8]) -> bool { s.contains(&3) }

spec! { steps: if s.len() > 3 { s.len() } else { 3 } }
pub fn at_least_three(s: &[u8]) -> bool { s.contains(&3) }
"#,
    );
}

/// Both sides are counted in more bits than a number of steps has.
#[test]
fn a_bound_does_not_wrap_around() {
    told_apart(
        r#"
spec! { steps: s.len() * s.len() }
pub fn square(s: &[u8]) -> bool { s.contains(&3) }

spec! { steps: s.len() * 4611686018427387904 }
pub fn many(s: &[u8]) -> bool { s.contains(&3) }

// Taken at 0, the difference is no number of steps.
spec! { steps: n - 1 }
pub fn below_cannot_prove_this(n: u32) -> u32 { n }
"#,
    );
}

#[test]
fn the_time_that_a_call_hides_is_counted() {
    none_is_linear(
        r#"
fn help(s: &[u32]) -> u32 { let mut t = 0; for x in s { t ^= *x; } t }
fn plain(n: u32) -> u32 { n ^ 1 }

spec! { steps: 5 * s.len() + 9 }
pub fn slow_callee(s: &[u32]) -> u32 { let mut t = 0u32; for _ in s { t ^= help(s); } t }

spec! { steps: 5 * s.len() + 9 }
pub fn slow_closure(s: &[u32]) -> u32 {
    let f = |x: &u32| { let mut t = *x; for y in s { t ^= *y; } t };
    let mut t = 0;
    for x in s { t ^= f(x); }
    t
}

spec! { steps: 5 * s.len() + 9 }
pub fn slow_count(s: &[u32]) -> usize {
    let mut n = 0usize;
    for x in s { n = n.wrapping_add(s.iter().filter(|y| *y == x).count()); }
    n
}

spec! { steps: 5 * s.len() + 9 }
pub fn slow_map(s: &[u32]) -> usize {
    s.iter().map(|x| s.iter().filter(|y| *y == x).count()).fold(0usize, |a, b| a.wrapping_add(b))
}

spec! { steps: 5 * s.len() + 9 }
pub fn slow_seen(s: &[u32]) -> usize {
    let mut n = 0;
    for i in 0..s.len() { if s[..i].contains(&s[i]) { n += 1; } }
    n
}

spec! { steps: 5 * s.len() + 9 }
pub fn slow_clones(s: &Vec<u8>) -> usize {
    let mut n = 0usize;
    for _ in 0..s.len() { let t = s.clone(); n = n.wrapping_add(t.len()); }
    n
}

spec! { steps: 5 * s.len() + 9 }
pub fn slow_eq(s: &[u8], t: &[u8]) -> usize {
    let mut n = 0usize;
    for _ in 0..s.len() { if s == t { n += 1; } }
    n
}

spec! { steps: 5 * v.len() + 9 }
pub fn slow_front(v: &mut Vec<u8>) { while !v.is_empty() { v.remove(0); } }

spec! { steps: 4 * s.len() + 4 }
pub fn slow_insert(s: &[u32]) -> Vec<u32> {
    let mut v = Vec::new();
    for i in 0..s.len() { v.insert(0, s[i]); }
    v
}

spec! { steps: 2 * s.len() + 5 }
pub fn slow_back(s: &[u8]) -> usize {
    let (mut i, mut k) = (0, 0usize);
    while i < s.len() {
        let mut j = i;
        while j > 0 && s[j] == s[i] { j -= 1; }
        i += 1;
        k = k.wrapping_add(j);
    }
    k
}

spec! { steps: 2 * n as usize + 5 }
pub fn slow_again(n: u32) -> u32 {
    let (mut i, mut r) = (0u32, 0u32);
    while i < n { i += 1; if i == n && r < 5 { r += 1; i = 0; } }
    r
}

spec! { steps: 0 }
pub fn slow_call(n: u32) -> u32 { plain(n) }

spec! { steps: 3 }
pub fn slow_zeros(n: usize) -> usize { let v = vec![0u8; n & 0xffff]; v.len() }

spec! { steps: 3 }
pub fn slow_array<const N: usize>() -> usize { let v = [0u8; N]; v.len() }

spec! { steps: 1 }
pub fn slow_equal(a: &[u8], b: &[u8]) -> bool { a == b }

spec! { steps: 3 }
pub fn slow_copy(v: &mut Vec<u8>, s: &[u8]) { v.extend_from_slice(s); }

spec! { steps: 3 }
pub fn slow_extend(v: &mut Vec<u8>, s: &[u8]) { v.extend(s.iter().map(|x| x ^ 1)); }

spec! { steps: 3 }
pub fn slow_collect(s: &[u8]) -> Vec<u8> { s.iter().map(|x| x ^ 1).collect() }

spec! { steps: 3 }
pub fn slow_text(s: &str) -> String { let mut t = String::new(); t.push_str(s); t }

spec! { steps: 10 }
pub fn slow_option(o: Option<Vec<u8>>) -> usize {
    o.map(|v| v.iter().filter(|x| **x == 0).count()).unwrap_or(0)
}

spec! { steps: 1000 }
pub fn slow_format(n: &str) -> String { format!("{n}x") }

spec! { steps: 1000 }
pub fn slow_forever(n: u32) -> u32 {
    let mut k = n;
    loop { if k == 7 { return k; } k = k.wrapping_mul(3); }
}
"#,
    );
}

/// An iterator that looks for its next item goes over all that are in front of it, whether they
/// were all looked at beforehand or not.
#[test]
fn what_an_iterator_leaves_out_takes_time() {
    told_apart(
        r#"
spec! { requires: xs.len() == 12, steps: 24 }
pub fn next(xs: &[u8]) -> bool { xs.iter().filter(|x| **x > 5).next().is_some() }
spec! { requires: xs.len() == 12, steps: 23 }
pub fn next_cannot_prove_this(xs: &[u8]) -> bool { xs.iter().filter(|x| **x > 5).next().is_some() }

spec! { requires: xs.len() == 12, steps: 24 }
pub fn nth(xs: &[u8]) -> bool { xs.iter().filter(|x| **x > 5).nth(1).is_some() }
spec! { requires: xs.len() == 12, steps: 23 }
pub fn nth_cannot_prove_this(xs: &[u8]) -> bool { xs.iter().filter(|x| **x > 5).nth(1).is_some() }

spec! { requires: xs.len() == 12 && xs[0] > 5 && xs[1] > 5, steps: 4 }
pub fn two(xs: &[u8]) { let mut i = xs.iter().filter(|x| **x > 5); i.next(); i.next(); }
spec! { requires: xs.len() == 12 && xs[0] > 5 && xs[1] > 5, steps: 3 }
pub fn two_cannot_prove_this(xs: &[u8]) {
    let mut i = xs.iter().filter(|x| **x > 5);
    i.next();
    i.next();
}

spec! { requires: xs.len() == 12 && xs[11] > 5 && xs[9] > 5 && xs[10] == 0, steps: 6 }
pub fn back(xs: &[u8]) { let mut i = xs.iter().filter(|x| **x > 5); i.next_back(); i.next_back(); }
spec! { requires: xs.len() == 12 && xs[11] > 5 && xs[9] > 5 && xs[10] == 0, steps: 5 }
pub fn back_cannot_prove_this(xs: &[u8]) {
    let mut i = xs.iter().filter(|x| **x > 5);
    i.next_back();
    i.next_back();
}

// None is looked at twice.
spec! { requires: xs.len() == 12, steps: 24 }
pub fn ends(xs: &[u8]) {
    let mut i = xs.iter().filter(|x| **x > 5);
    i.next();
    i.next_back();
    i.next();
}
spec! { requires: xs.len() == 12, steps: 23 }
pub fn ends_cannot_prove_this(xs: &[u8]) {
    let mut i = xs.iter().filter(|x| **x > 5);
    i.next();
    i.next_back();
    i.next();
}

// A slice gets behind any number of elements at once, and a closure is asked about each.
spec! { requires: xs.len() == 40, steps: 5 }
pub fn step(xs: &[u8]) -> Option<&u8> { let mut i = xs.iter().step_by(20); i.next(); i.next() }
spec! { requires: xs.len() == 40, steps: 5 }
pub fn step_cannot_prove_this(xs: &[u8]) -> Option<&u8> {
    let mut i = xs.iter().map(|x| x).step_by(20);
    i.next();
    i.next()
}

spec! { requires: xs.len() <= 40 && ys.len() <= 3, steps: 90 }
pub fn pairs(xs: &[u8], ys: &[u8]) -> usize { xs.iter().filter(|x| **x > 5).zip(ys).count() }
spec! { requires: xs.len() <= 40 && ys.len() <= 3, steps: 9 }
pub fn pairs_cannot_prove_this(xs: &[u8], ys: &[u8]) -> usize {
    xs.iter().filter(|x| **x > 5).zip(ys).count()
}
"#,
    );
}

/// So is that of a `Drop` of the crate, which nothing in the text shows.
#[test]
fn the_time_at_the_end_of_a_scope_is_counted() {
    none_is_linear(
        r#"
pub struct Slow(Vec<u8>);
impl Drop for Slow {
    fn drop(&mut self) { let mut t = 0u8; for x in &self.0 { t ^= *x; } }
}

spec! { steps: 3 }
pub fn slow_own(v: Slow) -> usize { v.0.len() }

spec! { steps: 3 }
pub fn slow_strings(v: Vec<String>) -> usize { v.len() }

spec! { steps: 5 * v.len() + 9 }
pub fn slow_nested(v: Vec<Vec<String>>) -> usize { let n = v.len(); drop(v); n }
"#,
    );
    told_apart(
        r#"
spec! { steps: 0 }
pub fn bytes(v: Vec<u8>) -> usize { v.len() }

spec! { steps: 0 }
pub fn strings_cannot_prove_this(v: Vec<String>) -> usize { v.len() }
"#,
    );
}

/// Who is given something by value drops it, or somebody else does: each of these throws away what
/// is in `v` somewhere in the library, which shows it nowhere.
#[test]
fn what_the_library_throws_away_takes_time() {
    none_is_proved(
        r#"
fn once<F: FnOnce() -> usize>(f: F) -> usize { f() }

/// steps: 20
pub fn by_a_closure(v: Vec<String>) -> usize { let f = move |x| x ^ v.len(); f(1) }

/// steps: 20
pub fn by_who_calls_it(v: Vec<String>) -> usize { once(move || v.len()) }

/// steps: 20
pub fn by_one_not_called(v: Vec<String>, o: Option<u8>) -> usize {
    o.map_or(0, move |x| x as usize ^ v.len())
}

/// steps: 20
pub fn by_a_box(v: Vec<String>) -> usize {
    let f: Box<dyn Fn() -> usize> = Box::new(move || v.len());
    f()
}

/// steps: 20
pub fn by_an_iterator(v: Vec<String>) -> usize { v.into_iter().take(1).count() }

/// steps: 20
pub fn by_a_shorter_one(v: Vec<String>, w: [u8; 2]) -> usize { v.into_iter().zip(w).count() }

/// steps: 20
pub fn from_the_other_end(v: Vec<String>) -> usize {
    let mut n = 0;
    for s in v.into_iter().take(1).rev() { n ^= s.len(); }
    n
}

/// requires: v.len() <= 40
/// steps: 20
pub fn those_between(v: Vec<String>) -> usize {
    let mut n = 0;
    for s in v.into_iter().step_by(20) { n ^= s.len(); }
    n
}

/// steps: 20
pub fn by_an_iterators_closure(v: Vec<String>) -> usize {
    (0..3usize).map(move |x| x ^ v.len()).fold(0, |a, x| a ^ x)
}

/// steps: 20
pub fn by_an_option(v: Vec<String>, o: Option<u8>) -> Result<u8, Vec<String>> { o.ok_or(v) }

/// steps: 20
pub fn by_a_bool(v: Vec<String>, b: bool) -> Option<Vec<String>> { b.then_some(v) }

/// steps: 20
pub fn by_an_error(v: Vec<String>, r: Result<u8, u8>) -> Result<Vec<String>, u8> { r.and(Ok(v)) }

/// steps: 20
pub fn pushed_in_there() {
    let mut w: Vec<String> = Vec::new();
    (0..3usize).for_each(move |_| {
        w.extend([String::new(), String::new(), String::new(), String::new()]);
        w.push(String::new());
        w.push(String::new());
        w.push(String::new());
    });
}

/// steps: 4 * v.len() + 20
pub fn with_all_in_it(v: Vec<Vec<String>>) -> usize { v.into_iter().count() }

/// steps: 4 * v.len() + 20
pub fn those_left_out(v: Vec<Vec<String>>) -> Vec<Vec<String>> {
    v.into_iter().filter(|x| x.len() == 1).collect()
}

/// steps: 4 * v.len() + 20
pub fn all_but_the_last(v: Vec<Vec<String>>) -> Option<Vec<String>> { v.into_iter().last() }
"#,
    );
    told_apart(
        r#"
fn go<F: Fn(usize) -> usize>(f: F) -> usize { f(1) }

/// steps: v.len() + 2
pub fn a_closure(v: Vec<String>) -> usize { go(move |x| x ^ v.len()) }

/// steps: v.len() + 1
pub fn a_closure_cannot_prove_this(v: Vec<String>) -> usize { go(move |x| x ^ v.len()) }

/// steps: v.len()
pub fn some(v: Vec<String>) -> Vec<String> { v.into_iter().take(3).collect() }

/// steps: v.len() - 1
/// requires: v.len() > 0
pub fn some_cannot_prove_this(v: Vec<String>) -> Vec<String> { v.into_iter().take(3).collect() }

/// steps: if o.is_some() { v.len() } else { 0 }
pub fn an_error(v: Vec<String>, o: Option<u8>) -> Result<u8, Vec<String>> { o.ok_or(v) }

/// steps: if o.is_some() { 0 } else { v.len() }
pub fn an_error_cannot_prove_this(v: Vec<String>, o: Option<u8>) -> Result<u8, Vec<String>> {
    o.ok_or(v)
}

/// steps: v.len() + 5
pub fn in_two(v: Vec<Vec<u8>>, w: [u8; 2]) -> usize { v.into_iter().zip(w).count() }

/// steps: v.len() - 1
/// requires: v.len() > 2
pub fn in_two_cannot_prove_this(v: Vec<Vec<u8>>, w: [u8; 2]) -> usize {
    v.into_iter().zip(w).count()
}

/// steps: 3 * v.len() + 4
pub fn each_calls(v: &[Option<u8>]) -> usize {
    v.iter().fold(0, |a, x| a ^ x.map_or(0, |x| x as usize))
}

/// steps: 2 * v.len() + 4
pub fn each_calls_cannot_prove_this(v: &[Option<u8>]) -> usize {
    v.iter().fold(0, |a, x| a ^ x.map_or(0, |x| x as usize))
}
"#,
    );
}

/// The steps of a function that is only known by its contract are those that it says.
#[test]
fn the_steps_of_a_call_are_what_its_contract_says() {
    told_apart(
        r#"
pub trait Find {
    spec! { steps: s.len() + 1, ensures: true }
    fn look(&self, s: &[u8]) -> bool;
}
pub struct Fast;
impl Find for Fast {
    fn look(&self, s: &[u8]) -> bool { let mut t = false; for x in s { t |= *x == 3; } t }
}

spec! { steps: s.len() + 2 }
pub fn ask<F: Find>(f: &F, s: &[u8]) -> bool { f.look(s) }

spec! { steps: s.len() + 1 }
pub fn ask_cannot_prove_this<F: Find>(f: &F, s: &[u8]) -> bool { f.look(s) }

unsafe extern "C" { spec! { steps: n + 1, ensures: true } safe fn outside(n: usize) -> usize; }

spec! { requires: n < 1000, steps: n + 2 }
pub fn declared(n: usize) -> usize { outside(n) }

spec! { requires: n < 1000, steps: n + 1 }
pub fn declared_cannot_prove_this(n: usize) -> usize { outside(n) }
"#,
    );
    none_is_linear(
        r#"
pub trait Find {
    spec! { steps: s.len() + 1, ensures: true }
    fn look(&self, s: &[u8]) -> bool;
}
pub struct Slow;
impl Find for Slow {
    fn look(&self, s: &[u8]) -> bool {
        let mut t = false;
        for x in s { for y in s { t |= x == y; } }
        t
    }
}
"#,
    );
    // Of one that says nothing of it a call is one step, if it is for others to say more.
    let quiet = r#"
pub trait Quiet {
    spec! { ensures: true }
    fn look(&self, s: &[u8]) -> bool;
    spec! { ensures: true }
    fn all(&self, s: &[u8]) -> bool { let mut t = true; for i in 0..s.len() { t &= self.look(&s[i..]); } t }
}
unsafe extern "C" { spec! { ensures: true } safe fn outside(n: usize) -> usize; }

spec! { steps: 1 }
pub fn brought<F: Quiet>(f: &F, s: &[u8]) -> bool { f.look(s) }

spec! { steps: 1000 }
pub fn given<F: Quiet>(f: &F, s: &[u8]) -> bool { f.all(s) }

spec! { steps: 1000 }
pub fn untold(n: usize) -> usize { outside(n) }
"#;
    for (name, o) in said(quiet) {
        let is_one = name == "brought" && o.is_verified();
        let is_open = matches!(o, FnOutcome::Incomplete { .. });
        assert!(is_one || is_open || name.contains("all"), "`{name}`: {o}");
    }
}

/// What a number of steps cannot be asked is refused, and not given a meaning.
#[test]
fn where_there_is_no_number_of_steps_it_cannot_be_named() {
    let refused = [
        (
            "spec! { requires: steps() == 0, ensures: true }\npub fn f(n: u32) -> u32 { n }",
            "`ensures`",
        ),
        ("spec! { steps: old(steps()) }\npub fn f(n: u32) -> u32 { n }", "compared with a number"),
        (
            "spec! { ensures: steps() / 2 <= 3 }\npub fn f(n: u32) -> u32 { n }",
            "compared with a number",
        ),
        ("spec! { steps: n }\npub fn f(n: i32) -> i32 { n }", "can be negative"),
        (
            "pub fn steps() -> usize { 3 }\nspec! { steps: 3 }\npub fn f(n: u32) -> u32 { n }",
            "is a function of the crate",
        ),
        (
            "pub fn f(s: &[u8]) -> u8 {\n    let mut t = 0;\n    spec! { steps: 3 }\n    \
             for x in s { t ^= *x; }\n    t\n}",
            "over a loop",
        ),
        (
            "pub fn f(s: &[u8]) -> u8 {\n    let mut t = 0;\n    \
             spec! { invariant: true, variant: steps() }\n    for x in s { t ^= *x; }\n    t\n}",
            "compared with a number",
        ),
    ];
    for (source, why) in refused {
        for (name, o) in said(source).into_iter().filter(|(n, _)| n == "f") {
            assert!(!o.is_verified() && o.to_string().contains(why), "{source}\n{name}: {o}");
        }
    }
}

/// A loop that nothing is written over is proved for every length, where what is needed can be
/// guessed. The guesses are proved too.
#[test]
fn a_loop_without_a_contract_can_be_proved() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn sum(s: &[u32]) -> u32 { let mut t = 0u32; for x in s { t = t.wrapping_add(*x); } t }

spec! { ensures: ret <= s.len() }
pub fn find(s: &[u32], x: u32) -> usize {
    let mut i = 0;
    while i < s.len() { if s[i] == x { return i; } i += 1; }
    i
}

spec! { ensures: ret < s.len() }
pub fn find_cannot_prove_this(s: &[u32], x: u32) -> usize {
    let mut i = 0;
    while i < s.len() { if s[i] == x { return i; } i += 1; }
    i
}

spec! { ensures: true }
pub fn gcd(a: u32, b: u32) -> u32 {
    let (mut a, mut b) = (a, b);
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

spec! { steps: v.len() }
pub fn pops_cannot_prove_this(v: &mut Vec<u32>) -> u32 {
    let mut t = 0;
    while let Some(x) = v.pop() { t ^= x; }
    t
}

spec! { steps: old(v.len()), ensures: v.is_empty() }
pub fn pops(v: &mut Vec<u32>) -> u32 {
    let mut t = 0;
    while let Some(x) = v.pop() { t ^= x; }
    t
}

spec! { steps: s.len(), ensures: ret.len() == s.len() }
pub fn doubled(s: &[u32]) -> Vec<u32> {
    let mut v = Vec::new();
    for x in s { v.push(x.wrapping_mul(2)); }
    v
}

spec! { ensures: true }
pub fn overflows_cannot_prove_this(s: &[u32]) -> u32 { let mut t = 0u32; for x in s { t += *x; } t }
"#,
    );
}

/// What gets less is how far a number is from where the loop stops it.
#[test]
fn a_loop_is_measured_by_what_stops_it() {
    told_apart(
        r#"
spec! { steps: n.unsigned_abs() as usize }
pub fn up_to_zero(n: i32) -> i32 { let mut i = n; while i < 0 { i += 1; } i }

spec! { steps: n.unsigned_abs() as usize }
pub fn beyond_zero_cannot_prove_this(n: i32) -> i32 { let mut i = n; while i < 1 { i += 1; } i }

spec! { steps: 20 }
pub fn capped(n: u32) -> u32 { let mut i = 0; while i < n && i < 20 { i += 1; } i }

spec! { steps: 19 }
pub fn capped_cannot_prove_this(n: u32) -> u32 {
    let mut i = 0;
    while i < n && i < 20 { i += 1; }
    i
}

spec! { requires: k > 0, steps: n as usize }
pub fn by_any(n: u32, k: u32) -> u32 {
    let mut i = 0u32;
    while i < n { i = i.saturating_add(k); }
    i
}

spec! { steps: s.len() }
pub fn by_one_or_two(s: &[u8]) -> usize {
    let (mut i, mut n) = (0, 0usize);
    while i + 1 < s.len() {
        if s[i] == s[i + 1] { n = n.wrapping_add(1); i += 2; } else { i += 1; }
    }
    n
}

spec! { steps: s.len() }
pub fn bisect(s: &[u8], x: u8) -> usize {
    let (mut lo, mut hi) = (0, s.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if s[mid] < x { lo = mid + 1; } else { hi = mid; }
    }
    lo
}
"#,
    );
    // Neither ends for each input.
    none_is_linear(
        r#"
spec! { steps: 2 * n as usize }
pub fn slow_over(n: u32) -> u32 { let mut i = 0u32; while i < n { i = i.wrapping_add(2); } i }

spec! { steps: 2 * n as usize }
pub fn slow_still(n: u32, k: u32) -> u32 {
    let mut i = 0u32;
    while i < n { i = i.saturating_add(k); }
    i
}
"#,
    );
}

/// Without a word about it in the source, each function has to be linear in what it is given.
#[test]
fn a_linear_bound_is_found_where_there_is_one() {
    if rustc().is_none() {
        return;
    }
    let source = r#"
pub fn plain(a: u32) -> u32 { a ^ 1 }
pub fn both(s: &[u32], t: &str) -> usize {
    s.iter().filter(|x| **x > 2).count() + t.bytes().filter(|b| *b == 3).count()
}
pub fn upto(n: u32) -> u32 { let mut t = 0; for i in 0..n { t ^= i; } t }
pub fn gcd(a: u32, b: u32) -> u32 {
    let (mut a, mut b) = (a, b);
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}
pub struct Stack { items: Vec<u32> }
impl Stack {
    pub fn clear(&mut self) { while let Some(_) = self.items.pop() {} }
}
pub fn zeros<const N: usize>() -> [u8; N] { [0; N] }
pub fn table(n: u8) -> u32 { let mut t = 0; for i in 0..200u32 { t ^= i ^ n as u32; } t }

spec! { decreases: n, ensures: ret == 0 }
pub fn down(n: u32) -> u32 { if n == 0 { 0 } else { down(n - 1) } }

spec! { steps: s.len() * s.len(), ensures: true }
pub fn says_so(s: &[u32]) -> bool { s.contains(&3) }

pub fn slow_pairs(s: &[u32]) -> u32 {
    let mut t = 0u32;
    for x in s { for y in s { t ^= *x & *y; } }
    t
}
pub fn slow_seen(s: &[u32]) -> usize {
    let mut n = 0;
    for i in 0..s.len() { if s[..i].contains(&s[i]) { n += 1; } }
    n
}
// What it has inside is not of a size that a bound can name.
pub fn slow_nested(v: &[Vec<u8>]) -> usize {
    let mut n = 0usize;
    for x in v { n = n.wrapping_add(x.iter().filter(|b| **b == 1).count()); }
    n
}

spec! { decreases: n, ensures: ret == 0 }
pub fn slow_twice(n: u32) -> u32 { if n == 0 { 0 } else { slow_twice(n - 1) + slow_twice(n - 1) } }
"#;
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let opts = MirOptions { linear: true, all_functions: true, jobs: 4, ..probe_opts() };
    let report = files.verify("f.rs", &opts);
    let found: Vec<(&str, &str)> =
        report.bounds.iter().map(|(n, b)| (n.as_str(), b.most.as_str())).collect();
    let want = [
        ("both", "2 * (s.len() + t.len()) + 16"),
        ("clear", "2 * old(self.items.len()) + 16"),
        ("down", "2 * (n as usize) + 16"),
        ("gcd", "2 * (a as usize + b as usize) + 16"),
        ("plain", "16"),
        ("table", "4096"),
        ("upto", "2 * (n as usize) + 16"),
        ("zeros", "2 * N + 16"),
    ];
    assert_eq!(found, want, "{report}");
    for (name, o) in &report.outcomes {
        assert_eq!(o.is_verified(), !name.starts_with("slow"), "{name}: {o}");
        if name.starts_with("slow") {
            let why = o.to_string();
            assert!(
                why.contains("linear in `") && why.contains("it can take more than 2 * "),
                "{why}"
            );
        }
    }
}

/// What a `derive` or a macro of the crate wrote has no source to be read, and takes time as well.
#[test]
fn a_linear_bound_is_found_for_what_a_macro_wrote() {
    if rustc().is_none() {
        return;
    }
    let source = r#"
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Named { name: String, bytes: Vec<u8>, n: u32 }
#[derive(Clone, Debug)]
pub struct Of<T> { t: T }
macro_rules! once { ($name:ident) => {
    pub fn $name(a: &[u8]) -> u32 {
        let mut n = 0u32;
        for x in a { n = n.wrapping_add(*x as u32); }
        n
    }
} }
once!(summed);
macro_rules! twice { ($name:ident) => {
    pub fn $name(a: &[u8]) -> u32 {
        let mut n = 0u32;
        for x in a { for y in a { if x == y { n = n.wrapping_add(1); } } }
        n
    }
} }
twice!(slow_pairs);
"#;
    let files = Files::new(&[("f.rs", source)]);
    let opts = MirOptions { linear: true, all_functions: true, jobs: 4, ..probe_opts() };
    let report = files.verify("f.rs", &opts);
    let found = |name: &str| {
        let one = report.bounds.iter().find(|(n, _)| n.as_str() == name);
        let (_, b) = one.unwrap_or_else(|| panic!("no bound of `{name}`:\n{report}"));
        (b.most.as_str(), b.one_step_each.join(" and "))
    };
    let of_self = "2 * (self.name.len() + self.bytes.len()) + 16";
    let writer = "a method of `Formatter`";
    assert_eq!(found("summed"), ("2 * a.len() + 16", String::new()));
    assert_eq!(found("Named::clone"), (of_self, String::new()));
    assert_eq!(found("Named::fmt"), (of_self, writer.into()));
    let both = "2 * (self.name.len() + self.bytes.len() + other.name.len() + other.bytes.len())";
    assert_eq!(found("eq"), (format!("{both} + 16").as_str(), String::new()));
    assert_eq!(found("hash"), (of_self, "`<__H as Hasher>::write`".into()));
    assert_eq!(found("Of::clone"), ("16", "`<T as Clone>::clone`".into()));
    let (most, each) = found("Of::fmt");
    assert_eq!(most, "16");
    assert!(each.contains("<T as") && each.contains(writer), "{each}");
    for (name, o) in &report.outcomes {
        assert_eq!(o.is_verified(), !name.starts_with("slow"), "{name}: {o}");
    }
    let slow = report.outcomes.iter().find(|(name, _)| name == "slow_pairs");
    let slow = slow.map(|(_, o)| o.to_string()).unwrap_or_default();
    assert!(slow.contains("it can take more than 2 * a.len() + 16"), "{slow}");
}

/// None of these may be verified, and each looks as if it could.
#[test]
fn a_guess_about_a_loop_does_not_hide_a_panic() {
    let all = said(
        r#"
spec! { ensures: true }
pub fn at_a_round(n: usize) { for i in 0..n { if i == 1000 { panic!() } } }
spec! { ensures: true }
pub fn counts(s: &[u8]) -> u8 { let mut c = 0u8; for _ in s { c += 1; } c }
spec! { ensures: true }
pub fn one_too_far(s: &[u8]) -> u8 {
    let (mut i, mut t) = (0, 0);
    while i <= s.len() { t ^= s[i]; i += 1; }
    t
}
spec! { ensures: true }
pub fn over_the_end(n: u32) -> u32 { let mut i = 0u32; while i != n { i += 2; } i }
spec! { ensures: true }
pub fn never(n: u32) -> u32 { let mut i = 0u32; while i < n { i += 0; } i }
spec! { ensures: true }
pub fn last(s: &[u32]) -> u32 { let mut k = 0usize; for x in s { k = *x as usize; } s[k % 7] }
spec! { ensures: true }
pub fn many_of_both(s: &[u32]) -> usize {
    let (mut a, mut b) = (0usize, 0usize);
    for x in s { if *x > 5 { a += 1; } else { b += 1; } }
    if a > 50 && b > 50 { panic!() }
    a + b
}
spec! { ensures: true }
pub fn stuck(s: &[u32]) -> usize {
    let (mut lo, mut hi) = (0, s.len());
    while lo < hi { let m = (lo + hi) / 2; if s[m] < 7 { lo = m; } else { hi = m; } }
    lo
}
spec! { ensures: v.len() == 100 }
pub fn fills(v: &mut Vec<u8>) { while v.len() < 100 { v.push(1); } }
spec! { ensures: true }
pub fn wraps(n: u8) -> u8 {
    let mut i = 0u8;
    loop { i = i.wrapping_add(1); if i == n { break; } if i == 200 { panic!() } }
    i
}
spec! { ensures: true }
pub fn two_before(s: &[u8]) -> u8 {
    let mut p = &s[0];
    for x in s { if *p == 9 && *x == 3 { panic!() } p = x; }
    *p
}
spec! { ensures: true }
pub fn closes(s: &[u8]) -> usize {
    let mut d = 0usize;
    for x in s { if *x == b'(' { d += 1; } else if *x == b')' { d -= 1; } }
    d
}
spec! { ensures: true }
pub fn all_bits(mut n: u64) -> u32 {
    let mut k = 0u32;
    while n > 0 { n &= n - 1; k += 1; }
    if k == 64 { panic!() }
    k
}
spec! { ensures: true }
pub fn longest(s: &[u8]) -> usize {
    let (mut best, mut run) = (0, 0);
    for x in s { if *x == 0 { run += 1; } else { best = best.max(run); run = 0; } }
    if best == 40 { panic!() }
    best
}
spec! { ensures: true }
pub fn at_the_nineteenth(n: usize) -> usize {
    let (mut a, mut i) = ([0u8; 16], 0);
    while i < n { a[i & 15] = i as u8; if a[3] == 19 { panic!() } i += 1; }
    i
}
spec! { ensures: true }
pub fn divides(s: &[i32]) -> i32 { let mut t = 0i32; for x in s { t = t.max(*x); } 100 / (t - 5) }
"#,
    );
    for (name, o) in all {
        assert!(!o.is_verified(), "`{name}` does not hold: {o}");
    }
}

/// Paths that come together go on as one, so a function with many `if`s one after another is
/// not twice as much work for each.
#[test]
fn many_branches_one_after_another_are_not_too_many_paths() {
    let mut ifs = String::new();
    for i in 0..40 {
        ifs += &format!("    if x >> {} & 1 == 1 {{ t += {i}; }} else {{ t += 1; }}\n", i % 32);
    }
    told_apart(&format!(
        "
spec! {{ ensures: ret <= 1000 }}
pub fn branches(x: u32) -> u32 {{\n    let mut t = 0u32;\n{ifs}    t\n}}

spec! {{ ensures: ret <= 40 }}
pub fn branches_cannot_prove_this(x: u32) -> u32 {{\n    let mut t = 0u32;\n{ifs}    t\n}}
"
    ));
}

/// How long a function of a text takes, and a loop over what it is cut into.
#[test]
fn the_time_that_a_text_takes_is_counted() {
    told_apart(
        r#"
spec! { steps: 3 * s.len() + 10 }
pub fn many(s: &str) -> usize { s.chars().count() }
spec! { steps: 10 }
pub fn many_cannot_prove_this(s: &str) -> usize { s.chars().count() }
spec! { steps: 3 * s.len() + 10 }
pub fn first(s: &str) -> Option<usize> { s.find('a') }
spec! { steps: 10 }
pub fn first_cannot_prove_this(s: &str) -> Option<usize> { s.find('a') }
spec! { steps: 4 * s.len() + 10 }
pub fn asked(s: &str) -> bool { s.contains(|c: char| c == 'a') }
spec! { steps: s.len() + 10 }
pub fn asked_cannot_prove_this(s: &str) -> bool { s.contains(|c: char| c == 'a') }
spec! { steps: 10 }
pub fn begins(s: &str) -> bool { s.starts_with('a') }

spec! { steps: 2 * s.len() + 10 }
pub fn read(s: &str) -> Option<u32> { s.parse().ok() }
spec! { steps: 10 }
pub fn read_cannot_prove_this(s: &str) -> Option<u32> { s.parse().ok() }
spec! { steps: s.len() + t.len() + 10 }
pub fn written(s: &str, t: &str) -> String { format!("{s}: {t}") }
spec! { steps: s.len() + 10 }
pub fn written_cannot_prove_this(s: &str, t: &str) -> String { format!("{s}: {t}") }
spec! { steps: 2 * b.len() + 10 }
pub fn is_text(b: &[u8]) -> bool { std::str::from_utf8(b).is_ok() }
spec! { steps: 10 }
pub fn is_text_cannot_prove_this(b: &[u8]) -> bool { std::str::from_utf8(b).is_ok() }

spec! { steps: 6 * s.len() + 20 }
pub fn second(s: &str) -> Option<&str> { let mut c = s.split_whitespace(); c.next(); c.next() }
spec! { steps: 20 }
pub fn second_cannot_prove_this(s: &str) -> Option<&str> {
    let mut c = s.split_whitespace();
    c.next();
    c.next()
}
spec! { steps: 20 }
pub fn second_character(s: &str) -> Option<char> { let mut c = s.chars(); c.next(); c.next() }

// Each of the rounds looks at its own part of the text.
spec! { steps: 4 * s.len() + 10 }
pub fn fields(s: &str) -> usize { let mut n = 0; for w in s.split(',') { n += w.len(); } n }
spec! { steps: s.len() }
pub fn fields_cannot_prove_this(s: &str) -> usize {
    let mut n = 0;
    for w in s.split(',') { n += w.len(); }
    n
}
"#,
    );
    none_is_linear(
        r#"
spec! { steps: 100 * s.len() + 100 }
pub fn slow_characters(s: &str) -> usize {
    let mut n = 0;
    for c in s.chars() { if s.contains(c) { n += 1; } }
    n
}
spec! { steps: 100 * s.len() + 100 }
pub fn slow_fields(s: &str) -> usize {
    let mut n = 0;
    for w in s.split(',') { n += s.len() - s.trim().len() + w.len(); }
    n
}
spec! { steps: 100 * s.len() + 100 }
pub fn slow_text(s: &str) -> String {
    let mut t = String::new();
    for c in s.chars() { t = format!("{t}{c}"); }
    t
}
"#,
    );
}

/// `format!` counted what it is given only where that is a text or a list itself.
#[test]
fn what_is_in_a_value_that_is_printed_takes_time() {
    none_is_proved(&format!(
        "{SPEC}{}",
        r#"
#[derive(Debug)] pub struct Held { pub all: Vec<u8> }
spec! { steps: 20 }
pub fn field_cannot_prove_this(d: &Held) -> String { format!("{:?}", d) }
spec! { steps: 20 }
pub fn variant_cannot_prove_this(d: &Option<Vec<u8>>) -> String { format!("{:?}", d) }
spec! { steps: 20 }
pub fn part_cannot_prove_this(d: &(Vec<u8>, u8)) -> String { format!("{:?}", d) }
spec! { steps: 20 }
pub fn list_cannot_prove_this(d: &Vec<u8>) -> String { format!("{:?}", d) }
spec! { steps: 100 }
pub fn text_cannot_prove_this(d: &(&str, u8)) -> String { format!("{:?}", d) }
spec! { steps: 100 }
pub fn one_text_cannot_prove_this(d: &Result<&str, u8>) -> String { format!("{:?}", d) }
"#
    ));
    told_apart(&format!(
        "{SPEC}{}",
        r#"
spec! { steps: 100 }
pub fn numbers(d: &(u8, Option<bool>)) -> String { format!("{:?}", d) }
spec! { steps: 3 * d.0.len() + 100 }
pub fn text(d: &(&str, u8)) -> String { format!("{:?}", d) }
"#
    ));
}

/// Where `take(n)` and `zip` are asked from behind, what they do not give is asked for first, and
/// thrown away. `step_by` goes on to the end behind the last one that it gives. At the end nothing
/// is given to a closure any more.
#[test]
fn what_is_asked_for_and_not_given_takes_time() {
    told_apart(
        r#"
fn id(x: &u8) -> u8 { *x }

/// steps: 3 * x.len() + 3 * y.len()
pub fn shorter(x: &[u8], y: &[u8]) -> usize { x.iter().map(id).zip(y).rev().count() }
/// steps: 10 * y.len() + 10
pub fn shorter_cannot_prove_this(x: &[u8], y: &[u8]) -> usize { x.iter().map(id).zip(y).rev().count() }
/// requires: x.len() == 12
/// steps: 24
pub fn few(x: &[u8]) -> Option<u8> { x.iter().map(id).take(2).rev().next() }
/// requires: x.len() == 12
/// steps: 10
pub fn few_cannot_prove_this(x: &[u8]) -> Option<u8> { x.iter().map(id).take(2).rev().next() }
/// requires: x.len() == 12
/// steps: 3
pub fn last(x: &[u8]) -> Option<u8> { x.iter().map(id).take(12).next_back() }
/// requires: x.len() == 12
/// steps: 0
pub fn last_cannot_prove_this(x: &[u8]) -> Option<u8> { x.iter().map(id).take(12).next_back() }
/// requires: x.len() == 12
/// steps: 30
pub fn kept(x: &[u8]) -> bool { x.iter().map(id).take(2).rev().filter(|a| *a == 1).next().is_some() }
/// requires: x.len() == 9 && x[0] == 1
/// steps: 45
pub fn tail(x: &[u8]) -> u8 {
    let mut t = 0;
    for a in x.iter().map(id).step_by(10).skip_while(|a| id(a) < 2) { t ^= a; }
    t
}
/// requires: x.len() == 9 && x[0] == 1
/// steps: 9
pub fn tail_cannot_prove_this(x: &[u8]) -> u8 {
    let mut t = 0;
    for a in x.iter().map(id).step_by(10).skip_while(|a| id(a) < 2) { t ^= a; }
    t
}
/// steps: 2 * x.len()
pub fn at_its_end(x: &[u8]) -> u8 { let mut t = 0; for a in x.iter().map(id) { t ^= a; } t }
/// requires: x.len() > 0
/// steps: 2 * x.len() - 1
pub fn at_its_end_cannot_prove_this(x: &[u8]) -> u8 { let mut t = 0; for a in x.iter().map(id) { t ^= a; } t }
"#,
    );
    none_is_proved(
        r#"
fn id(x: &u8) -> u8 { *x }
/// requires: x.len() == 12
/// steps: 11
pub fn kept_cannot_prove_this(x: &[u8]) -> bool { x.iter().map(id).take(2).rev().filter(|a| *a == 1).next().is_some() }
"#,
    );
}

/// A `chain` whose first part finds nothing has gone over all of it.
#[test]
fn what_a_chain_begins_with_and_finds_nothing_in_is_counted() {
    sorted(
        r#"
fn id(x: u8) -> u8 { x }
/// requires: x.len() == 2
/// steps: 11
pub fn first(x: &[u8]) -> bool { x.iter().copied().filter(|v| id(*v) > 7).chain(x.iter().copied()).next().is_some() }
/// requires: x.len() == 2 && x[0] == 1 && x[1] == 1
/// steps: 5
pub fn first_cannot_prove_this(x: &[u8]) -> bool { x.iter().copied().filter(|v| id(*v) > 7).chain(x.iter().copied()).next().is_some() }
/// requires: x.len() == 2
/// steps: 11
pub fn last(x: &[u8]) -> bool { x.iter().copied().chain(x.iter().copied().filter(|v| id(*v) > 7)).next_back().is_some() }
/// requires: x.len() == 2 && x[0] == 1 && x[1] == 1
/// steps: 5
pub fn last_cannot_prove_this(x: &[u8]) -> bool { x.iter().copied().chain(x.iter().copied().filter(|v| id(*v) > 7)).next_back().is_some() }
/// requires: x.len() == 2
/// steps: 12
pub fn round(x: &[u8]) -> u8 { for v in x.iter().copied().filter(|v| id(*v) > 7).chain(x.iter().copied()) { return v; } 0 }
/// requires: x.len() == 2 && x[0] == 1 && x[1] == 1
/// steps: 5
pub fn round_cannot_prove_this(x: &[u8]) -> u8 { for v in x.iter().copied().filter(|v| id(*v) > 7).chain(x.iter().copied()) { return v; } 0 }
/// requires: x.len() == 2
/// steps: 11
pub fn skipped(x: &[u8]) -> bool { x.iter().copied().skip_while(|v| id(*v) < 7).chain(x.iter().copied()).next().is_some() }
/// requires: x.len() == 2 && x[0] == 1 && x[1] == 1
/// steps: 5
pub fn skipped_cannot_prove_this(x: &[u8]) -> bool { x.iter().copied().skip_while(|v| id(*v) < 7).chain(x.iter().copied()).next().is_some() }
/// requires: x.len() == 4
/// steps: 13
pub fn beyond(x: &[u8]) -> bool { x.iter().map(|v| id(*v)).skip(5).chain(x.iter().copied()).next().is_some() }
/// requires: x.len() == 4
/// steps: 11
pub fn beyond_cannot_prove_this(x: &[u8]) -> bool { x.iter().map(|v| id(*v)).skip(5).chain(x.iter().copied()).next().is_some() }
/// requires: s.len() == 6
/// steps: 14
pub fn words(s: &str) -> bool { s.split_whitespace().chain(["a"]).next().is_some() }
/// requires: s == "      "
/// steps: 5
pub fn words_cannot_prove_this(s: &str) -> bool { s.split_whitespace().chain(["a"]).next().is_some() }
/// steps: 2
pub fn short(x: &[u8], y: &[u8]) -> bool { x.iter().map(|v| id(*v)).chain(y.iter().map(|v| id(*v))).next().is_some() }
/// steps: 1
pub fn short_cannot_prove_this(x: &[u8], y: &[u8]) -> bool { x.iter().map(|v| id(*v)).chain(y.iter().map(|v| id(*v))).next().is_some() }
"#,
    );
}

/// What `step_by`, `take_while` and the characters of a text have places for is more than they
/// give, and a `chain` asks its second part for the rest. A `zip` asks for one more than it gives.
#[test]
fn an_iterator_with_fewer_items_than_places_is_asked_no_less() {
    sorted(
        r#"
fn one(x: u8) -> u8 { x ^ 1 }
fn long(x: &u8) -> u8 { one(one(one(one(one(one(one(one(one(*x))))))))) }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 50
pub fn stepped(a: &[u8], b: &[u8]) -> bool { a.iter().step_by(2).copied().chain(b.iter().map(long)).nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 29
pub fn stepped_cannot_prove_this(a: &[u8], b: &[u8]) -> bool { a.iter().step_by(2).copied().chain(b.iter().map(long)).nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 80
pub fn ended(a: &[u8], b: &[u8]) -> bool { a.iter().copied().take_while(|x| *x > 9).chain(b.iter().map(long)).nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6 && a[0] == 1
/// steps: 49
pub fn ended_cannot_prove_this(a: &[u8], b: &[u8]) -> bool { a.iter().copied().take_while(|x| *x > 9).chain(b.iter().map(long)).nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 80
pub fn text(a: &str, b: &[u8]) -> bool { a.chars().map(|c| c as u8).chain(b.iter().map(long)).nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6 && a.as_bytes()[0] == 0xc3
/// steps: 14
pub fn text_cannot_prove_this(a: &str, b: &[u8]) -> bool { a.chars().map(|c| c as u8).chain(b.iter().map(long)).nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 50
pub fn behind(a: &[u8], b: &[u8]) -> bool { b.iter().map(long).chain(a.iter().step_by(2).copied()).rev().nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 29
pub fn behind_cannot_prove_this(a: &[u8], b: &[u8]) -> bool { b.iter().map(long).chain(a.iter().step_by(2).copied()).rev().nth(5).is_some() }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 50
pub fn few(a: &[u8], b: &[u8]) -> usize { a.iter().step_by(2).copied().chain(b.iter().map(long)).take(6).count() }
/// requires: a.len() == 6 && b.len() == 6
/// steps: 29
pub fn few_cannot_prove_this(a: &[u8], b: &[u8]) -> usize { a.iter().step_by(2).copied().chain(b.iter().map(long)).take(6).count() }
/// steps: 20 * t.len() + 20
pub fn paired(s: &str, t: &[u8]) -> usize { t.iter().zip(s.chars().step_by(20)).count() }
/// steps: 2 * t.len() + 9
pub fn paired_cannot_prove_this(s: &str, t: &[u8]) -> usize { t.iter().zip(s.chars().step_by(20)).count() }
/// steps: 2 * t.len() + 9
pub fn in_front_cannot_prove_this(s: &str, t: &[u8]) -> usize { s.chars().step_by(20).zip(t).count() }
/// requires: a.len() == 9 && b.len() == 4
/// steps: 64
pub fn both(a: &[u8], b: &[u8]) -> usize { a.iter().zip(b.iter().map(long).zip(&b[1..])).count() }
/// requires: a.len() == 9 && b.len() == 4
/// steps: 39
pub fn both_cannot_prove_this(a: &[u8], b: &[u8]) -> usize { a.iter().zip(b.iter().map(long).zip(&b[1..])).count() }
/// requires: s.len() == 2
/// steps: 5
pub fn at_the_end(s: &[u8]) -> usize { let mut i = s.iter().map(|x| *x).step_by(3); i.next(); i.next().map_or(0, |x| x as usize) }
/// requires: s.len() == 2
/// steps: 1
pub fn at_the_end_cannot_prove_this(s: &[u8]) -> usize { let mut i = s.iter().map(|x| *x).step_by(3); i.next(); i.next().map_or(0, |x| x as usize) }
/// requires: s.len() == 4
/// steps: 4
pub fn every_other(s: &[u8]) -> usize { s.iter().step_by(2).map(|x| *x).count() }
/// requires: s.len() == 4
/// steps: 1
pub fn every_other_cannot_prove_this(s: &[u8]) -> usize { s.iter().step_by(2).map(|x| *x).count() }
/// steps: 2 * s.len() / 7 + 3
pub fn seventh(s: &[u8]) -> usize { s.iter().step_by(7).map(|x| *x as usize).last().unwrap_or(0) }
/// steps: 2 * s.len() / 7
pub fn seventh_cannot_prove_this(s: &[u8]) -> usize { s.iter().step_by(7).map(|x| *x as usize).last().unwrap_or(0) }
"#,
    );
}

/// What is asked of a type is not asked of it again: a `Box` is cloned as what is in it. To see a
/// slice as an array only its length is looked at.
/// What compares by a key makes keys, compares them and drops them.
#[test]
fn a_key_takes_time_to_compare_and_to_drop() {
    sorted(
        r#"
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub struct E(pub u8);
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub struct E2(pub E, pub E);
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub struct E4(pub E2, pub E2);
/// ensures: steps() <= 3 * s.len() + 5
pub fn longest<'a>(s: &[&'a str]) -> Option<&'a str> { s.iter().copied().max_by_key(|x| x.len()) }
/// ensures: steps() <= 2 * s.len() + 5
pub fn last_is_not_known<'a>(s: &[&'a str]) -> Option<&'a str> {
    s.iter().copied().max_by_key(|x| *x)
}
/// ensures: steps() <= 2 * s.len() + 5
pub fn first_is_not_known(s: &[Box<[u8]>]) -> bool { s.iter().min_by_key(|x| &***x).is_some() }
/// ensures: steps() <= 27
pub fn of_three(s: &mut [E4; 3]) -> bool { s.iter().max_by_key(|x| **x).is_some() }
/// ensures: steps() <= 14
pub fn of_three_cannot_prove_this(s: &mut [E4; 3]) -> bool { s.iter().max_by_key(|x| **x).is_some() }
/// ensures: steps() <= 27
pub fn sort(s: &mut [(u8, E4); 3]) { s.sort_by_key(|x| x.0) }
/// ensures: steps() <= 27
pub fn sort_is_not_known(s: &mut [(u8, E4); 3]) { s.sort_by_key(|x| x.1) }
/// ensures: steps() <= 20
pub fn five_is_not_known(s: &mut [u8; 5]) { s.sort() }
/// ensures: steps() <= 25
pub fn five(s: &mut [u8; 5]) { s.sort() }
/// ensures: steps() <= 4
pub fn five_cannot_prove_this(s: &mut [u8; 5]) { s.sort() }
/// ensures: steps() <= 27
pub fn sort_and_drop_is_not_known(s: &mut [u8; 3]) { s.sort_by_key(|x| Loud(*x)) }
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Loud(pub u8);
impl Drop for Loud { fn drop(&mut self) { for _ in 0..3 { } } }
/// requires: s.is_sorted()
/// ensures: steps() <= 128
pub fn search(s: &[u8], k: u8) -> bool { s.binary_search_by_key(&k, |x| *x).is_ok() }
/// requires: s.is_sorted()
/// ensures: steps() <= 128
pub fn search_cannot_prove_this(s: &[u8], k: E) -> bool { s.binary_search_by_key(&k, |x| E(*x)).is_ok() }
"#,
    );
}

#[test]
fn a_clone_takes_what_is_in_it_and_an_array_of_a_slice_nothing() {
    told_apart(
        r#"
use std::rc::Rc;
/// steps: 0
pub fn boxed(a: &Option<Box<u8>>) -> Option<Box<u8>> { a.clone() }
/// steps: 3
pub fn pairs(a: &[Box<u8>; 3]) -> [Box<u8>; 3] { a.clone() }
/// steps: 2
pub fn pairs_cannot_prove_this(a: &[Box<u8>; 3]) -> [Box<u8>; 3] { a.clone() }
/// steps: 2
pub fn counted(a: &(Rc<Vec<u8>>, [Rc<u8>; 2])) -> (Rc<Vec<u8>>, [Rc<u8>; 2]) { a.clone() }
/// requires: a.len() == 8
/// steps: 0
pub fn seen(a: &mut [u8]) -> &mut [u8; 8] { a.try_into().unwrap() }
/// requires: a.len() == 8
/// steps: 8
pub fn taken(a: &[u8]) -> [u8; 8] { a.try_into().unwrap() }
/// requires: a.len() == 8
/// steps: 7
pub fn taken_cannot_prove_this(a: &[u8]) -> [u8; 8] { a.try_into().unwrap() }
"#,
    );
    none_is_proved(
        r#"
use std::rc::Rc;
/// steps: 1
pub fn counted(a: &(Rc<u8>, [Rc<u8>; 2])) -> (Rc<u8>, [Rc<u8>; 2]) { a.clone() }
/// steps: 9
pub fn long(a: &Option<Box<Vec<u8>>>) -> Option<Box<Vec<u8>>> { a.clone() }
"#,
    );
}

/// To print something takes what there is of it: the text, the elements, and what a `fmt` of the
/// crate goes round. What a `Formatter` or another writer does that somebody brings is one step
/// each time.
#[test]
fn what_is_printed_takes_time() {
    let types = r#"
use std::fmt::{self, Debug, Display, Write};
#[derive(Debug)]
pub struct P { a: u8, b: Option<u32> }
#[derive(Debug)]
pub struct Q { a: String, v: Vec<u8>, p: P }
pub struct D(Vec<u8>);
impl Display for D {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for x in &self.0 { write!(f, "{x:02x}")?; }
        Ok(())
    }
}
"#;
    let pairs = r#"
/// steps: s.len() + 1
pub fn at_once(f: &mut fmt::Formatter<'_>, s: &str) -> fmt::Result { f.write_str(s) }
/// steps: s.len()
pub fn at_once_cannot_prove_this(f: &mut fmt::Formatter<'_>, s: &str) -> fmt::Result {
    f.write_str(s)
}
/// steps: s.len() + 1
pub fn padded(f: &mut fmt::Formatter<'_>, s: &str) -> fmt::Result { f.pad(s) }
/// steps: 5
pub fn padded_cannot_prove_this(f: &mut fmt::Formatter<'_>, s: &str) -> fmt::Result { f.pad(s) }
/// steps: s.len() + 1
pub fn both(f: &mut fmt::Formatter<'_>, s: &str, n: u32) -> fmt::Result {
    write!(f, "{s} and {n:>08x}")
}
/// steps: 5
pub fn both_cannot_prove_this(f: &mut fmt::Formatter<'_>, s: &str, n: u32) -> fmt::Result {
    write!(f, "{s} and {n:>08x}")
}
/// steps: prefix.len() + 2
pub fn number(f: &mut fmt::Formatter<'_>, prefix: &str) -> fmt::Result {
    f.pad_integral(true, prefix, "5")
}
/// steps: 5
pub fn number_cannot_prove_this(f: &mut fmt::Formatter<'_>, prefix: &str) -> fmt::Result {
    f.pad_integral(true, prefix, "5")
}
/// steps: 5
pub fn derived(p: &P, f: &mut fmt::Formatter<'_>) -> fmt::Result { p.fmt(f) }
/// steps: q.a.len() + q.v.len() + 5
pub fn long(q: &Q, f: &mut fmt::Formatter<'_>) -> fmt::Result { q.fmt(f) }
/// steps: 5
pub fn long_cannot_prove_this(q: &Q, f: &mut fmt::Formatter<'_>) -> fmt::Result { q.fmt(f) }
/// steps: 2 * d.0.len() + 9
pub fn own(d: &D, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "<{d}>") }
/// steps: 9
pub fn own_cannot_prove_this(d: &D, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "<{d}>")
}
/// steps: 2
pub fn brought<T: Display>(t: &T, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "<{t}>") }
/// steps: 1
pub fn brought_cannot_prove_this<T: Display>(t: &T, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "<{t}>")
}
/// steps: s.len() + 1
pub fn to_another<W: Write>(w: &mut W, s: &str) -> fmt::Result { write!(w, "<{s}>") }
/// steps: 9
pub fn to_another_cannot_prove_this<W: Write>(w: &mut W, s: &str) -> fmt::Result {
    write!(w, "<{s}>")
}
/// requires: d.0.len() == 2
/// steps: 3
pub fn as_text(d: &D) -> String { d.to_string() }
/// steps: s.len() + 2
pub fn behind(t: &mut String, s: &str) { let _ = write!(t, "a {s}"); }
/// steps: 9
pub fn behind_cannot_prove_this(t: &mut String, s: &str) { let _ = write!(t, "a {s}"); }
/// steps: s.len() + 3
pub fn out(s: &str) { println!("a {s}") }
/// steps: 9
pub fn out_cannot_prove_this(s: &str) { println!("a {s}") }
"#;
    told_apart(&format!("{types}{pairs}"));
    let open = r#"
struct Mine(u64);
impl Write for Mine {
    fn write_str(&mut self, s: &str) -> fmt::Result { for _ in s.bytes() { self.0 ^= 1; } Ok(()) }
}
/// steps: 9
pub fn mine(s: &str) -> u64 { let mut m = Mine(0); let _ = write!(m, "{s}, {}", 5); m.0 }
/// steps: 9
pub fn mine_and_own(s: &D) -> u64 { let mut m = Mine(0); let _ = write!(m, "{s}"); m.0 }
/// requires: d.0.len() == 2
/// steps: 2
pub fn as_text(d: &D) -> String { d.to_string() }
/// steps: 9
pub fn quoted(p: &Q) -> String { format!("{p:?}") }
/// steps: 9
pub fn as_wide_as(s: &str, k: usize) -> String { format!("{:k$}", s) }
/// steps: 9
pub fn given_on<W: Write>(w: &mut W, s: &D) -> fmt::Result { write!(w, "<{s}>") }
"#;
    none_is_proved(&format!("{types}{open}"));
}

/// A width in the text of the program is a constant, and one that is given is not.
#[test]
fn a_width_that_is_given_takes_time() {
    sorted(
        r#"
use std::fmt;
/// steps: s.len() + 1
pub fn eight(f: &mut fmt::Formatter<'_>, s: &str, n: u32) -> fmt::Result {
    write!(f, "{s:>8} {n:08x}")
}
/// steps: 5
pub fn eight_cannot_prove_this(f: &mut fmt::Formatter<'_>, s: &str, n: u32) -> fmt::Result {
    write!(f, "{s:>8} {n:08x}")
}
/// requires: n <= 60000
/// steps: s.len() + 1
pub fn wide_is_not_known(f: &mut fmt::Formatter<'_>, s: &str, n: usize) -> fmt::Result {
    write!(f, "{s:>n$}")
}
/// requires: n <= 60000
/// steps: 10
pub fn text_is_not_known(s: u32, n: usize) -> String { format!("{s:0n$}") }
"#,
    );
}

/// A contract of a generic function counts the calls of what comes with the type. Where the type is
/// known, what is called is, and how long that takes.
#[test]
fn a_contract_that_counts_calls_says_nothing_of_a_type_that_is_known() {
    told_apart(
        r#"
use std::fmt::{self, Display, Formatter};
use std::hash::{Hash, Hasher};
/// ensures: true
/// steps: 1
pub fn copied<T: Clone>(t: &T) -> T { t.clone() }
/// steps: 9
pub fn copied_cannot_prove_this(d: &Vec<u8>) -> Vec<u8> { copied(d) }
/// ensures: true
/// steps: 1
pub fn called<F: Fn(&str) -> String>(f: &F, s: &str) -> String { f(s) }
/// steps: 9
pub fn a_function_cannot_prove_this(d: &str) -> String { called(&str::to_string, d) }
/// steps: 9
pub fn a_closure_cannot_prove_this(d: &str) -> String { called(&|s| s.to_string(), d) }
/// ensures: true
/// steps: 1
pub fn seen(f: &dyn Fn(&str) -> String, s: &str) -> String { f(s) }
/// steps: 9
pub fn behind_a_dyn_cannot_prove_this(d: &str) -> String { seen(&str::to_string, d) }
/// ensures: true
/// steps: 1
pub fn same<T: PartialEq>(a: &T, b: &T) -> bool { a == b }
/// steps: 9
pub fn same_cannot_prove_this(a: &str, b: &str) -> bool { same(&a, &b) }
/// ensures: true
/// steps: 1
pub fn next<I: Iterator<Item = u8>>(a: &mut I) -> Option<u8> { a.next() }
/// steps: 9
pub fn next_cannot_prove_this(a: &[u8]) -> Option<u8> {
    next(&mut a.iter().copied().filter(|x| *x == 3))
}
/// ensures: true
/// steps: 1
pub fn shown<T: Display>(a: &T, f: &mut Formatter<'_>) -> fmt::Result { a.fmt(f) }
/// steps: 9
pub fn shown_cannot_prove_this(a: &String, f: &mut Formatter<'_>) -> fmt::Result { shown(a, f) }
/// ensures: true
/// steps: 1
pub fn hashed<T: Hash, H: Hasher>(a: &T, h: &mut H) { a.hash(h) }
/// steps: 9
pub fn hashed_cannot_prove_this<H: Hasher>(a: &Vec<u8>, h: &mut H) { hashed(a, h) }
"#,
    );
}

/// The library calls a `Hasher` as often as there are parts, and once for all bytes in a row.
#[test]
fn each_call_of_a_hasher_is_a_step() {
    told_apart(
        r#"
use std::hash::{Hash, Hasher};
/// steps: a.len() + 2
pub fn bytes<H: Hasher>(a: &[u8], h: &mut H) { a.hash(h) }
/// steps: a.len()
pub fn bytes_cannot_prove_this<H: Hasher>(a: &[u8], h: &mut H) { a.hash(h) }
/// steps: 3 * a.len() + 2
pub fn pairs<H: Hasher>(a: &[(u8, u32)], h: &mut H) { a.hash(h) }
/// steps: 2 * a.len() + 9
pub fn pairs_cannot_prove_this<H: Hasher>(a: &[(u8, u32)], h: &mut H) { a.hash(h) }
/// steps: s.len() + 2
pub fn text<H: Hasher>(s: &str, h: &mut H) { s.hash(h) }
/// steps: s.len()
pub fn text_cannot_prove_this<H: Hasher>(s: &str, h: &mut H) { s.hash(h) }
/// steps: 4
pub fn parts<H: Hasher>(p: &(u8, Option<(u8, u8)>), h: &mut H) { p.hash(h) }
/// steps: 1
pub fn parts_cannot_prove_this<H: Hasher>(p: &(u8, Option<(u8, u8)>), h: &mut H) { p.hash(h) }
/// steps: 2 * a.len() + 2
pub fn brought<T: Hash, H: Hasher>(a: &[T], h: &mut H) { a.hash(h) }
/// steps: a.len()
pub fn brought_cannot_prove_this<T: Hash, H: Hasher>(a: &[T], h: &mut H) { a.hash(h) }
"#,
    );
}
