//! Functions that say for which input they panic, with `panics_if:`.

use crate::support::{Files, SPEC, pick, probe_opts, rustc, sorted, verify_all_src};
use verif::mir::verify::{FileReport, FnOutcome, MirOptions};

const ARENA: &str = r#"
pub struct Arena<T> { items: Vec<T> }
#[derive(Clone, Copy)]
pub struct Id(u32);
impl<T> Arena<T> {
    /// panics_if: id.0 as usize >= self.items.len()
    pub fn get(&self, id: Id) -> &T { &self.items[id.0 as usize] }
    pub fn len(&self) -> usize { self.items.len() }
}
"#;

/// Each source with the arena in front of it: what it asks for is the first line.
fn with_arena(rest: &str) -> String {
    format!("{ARENA}{rest}")
}

/// What is found out about all functions, with a contract or without one.
fn every_function(source: &str) -> FileReport {
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    files.verify("f.rs", &MirOptions { all_functions: true, ..probe_opts() })
}

/// The functions that the proof of each is only good for as long as they do not panic.
fn hangs_on(source: &str, want: &[(&str, &[&str])]) {
    if rustc().is_none() {
        return;
    }
    let report = every_function(source);
    for (name, names) in want {
        match pick(&report.outcomes, name) {
            FnOutcome::Verified { as_long_as, .. } => assert_eq!(as_long_as, names, "{name}"),
            o => panic!("`{name}` has to be verified, got: {o}"),
        }
    }
}

/// It is checked for every input that the function panics only where it says so, and that what it
/// promises is true wherever it returns.
#[test]
fn a_function_panics_only_where_it_says_so() {
    sorted(
        r#"
/// panics_if: i >= a.len()
pub fn at(a: &[u8], i: usize) -> u8 { a[i] }
/// panics_if: i > a.len()
pub fn at_cannot_prove_this(a: &[u8], i: usize) -> u8 { a[i] }
/// panics_if: false
pub fn first_cannot_prove_this(a: &[u8]) -> u8 { a[0] }
/// panics_if: i >= a.len()
/// panics_if: by == 0
pub fn either(a: &[u8], i: usize, by: u8) -> u8 { a[i] / by }
/// panics_if: i >= a.len() && by == 0
pub fn either_cannot_prove_this(a: &[u8], i: usize, by: u8) -> u8 { a[i] / by }
/// panics_if: a.len() == 0
/// requires: a.len() < 9
pub fn last(a: &[u8]) -> u8 { a[a.len() - 1] }
/// panics_if: a.is_empty()
pub fn by_a_call(a: &[u8]) -> u8 { head_cannot_prove_this(a) }
fn head_cannot_prove_this(a: &[u8]) -> u8 { a[0] }
/// panics_if: n == 0
/// ensures: ret > 0
pub fn written(n: u32) -> u32 { if n == 0 { panic!("none") } n }
/// panics_if: n == 0
/// ensures: ret > 1
pub fn written_cannot_prove_this(n: u32) -> u32 { if n == 0 { panic!("none") } n }
/// panics_if: n > 0
pub fn ends_cannot_prove_this(n: u8) { if n > 0 { std::process::abort() } }
/// panics_if: i >= a.len()
pub fn raw_cannot_prove_this(a: &[u8], i: usize) -> u8 { unsafe { *a.as_ptr().add(i) } }
/// panics_if: v.is_empty()
pub fn given_is_not_known<F: Fn(u8) -> u8>(v: &[u8], f: F) -> u8 { f(v[0]) }
"#,
    );
}

/// Where such a function is called only what else goes wrong is found.
#[test]
fn what_else_goes_wrong_around_one_is_found() {
    sorted(&with_arena(
        r#"
pub fn sum(a: &Arena<u8>, x: Id, y: Id) -> u16 { u16::from(*a.get(x)) + u16::from(*a.get(y)) }
/// ensures: ret < 255
pub fn sum_cannot_prove_this(a: &Arena<u8>, x: Id) -> u8 { *a.get(x) }
pub fn by_zero_cannot_prove_this(a: &Arena<u8>, x: Id, n: u8) -> u8 { *a.get(x) / n }
pub fn each(a: &Arena<u8>, ids: &[Id]) -> bool { ids.iter().all(|i| *a.get(*i) > 3) }
pub fn each_cannot_prove_this(a: &Arena<u8>, ids: &[Id], n: u8) -> bool { ids.iter().all(|i| *a.get(*i) / n > 3) }
/// ensures: ret.len() == ids.len()
pub fn list(a: &Arena<u8>, ids: &[Id]) -> Vec<u8> { ids.iter().map(|i| *a.get(*i)).collect() }
pub fn looped(a: &Arena<u8>, ids: &[Id]) -> u64 { let mut s = 0u64; for i in ids { s = s.wrapping_add(u64::from(*a.get(*i))); } s }
pub fn looped_cannot_prove_this(a: &Arena<u8>, ids: &[Id]) -> u8 { let mut s = 0; for i in ids { s += *a.get(*i); } s }
/// requires: (x.0 as usize) < a.len() && *a.get(x) > 0
pub fn in_a_clause(a: &Arena<u8>, x: Id) -> u8 { 9 / *a.get(x) }
"#,
    ));
}

/// The report names it, but not where it is shown that it does not panic.
#[test]
fn the_report_names_what_may_panic() {
    hangs_on(
        &with_arena(
            r#"
pub fn sum(a: &Arena<u8>, x: Id, y: Id) -> u16 { u16::from(*a.get(x)) + u16::from(*a.get(y)) }
pub fn deeper(a: &Arena<u8>, x: Id) -> u16 { sum(a, x, x) }
pub fn each(a: &Arena<u8>, ids: &[Id]) -> bool { ids.iter().all(|i| *a.get(*i) > 3) }
pub fn looped(a: &Arena<u8>, ids: &[Id]) { for i in ids { a.get(*i); } }
pub fn checked(a: &Arena<u8>, x: Id) -> u8 { if (x.0 as usize) < a.len() { *a.get(x) } else { 0 } }
/// panics_if: x.0 as usize >= a.len()
pub fn two(a: &Arena<u8>, x: Id, v: &[u8]) -> u8 { if v.is_empty() { *a.get(x) } else { v[0] } }
/// panics_if: i >= v.len()
pub fn own(v: &[u8], i: usize) -> u8 { v[i] }
/// panics_if: i >= v.len()
/// requires: i < v.len()
pub fn never(v: &[u8], i: usize) -> u8 { v[i] }
pub const fn taken(v: &[u8], i: usize) -> u8 { if i < v.len() { own_too(v, i) } else { 0 } }
/// panics_if: i >= v.len()
pub const fn own_too(v: &[u8], i: usize) -> u8 { v[i] }
pub const N: u8 = own_too(&[1, 2], 1);
pub fn of_a_constant() -> u8 { N + 1 }
"#,
        ),
        &[
            ("sum", &["`Arena::get`"]),
            ("deeper", &["`Arena::get`"]),
            ("each", &["`Arena::get`"]),
            ("looped", &["`Arena::get`"]),
            ("checked", &[]),
            ("two", &["`Arena::get`"]),
            ("own", &["`own`"]),
            ("never", &[]),
            ("taken", &[]),
            ("of_a_constant", &[]),
        ],
    );
}

/// Of what the caller gives it the clause says nothing, nor of an index that is there.
#[test]
fn a_panic_that_the_clause_does_not_say_is_one_of_the_caller() {
    sorted(
        r#"
pub struct S { v: Vec<u32> }
impl S {
    /// panics_if: i >= self.v.len()
    pub fn with_is_not_known<R>(&self, i: usize, f: impl FnOnce(u32) -> R) -> R { f(self.v[i]) }
    /// panics_if: i >= self.v.len()
    pub fn at(&self, i: usize) -> u32 { let g = |k: usize| self.v[k]; g(i) / 2 }
}
fn inverse(x: u32) -> u32 { if x == 0 { 0 } else { 10 / x } }
pub fn by_a_closure(s: &S, i: usize) -> u32 { s.with_is_not_known(i, |x| x / 2) }
pub fn by_a_function(s: &S, i: usize) -> u32 { s.with_is_not_known(i, inverse) }
pub fn in_the_closure(s: &S, i: usize) -> u32 { s.with_is_not_known(0, |x| x ^ s.at(i)) }
pub fn by_a_closure_cannot_prove_this(s: &S, d: u32) -> u32 { s.with_is_not_known(0, |x| x / d) }
pub fn in_bounds_cannot_prove_this(d: u32) -> u32 {
    let s = S { v: vec![1, 2] };
    s.with_is_not_known(0, |x| x / d)
}
pub fn unwrapped_cannot_prove_this(s: &S, o: Option<u32>) -> u32 {
    s.with_is_not_known(0, |x| x ^ o.unwrap())
}
pub fn borrowed_cannot_prove_this(s: &S, d: u32) -> u32 {
    let f = |x: u32| x / d;
    s.with_is_not_known(0, &f)
}
pub fn surely_cannot_prove_this() -> u32 { S { v: vec![1, 2] }.at(2) }
pub fn on_a_way_cannot_prove_this(s: &S, i: usize) -> u32 {
    if i < s.v.len() { 0 } else { s.at(i) }
}
/// panics_if: i >= s.v.len()
pub fn as_it_says(s: &S, i: usize) -> u32 { if i < s.v.len() { 0 } else { s.at(i) } }
pub fn nested_cannot_prove_this(s: &S, d: u32) -> u32 {
    s.with_is_not_known(0, |x| s.with_is_not_known(1, |y| (x ^ y) / d))
}
"#,
    );
    let source = r#"
pub struct S { v: Vec<u32> }
impl S {
    /// panics_if: i >= self.v.len()
    pub fn drops<T>(&self, i: usize, t: T) -> u32 { let _t = t; self.v[i] }
    /// panics_if: i >= self.v.len()
    pub fn into<T: Into<u32>>(&self, i: usize, t: T) -> u32 { self.v[i] ^ t.into() }
}
pub struct D(u32);
impl Drop for D { fn drop(&mut self) { let _ = 1 / self.0; } }
pub struct Z(u32);
impl From<Z> for u32 { fn from(z: Z) -> u32 { 5 / z.0 } }
pub fn by_a_drop(s: &S, d: u32) -> u32 { s.drops(0, D(d)) }
pub fn by_a_trait(s: &S, d: u32) -> u32 { s.into(0, Z(d)) }
"#;
    if rustc().is_none() {
        return;
    }
    let report = every_function(source);
    for name in ["by_a_drop", "by_a_trait"] {
        let o = pick(&report.outcomes, name);
        assert!(matches!(o, FnOutcome::Failed { .. }), "{name}: {o}");
    }
}

/// What a trait says is checked of each `impl`, and a call of whichever there is hangs on it.
#[test]
fn a_method_says_it_for_each_type() {
    let source = r#"
pub trait Tr {
    /// panics_if: x > 7
    /// ensures: ret <= 8
    fn m(&self, x: u8) -> u8;
}
pub struct A;
#[allow(non_camel_case_types)]
pub struct B_cannot_prove_this;
impl Tr for A { fn m(&self, x: u8) -> u8 { assert!(x <= 7); x + 1 } }
impl Tr for B_cannot_prove_this { fn m(&self, x: u8) -> u8 { assert!(x <= 6); x + 1 } }
pub fn by_dyn(t: &dyn Tr, x: u8) -> u8 { t.m(x) * 2 }
pub fn by_dyn_cannot_prove_this(t: &dyn Tr, x: u8) -> u8 { t.m(x) * 32 }
pub fn by_type<T: Tr>(t: &T, x: u8) -> u8 { t.m(x) * 2 }
pub fn of_one(x: u8) -> u8 { A.m(x) * 2 }
"#;
    sorted(source);
    hangs_on(
        source,
        &[("by_dyn", &["`Tr::m`"]), ("by_type", &["`Tr::m`"]), ("of_one", &["`A::m`"])],
    );
}

/// A large function is shown once for all that call it, and what it hangs on they do too.
#[test]
fn what_is_shown_once_hangs_on_it_for_every_caller() {
    let calls = "n = field(a, ids, n)?; ".repeat(12);
    let source = with_arena(&format!(
        r#"
fn field(a: &Arena<u8>, ids: &[Id], at: usize) -> Result<usize, u8> {{
    let mut i = at;
    while i < ids.len() {{
        match *a.get(ids[i]) {{
            b'0'..=b'9' | b'.' => i += 1,
            b'\\' if i + 1 < ids.len() => i += 2,
            b',' | b' ' => return Ok(i + 1),
            c => return Err(c),
        }}
    }}
    Ok(i)
}}
pub fn record(a: &Arena<u8>, ids: &[Id]) -> Result<usize, u8> {{ let mut n = 0; {calls} Ok(n) }}
"#
    ));
    hangs_on(&source, &[("field", &["`Arena::get`"]), ("record", &["`Arena::get`"])]);
}

/// A contract that cannot be checked is not taken for one that holds.
#[test]
fn what_cannot_be_said_is_refused() {
    let Some(outcomes) = verify_all_src(&with_arena(
        r#"
/// requires: *a.get(x) > 0
pub fn in_a_clause(a: &Arena<u8>, x: Id) -> u8 { 9 / *a.get(x) }
/// panics_if: a[i] == 0
pub fn without_a_value(a: &[u8], i: usize) -> u8 { 9 / a[i] }
/// panics_if: n > 3
/// decreases: n
pub fn into_itself(n: u32) -> u32 { if n > 3 { panic!() } if n == 0 { 0 } else { into_itself(n - 1) } }
/// panics_if: ret == 0
pub fn of_the_end(n: u32) -> u32 { if n == 0 { panic!() } n }
pub fn over_a_loop(n: u32) -> u32 {
    let mut i = 0;
    /// panics_if: i > n
    while i < n { i += 1; }
    i
}
"#,
    )) else {
        return;
    };
    for name in ["in_a_clause", "without_a_value", "into_itself", "of_the_end", "over_a_loop"] {
        let o = pick(&outcomes, name);
        assert!(matches!(o, FnOutcome::Skipped { .. }), "{name}: {o}");
    }
}
