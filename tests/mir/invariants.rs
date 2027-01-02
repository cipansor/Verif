//! `invariant:` over a struct: what every function keeps, and what every function may use.
//!
//! The second is only as good as the first, so most of this is ways to break one that are easy
//! to overlook: a `&mut` to a field that is given out, a constant, a constructor that is handed
//! to `map`, a `CAP` of zero.

use crate::support::{
    Files, SPEC, names, pick, probe_opts, rustc, sorted, told_apart, verdict, verify_all_outcomes,
};
use verif::mir::verify::{self, FnOutcome, MirOptions};

const STACK: &str = "
/// invariant: self.len <= 4
#[derive(Clone, Default, PartialEq)]
pub struct Stack { xs: [u32; 4], len: usize }
";

/// The verdict on each function, and what is reported as not checked.
fn verdicts(source: &str) -> (Vec<(String, FnOutcome)>, Vec<String>) {
    verify_all_outcomes(&format!("{SPEC}{STACK}{source}"))
}

/// Every one of these can break an invariant, and none may be `verified`.
fn none_keeps_it(source: &str, functions: usize) {
    if rustc().is_none() {
        return;
    }
    let (outcomes, _) = verdicts(source);
    let bad = outcomes.iter().filter(|(n, _)| n.contains("bad"));
    let bad: Vec<_> = bad.inspect(|(n, o)| assert!(!o.is_verified(), "{n}: {o}")).collect();
    assert_eq!(bad.len(), functions, "{:?}", outcomes.iter().map(|o| &o.0).collect::<Vec<_>>());
}

#[test]
fn it_is_kept_and_can_be_used() {
    told_apart(&format!(
        "{STACK}{}",
        r#"
impl Stack {
    pub fn new() -> Stack { Stack { xs: [0; 4], len: 0 } }
    pub fn full_cannot_prove_this() -> Stack { Stack { xs: [0; 4], len: 5 } }
    /// ensures: ret == (old(self.len) < 4)
    pub fn push(&mut self, x: u32) -> bool {
        if self.len == 4 { return false; }
        self.xs[self.len] = x;
        self.len += 1;
        true
    }
    /// ensures: ret.is_some() == (old(self.len) > 0)
    pub fn pop(&mut self) -> Option<u32> {
        if self.len == 0 { return None; }
        self.len -= 1;
        Some(self.xs[self.len])
    }
    pub fn grow_cannot_prove_this(&mut self) { self.len += 1; }
    /// ensures: ret.len() == self.len
    pub fn as_slice(&self) -> &[u32] { &self.xs[..self.len] }
    pub fn through_cannot_prove_this(&mut self) { more(&mut self.len) }
}
fn more(n: &mut usize) { if *n < 10 { *n += 1; } }

/// ensures: ret <= 4
pub fn first(all: &[Stack]) -> usize { if all.is_empty() { 0 } else { all[0].len } }
/// ensures: ret <= 3
pub fn first_cannot_prove_this(all: &[Stack]) -> usize { if all.is_empty() { 0 } else { all[0].len } }
/// ensures: ret == all.iter().all(|s| s.len <= 4)
pub fn all(all: &[Stack]) -> bool { true }
/// ensures: ret == all.iter().all(|s| s.len <= 3)
pub fn all_cannot_prove_this(all: &[Stack]) -> bool { true }
/// ensures: ret <= 4
pub fn some(s: Option<Stack>) -> usize { s.map_or(0, |s| s.len) }
pub fn one(all: &mut [Stack], i: usize) { if i < all.len() { all[i].len = 0; } }
pub fn one_cannot_prove_this(all: &mut [Stack], i: usize) { if i < all.len() { all[i].len = 7; } }
pub fn give(n: usize) -> Option<Stack> { (n <= 4).then(|| Stack { xs: [1; 4], len: n }) }
pub fn give_cannot_prove_this(n: usize) -> Option<Stack> { (n <= 5).then(|| Stack { xs: [1; 4], len: n }) }
pub fn two() -> Vec<Stack> { vec![Stack::new(), Stack::new()] }
pub fn swapped(a: &mut Stack, b: &mut Stack) { std::mem::swap(&mut a.len, &mut b.len) }
"#
    ));
}

/// In a `spec!`, over a tuple struct, a `Vec` in one, and each element of it.
#[test]
fn it_can_be_about_anything_in_the_struct() {
    told_apart(
        r#"
spec! { invariant: self.0.len() <= 3 }
pub struct Few(Vec<u8>);
impl Few {
    pub fn push(&mut self, x: u8) { if self.0.len() < 3 { self.0.push(x) } }
    pub fn push_cannot_prove_this(&mut self, x: u8) { if self.0.len() < 4 { self.0.push(x) } }
    pub fn slice(&mut self) -> &mut [u8] { &mut self.0 }
    pub fn vec_cannot_prove_this(&mut self) -> &mut Vec<u8> { &mut self.0 }
}

/// invariant: self.xs.iter().all(|x| *x < 10)
pub struct Digits { xs: Vec<u8> }
impl Digits {
    pub fn push(&mut self, x: u8) { if x < 10 { self.xs.push(x) } }
    pub fn add_cannot_prove_this(&mut self, x: u8) { if x <= 10 { self.xs.push(x) } }
    /// requires: i < self.xs.len()
    /// ensures: ret < 10
    pub fn get(&self, i: usize) -> u8 { self.xs[i] }
    /// requires: i < self.xs.len()
    /// ensures: ret < 9
    pub fn get_cannot_prove_this(&self, i: usize) -> u8 { self.xs[i] }
    /// requires: i < self.xs.len()
    pub fn elem_cannot_prove_this(&mut self, i: usize) -> &mut u8 { &mut self.xs[i] }
}

/// invariant: self.next.is_none() || self.n > 0
pub struct List { n: u32, next: Option<Box<List>> }
/// ensures: ret > 0
pub fn own(x: &List) -> u32 { if x.next.is_some() { x.n } else { 1 } }
/// ensures: ret > 0
pub fn next_cannot_prove_this(x: &List) -> u32 { x.next.as_ref().map_or(1, |n| n.n) }
pub fn cons(x: List) -> List { List { n: 1, next: Some(Box::new(x)) } }
pub fn cons_cannot_prove_this(x: List, n: u32) -> List { List { n, next: Some(Box::new(x)) } }

// What it is about can be somewhere else.
/// invariant: *self.n <= 9
pub struct Low<'a> { n: &'a mut usize }
impl<'a> Low<'a> {
    pub fn new(n: &'a mut usize) -> Low<'a> { *n = 3; Low { n } }
    pub fn new_cannot_prove_this(n: &'a mut usize) -> Low<'a> { Low { n } }
    pub fn set(&mut self, k: usize) { *self.n = k % 10; }
    pub fn set_cannot_prove_this(&mut self, k: usize) { *self.n = k % 11; }
    pub fn inner_cannot_prove_this(&mut self) -> &mut usize { self.n }
}

// By a method, and with constants of the type and of the crate.
/// invariant: self.even() && self.n <= Self::MOST && self.n >= LEAST
pub struct Even { n: u32 }
const LEAST: u32 = 2;
impl Even {
    pub const MOST: u32 = 100;
    fn even(&self) -> bool { self.n % 2 == 0 }
    /// ensures: ret % 2 == 0 && ret >= 2 && ret <= 100
    pub fn get(&self) -> u32 { self.n }
    pub fn less(&mut self) { if self.n > 2 { self.n -= 2; } }
    pub fn less_cannot_prove_this(&mut self) { if self.n > 1 { self.n -= 2; } }
}
"#,
    );
}

/// What is written through a `&mut` after the function that gave it out has returned.
#[test]
fn it_holds_whatever_is_written_later() {
    told_apart(
        r#"
/// invariant: self.a <= self.b
pub struct P { a: usize, b: usize }
impl P {
    pub fn a_cannot_prove_this(&mut self) -> &mut usize { &mut self.a }
    /// requires: self.b == usize::MAX
    pub fn a(&mut self) -> &mut usize { &mut self.a }
    pub fn both_cannot_prove_this(&mut self) -> (&mut usize, &mut usize) { (&mut self.a, &mut self.b) }
    pub fn some_cannot_prove_this(&mut self, k: bool) -> Option<&mut usize> { k.then_some(&mut self.b) }
}
pub struct W { pub p: P, q: [P; 3], r: Vec<P> }
impl W {
    pub fn p_a_cannot_prove_this(&mut self) -> &mut usize { &mut self.p.a }
    pub fn q_cannot_prove_this(&mut self, i: usize) -> Option<&mut usize> {
        if i < 3 { Some(&mut self.q[i].a) } else { None }
    }
    pub fn r_cannot_prove_this(&mut self, i: usize) -> Option<&mut usize> {
        if i < self.r.len() { Some(&mut self.r[i].a) } else { None }
    }
    // Whoever has all of a `P` keeps what is said of it.
    pub fn r(&mut self, i: usize) -> Option<&mut P> {
        if i >= self.r.len() { return None; }
        let p = &mut self.r[i];
        p.a = 0;
        Some(p)
    }
    pub fn take(&mut self) -> P { std::mem::replace(&mut self.p, P { a: 1, b: 1 }) }
    pub fn take_cannot_prove_this(&mut self) -> P { std::mem::replace(&mut self.p, P { a: 1, b: 0 }) }
}

// One that is about what another one says of itself.
/// invariant: self.p.a >= 5
pub struct Outer { p: P }
impl Outer {
    /// ensures: ret >= 5
    pub fn b(&self) -> usize { self.p.b }
    pub fn p_cannot_prove_this(&mut self) -> &mut P { &mut self.p }
    pub fn down(&mut self) { if self.p.a > 5 { self.p.a -= 1; } }
    pub fn down_cannot_prove_this(&mut self) { if self.p.a > 5 { self.p.b -= 1; } }
}
"#,
    );
}

/// The invariant is only there where a value is. With `CAP = 0` there is none, so that nothing
/// follows from an empty slice of them.
#[test]
fn nothing_follows_from_a_value_that_is_not_there() {
    told_apart(
        r#"
/// invariant: self.len < CAP
#[derive(Clone)]
pub struct Ring<const CAP: usize> { len: usize }
/// ensures: CAP > 0
pub fn one<const CAP: usize>(x: &Ring<CAP>) -> usize { x.len }
/// ensures: CAP > 0
pub fn some_cannot_prove_this<const CAP: usize>(x: Option<&Ring<CAP>>) {}
/// ensures: CAP > 0
pub fn row_cannot_prove_this<const CAP: usize>(x: &[Ring<CAP>]) -> usize {
    if x.len() > 0 { x[0].len } else { 0 }
}
/// ensures: CAP > 0
pub fn none_cannot_prove_this<const CAP: usize>() -> Option<Ring<CAP>> { None }
/// requires: CAP > 3
pub fn make<const CAP: usize>() -> Ring<CAP> { Ring { len: 3 } }
pub fn make_cannot_prove_this<const CAP: usize>() -> Ring<CAP> { Ring { len: 0 } }
impl<const CAP: usize> Ring<CAP> {
    pub const ZERO_cannot_prove_this: Ring<CAP> = Ring { len: 0 };
    pub const FOUR: Ring<5> = Ring { len: 4 };
}

// These read what is in there before it is known whether anything is.
/// ensures: CAP > 0
pub fn map_cannot_prove_this<const CAP: usize>(x: Option<&Ring<CAP>>) -> usize { x.map_or(0, |r| r.len) }
/// ensures: x.is_none() || CAP > 0
pub fn map<const CAP: usize>(x: Option<&Ring<CAP>>) -> usize { x.map_or(0, |r| r.len) }
/// ensures: CAP > 0
pub fn first_cannot_prove_this<const CAP: usize>(x: &[Ring<CAP>]) -> usize { x.first().map_or(0, |r| r.len) }
/// ensures: CAP > 0
pub fn max_cannot_prove_this<const CAP: usize>(x: &[Ring<CAP>]) -> usize { x.iter().map(|r| r.len).max().unwrap_or(0) }
/// ensures: CAP > 0
pub fn any_cannot_prove_this<const CAP: usize>(x: &[Ring<CAP>]) -> bool { x.iter().any(|r| r.len == 3) }
/// requires: x.is_none() || x.unwrap().len < 5
/// ensures: CAP > 0
pub fn required_cannot_prove_this<const CAP: usize>(x: Option<&Ring<CAP>>) {}
/// requires: valid(p, n)
/// ensures: CAP > 0
pub unsafe fn behind_cannot_prove_this<const CAP: usize>(p: *const Ring<CAP>, n: usize) -> usize {
    if n > 0 { unsafe { (*p).len } } else { 0 }
}
pub enum Either<const CAP: usize> { A(Ring<CAP>), B(u8) }
/// ensures: CAP > 0
pub fn both_cannot_prove_this<const CAP: usize>(e: &Either<CAP>, f: &Either<CAP>) -> bool {
    matches!((e, f), (Either::A(a), Either::A(b)) if a.len == b.len)
}
/// ensures: CAP > 0
pub fn or_cannot_prove_this<const CAP: usize>(e: Option<Ring<CAP>>, f: Option<Ring<CAP>>) -> Option<Ring<CAP>> {
    e.or(f)
}
"#,
    );
}

/// A closure can be called where the invariant is broken.
#[test]
fn a_closure_by_itself_has_no_invariant() {
    if rustc().is_none() {
        return;
    }
    let source = format!(
        "{STACK}{}",
        "pub fn outer(s: &mut Stack) -> bool {
    s.len = 9;
    let whole = |s: &Stack| if s.len > 4 { panic!() } else { true };
    whole(s)
}"
    );
    let files = Files::new(&[("f.rs", &source)]);
    let only = ["outer::{closure#0}".to_string()];
    let report = verify::verify_file(&files.path("f.rs"), &only, &probe_opts()).unwrap();
    assert!(report.outcomes.len() == 1 && report.verified() == 0, "{report}");
}

/// Nobody wrote anything over these loops. That the struct is whole at the head of one is a
/// guess like the others, and is given up where it is not true.
#[test]
fn a_loop_keeps_it() {
    told_apart(
        r#"
/// invariant: self.len <= CAP
pub struct Buf<const CAP: usize> { xs: [u8; CAP], len: usize }
impl<const CAP: usize> Buf<CAP> {
    pub fn push(&mut self, x: u8) -> Option<()> {
        if self.len >= CAP { return None; }
        self.xs[self.len] = x;
        self.len += 1;
        Some(())
    }
    pub fn fill(&mut self) { while self.len < CAP { self.xs[self.len] = 1; self.len += 1; } }
    pub fn fill_cannot_prove_this(&mut self) { while self.len <= CAP { self.len += 1; } }
    pub fn without_zeros(&mut self) {
        let mut i = 0;
        while i < self.len {
            if self.xs[i] == 0 { self.len -= 1; self.xs[i] = self.xs[self.len]; } else { i += 1; }
        }
    }
}
/// ensures: ret <= 4
pub fn many(b: &mut Buf<4>, n: usize) -> usize {
    let mut i = 0;
    while i < n { b.push(3); i += 1; }
    b.len
}
/// ensures: ret <= 3
pub fn many_cannot_prove_this(b: &mut Buf<4>, n: usize) -> usize {
    let mut i = 0;
    while i < n { b.push(3); i += 1; }
    b.len
}
/// ensures: ret <= 4
pub fn written(b: &mut Buf<4>, n: usize) -> usize {
    let mut i = 0;
    /// invariant: i <= n
    while i < n { b.push(3); i += 1; }
    b.len
}
/// decreases: n
/// ensures: true
pub fn down(s: &mut Buf<4>, n: u32) { if n > 0 { s.len = 3; down(s, n - 1); s.xs[3] = s.xs[s.len.min(3)]; } }
/// decreases: n
/// ensures: true
pub fn down_cannot_prove_this(s: &mut Buf<4>, n: u32) {
    if n > 0 { s.len = 5; down_cannot_prove_this(s, n - 1); }
}
"#,
    );
}

/// What makes one without a function of the source that says so.
#[test]
fn it_is_asked_of_what_a_macro_or_a_derive_makes_and_of_constants() {
    told_apart(&format!(
        "{STACK}{}",
        r#"
macro_rules! mk { ($n:ident, $k:expr) => { pub fn $n() -> Stack { Stack { xs: [0; 4], len: $k } } } }
mk!(two, 2);
mk!(seven_cannot_prove_this, 7);
pub const EMPTY: Stack = Stack { xs: [0; 4], len: 0 };
pub const FULL_cannot_prove_this: Stack = Stack { xs: [0; 4], len: 9 };
pub static ONE: Stack = Stack { xs: [0; 4], len: 1 };
pub static FIVE_cannot_prove_this: Stack = Stack { xs: [0; 4], len: 5 };
pub fn promoted_cannot_prove_this() -> &'static Stack { &Stack { xs: [0; 4], len: 9 } }

/// invariant: self.0.len() <= 3
pub struct Few(Vec<u8>);
pub fn map_cannot_prove_this(v: Option<Vec<u8>>) -> Option<Few> { v.map(Few) }
pub fn alias_cannot_prove_this(v: Vec<u8>) -> Few { let f = Few; f(v) }
pub fn helped_cannot_prove_this() -> Few { helper(Few) }
fn helper(f: impl Fn(Vec<u8>) -> Few) -> Few { f(vec![0; 9]) }

/// invariant: self.n > 0
#[derive(Clone)]
pub struct Some_ { n: u32 }
pub trait Make { fn make(n: u32) -> Self; }
impl Make for Some_ { fn make(n: u32) -> Some_ { Some_ { n: n | 1 } } }
pub struct Other(pub Some_);
impl Make for Other { fn make(n: u32) -> Other { Other(Some_::make(n)) } }
"#
    ));
    if rustc().is_none() {
        return;
    }
    let (outcomes, _) = verify_all_outcomes(
        "/// invariant: self.n > 0\n#[derive(Default, Clone)]\npub struct One { n: u32 }",
    );
    assert!(matches!(pick(&outcomes, "default"), FnOutcome::Failed { .. }));
    assert!(pick(&outcomes, "clone").is_verified());
}

/// Nothing is said of what cannot be followed.
#[test]
fn what_could_break_it_unseen_is_not_verified() {
    none_keeps_it(
        r#"
use std::cell::RefCell;
use std::sync::Mutex;
impl Stack {
    pub fn bad_closure<'a>(&'a mut self) -> impl FnMut() + 'a { move || self.len = 77 }
    pub fn bad_box<'a>(&'a mut self) -> Box<dyn FnMut() + 'a> { Box::new(move || self.len = 77) }
    pub fn bad_with(&mut self, f: impl Fn(&mut Stack)) { self.len += 1; f(self); self.len = 0; }
    pub fn bad_guard(&mut self) -> Guard<'_> { Guard { n: &mut self.len } }
    pub async fn bad_later(&mut self) { self.len = 9; }
    pub fn bad_owned(mut self) -> Box<dyn FnMut() -> usize> {
        Box::new(move || { let s = &mut self; s.len += 1; s.len })
    }
    pub fn bad_once(&mut self) -> std::iter::Once<&mut usize> { std::iter::once(&mut self.len) }
}
pub struct Guard<'a> { n: &'a mut usize }
pub fn bad_cell(d: &RefCell<Stack>) { d.borrow_mut().len = 9; }
pub fn bad_mutex(d: &Mutex<Stack>) { d.lock().unwrap().len = 9; }
pub fn bad_raw(s: &mut Stack) { unsafe { *(s as *mut Stack as *mut usize) = 9; } }
pub fn bad_bytes(b: [u8; 24]) -> Stack { unsafe { std::mem::transmute(b) } }
pub trait Shape { fn n(&self) -> usize; }
impl Shape for Stack { fn n(&self) -> usize { self.len } }
pub fn bad_dyn() -> Box<dyn Shape> { Box::new(Stack { xs: [0; 4], len: 9 }) }
pub fn bad_maker() -> fn(Vec<u8>) -> Few { Few }
/// invariant: self.0.len() <= 3
pub struct Few(Vec<u8>);
pub fn bad_pointer() -> *mut Stack { Box::into_raw(Box::new(Stack { xs: [0; 4], len: 9 })) }
/// requires: valid(p, 1)
pub unsafe fn bad_behind(p: *mut Stack) { unsafe { (*p).len = 7 } }
/// requires: valid(p, n) && i < n && n < 100
pub unsafe fn bad_behind_row(p: *mut Stack, n: usize, i: usize) { unsafe { (*p.add(i)).len += 1 } }
"#,
        16,
    );
}

/// Code that does not know the struct can make one of nothing, or change it. Who calls that for it
/// is asked, for nobody else can be.
#[test]
fn what_makes_one_of_any_type_does_not_go_unseen() {
    none_keeps_it(
        r#"
fn blank<T>() -> T { unsafe { std::mem::zeroed() } }
fn twice<T>() -> (T, T) { (blank(), blank()) }
fn seen<T>(b: &u8) -> &T { unsafe { &*(b as *const u8 as *const T) } }
fn put<T, U: Copy>(t: &mut T, u: U) { unsafe { *(t as *mut T as *mut U) = u } }
trait Blank: Sized { fn made() -> Self { unsafe { std::mem::zeroed() } } }
impl Blank for Odd {}
struct Row<T> { v: Option<T> }
impl<T> Row<T> { fn new() -> Self { Row { v: Some(blank()) } } }
pub struct Around { odd: Odd }
union Both { a: u8, odd: Odd }
unsafe extern "C" { fn other() -> Odd; fn change(odd: &mut Odd); }

/// invariant: self.0 % 2 == 1
#[derive(Clone, Copy)] #[repr(transparent)] pub struct Odd(u8);
pub fn bad_blank() -> Odd { blank() }
pub fn bad_twice() -> Odd { twice().0 }
pub fn bad_seen(b: &u8) -> &Odd { seen(b) }
pub fn bad_put(o: &mut Odd) { put(o, 2u8) }
pub fn bad_trait() -> Odd { Odd::made() }
pub fn bad_row() -> Odd { Row::new().v.unwrap() }
pub fn bad_around() -> Around { blank() }
pub fn bad_value() -> Odd { let f: fn() -> Odd = blank; f() }
pub fn bad_closure() -> Odd { (|| blank::<Odd>())() }
pub fn bad_union() -> Odd { let b = Both { a: 2 }; unsafe { b.odd } }
pub fn bad_other() -> Odd { unsafe { other() } }
pub fn bad_change(o: &mut Odd) { unsafe { change(o) } }
"#,
        12,
    );
    // Nobody in the crate calls these for an `Odd`, and others can.
    none_keeps_it(
        r#"
pub unsafe trait Plain: Copy {}
unsafe impl Plain for Odd {}
pub trait Wipe: Sized {
    fn bad_wipe(&mut self) { unsafe { *(self as *mut Self as *mut u8) = 0; } }
}
impl Wipe for Odd {}
pub fn bad_zero<T: Plain>() -> T { unsafe { std::mem::zeroed() } }
pub struct Get<T>(T);
impl<T: Plain> Get<T> { pub fn bad_get() -> T { unsafe { std::mem::zeroed() } } }

/// invariant: self.0 % 2 == 1
#[derive(Clone, Copy)] #[repr(transparent)] pub struct Odd(u8);
"#,
        3,
    );
    // It is nobody else's business.
    told_apart(
        r#"
fn blank<T>() -> T { unsafe { std::mem::zeroed() } }
/// invariant: self.0 % 2 == 1
pub struct Odd(u8);
impl Odd {
    pub fn new() -> Odd { Odd(blank::<u8>() + 1) }
    pub fn new_cannot_prove_this() -> Odd { Odd(blank()) }
    /// ensures: ret != 0
    pub fn get(&self) -> u8 { self.0 }
}
"#,
    );
}

/// With a trait of another crate a type can say that any bytes are one, and nothing of that is in
/// the crate. One of `std` says no such thing, and neither does what the crate has itself.
#[test]
fn a_type_that_any_bytes_are_has_no_invariant() {
    if rustc().is_none() {
        return;
    }
    let source = |says: &str| {
        format!(
            "{SPEC} /// invariant: self.0 % 2 == 1
             #[derive(Clone, Copy)] #[repr(transparent)] pub struct Odd(u8);
             impl Odd {{
                 /// ensures: ret != 0
                 pub fn get(&self) -> u8 {{ self.0 }}
             }}
             {says}"
        )
    };
    let plain = "pub unsafe trait Pod {}
                 pub fn zeroed<T: Pod>() -> T { unsafe { std::mem::zeroed() } }";
    let derives = "extern crate proc_macro;
                   #[proc_macro_derive(Pod)]
                   pub fn pod(_: proc_macro::TokenStream) -> proc_macro::TokenStream {
                       Default::default()
                   }
                   #[proc_macro]
                   pub fn nothing(_: proc_macro::TokenStream) -> proc_macro::TokenStream {
                       Default::default()
                   }
                   #[proc_macro_attribute]
                   pub fn same(
                       _: proc_macro::TokenStream,
                       item: proc_macro::TokenStream,
                   ) -> proc_macro::TokenStream {
                       item
                   }";
    const TWO: &str = "pub struct Two { pub odd: Odd }";
    const GEN: &str = "pub struct Gen<T> { pub odd: Odd, pub t: T }";
    let two = |more: &str| format!("{TWO} {more}");
    let gen_of = |more: &str| format!("{GEN} {more}");
    let other = |more: &str| format!("pub struct Other(u8); {more}");
    let cases = [
        ("plain", "unsafe impl plain::Pod for Odd {}".to_string(), false),
        ("plain", "use plain::Pod as Sync; unsafe impl Sync for Odd {}".to_string(), false),
        (
            "plain",
            "pub struct Two { pub odd: Odd } unsafe impl plain::Pod for Two {}".to_string(),
            false,
        ),
        ("plain", "pub struct Other(u8); unsafe impl plain::Pod for Other {}".to_string(), true),
        (
            "plain",
            "unsafe impl Send for Odd {} unsafe impl core::marker::Sync for Odd {}".to_string(),
            true,
        ),
        ("plain", "unsafe trait Pod {} unsafe impl Pod for Odd {}".to_string(), true),
        ("derives", "#[derive(derives::Pod)] pub struct Two { pub odd: Odd }".to_string(), false),
        ("derives", "#[derive(derives::Pod)] pub enum May { Be(Odd), No }".to_string(), false),
        ("derives", "#[derive(derives::Pod)] pub struct Other(u8);".to_string(), true),
        (
            "derives",
            "#[derive(Clone, Default)] pub struct Two { pub odd: Option<Odd> }".to_string(),
            true,
        ),
        // A field of which it is not known whether it is there, and one for every `T`.
        (
            "plain",
            "pub struct Two { pub odd: Odd, #[cfg(nothing_known)] pub x: u8 }
             unsafe impl plain::Pod for Two {}"
                .to_string(),
            false,
        ),
        ("plain", gen_of("unsafe impl plain::Pod for Gen<u8> {}"), false),
        // What another macro makes of the names that it is given.
        ("derives", "#[derives::same] pub struct Two { pub odd: Odd }".to_string(), false),
        ("derives", "#[derives::same] pub enum May { Be(Odd), No }".to_string(), false),
        ("derives", format!("#[derives::same] pub mod a {{ use super::Odd; {TWO} }}"), false),
        ("derives", two("#[derives::same(Two)] pub fn f() {}"), false),
        ("derives", two("#[derives::same] pub const N: Option<Two> = None;"), false),
        ("derives", two("derives::nothing!(Two);"), false),
        ("derives", two("pub fn f() { derives::nothing!(Two); }"), false),
        ("derives", two("pub type Al = Two; derives::nothing!(Al);"), false),
        ("derives", gen_of("pub type Al<T> = Gen<T>; derives::nothing!(Al<u8>);"), false),
        ("derives", "mod a { pub use super::Odd as Im; } derives::nothing!(a::Im);".into(), false),
        (
            "derives",
            two("macro_rules! own { ($t:ty) => { derives::nothing!{$t} } } own!(Two);"),
            false,
        ),
        ("derives", two("macro_rules! own { () => { derives::nothing!{Two} } } own!();"), false),
        ("derives", two("derives::nothing!(a b c);"), true),
        ("derives", two("#[derives::same] pub fn f(n: u8) -> u8 { n }"), true),
        ("derives", other("derives::nothing!(Other);"), true),
        ("derives", other("#[derives::same] pub fn f(o: &Other) -> u8 { o.0 }"), true),
        ("derives", two("macro_rules! own { ($t:ty) => { impl $t {} } } own!(Two);"), true),
    ];
    let named: Vec<String> = (0..cases.len()).map(|n| format!("case{n}.rs")).collect();
    let sources: Vec<String> = cases.iter().map(|(_, says, _)| source(says)).collect();
    let mut all = vec![("plain.rs", plain), ("derives.rs", derives)];
    all.extend(named.iter().zip(&sources).map(|(n, s)| (n.as_str(), s.as_str())));
    let files = Files::new(&all);
    let plain = files.with_library("plain", "rlib");
    let derives = files.with_library("derives", "proc-macro");
    for ((library, says, holds), name) in cases.iter().zip(&named) {
        let report = files.verify(name, if *library == "plain" { &plain } else { &derives });
        let get = pick(&report.outcomes, "get");
        assert_eq!(
            (get.is_verified(), report.missing.is_empty()),
            (*holds, *holds),
            "{says}: {report}"
        );
    }
}

/// An iterator over what is only read, a pointer that is written through where it does no harm,
/// and what drops one.
#[test]
fn what_cannot_break_it_is_not_in_the_way() {
    told_apart(&format!(
        "{STACK}{}",
        r#"
impl Stack {
    pub fn iter(&mut self) -> impl Iterator<Item = u32> + '_ { self.len = 0; self.xs.iter().copied() }
    pub fn pairs(&mut self) -> std::iter::Enumerate<std::slice::Iter<'_, u32>> {
        self.len = 0;
        self.xs.iter().enumerate()
    }
    pub fn clear(&mut self) { self.len = 0; }
    pub fn cleared(&mut self) -> fn(&mut Stack) { self.len = 0; Stack::clear }
    pub fn xs(&mut self) -> *mut u32 { self.len = 0; self.xs.as_mut_ptr() }
}
pub struct Cleared<'a>(&'a mut Stack);
impl Drop for Cleared<'_> { fn drop(&mut self) { self.0.len = 0; } }
/// requires: valid(p, 1)
/// ensures: ret <= 4
pub unsafe fn behind(p: *const Stack) -> usize { unsafe { (*p).len } }
/// requires: valid(p, 1)
pub unsafe fn write(p: *mut Stack) { unsafe { (*p).len = 1 } }

// It is gone when it is dropped.
/// invariant: self.n > 0
pub struct Handle { n: u32 }
impl Drop for Handle { fn drop(&mut self) { self.n = 0; } }
pub fn closed(h: &mut Handle) { *h = Handle { n: 1 } }
pub fn closed_cannot_prove_this(h: &mut Handle) { *h = Handle { n: 0 } }
"#
    ));
}

/// A function that is only called on the way says that it breaks one.
#[test]
fn a_function_can_say_that_it_breaks_it() {
    told_apart(&format!(
        "{STACK}{}",
        r#"
impl Stack {
    /// breaks: Stack
    /// requires: self.len < usize::MAX
    fn bump(&mut self) { self.len += 1; }
    pub fn there_and_back(&mut self) { self.bump(); self.len -= 1; }
    pub fn there_cannot_prove_this(&mut self) { self.bump(); }
    // It does not get it either.
    /// breaks: Stack
    /// ensures: ret <= 4
    fn len_cannot_prove_this(&self) -> usize { self.len }
}
"#
    ));
    if rustc().is_none() {
        return;
    }
    let (outcomes, _) = verdicts(
        r#"
impl Stack {
    /// breaks: Stack
    pub fn seen(&mut self) { self.len = 9; }
    /// breaks: Stack
    fn handed(&mut self) { self.len = 9; }
    pub fn hands(&mut self) -> fn(&mut Stack) { Stack::handed }
    /// breaks: Stak
    fn misspelt(&mut self) { self.len = 9; }
}
pub trait T { fn t(&mut self); }
impl T for Stack {
    /// breaks: Stack
    fn t(&mut self) { self.len = 9; }
}
/// breaks: Stack
#[unsafe(no_mangle)]
extern "C" fn linked(s: &mut Stack) { s.len = 9; }
"#,
    );
    for name in ["seen", "handed", "misspelt", "t", "linked"] {
        assert_eq!(verdict(pick(&outcomes, name)), "skipped", "{name}");
    }
}

/// Code outside the crate can set a `pub` field, and nothing can be said of what a `Cell`, an
/// atomic or a raw pointer leads to.
#[test]
fn one_that_nobody_could_keep_is_refused() {
    if rustc().is_none() {
        return;
    }
    let (outcomes, missing) = verdicts(
        r#"
use std::{cell::Cell, sync::atomic::{AtomicU32, Ordering::Relaxed}};
/// invariant: self.a <= self.b
pub struct Open { pub a: u8, b: u8 }
/// ensures: true
pub fn open(x: &Open) -> u8 { x.b - x.a }
/// invariant: self.ok()
pub struct Whole { pub a: u8, b: u8 }
impl Whole { fn ok(&self) -> bool { self.a <= self.b } }
/// ensures: true
pub fn whole(x: &Whole) -> u8 { x.b - x.a }
/// invariant: self.n.load(Relaxed) <= 4
pub struct Atomic { n: AtomicU32 }
impl Atomic { pub fn put(&self) { self.n.store(9, Relaxed) } }
/// invariant: self.n.get() <= 4
pub struct InCell { n: Cell<u32> }
/// invariant: *self.p <= 4
pub struct Raw { p: *mut u8 }
/// invariant: old(self.n) <= 4
pub struct Before { n: u8 }
/// invariant: ret <= 4
pub struct Returned { n: u8 }
/// invariant: n <= 4
pub struct Loose { n: u8 }
/// ensures: ret <= 4
pub fn loose(x: &Loose) -> u8 { x.n }
/// invariant: self.n >= 3 && self.n < 2
pub struct Never { n: u8 }
/// ensures: ret == 9
pub fn never(x: &Never) -> u8 { x.n }
/// requires: self.n <= 4
pub struct Wrong { n: u8 }
/// invariant: self.n <= 4
pub enum Neither { A }
"#,
    );
    let derived = ["clone", "default", "eq"];
    for (name, o) in outcomes.iter().filter(|(n, _)| !derived.contains(&n.as_str())) {
        assert_eq!(verdict(o), "skipped", "{name}: {o}");
    }
    let of = |s: &str| format!("the invariant of `{s}`");
    let mut wanted: Vec<String> =
        ["Open", "Whole", "Atomic", "InCell", "Raw", "Before", "Returned", "Loose"].map(of).into();
    wanted.push("a contract over `struct Wrong`, of which only an `invariant:` can be said".into());
    wanted.push("a contract over `enum Neither`, which is not a function".into());
    assert_eq!(missing, wanted);
}

/// A run of some functions says which others have to keep what it relies on.
#[test]
fn a_run_of_some_functions_names_the_others() {
    if rustc().is_none() {
        return;
    }
    let source = format!(
        "{STACK}{}",
        "impl Stack {
    /// ensures: ret <= 4
    pub fn len(&self) -> usize { self.len }
    pub fn grow(&mut self) { self.len += 1; }
}"
    );
    let files = Files::new(&[("f.rs", &source)]);
    let run = |only: &[&str], opts: &MirOptions| {
        let only: Vec<String> = only.iter().map(|n| n.to_string()).collect();
        verify::verify_file(&files.path("f.rs"), &only, opts).expect("the file compiles")
    };
    let all = run(&[], &probe_opts());
    assert!(all.not_run.is_empty() && !all.is_clean(), "{all}");
    let one = run(&["len"], &probe_opts());
    assert!(one.is_clean() && one.not_run.iter().any(|n| n == "grow"), "{one}");
    assert!(one.to_string().contains("relies on an `invariant:`"), "{one}");
    // And so does a run of the functions in some files.
    let files_ = vec![files.path("other.rs")];
    let elsewhere = run(&[], &MirOptions { files: files_, ..probe_opts() });
    assert!(elsewhere.outcomes.is_empty() && elsewhere.not_run.len() == all.outcomes.len() - 1);
    assert!(names(&elsewhere.missing).is_empty());
}

/// A destructor need not leave the value as it has to be, for nobody sees it again. A method
/// `drop` of another trait has to.
#[test]
fn only_a_destructor_may_leave_it_broken() {
    let source = |of: &str| {
        format!(
            "pub mod m {{ pub trait Drop {{ fn drop(&mut self); }} }}
             /// invariant: self.n < 4
             pub struct S {{ n: usize, xs: [u8; 4] }}
             impl {of} for S {{ fn drop(&mut self) {{ self.n = 9; }} }}
             impl S {{ pub fn new() -> S {{ S {{ n: 0, xs: [0; 4] }} }} }}"
        )
    };
    if rustc().is_none() {
        return;
    }
    let of = |source: &str, name: &str| pick(&verify_all_outcomes(source).0, name).clone();
    let std = source("Drop");
    assert!(of(&std, "drop").is_verified());
    let imported = std.replace("pub mod m", "use m::Drop; pub mod m");
    for another in [source("m::Drop"), imported] {
        assert!(matches!(of(&another, "drop"), FnOutcome::Failed { .. }), "{another}");
    }
}

/// Whoever prints a value gives its `Formatter` back, and that leads to nothing with an invariant.
/// What it writes to is changed by a `write_str`, and one of the crate is checked on its own.
#[test]
fn a_formatter_leads_to_no_invariant() {
    sorted(
        r#"
use std::fmt;
/// invariant: self.n < 10
#[derive(Debug, Clone)] pub struct S { n: u8, v: Vec<u8> }
#[derive(Debug)] pub struct Two { a: S, b: Option<S> }
#[derive(Debug)] pub enum Of { One(S), Other }
impl fmt::Display for S {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}", self.n) }
}
impl fmt::Write for S {
    fn write_str(&mut self, x: &str) -> fmt::Result { self.n = (x.len() % 10) as u8; Ok(()) }
}
pub struct Log_cannot_prove_this(S);
impl fmt::Write for Log_cannot_prove_this {
    fn write_str(&mut self, x: &str) -> fmt::Result { self.0.n = x.len() as u8; Ok(()) }
}
pub fn handed_on<'a, 'b>(s: &mut S, f: &'a mut fmt::Formatter<'b>) -> &'a mut fmt::Formatter<'b> {
    s.n = 1;
    f
}
pub fn broken_cannot_prove_this(s: &mut S, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    s.n = 10;
    f.write_str("x")
}
"#,
    );
}

/// The library has some types in two modules. The source can say either, and rustc prints one.
#[test]
fn a_type_of_two_modules_is_one() {
    sorted(
        r#"
use std::collections::hash_map::{DefaultHasher, RandomState};
pub struct S { h: RandomState, d: DefaultHasher, m: std::collections::btree_map::BTreeMap<u8, u8>, k: u8 }
pub fn renewed(s: &mut S, h: RandomState) -> u8 { s.h = h; s.k }
pub fn hashed(s: &mut S, d: DefaultHasher) -> u8 { s.d = d; s.k }
pub fn of_a_map(s: &mut S) -> usize { s.k = 1; s.m.len() }
pub fn another_cannot_prove_this(s: &mut S, h: RandomState) { s.h = h; assert!(s.k == 1); }
"#,
    );
}

/// Nothing is written through a `Cow` of a text or of bytes. One of cells leads to them.
#[test]
fn a_cow_that_is_given_out_leads_to_nothing_that_can_be_written() {
    sorted(
        r#"
use std::borrow::Cow;
use std::cell::Cell;
/// invariant: self.n <= 9
pub struct Small { n: u8 }
impl Small {
    pub fn new() -> Self { Small { n: 3 } }
    pub fn add(&mut self) { if self.n < 9 { self.n += 1; } }
    pub fn add_cannot_prove_this(&mut self) { self.n += 1; }
    pub fn name(&mut self) -> Cow<'static, str> { self.n = 2; Cow::Borrowed("x") }
    pub fn name_cannot_prove_this(&mut self) -> Cow<'static, str> { self.n = 20; Cow::Borrowed("x") }
    pub fn part<'a>(&mut self, of: &'a str) -> Cow<'a, str> {
        if of.len() > 3 { Cow::Borrowed(of) } else { Cow::Owned(of.to_string()) }
    }
    pub fn bytes<'a>(&mut self, of: &'a [u8]) -> Cow<'a, [u8]> { Cow::Borrowed(of) }
    pub fn cells_is_not_known<'a>(&mut self, of: &'a [Cell<u8>]) -> Cow<'a, [Cell<u8>]> {
        Cow::Borrowed(of)
    }
}
"#,
    );
}
