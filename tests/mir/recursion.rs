//! Functions that call themselves, and what calls them, with nothing written about either.
//!
//! What gets less with each call is found: a number, a length, or how much of a tree is left.
//! What is shown of such a function is then all that is said of a call to it, so a caller must not
//! be told more than that: that it left alone what it can write, gives what it gave before, or
//! ends.

use crate::support::sorted;

#[test]
fn a_number_or_a_length_gets_less_with_each_call() {
    sorted(
        r#"
pub fn digits(val: u64) -> usize { if val < 10 { 1 } else { 1 + digits(val / 10) } }
pub fn count(n: u64) -> u64 { if n == 0 { 0 } else { 1 + count(n - 1) } }
pub fn fib(n: u32) -> u32 { if n < 2 { n } else { fib(n - 1).wrapping_add(fib(n - 2)) } }
pub fn bits(n: u32) -> u32 { if n == 0 { 0 } else { (n & 1) + bits(n >> 1) } }
pub fn gcd(a: u32, b: u32) -> u32 { if b == 0 { a } else { gcd(b, a % b) } }
pub fn sum(s: &[u8]) -> u32 {
    match s { [] => 0, [a, rest @ ..] => sum(rest).wrapping_add(*a as u32) }
}
pub fn bin(s: &[u32], x: u32) -> bool {
    if s.is_empty() { return false; }
    let m = s.len() / 2;
    if s[m] == x { true } else if s[m] < x { bin(&s[m + 1..], x) } else { bin(&s[..m], x) }
}
pub fn between(lo: usize, hi: usize, s: &[u8]) -> u8 {
    if lo >= hi { return 0; }
    let m = lo + (hi - lo) / 2;
    if m < s.len() && s[m] > 3 { between(lo, m, s) } else { between(m + 1, hi, s) }
}
// One of the two gets shorter, and which of them hangs on what is in them.
pub fn merge(a: &[u32], b: &[u32], out: &mut Vec<u32>) {
    match (a, b) {
        ([], _) => out.extend_from_slice(b),
        (_, []) => out.extend_from_slice(a),
        ([x, r @ ..], [y, t @ ..]) => {
            if x < y { out.push(*x); merge(r, b, out) } else { out.push(*y); merge(a, t, out) }
        }
    }
}
pub fn quad(s: &[u8]) -> u32 {
    let [_, rest @ ..] = s else { return 0 };
    let mut t = 0u32;
    for x in s { t = t.wrapping_add(*x as u32); }
    quad(rest).wrapping_add(t)
}
pub fn fill(s: &mut [u8]) { if let [a, rest @ ..] = s { *a = 7; fill(rest) } }

pub fn past_the_end_cannot_prove_this(i: usize, s: &[u8]) -> u8 {
    if i > s.len() { 0 } else { s[i] ^ past_the_end_cannot_prove_this(i + 1, s) }
}
pub fn forever_is_not_known(n: u32) -> u32 {
    if n == 7 { 0 } else { forever_is_not_known(n.wrapping_mul(3)) }
}
pub fn the_same_is_not_known(n: u32) -> u32 {
    if n == 0 { 0 } else { the_same_is_not_known(n) }
}
pub fn collatz_is_not_known(n: u32) -> u32 {
    if n <= 1 { return 0; }
    if n % 2 == 0 { return collatz_is_not_known(n / 2); }
    collatz_is_not_known(n.wrapping_mul(3).wrapping_add(1))
}
"#,
    );
}

#[test]
fn functions_that_call_one_another_end_when_what_they_pass_on_gets_less() {
    sorted(
        r#"
pub fn up(s: &[u8], n: u32) -> u32 {
    let mut k = 0u32;
    for x in s { if *x == 7 { k ^= n } }
    if n == 0 { k } else { down(s, n - 1) }
}
pub fn down(s: &[u8], n: u32) -> u32 {
    let mut k = 1u32;
    for x in s { if *x == 9 { k ^= n } }
    if n == 0 { k } else { up(s, n - 1) }
}
pub fn down_cannot_prove_this(s: &[u8]) -> u8 { s[down(s, 0) as usize] }
pub fn even(n: u32) -> bool { if n == 0 { true } else { odd(n - 1) } }
pub fn odd(n: u32) -> bool { if n == 0 { false } else { even(n - 1) } }
pub fn both(n: u32, m: u32) -> bool { even(n) && odd(m) }
pub fn ping_is_not_known(n: u32) -> u32 { if n == 0 { 0 } else { pong_is_not_known(n) } }
pub fn pong_is_not_known(n: u32) -> u32 { if n == 0 { 0 } else { ping_is_not_known(n) } }
pub fn a_caller_is_not_known(n: u32) -> u32 { ping_is_not_known(n) }
"#,
    );
}

#[test]
fn a_tree_is_smaller_in_each_of_its_parts() {
    sorted(
        r#"
pub struct Node { v: u32, next: Option<Box<Node>> }
impl Node {
    pub fn is_in(&self, x: u32) -> bool {
        self.v == x || match &self.next { Some(n) => n.is_in(x), None => false }
    }
    pub fn push(&mut self, x: u32) {
        match &mut self.next {
            Some(n) => n.push(x),
            None => self.next = Some(Box::new(Node { v: x, next: None })),
        }
    }
    pub fn grows_is_not_known(&mut self, x: u32) {
        self.next = Some(Box::new(Node { v: x, next: None }));
        if let Some(n) = &mut self.next { n.grows_is_not_known(x) }
    }
    pub fn again_is_not_known(&self, x: u32) -> u32 {
        if self.v == x { 0 } else { self.again_is_not_known(x) }
    }
}
pub struct Tree { v: u32, l: Option<Box<Tree>>, r: Option<Box<Tree>> }
impl Tree {
    pub fn has(&self, x: u32) -> bool {
        if x == self.v { return true; }
        let side = if x < self.v { &self.l } else { &self.r };
        match side { Some(n) => n.has(x), None => false }
    }
    pub fn insert(&mut self, x: u32) {
        let side = if x < self.v { &mut self.l } else { &mut self.r };
        match side {
            Some(n) => n.insert(x),
            None => *side = Some(Box::new(Tree { v: x, l: None, r: None })),
        }
    }
    pub fn sum(&self) -> u32 {
        let l = self.l.as_ref().map_or(0, |t| t.sum());
        let r = self.r.as_deref().map_or(0, Tree::sum);
        l.wrapping_add(r).wrapping_add(self.v)
    }
    pub fn mirror(&mut self) {
        std::mem::swap(&mut self.l, &mut self.r);
        if let Some(l) = &mut self.l { l.mirror() }
        if let Some(r) = &mut self.r { r.mirror() }
    }
    pub fn in_order(&self, out: &mut Vec<u32>) {
        if let Some(l) = &self.l { l.in_order(out) }
        out.push(self.v);
        if let Some(r) = &self.r { r.in_order(out) }
    }
}
pub fn find(t: Option<&Tree>, x: u32) -> bool {
    let Some(t) = t else { return false };
    t.v == x || find(t.l.as_deref(), x) || find(t.r.as_deref(), x)
}
pub struct Dir { size: u32, kids: Vec<Dir> }
pub fn all(d: &Dir) -> u32 {
    let mut t = d.size;
    for k in &d.kids { t = t.wrapping_add(all(k)); }
    t
}
pub enum Expr { Num(u32), Add(Box<Expr>, Box<Expr>), Neg(Box<Expr>) }
pub fn eat(e: Expr) -> u32 {
    match e { Expr::Num(n) => n, Expr::Add(a, b) => eat(*a) ^ eat(*b), Expr::Neg(a) => !eat(*a) }
}
spec! { decreases: e, ensures: ret % 2 == 0 }
pub fn doubled(e: &Expr) -> u32 {
    match e {
        Expr::Num(n) => n.wrapping_mul(2),
        Expr::Add(a, b) => doubled(a).wrapping_add(doubled(b)),
        Expr::Neg(a) => doubled(a),
    }
}
spec! { decreases: e, ensures: ret % 4 == 0 }
pub fn doubled_cannot_prove_this(e: &Expr) -> u32 {
    match e {
        Expr::Num(n) => n.wrapping_mul(2),
        Expr::Add(a, b) => {
            doubled_cannot_prove_this(a).wrapping_add(doubled_cannot_prove_this(b))
        }
        Expr::Neg(a) => doubled_cannot_prove_this(a),
    }
}
spec! { ensures: ret % 2 == 0 }
pub fn of_a_caller(e: &Expr) -> u32 { doubled(e) }
"#,
    );
}

/// What a reference leads to is no part of what has it: it can lead back to it.
#[test]
fn what_leads_back_to_itself_gets_no_smaller() {
    sorted(
        r#"
pub struct Ring { v: u32, next: Option<&'static Ring> }
pub static ONE: Ring = Ring { v: 1, next: Some(&TWO) };
pub static TWO: Ring = Ring { v: 2, next: Some(&ONE) };
pub fn round_is_not_known(r: &Ring) -> u32 {
    match r.next { Some(n) => round_is_not_known(n), None => r.v }
}
pub fn owned_is_not_known(r: Ring) -> u32 {
    match r.next { Some(n) => owned_is_not_known(Ring { v: n.v, next: n.next }), None => r.v }
}
pub fn plain(r: &Ring) -> u32 { r.v }
"#,
    );
}

/// One that breaks an invariant leaves values without it, and its callers know that.
#[test]
fn what_breaks_an_invariant_is_not_known_to_keep_it() {
    sorted(
        r#"
/// invariant: self.at <= 5
pub struct Place { at: usize }
/// breaks: Place
fn far(p: &mut Place, n: u32) { if n > 0 { p.at = 1000; far(p, n - 1) } }
/// breaks: Place
fn made(n: u32) -> Place { if n == 0 { Place { at: 1000 } } else { made(n - 1) } }
pub fn leaves_it_cannot_prove_this(p: &mut Place, n: u32) { far(p, n) }
pub fn is_near_cannot_prove_this(n: u32) {
    let mut p = Place { at: 0 };
    far(&mut p, n);
    let at = p.at;
    p.at = 0;
    assert!(at <= 5);
}
pub fn is_made_cannot_prove_this(n: u32) { let mut p = made(n); let at = p.at; p.at = 0; assert!(at <= 5) }

fn near(p: &mut Place, n: u32) { if n > 0 { p.at = 4; near(p, n - 1) } }
pub fn keeps(p: &mut Place, n: u32) { near(p, n); assert!(p.at <= 5) }
pub fn is_where_it_was_cannot_prove_this(p: &mut Place, n: u32) {
    let at = p.at;
    near(p, n);
    assert!(p.at == at);
}
"#,
    );
}

/// A caller is told that such a function ends and does not panic, and nothing of what it gives
/// or of what it writes.
#[test]
fn a_caller_is_told_no_more_than_was_shown() {
    sorted(
        r#"
pub fn sum(s: &[u8]) -> u32 {
    match s { [] => 0, [a, rest @ ..] => sum(rest).wrapping_add(*a as u32) }
}
pub fn two(s: &[u8], t: &[u8]) -> u32 { sum(s) ^ sum(t) }
pub fn halves(s: &[u8]) -> u32 { sum(s) ^ sum(&s[s.len() / 2..]) }
pub fn len(s: &[u8]) -> usize { match s { [] => 0, [_, rest @ ..] => len(rest) + 1 } }
pub fn last(s: &[u8]) -> u8 { let n = len(s); if n == 0 { 0 } else { s[n - 1] } }
pub fn last_cannot_prove_this(s: &[u8]) -> u8 { s[len(s)] }
pub fn long_cannot_prove_this(s: &[u8], t: &[u8]) -> u8 { if len(s) == 5 { t[2] } else { 0 } }
spec! { ensures: ret != 40 }
pub fn forty_cannot_prove_this(s: &[u8]) -> usize { len(s) }

pub fn fill(s: &mut [u8]) { if let [a, rest @ ..] = s { *a = 7; fill(rest) } }
pub fn is_as_long(s: &mut [u8; 3]) { fill(s); assert!(s.len() == 3); }
pub fn is_as_it_was_cannot_prove_this(s: &mut [u8; 3]) { s[0] = 1; fill(s); assert!(s[0] == 1); }
pub fn grow(v: &mut Vec<u8>, n: u32) { if n > 0 { v.push(1); grow(v, n - 1) } }
pub fn grown_cannot_prove_this(n: u32) {
    let mut v = vec![0u8];
    grow(&mut v, n);
    assert!(v.len() == 1);
}
pub fn through_is_not_known(o: Option<&mut u32>, n: u32) {
    if n > 0 { if let Some(x) = o { *x = 0; through_is_not_known(Some(x), n - 1) } }
}
pub fn behind_an_option_cannot_prove_this(n: u32) {
    let mut a = 9;
    through_is_not_known(Some(&mut a), n);
    assert!(a == 9);
}

spec! { requires: n < 100 }
pub fn up_to(n: u32) -> u32 { assert!(n < 100); if n == 0 { 0 } else { up_to(n - 1) } }
pub fn few(n: u32) -> u32 { up_to(n % 100) }
pub fn many_cannot_prove_this(n: u32) -> u32 { up_to(n) }

spec! { ensures: ret == 0 }
pub fn lies_cannot_prove_this(s: &[u8]) -> usize {
    match s { [] => 0, [_, r @ ..] => lies_cannot_prove_this(r) + 1 }
}
spec! { ensures: ret == 0 }
pub fn believes_it_cannot_prove_this(s: &[u8]) -> usize { lies_cannot_prove_this(s) }

pub trait Tr { fn m(&self) -> bool; }
pub fn general<T: Tr>(t: &T, n: u32) -> u32 { if n == 0 || t.m() { 0 } else { general(t, n - 1) } }
struct Panics_cannot_prove_this;
impl Tr for Panics_cannot_prove_this { fn m(&self) -> bool { panic!() } }
struct Fine;
impl Tr for Fine { fn m(&self) -> bool { false } }
pub fn with_fine(n: u32) -> u32 { general(&Fine, n) }
pub fn with_one_that_panics_cannot_prove_this(n: u32) -> u32 {
    general(&Panics_cannot_prove_this, n)
}
"#,
    );
}
