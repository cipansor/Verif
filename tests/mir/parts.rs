//! A caller of large functions, each looked at once and not wherever it is called; what a call
//! leaves as it was; and places in a text that are between two characters.

use crate::support::*;
use verif::mir::verify::FnOutcome;

/// Each of these is proved, and nothing that is false.
#[track_caller]
fn those_are_proved(source: &str, names: &[&str]) {
    let Some(all) = verify_all_src(source) else { return };
    for name in names {
        let o = pick(&all, name);
        assert!(o.is_verified(), "`{name}` {o}");
    }
    let wrong =
        |(n, o): &&(String, FnOutcome)| n.ends_with("_cannot_prove_this") && o.is_verified();
    assert_eq!(all.iter().filter(wrong).count(), 0, "{all:?}");
}

/// Each step has several ways to go on, and one after the other they are too many.
#[test]
fn a_caller_of_many_large_functions_is_proved_by_what_is_shown_of_them() {
    sorted(
        r#"
fn step(xs: &[u8], at: usize) -> Result<usize, u8> {
    let mut i = at;
    while i < xs.len() {
        match xs[i] {
            b'0'..=b'9' => i += 1,
            b'a' | b'b' => { if i + 1 < xs.len() && xs[i + 1] == b'c' { i += 2 } else { return Err(1) } }
            b' ' => return Ok(i),
            b'\t' if at > 0 => return Ok(i),
            b';' => break,
            c => return Err(c),
        }
    }
    Ok(i)
}
/// ensures: true
pub fn all(xs: &[u8]) -> Result<usize, u8> {
    let a = step(xs, 0)?;
    let b = step(xs, a)?;
    let c = step(xs, b)?;
    let d = step(xs, c)?;
    let e = step(xs, d)?;
    let f = step(xs, e)?;
    step(xs, f)
}
/// ensures: true
pub fn all_cannot_prove_this(xs: &[u8]) -> Result<u8, u8> {
    let a = step(xs, 0)?;
    let b = step(xs, a)?;
    let c = step(xs, b)?;
    let d = step(xs, c)?;
    let e = step(xs, d)?;
    let f = step(xs, e)?;
    Ok(xs[f])
}
/// steps: 200 * xs.len() + 500
pub fn timed(xs: &[u8]) -> Result<usize, u8> {
    let a = step(xs, 0)?;
    let b = step(xs, a)?;
    let c = step(xs, b)?;
    let d = step(xs, c)?;
    let e = step(xs, d)?;
    let f = step(xs, e)?;
    step(xs, f)
}
"#,
    );
}

/// What is needed grows with the text of a function, and not with all that there is below it: the
/// last one has 512 calls of the first.
#[test]
fn a_caller_of_callers_takes_no_longer() {
    sorted(
        r#"
fn field(s: &[u8], at: usize) -> Result<usize, u8> {
    let mut i = at;
    while i < s.len() {
        match s[i] {
            b'0'..=b'9' | b'.' => i += 1,
            b'\\' if i + 1 < s.len() => i += 2,
            b',' | b' ' => return Ok(i),
            c => return Err(c),
        }
    }
    Ok(i)
}
fn record(s: &[u8], at: usize) -> Result<usize, u8> {
    let a = field(s, at)?; let b = field(s, a)?; let c = field(s, b)?; let d = field(s, c)?;
    let e = field(s, d)?; let f = field(s, e)?; let g = field(s, f)?; field(s, g)
}
fn page(s: &[u8], at: usize) -> Result<usize, u8> {
    let a = record(s, at)?; let b = record(s, a)?; let c = record(s, b)?; let d = record(s, c)?;
    let e = record(s, d)?; let f = record(s, e)?; let g = record(s, f)?; record(s, g)
}
pub fn book(s: &[u8]) -> Result<usize, u8> {
    let a = page(s, 0)?; let b = page(s, a)?; let c = page(s, b)?; let d = page(s, c)?;
    let e = page(s, d)?; let f = page(s, e)?; let g = page(s, f)?; page(s, g)
}
pub fn after_one_cannot_prove_this(s: &[u8]) -> Result<u8, u8> { Ok(s[field(s, 0)?]) }
"#,
    );
}

/// What such a function writes is not lost, whichever way it gets there.
#[test]
fn what_the_large_functions_write_is_written() {
    let source = r#"
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};
static HITS: AtomicU32 = AtomicU32::new(0);
pub enum E { A, B(u8) }
// every one of these is large, for it has a loop
fn sum(xs: &[u8], into: &Cell<u32>) -> Result<usize, E> {
    let mut i = 0;
    while i < xs.len() {
        match xs[i] { b'0'..=b'9' => { into.set(7); i += 1 } b' ' if i > 3 => return Ok(i), b'a' => return Err(E::A), b';' => i += 1, c => return Err(E::B(c)) }
    }
    Ok(i)
}
/// ensures: ret.is_err() || ret.is_ok()
pub fn cells(xs: &[u8]) -> Result<u32, E> {
    let c = Cell::new(1);
    let mut at = 0;
    at = sum(&xs[at..], &c)?; at = sum(&xs[at..], &c)?; at = sum(&xs[at..], &c)?; at = sum(&xs[at..], &c)?; at = sum(&xs[at..], &c)?; at = sum(&xs[at..], &c)?; 
    sum(&xs[at..], &c)?;
    Ok(c.get())
}
/// ensures: ret.is_err() || ret == Ok(1)
pub fn cells_cannot_prove_this(xs: &[u8]) -> Result<u32, ()> {
    let c = Cell::new(1);
    let mut at = 0;
    at = sum(&xs[at..], &c).map_err(|_| ())?; at = sum(&xs[at..], &c).map_err(|_| ())?; at = sum(&xs[at..], &c).map_err(|_| ())?; at = sum(&xs[at..], &c).map_err(|_| ())?; at = sum(&xs[at..], &c).map_err(|_| ())?; at = sum(&xs[at..], &c).map_err(|_| ())?; 
    sum(&xs[at..], &c).map_err(|_| ())?;
    Ok(c.get())
}
fn pick<'a>(xs: &'a mut [u8], by: &[u8]) -> &'a mut [u8] {
    let mut i = 0;
    while i < xs.len() && i < by.len() {
        match by[i] { b'0'..=b'9' => i += 1, b' ' if i > 3 => break, b'a' => return &mut xs[i..], b';' => i += 1, _ => return &mut xs[..i] }
    }
    xs
}
/// ensures: ret == 5
pub fn lent_cannot_prove_this(by: &[u8]) -> u8 {
    let mut a = [5u8; 6];
    for _ in 0..1 { let r = pick(&mut a, by); let r = pick(r, by); let r = pick(r, by); let r = pick(r, by); let r = pick(r, by); let r = pick(r, by); let r = pick(r, by); if let Some(x) = r.first_mut() { *x = 6; } }
    a[0]
}
fn count(xs: &[u8]) -> Result<usize, E> {
    let mut i = 0;
    while i < xs.len() {
        match xs[i] { b'0'..=b'9' => { HITS.store(9, Ordering::Relaxed); i += 1 } b' ' if i > 3 => return Ok(i), b'a' => return Err(E::A), b';' => i += 1, c => return Err(E::B(c)) }
    }
    Ok(i)
}
/// ensures: ret.is_err() || ret == Ok(0)
pub fn shared_cannot_prove_this(xs: &[u8]) -> Result<u32, ()> {
    HITS.store(0, Ordering::Relaxed);
    let mut at = 0;
    at = count(&xs[at..]).map_err(|_| ())?; at = count(&xs[at..]).map_err(|_| ())?; at = count(&xs[at..]).map_err(|_| ())?; at = count(&xs[at..]).map_err(|_| ())?; at = count(&xs[at..]).map_err(|_| ())?; at = count(&xs[at..]).map_err(|_| ())?; 
    count(&xs[at..]).map_err(|_| ())?;
    Ok(HITS.load(Ordering::Relaxed))
}
fn put(xs: &[u8], into: &Rc<RefCell<Vec<u8>>>) -> Result<usize, E> {
    let mut i = 0;
    while i < xs.len() {
        match xs[i] { b'0'..=b'9' => { into.borrow_mut().push(xs[i]); i += 1 } b' ' if i > 3 => return Ok(i), b'a' => return Err(E::A), b';' => i += 1, c => return Err(E::B(c)) }
    }
    Ok(i)
}
/// ensures: ret.is_err() || ret == Ok(0)
pub fn owned_cannot_prove_this(xs: &[u8]) -> Result<usize, ()> {
    let v = Rc::new(RefCell::new(Vec::new()));
    let mut at = 0;
    at = put(&xs[at..], &v).map_err(|_| ())?; at = put(&xs[at..], &v).map_err(|_| ())?; at = put(&xs[at..], &v).map_err(|_| ())?; at = put(&xs[at..], &v).map_err(|_| ())?; at = put(&xs[at..], &v).map_err(|_| ())?; at = put(&xs[at..], &v).map_err(|_| ())?; 
    put(&xs[at..], &v).map_err(|_| ())?;
    let n = v.borrow().len();
    Ok(n)
}
"#;
    those_are_proved(source, &["cells"]);
}

/// A function that is not run changes the fields that it writes to and no others.
#[test]
fn what_a_call_does_not_touch_is_as_it_was() {
    sorted(
        r#"
pub struct L<'a> { s: &'a [u8], at: usize, n: u32, b: Box<u32>, v: Vec<u8> }
fn only_at(l: &mut L, d: u32) -> bool { if d == 0 { return false } l.at = 7; only_at(l, d - 1) }
fn by_ref(l: &mut L, d: u32) -> bool { if d == 0 { return false } let r = &mut l.at; *r = 7; by_ref(l, d - 1) }
fn by_method(l: &mut L, d: u32) -> bool { if d == 0 { return false } l.put(); by_method(l, d - 1) }
fn by_box(l: &mut L, d: u32) -> bool { if d == 0 { return false } *l.b = 7; by_box(l, d - 1) }
fn by_closure(l: &mut L, d: u32) -> bool { if d == 0 { return false } let mut f = || l.n = 7; f(); by_closure(l, d - 1) }
fn by_swap(l: &mut L, d: u32) -> bool { if d == 0 { return false } let mut n = 7; std::mem::swap(&mut l.n, &mut n); by_swap(l, d - 1) }
fn by_push(l: &mut L, d: u32) -> bool { if d == 0 { return false } l.v.push(7); by_push(l, d - 1) }
fn by_alias(l: &mut L, d: u32) -> bool { if d == 0 { return false } let k = &mut *l; let m = k; m.n = 7; by_alias(l, d - 1) }
fn by_ptr(l: &mut L, d: u32) -> bool { if d == 0 { return false } let p = &mut *l as *mut L; unsafe { (*p).n = 7 }; by_ptr(l, d - 1) }
fn by_all(l: &mut L, d: u32) -> bool { if d == 0 { return false } *l = L { s: &[], at: 7, n: 7, b: Box::new(7), v: Vec::new() }; by_all(l, d - 1) }
fn lends<'x>(l: &'x mut L, d: u32) -> Option<&'x mut u32> { if d == 0 { return None } if d == 1 { return Some(&mut l.n) } lends(l, d - 1) }
fn by_index(l: &mut L, d: u32) -> bool { if d == 0 { return false } if l.v.len() > 0 { l.v[0] = 7; } by_index(l, d - 1) }
fn by_iter(l: &mut L, d: u32) -> bool { if d == 0 { return false } for x in l.v.iter_mut() { *x = 7; } by_iter(l, d - 1) }
fn by_match(l: &mut L, d: u32) -> bool { if d == 0 { return false } let L { n, .. } = l; *n = 7; by_match(l, d - 1) }
impl<'a> L<'a> { fn put(&mut self) { self.n = 7; } }
fn new<'a>(s: &'a [u8]) -> L<'a> { L { s, at: 0, n: 1, b: Box::new(1), v: vec![1] } }
/// ensures: ret == s.len() as u32 + 3
/// requires: s.len() < 100
pub fn a1(s: &[u8], d: u32) -> u32 { let mut l = new(s); only_at(&mut l, d); l.s.len() as u32 + l.n + *l.b + l.v[0] as u32 }
/// ensures: ret == 0
pub fn a1_cannot_prove_this(s: &[u8], d: u32) -> usize { let mut l = new(s); only_at(&mut l, d); l.at }
/// ensures: ret == 1
pub fn a2(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_ref(&mut l, d); l.n }
/// ensures: ret == 0
pub fn a2_cannot_prove_this(s: &[u8], d: u32) -> usize { let mut l = new(s); by_ref(&mut l, d); l.at }
/// ensures: ret == 0
pub fn a3(s: &[u8], d: u32) -> usize { let mut l = new(s); by_method(&mut l, d); l.at }
/// ensures: ret == 1
pub fn a3_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_method(&mut l, d); l.n }
/// ensures: ret == 1
pub fn a4(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_box(&mut l, d); l.n }
/// ensures: ret == 1
pub fn a4_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_box(&mut l, d); *l.b }
/// ensures: ret == 1
pub fn a5_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_closure(&mut l, d); l.n }
/// ensures: ret == 1
pub fn a6(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_swap(&mut l, d); *l.b }
/// ensures: ret == 1
pub fn a6_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_swap(&mut l, d); l.n }
/// ensures: ret == 1
pub fn a7(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_push(&mut l, d); l.n }
/// ensures: ret == 1
pub fn a7_cannot_prove_this(s: &[u8], d: u32) -> usize { let mut l = new(s); by_push(&mut l, d); l.v.len() }
/// ensures: ret == 0
pub fn a8(s: &[u8], d: u32) -> usize { let mut l = new(s); by_alias(&mut l, d); l.at }
/// ensures: ret == 1
pub fn a8_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_alias(&mut l, d); l.n }
/// ensures: ret == 1
pub fn a9_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_ptr(&mut l, d); l.n }
/// ensures: ret == 1
pub fn b1_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_all(&mut l, d); l.n }
/// ensures: ret == 1
pub fn b2_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); if let Some(n) = lends(&mut l, d) { *n = 7; } l.n }
/// ensures: ret == 1
pub fn b3_cannot_prove_this(s: &[u8], d: u32) -> u8 { let mut l = new(s); by_index(&mut l, d); l.v[0] }
/// ensures: ret == 1
pub fn b4_cannot_prove_this(s: &[u8], d: u32) -> u8 { let mut l = new(s); by_iter(&mut l, d); l.v[0] }
/// ensures: ret == 0
pub fn b5(s: &[u8], d: u32) -> usize { let mut l = new(s); by_match(&mut l, d); l.at }
/// ensures: ret == 1
pub fn b5_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_match(&mut l, d); l.n }
/// ensures: ret == 1
/// requires: d > 0
pub fn b6_cannot_prove_this(d: u32) -> u8 { let mut l = new(&[]); let p = l.v.as_ptr(); by_push(&mut l, d); unsafe { *p } }
"#,
    );
}

/// There are many ways to write to a field.
#[test]
fn a_field_is_touched_by_whatever_leads_to_it() {
    sorted(
        r#"
#[repr(C)] pub struct C { a: u32, b: u32, c: [u32; 3] }
fn by_cast(l: &mut C, d: u32) -> bool { if d == 0 { return false } let p = l as *mut C as *mut u32; unsafe { *p.add(1) = 7 }; by_cast(l, d - 1) }
fn by_write(l: &mut C, d: u32) -> bool { if d == 0 { return false } unsafe { std::ptr::write(&mut l.b, 7) }; by_write(l, d - 1) }
fn by_replace(l: &mut C, d: u32) -> bool { if d == 0 { return false } let _ = std::mem::replace(l, C { a: 7, b: 7, c: [7; 3] }); by_replace(l, d - 1) }
fn by_slice(l: &mut C, d: u32) -> bool { if d == 0 { return false } l.c[..2].fill(7); by_slice(l, d - 1) }
fn by_split(l: &mut C, d: u32) -> bool { if d == 0 { return false } let (x, _) = l.c.split_at_mut(1); x[0] = 7; by_split(l, d - 1) }
fn by_max(l: &mut C, d: u32) -> bool { if d == 0 { return false } *std::cmp::max(&mut l.a, &mut l.b) = 7; by_max(l, d - 1) }
fn by_if(l: &mut C, d: u32) -> bool { if d == 0 { return false } let r = if d > 5 { &mut l.a } else { &mut l.b }; *r = 7; by_if(l, d - 1) }
fn by_dyn(l: &mut C, d: u32, f: &dyn Fn(&mut C)) -> bool { if d == 0 { return false } f(l); by_dyn(l, d - 1, f) }
fn by_option(l: &mut C, d: u32) -> bool { if d == 0 { return false } let o = Some(&mut l.b); if let Some(x) = o { *x = 7 } by_option(l, d - 1) }
fn by_tuple(l: &mut C, d: u32) -> bool { if d == 0 { return false } let o = (&mut l.b, 1); *o.0 = 7; by_tuple(l, d - 1) }
struct W<'a> { r: &'a mut C }
impl<'a> W<'a> { fn go(&mut self) { self.r.b = 7 } }
impl<'a> Drop for W<'a> { fn drop(&mut self) { self.r.a = 7 } }
fn by_struct(l: &mut C, d: u32) -> bool { if d == 0 { return false } { let mut w = W { r: &mut *l }; w.go(); } by_struct(l, d - 1) }
fn by_loop(l: &mut C, d: u32) -> bool { if d == 0 { return false } let mut p = &mut l.a; for i in 0..2 { if i == 1 { p = &mut l.b; } *p = 7; } by_loop(l, d - 1) }
fn by_two(l: &mut C, d: u32) -> bool { if d == 0 { return false } two(&mut l.a, &mut l.b); by_two(l, d - 1) }
fn two(a: &mut u32, b: &mut u32) { *b = *a }
fn by_deep(l: &mut C, d: u32) -> bool { if d == 0 { return false } one(l); by_deep(l, d - 1) }
fn one(l: &mut C) { three(l) }
fn three(l: &mut C) { let q = &mut l.b; four(q) }
fn four(l: &mut u32) { *l = 7 }
fn by_ret(l: &mut C, d: u32) -> bool { if d == 0 { return false } *get(l) = 7; by_ret(l, d - 1) }
fn get(l: &mut C) -> &mut u32 { &mut l.b }
fn by_bytes(l: &mut C, d: u32) -> bool { if d == 0 { return false } let p: &mut [u32; 5] = unsafe { std::mem::transmute(&mut *l) }; p[1] = 7; by_bytes(l, d - 1) }
fn by_addr(l: &mut C, d: u32) -> bool { if d == 0 { return false } let p = &raw mut l.b; unsafe { *p = 7 }; by_addr(l, d - 1) }
fn new() -> C { C { a: 1, b: 1, c: [1; 3] } }
/// ensures: ret == 1
pub fn c1_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_cast(&mut l, d); l.b }
/// ensures: ret == 1
pub fn c2_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_write(&mut l, d); l.b }
/// ensures: ret == 1
pub fn c3_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_replace(&mut l, d); l.b }
/// ensures: ret == 1
pub fn c4_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_slice(&mut l, d); l.c[1] }
/// ensures: ret == 1
pub fn c4(d: u32) -> u32 { let mut l = new(); by_slice(&mut l, d); l.b }
/// ensures: ret == 1
pub fn c5_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_split(&mut l, d); l.c[0] }
/// ensures: ret == 1
pub fn c6_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_max(&mut l, d); l.b }
/// ensures: ret == 1
pub fn c6b_cannot_prove_this(d: u32) -> u32 { let mut l = new(); l.b = 0; by_max(&mut l, d); l.a }
/// ensures: ret == 1
pub fn c7_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_if(&mut l, d); l.b }
/// ensures: ret == 1
pub fn c7(d: u32) -> u32 { let mut l = new(); by_if(&mut l, d); l.c[0] }
/// ensures: ret == 1
pub fn c9_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_dyn(&mut l, d, &|l| l.b = 7); l.b }
/// ensures: ret == 1
pub fn d1_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_option(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d2_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_tuple(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d3_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_struct(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d3b_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_struct(&mut l, d); l.a }
/// ensures: ret == 1
pub fn d4_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_loop(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d5_cannot_prove_this(d: u32) -> u32 { let mut l = new(); l.a = 3; by_two(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d6_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_deep(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d6(d: u32) -> u32 { let mut l = new(); by_deep(&mut l, d); l.a }
/// ensures: ret == 1
pub fn d7_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_ret(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d8_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_bytes(&mut l, d); l.b }
/// ensures: ret == 1
pub fn d9_cannot_prove_this(d: u32) -> u32 { let mut l = new(); by_addr(&mut l, d); l.b }
"#,
    );
}

/// The reference itself can be given away, and what is written there later is written to the field.
#[test]
fn what_gets_away_is_not_as_it_was() {
    sorted(
        r#"
pub struct L<'a> { s: &'a [u8], at: usize, n: u32 }
fn new<'a>(s: &'a [u8]) -> L<'a> { L { s, at: 0, n: 1 } }
fn seven() -> u32 { 7 }
fn by_call(l: &mut L, d: u32) -> bool { if d == 0 { return false } l.n = seven(); by_call(l, d - 1) }
fn same<'x, 'a>(l: &'x mut L<'a>, d: u32) -> &'x mut L<'a> { if d == 0 { l } else { same(l, d - 1) } }
fn keep_is_not_known<'x, 'a>(l: &'x mut L<'a>, d: u32, to: &mut Option<&'x mut L<'a>>) { if d == 0 { *to = Some(l) } else { keep_is_not_known(l, d - 1, to) } }
fn put_is_not_known<'x, 'a>(l: &'x mut L<'a>, d: u32, to: &mut &'x mut L<'a>) { if d == 0 { *to = l } else { put_is_not_known(l, d - 1, to) } }
/// ensures: ret == 0
pub fn e1(s: &[u8], d: u32) -> usize { let mut l = new(s); by_call(&mut l, d); l.at }
/// ensures: ret == 1
pub fn e1_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); by_call(&mut l, d); l.n }
/// requires: d > 0
/// ensures: ret == 1
pub fn e2_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); same(&mut l, d).n = 7; l.n }
/// requires: d > 0
/// ensures: ret == 1
pub fn e3_cannot_prove_this(s: &[u8], d: u32) -> u32 { let mut l = new(s); let mut o = None; keep_is_not_known(&mut l, d, &mut o); if let Some(x) = o { x.n = 7; } l.n }
/// requires: d > 0
/// ensures: ret == 1
pub fn e4_cannot_prove_this(s: &[u8], d: u32) -> u32 { let (mut l, mut m) = (new(s), new(s)); let mut o = &mut m; put_is_not_known(&mut l, d, &mut o); o.n = 7; l.n }
"#,
    );
}

/// What is behind a `&` can change where it is a cell.
#[test]
fn a_cell_is_changed_through_what_is_shared() {
    none_is_proved(
        r#"
use std::cell::{Cell, RefCell, OnceCell, UnsafeCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::Mutex;
pub struct L { a: u32, c: Cell<u32>, r: RefCell<u32>, t: AtomicU32 }
pub struct M { a: u32, r: Rc<Cell<u32>> }
pub struct N<'a> { a: u32, r: &'a Cell<u32> }
pub struct O { a: u32, r: UnsafeCell<u32> }
pub struct P { a: u32, v: Vec<Cell<u32>>, m: Option<Cell<u32>> }
pub struct Q<'a> { a: u32, r: &'a [AtomicU32] }
fn l() -> L { L { a: 1, c: Cell::new(1), r: RefCell::new(1), t: AtomicU32::new(1) } }
fn by_cell(l: &mut L, d: u32) -> bool { if d == 0 { return false } l.c.set(7); by_cell(l, d - 1) }
fn by_ref(l: &mut L, d: u32) -> bool { if d == 0 { return false } if let Ok(mut x) = l.r.try_borrow_mut() { *x = 7; } by_ref(l, d - 1) }
fn by_atom(l: &mut L, d: u32) -> bool { if d == 0 { return false } l.t.store(7, Relaxed); by_atom(l, d - 1) }
fn by_shared(l: &mut L, d: u32) -> bool { if d == 0 { return false } sh(l); by_shared(l, d - 1) }
fn sh(l: &L) { l.c.set(7) }
fn by_rc(l: &mut M, d: u32) -> bool { if d == 0 { return false } l.r.set(7); by_rc(l, d - 1) }
fn by_lent(l: &mut N, d: u32) -> bool { if d == 0 { return false } l.r.set(7); by_lent(l, d - 1) }
fn by_a(l: &mut N, d: u32) -> bool { if d == 0 { return false } l.a = 7; by_a(l, d - 1) }
fn by_unsafe(l: &mut O, d: u32) -> bool { if d == 0 { return false } unsafe { *l.r.get() = 7 }; by_unsafe(l, d - 1) }
fn by_vec(l: &mut P, d: u32) -> bool { if d == 0 { return false } for x in &l.v { x.set(7) } by_vec(l, d - 1) }
fn by_opt(l: &mut P, d: u32) -> bool { if d == 0 { return false } if let Some(x) = &l.m { x.set(7) } by_opt(l, d - 1) }
fn by_atoms(l: &mut Q, d: u32) -> bool { if d == 0 { return false } if l.r.len() > 0 { l.r[0].store(7, Relaxed) } by_atoms(l, d - 1) }
/// ensures: ret == 1
pub fn a1_cannot_prove_this(d: u32) -> u32 { let mut l = l(); by_cell(&mut l, d); l.c.get() }
/// ensures: ret == 1
pub fn a2_cannot_prove_this(d: u32) -> u32 { let mut l = l(); by_ref(&mut l, d); let x = *l.r.borrow(); x }
/// ensures: ret == 1
pub fn a3_cannot_prove_this(d: u32) -> u32 { let mut l = l(); by_atom(&mut l, d); l.t.load(Relaxed) }
/// ensures: ret == 1
pub fn a4_cannot_prove_this(d: u32) -> u32 { let mut l = l(); by_shared(&mut l, d); l.c.get() }
/// ensures: ret == 1
pub fn a5_cannot_prove_this(d: u32) -> u32 { let mut l = M { a: 1, r: Rc::new(Cell::new(1)) }; by_rc(&mut l, d); l.r.get() }
/// ensures: ret == 1
pub fn a6_cannot_prove_this(d: u32) -> u32 { let c = Cell::new(1); let mut l = N { a: 1, r: &c }; by_lent(&mut l, d); c.get() }
/// ensures: ret == 1
pub fn a6b_cannot_prove_this(d: u32) -> u32 { let c = Cell::new(1); let mut l = N { a: 1, r: &c }; by_a(&mut l, d); l.a }
/// ensures: ret == 1
pub fn a7_cannot_prove_this(d: u32) -> u32 { let mut l = O { a: 1, r: UnsafeCell::new(1) }; by_unsafe(&mut l, d); l.r.into_inner() }
/// ensures: ret == 1
pub fn a8_cannot_prove_this(d: u32) -> u32 { let mut l = P { a: 1, v: vec![Cell::new(1)], m: None }; by_vec(&mut l, d); l.v[0].get() }
/// ensures: ret == Some(1)
pub fn a9_cannot_prove_this(d: u32) -> Option<u32> { let mut l = P { a: 1, v: vec![], m: Some(Cell::new(1)) }; by_opt(&mut l, d); l.m.map(|c| c.get()) }
/// ensures: ret == 1
pub fn b1_cannot_prove_this(d: u32) -> u32 { let a = [AtomicU32::new(1)]; let mut l = Q { a: 1, r: &a }; by_atoms(&mut l, d); a[0].load(Relaxed) }
"#,
    );
}

/// An index that has gone over whole characters is between two of them.
#[test]
fn an_index_into_a_text_is_between_two_characters() {
    sorted(
        r#"
pub enum E { Zero, Over, Char(char), End }
/// ensures: true
pub fn a1(input: &str) -> Result<(u64, &str), E> {
    let mut len = 0;
    let mut value = 0u64;
    while let Some(&digit) = input.as_bytes().get(len) {
        if digit < b'0' || digit > b'9' { break; }
        if value == 0 && len > 0 { return Err(E::Zero); }
        match value.checked_mul(10).and_then(|value| value.checked_add((digit - b'0') as u64)) {
            Some(sum) => value = sum,
            None => return Err(E::Over),
        }
        len += 1;
    }
    if len > 0 { Ok((value, &input[len..])) }
    else if let Some(unexpected) = input[len..].chars().next() { Err(E::Char(unexpected)) }
    else { Err(E::End) }
}
/// ensures: true
pub fn a2(input: &str) -> &str {
    let mut len = 0;
    while let Some(&digit) = input.as_bytes().get(len) {
        if digit < b'0' || digit > b'9' { break; }
        len += 1;
    }
    &input[len..]
}
/// ensures: true
pub fn a2_cannot_prove_this(input: &str) -> &str {
    let mut len = 0;
    while let Some(&digit) = input.as_bytes().get(len) {
        if digit < 0x90 { break; }
        len += 1;
    }
    &input[len..]
}
/// ensures: true
pub fn a3(input: &str) -> Option<(u64, &str)> {
    let mut len = 0;
    let mut value = 0u64;
    while let Some(&digit) = input.as_bytes().get(len) {
        if digit < b'0' || digit > b'9' { break; }
        value = value.checked_mul(10)?.checked_add((digit - b'0') as u64)?;
        len += 1;
    }
    Some((value, &input[len..]))
}
/// ensures: true
pub fn a4(input: &str) -> Option<(u64, &str)> {
    let mut len = 0;
    let mut value = 0u64;
    while let Some(&digit) = input.as_bytes().get(len) {
        if digit < b'0' || digit > b'9' { break; }
        value = value.checked_mul(10).and_then(|value| value.checked_add((digit - b'0') as u64))?;
        len += 1;
    }
    Some((value, &input[len..]))
}
#[derive(PartialEq, Clone, Copy)]
pub enum P { Pre, Build }
/// ensures: true
pub fn i1(input: &str, pos: P) -> Result<(&str, &str), E> {
    let mut accumulated_len = 0;
    let mut segment_len = 0;
    let mut segment_has_nondigit = false;
    loop {
        match input.as_bytes().get(accumulated_len + segment_len) {
            Some(b'A'..=b'Z') | Some(b'a'..=b'z') | Some(b'-') => {
                segment_len += 1;
                segment_has_nondigit = true;
            }
            Some(b'0'..=b'9') => { segment_len += 1; }
            boundary => {
                if segment_len == 0 {
                    if accumulated_len == 0 && boundary != Some(&b'.') { return Ok(("", input)); }
                    else { return Err(E::End); }
                }
                if pos == P::Pre && segment_len > 1 && !segment_has_nondigit
                    && input[accumulated_len..].starts_with('0') { return Err(E::Zero); }
                accumulated_len += segment_len;
                if boundary == Some(&b'.') {
                    accumulated_len += 1;
                    segment_len = 0;
                    segment_has_nondigit = false;
                } else {
                    return Ok(input.split_at(accumulated_len));
                }
            }
        }
    }
}
/// ensures: true
pub fn i2(input: &str) -> Result<(&str, &str), E> {
    let mut acc = 0;
    let mut seg = 0;
    loop {
        match input.as_bytes().get(acc + seg) {
            Some(b'0'..=b'9') => { seg += 1; }
            boundary => {
                if seg == 0 { return Err(E::End); }
                acc += seg;
                if boundary == Some(&b'.') { acc += 1; seg = 0; } else { return Ok(input.split_at(acc)); }
            }
        }
    }
}
/// ensures: true
pub fn i3(input: &str) -> &str {
    let mut i = 0;
    let b = input.as_bytes();
    while i < b.len() && b[i].is_ascii_alphanumeric() { i += 1; }
    &input[i..]
}
/// ensures: true
pub fn i4(input: &str) -> &str {
    let b = input.as_bytes();
    let (mut acc, mut seg) = (0, 0);
    while acc + seg < b.len() && b[acc + seg] < 128 { if b[acc + seg] == b'.' { acc += seg + 1; seg = 0; } else { seg += 1; } }
    &input[acc..acc + seg]
}
"#,
    );
}

/// The sum of two is in front of the end, and neither of them says so.
#[test]
fn two_that_are_added_are_not_too_far_together() {
    sorted(
        r#"
pub fn last(b: &[u8]) -> &[u8] {
    let (mut from, mut len) = (0, 0);
    while let Some(c) = b.get(from + len) { if *c == b'.' { from += len + 1; len = 0; } else { len += 1; } }
    &b[from..from + len]
}
pub fn last_cannot_prove_this(b: &[u8]) -> &[u8] {
    let (mut from, mut len) = (0, 0);
    while let Some(c) = b.get(from + len) { if *c == b'.' { from += len + 2; len = 0; } else { len += 1; } }
    &b[from..from + len]
}
"#,
    );
}

/// The same of an index that a struct has beside its text.
#[test]
fn a_struct_has_a_place_in_a_text() {
    sorted(
        r#"
pub struct Lex<'a> { s: &'a str, at: usize }
impl<'a> Lex<'a> {
    pub fn new(s: &'a str) -> Self { Lex { s, at: 0 } }
    pub fn skip(&mut self) {
        let b = self.s.as_bytes();
        while self.at < b.len() && b[self.at] == b' ' { self.at += 1; }
    }
    pub fn word(&mut self) -> &'a str {
        let b = self.s.as_bytes();
        let from = self.at;
        while self.at < b.len() && b[self.at] == b'a' { self.at += 1; }
        &self.s[from..self.at]
    }
    pub fn word2(&mut self) -> Option<&'a str> {
        let b = self.s.as_bytes();
        let from = self.at;
        while self.at < b.len() { match b[self.at] { b'a'..=b'z' | b'-' => self.at += 1, b' ' | b',' => break, b'0'..=b'9' if self.at > from => self.at += 1, _ => return None } }
        Some(&self.s[from..self.at])
    }
    pub fn rest(&self) -> &'a str { &self.s[self.at..] }
}
pub struct Lax<'a> { s: &'a str, at: usize }
impl<'a> Lax<'a> {
    pub fn new(s: &'a str) -> Self { Lax { s, at: 0 } }
    pub fn skip(&mut self) {
        let b = self.s.as_bytes();
        if self.at < b.len() { self.at += 1; }
    }
    pub fn rest_cannot_prove_this(&self) -> &'a str { &self.s[self.at..] }
}
pub struct Two<'a> { s: &'a str, at: usize }
impl<'a> Two<'a> {
    pub fn new(s: &'a str) -> Self { Two { s, at: 0 } }
    pub fn word1(&mut self) -> Option<&'a str> {
        let b = self.s.as_bytes();
        let from = self.at;
        while self.at < b.len() { match b[self.at] { b'a'..=b'z' | b'-' => self.at += 1, b' ' | b',' => break, _ => return None } }
        Some(&self.s[from..self.at])
    }
    pub fn word2(&mut self) -> Option<&'a str> {
        let b = self.s.as_bytes();
        let from = self.at;
        while self.at < b.len() { match b[self.at] { b'a'..=b'z' | b'-' => self.at += 1, b' ' | b',' => break, b'0'..=b'9' if self.at > from => self.at += 1, _ => return None } }
        Some(&self.s[from..self.at])
    }
}
"#,
    );
}

/// It is found where the words are read by one method, and asked for by a function with many calls.
#[test]
fn a_scanner_that_is_asked_for_many_words() {
    sorted(
        r#"
pub struct Lex<'a> { s: &'a str, at: usize }
impl<'a> Lex<'a> {
    fn word(&mut self) -> Option<&'a str> {
        let (b, from) = (self.s.as_bytes(), self.at);
        while self.at < b.len() {
            match b[self.at] {
                b'a'..=b'z' | b'-' => self.at += 1,
                b' ' => break,
                _ => return None,
            }
        }
        let word = &self.s[from..self.at];
        if self.at < b.len() { self.at += 1; }
        Some(word)
    }
}
pub fn words(s: &str) -> Option<usize> {
    let mut l = Lex { s, at: 0 };
    let a = l.word()?; let b = l.word()?; let c = l.word()?; let d = l.word()?; let e = l.word()?; let f = l.word()?;
    Some(a.len() ^ b.len() ^ c.len() ^ d.len() ^ e.len() ^ f.len())
}
pub fn after_two_cannot_prove_this(s: &str) -> Option<u8> {
    let mut l = Lex { s, at: 0 };
    let a = l.word()?; let _ = l.word()?;
    Some(s.as_bytes()[l.at] ^ a.len() as u8)
}
"#,
    );
}

/// It is made by nobody but a caller of many of its methods.
#[test]
fn a_scanner_that_only_a_long_function_makes() {
    sorted(
        r#"
pub struct Tokens<'a> { s: &'a str, at: usize }
impl<'a> Tokens<'a> {
    fn word(&mut self) -> Option<&'a str> {
        let (b, from) = (self.s.as_bytes(), self.at);
        while self.at < b.len() {
            match b[self.at] {
                b'a'..=b'z' | b'-' => self.at += 1,
                b' ' => break,
                _ => return None,
            }
        }
        let word = &self.s[from..self.at];
        if self.at < b.len() { self.at += 1; }
        Some(word)
    }
}
pub fn tokens(s: &str) -> Option<usize> {
    let mut l = Tokens { s, at: 0 };
    let a = l.word()?; let b = l.word()?; let c = l.word()?; let d = l.word()?; let e = l.word()?; let f = l.word()?;
    let g = l.word()?; let h = l.word()?; let i = l.word()?; let j = l.word()?; let k = l.word()?; 
    Some(a.len() ^ b.len() ^ c.len() ^ d.len() ^ e.len() ^ f.len() ^ g.len() ^ h.len() ^ i.len() ^ j.len() ^ k.len() ^ l.at)
}
pub fn first_cannot_prove_this(s: &str) -> u8 { s.as_bytes()[0] }
"#,
    );
}

/// Who took a function to keep what is guessed of a struct is looked at again when that one is let
/// off, since it does not.
#[test]
fn a_function_that_is_let_off_is_not_taken_to_keep_the_guess() {
    sorted(
        r#"
pub struct Room { len: usize, cap: usize }
impl Room {
    pub fn new(cap: usize) -> Room { Room { len: 0, cap } }
    fn far(&mut self, s: &[u8]) -> Result<usize, u8> {
        let mut i = 0;
        while i < s.len() {
            match s[i] {
                b'0'..=b'9' | b'.' => i += 1,
                b'!' => { self.len = self.cap.wrapping_add(1); i += 1 }
                b'\\' if i + 1 < s.len() => i += 2,
                b',' | b' ' => return Ok(i),
                c => return Err(c),
            }
        }
        Ok(i)
    }
    pub fn some(&mut self, s: &[u8]) -> Result<usize, u8> {
        let mut at = 0;
        self.len = 0;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        at ^= self.far(s)?;
        Ok(at)
    }
    pub fn left_cannot_prove_this(&self) -> usize { self.cap - self.len }
}
pub struct Shelf { len: usize, cap: usize }
impl Shelf {
    pub fn new(cap: usize) -> Shelf { Shelf { len: 0, cap } }
    fn near(&mut self, s: &[u8]) -> Result<usize, u8> {
        let mut i = 0;
        while i < s.len() {
            match s[i] {
                b'0'..=b'9' | b'.' => i += 1,
                b'!' => { self.len = self.cap; i += 1 }
                b'\\' if i + 1 < s.len() => i += 2,
                b',' | b' ' => return Ok(i),
                c => return Err(c),
            }
        }
        Ok(i)
    }
    pub fn some(&mut self, s: &[u8]) -> Result<usize, u8> {
        let mut at = 0;
        self.len = 0;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        at ^= self.near(s)?;
        Ok(at)
    }
    pub fn left(&self) -> usize { self.cap - self.len }
}
"#,
    );
}
