//! What a pointer can point at.
//!
//! A `&mut` among the arguments is the only way to what it points at. One that a loop or a
//! callee left behind can point at a variable that is in sight, and a raw pointer can also
//! be null, dangle, or be the same as another one.

use crate::support::*;

#[test]
fn a_raw_pointer_that_is_given_can_be_anything() {
    none_is_proved(
        r#"
spec! { ensures: true }
pub unsafe fn null_cannot_prove_this(p: *const u8) -> u8 { unsafe { *p } }
spec! { ensures: true }
pub unsafe fn unaligned_cannot_prove_this(p: *mut u32) { unsafe { *p = 1; } }
pub struct Node { pub v: u8, pub next: *mut Node }
spec! { ensures: ret == 0 }
pub unsafe fn aliased_cannot_prove_this(p: *mut u8, q: *mut u8) -> u8 {
    unsafe { *p = 0; *q = 1; *p }
}
spec! { requires: n.v == 0, ensures: ret == 0 }
pub unsafe fn circular_cannot_prove_this(n: &mut Node) -> u8 {
    let q = n.next;
    unsafe { (*q).v = 1; }
    n.v
}
"#,
    );
    // One that is made from a reference is as good as that.
    told_apart(
        r#"
spec! { ensures: ret == 1 && *x == 1 }
pub fn from_a_reference(x: &mut u8) -> u8 {
    let (p, q) = (x as *mut u8, x as *mut u8);
    unsafe { *p = 0; *q = 1; *p }
}
spec! { ensures: ret == 0 }
pub fn from_a_reference_cannot_prove_this(x: &mut u8) -> u8 {
    let (p, q) = (x as *mut u8, x as *mut u8);
    unsafe { *p = 0; *q = 1; *p }
}
"#,
    );
}

#[test]
fn a_reference_from_a_callee_can_point_at_what_was_given_to_it() {
    none_is_proved(
        r#"
unsafe extern "C" {
    /// ensures: *x == 0
    fn zero(x: &mut u8) -> &mut u8;
    /// ensures: *x == 0
    fn zero_some(x: &mut u8) -> Option<&mut u8>;
    /// ensures: *x == 0
    fn zero_from(x: *mut u8) -> bool;
}
spec! { ensures: ret == 0 }
pub fn returned_cannot_prove_this() -> u8 {
    let mut x = 0;
    let r = unsafe { zero(&mut x) };
    *r = 5;
    x
}
spec! { ensures: ret == 0 }
pub fn in_an_option_cannot_prove_this() -> u8 {
    let mut x = 0;
    if let Some(r) = unsafe { zero_some(&mut x) } { *r = 5; }
    x
}
spec! { ensures: ret == 2 }
pub fn through_a_raw_one_cannot_prove_this() -> u8 {
    let mut a = [1u8, 2];
    unsafe { zero_from(&mut a as *mut [u8; 2] as *mut u8) };
    a[1]
}
spec! { decreases: n, requires: *x == 0, ensures: *x == 0 }
pub fn of_the_recursive_call_cannot_prove_this(x: &mut u8, n: u8) -> &mut u8 {
    if n == 0 { return x; }
    let r = of_the_recursive_call_cannot_prove_this(x, n - 1);
    *r = 7;
    r
}
"#,
    );
}

#[test]
fn a_reference_from_an_earlier_round_can_lead_to_a_variable() {
    told_apart(
        r#"
spec! { ensures: !ret }
pub fn two_variables() -> bool { let (a, z) = (1u32, 1u32); std::ptr::eq(&a, &z) }
spec! { ensures: !ret }
pub fn in_an_option_cannot_prove_this(n: u32) -> bool {
    let (a, z) = (1u32, 1u32);
    let (mut at, mut i) = (Some(&z), 0);
    while i < n { at = Some(&a); i += 1; }
    at.is_some_and(|at| std::ptr::eq(at, &a))
}
spec! { ensures: !ret }
pub fn of_an_argument_cannot_prove_this(n: u32, a: &mut u32, z: &u32) -> bool {
    let (mut at, mut i) = (Some(z), 0);
    while i < n { at = Some(&*a); i += 1; }
    at.is_some_and(|at| std::ptr::eq(at, a))
}
spec! { ensures: !ret }
pub fn in_a_vec_cannot_prove_this(n: u32) -> bool {
    let a = 1u32;
    let (mut all, mut i) = (Vec::new(), 0);
    while i < n { all.push(&a); i += 1; }
    all.first().is_some_and(|at| std::ptr::eq(*at, &a))
}
spec! { ensures: !ret }
pub fn of_a_slice_cannot_prove_this(n: u32) -> bool {
    let (a, z) = ([1u8, 2], [3u8]);
    let (mut at, mut i) = (Some(&z[..]), 0);
    while i < n { at = Some(&a[..]); i += 1; }
    at.is_some_and(|at| at.as_ptr() == a.as_ptr())
}
spec! { ensures: !ret }
pub fn of_an_iterator_cannot_prove_this(n: u32) -> bool {
    let (a, z) = ([1u8, 2], [3u8]);
    let (mut at, mut i) = (Some(z.iter()), 0);
    while i < n { at = Some(a.iter()); i += 1; }
    at.is_some_and(|at| at.as_slice().as_ptr() == a.as_ptr())
}
"#,
    );
    // The same where a function gives it.
    told_apart(
        r#"
spec! { decreases: n, ensures: true }
pub fn one_of<'a>(a: &'a u32, z: &'a u32, n: u32) -> &'a u32 {
    if n == 0 { a } else { one_of(z, a, n - 1) }
}
spec! { ensures: !ret }
pub fn returned_cannot_prove_this(z: &u32, n: u32) -> bool {
    let a = 1u32;
    std::ptr::eq(one_of(&a, z, n), &a)
}
"#,
    );
}

#[test]
fn a_callee_writes_through_an_iterator_that_it_is_given() {
    none_is_proved(
        r#"
use std::slice::IterMut;
pub struct Held<'a> { pub it: IterMut<'a, u32> }
unsafe extern "Rust" {
    /// ensures: true
    fn wipe(it: IterMut<'_, u32>);
    /// ensures: true
    fn wipe_some(it: &mut IterMut<'_, u32>);
    /// ensures: true
    fn wipe_held(it: Held<'_>);
}
spec! { ensures: true }
pub fn all_cannot_prove_this() {
    let mut a = [9; 3];
    unsafe { wipe(a.iter_mut()) };
    assert!(a[0] == 9);
}
spec! { ensures: true }
pub fn some_cannot_prove_this() {
    let mut a = [9; 3];
    unsafe { wipe_some(&mut a.iter_mut()) };
    assert!(a[0] == 9);
}
spec! { ensures: true }
pub fn held_cannot_prove_this() {
    let mut a = [9; 3];
    unsafe { wipe_held(Held { it: a.iter_mut() }) };
    assert!(a[0] == 9);
}
spec! { decreases: n, ensures: true }
pub fn by_itself_cannot_prove_this(it: Option<IterMut<'_, u32>>, n: u8) {
    if n > 0 {
        let mut a = [9; 3];
        by_itself_cannot_prove_this(Some(a.iter_mut()), n - 1);
        assert!(a[0] == 9);
    }
    if let Some(mut it) = it { if let Some(x) = it.next() { *x = 0; } }
}
"#,
    );
    told_apart(
        r#"
unsafe extern "Rust" {
    /// ensures: true
    fn look(it: std::slice::Iter<'_, u32>);
}
spec! { ensures: ret == 9 }
pub fn only_read() -> u32 { let a = [9; 3]; unsafe { look(a.iter()) }; a[0] }
spec! { ensures: ret == 8 }
pub fn only_read_cannot_prove_this() -> u32 { let a = [9; 3]; unsafe { look(a.iter()) }; a[0] }
"#,
    );
}

#[test]
fn a_reference_that_a_loop_changes_can_point_at_any_variable() {
    none_is_proved(
        r#"
spec! { requires: n < 10, ensures: ret == 0 }
pub fn after_it_cannot_prove_this(n: u8) -> u8 {
    let mut a = 0u8;
    let mut r: Option<&mut u8> = Some(&mut a);
    let mut i = 0;
    spec! { invariant: i <= n }
    while i < n { r = r.take(); i += 1; }
    if let Some(p) = r { *p = 5; }
    a
}
spec! { requires: n < 10, ensures: ret == 0 }
pub fn in_it_cannot_prove_this(n: u8) -> u8 {
    let (mut a, mut b) = (0u8, 0u8);
    let (mut r, mut s): (Option<&mut u8>, Option<&mut u8>) = (Some(&mut a), Some(&mut b));
    let mut i = 0;
    spec! { invariant: i <= n }
    while i < n {
        std::mem::swap(&mut r, &mut s);
        if let Some(p) = &mut r { **p = 5; }
        i += 1;
    }
    a
}
spec! { requires: n < 10, ensures: ret == 0 }
pub fn in_an_array_cannot_prove_this(n: u8) -> u8 {
    let (mut a, mut b) = (0u8, 0u8);
    let mut l = [&mut a, &mut b];
    let mut i = 0;
    spec! { invariant: i <= n }
    while i < n { l.swap(0, 1); i += 1; }
    *l[0] = 5;
    a
}
"#,
    );
}

/// Two indices that are equal lead to one element, and what it points at is one place.
#[test]
fn elements_that_are_references_are_not_doubled() {
    none_is_proved(
        r#"
spec! { requires: i < xs.len() && j < xs.len() && i == j, ensures: ret != 5 }
pub fn doubled_cannot_prove_this(xs: &mut [&mut u8], i: usize, j: usize) -> u8 {
    *xs[j] = 0;
    *xs[i] = 5;
    *xs[j]
}
"#,
    );
    told_apart(
        r#"
spec! { requires: xs.len() == 3 && i < 3, ensures: ret == 5 }
pub fn short(xs: &mut [&mut u8], i: usize) -> u8 { *xs[i] = 5; *xs[i] }
spec! { requires: xs.len() == 3 && i < 3, ensures: ret == 5 }
pub fn short_cannot_prove_this(xs: &mut [&mut u8], i: usize) -> u8 { *xs[i] = 5; *xs[0] }
"#,
    );
}

/// The contract of a trait answers a call on a type that is not known, whether it is a
/// parameter or a `dyn`. Nothing that is known can change behind a `&`, except in a cell.
#[test]
fn a_shared_reference_to_an_unknown_type_changes_nothing() {
    told_apart(
        r#"
pub trait Shape { spec! { ensures: ret <= 10 } fn sides(&self) -> u8; }
pub struct Square;
impl Shape for Square { fn sides(&self) -> u8 { 4 } }
spec! { ensures: ret <= 10 }
pub fn of_a_dyn(s: &dyn Shape) -> u8 { s.sides() }
spec! { ensures: ret < 10 }
pub fn of_a_dyn_cannot_prove_this(s: &dyn Shape) -> u8 { s.sides() }
spec! { ensures: ret <= 20 }
pub fn of_a_parameter<S: Shape>(s: &S, t: &S) -> u8 { s.sides() + t.sides() }
spec! { ensures: ret == 0 }
pub fn of_a_parameter_cannot_prove_this<S: Shape>(s: &S, t: &S) -> u8 { s.sides() ^ s.sides() }
pub struct Holder<S> { pub s: S, pub n: u32 }
impl<S: Shape> Holder<S> {
    spec! { requires: self.n < 100, ensures: ret == self.n + 1 && self.n == old(self.n) }
    pub fn beside(&mut self) -> u32 { let _ = self.s.sides(); self.n + 1 }
    spec! { requires: self.n < 100, ensures: ret == self.n }
    pub fn beside_cannot_prove_this(&mut self) -> u32 { let _ = self.s.sides(); self.n + 1 }
}
"#,
    );
    none_is_proved(
        r#"
use std::cell::Cell;
unsafe extern "C" {
    /// ensures: ret <= 10
    fn poke(c: &Cell<u8>) -> u8;
}
spec! { requires: *x == 0, ensures: *x == 0 }
pub fn a_cell_over_it_cannot_prove_this(x: &mut u8) {
    let c = unsafe { &*(x as *mut u8 as *const Cell<u8>) };
    unsafe { poke(c) };
}
"#,
    );
}

/// A `Box` is a pointer to what it owns, and moving it moves nothing else. rustc says `copy`
/// for a move once it has optimized a function.
#[test]
fn what_a_box_owns_stays_where_it_is() {
    told_apart(
        r#"
fn id(b: Box<u32>) -> Box<u32> { b }
pub struct Holder { b: Box<u32>, n: u32 }

spec! { ensures: ret == 0 }
pub fn kept() -> u32 {
    let mut first = Box::new(7);
    for i in 0..2u32 { let b = Box::new(i); let c = id(b); if i == 0 { first = c } }
    *first
}
spec! { ensures: ret == 1 }
pub fn kept_cannot_prove_this() -> u32 {
    let mut first = Box::new(7);
    for i in 0..2u32 { let b = Box::new(i); let c = id(b); if i == 0 { first = c } }
    *first
}
spec! { ensures: ret == 2 }
pub fn moved() -> u32 {
    let mut b = Box::new(1);
    let p = &raw mut *b;
    let c = b;
    unsafe { *p = 2 };
    *c
}
spec! { ensures: ret == 1 }
pub fn moved_cannot_prove_this() -> u32 {
    let mut b = Box::new(1);
    let p = &raw mut *b;
    let c = b;
    unsafe { *p = 2 };
    *c
}
spec! { ensures: ret == 2 }
pub fn in_a_field() -> u32 {
    let mut h = Holder { b: Box::new(1), n: 3 };
    let p = &raw mut *h.b;
    let g = h;
    unsafe { *p = g.n - 1 };
    *g.b
}
spec! { ensures: ret == 1 }
pub fn in_a_field_cannot_prove_this() -> u32 {
    let mut h = Holder { b: Box::new(1), n: 3 };
    let p = &raw mut *h.b;
    let g = h;
    unsafe { *p = g.n - 1 };
    *g.b
}
spec! { ensures: ret == 2 }
pub fn taken() -> u32 {
    let mut b = Some(Box::new(1));
    let p = &raw mut **b.as_mut().unwrap();
    let c = b.take().unwrap();
    unsafe { *p = 2 };
    *c
}
spec! { ensures: ret == 1 }
pub fn taken_cannot_prove_this() -> u32 {
    let mut b = Some(Box::new(1));
    let p = &raw mut **b.as_mut().unwrap();
    let c = b.take().unwrap();
    unsafe { *p = 2 };
    *c
}
spec! { ensures: ret == 9 }
pub fn swapped() -> u32 {
    let mut v = vec![Box::new(1u32), Box::new(9)];
    let p = &raw const *v[1];
    v.swap(0, 1);
    unsafe { *p }
}
spec! { ensures: ret == 1 }
pub fn swapped_cannot_prove_this() -> u32 {
    let mut v = vec![Box::new(1u32), Box::new(9)];
    let p = &raw const *v[1];
    v.swap(0, 1);
    unsafe { *p }
}
spec! { ensures: ret == 1 }
pub fn cloned() -> u32 {
    let mut v = vec![Box::new(1u32)];
    let p = &raw mut *v[0];
    let w = v.clone();
    unsafe { *p = 2 };
    *w[0]
}
spec! { ensures: ret == 2 }
pub fn cloned_cannot_prove_this() -> u32 {
    let mut v = vec![Box::new(1u32)];
    let p = &raw mut *v[0];
    let w = v.clone();
    unsafe { *p = 2 };
    *w[0]
}
spec! { ensures: *h.b == 4 }
pub fn given(h: &mut Holder) {
    let p = &raw mut *h.b;
    unsafe { *p = 4 };
}
spec! { ensures: *h.b == old(*h.b) }
pub fn given_cannot_prove_this(h: &mut Holder) {
    let p = &raw mut *h.b;
    unsafe { *p = 4 };
}
spec! { ensures: ret == 7 }
pub fn looped(n: u32) -> u32 {
    let mut b = Box::new(7);
    let p = &raw mut *b;
    let mut i = 0;
    spec! { invariant: i <= n && *b == 7 }
    while i < n { unsafe { *p = 7 }; i += 1; }
    let c = b;
    *c
}
spec! { ensures: ret == 7 }
pub fn looped_cannot_prove_this(n: u32) -> u32 {
    let mut b = Box::new(7);
    let p = &raw mut *b;
    let mut i = 0;
    spec! { invariant: i <= n }
    while i < n { unsafe { *p = 8 }; i += 1; }
    let c = b;
    *c
}
"#,
    );
}

/// The elements of a `Vec` are where they were when it is moved or gets shorter.
#[test]
fn a_buffer_stays_where_it_is() {
    told_apart(
        r#"
spec! { ensures: ret == 2 }
pub fn moved() -> u32 {
    let mut b = vec![1u32, 5];
    let p = &raw mut b[0];
    let c = b;
    unsafe { *p = 2 };
    c[0]
}
spec! { ensures: ret == 1 }
pub fn moved_cannot_prove_this() -> u32 {
    let mut b = vec![1u32, 5];
    let p = &raw mut b[0];
    let c = b;
    unsafe { *p = 2 };
    c[0]
}
spec! { ensures: ret == 4 }
pub fn shorter() -> u32 {
    let mut b = vec![1u32, 5];
    let p = &raw const b[0];
    b.pop();
    b[0] = 4;
    unsafe { *p }
}
spec! { ensures: ret == 1 }
pub fn shorter_cannot_prove_this() -> u32 {
    let mut b = vec![1u32, 5];
    let p = &raw const b[0];
    b.pop();
    b[0] = 4;
    unsafe { *p }
}
spec! { ensures: ret == 1 }
pub fn cleared() -> u32 {
    let mut b = vec![1u32];
    let p = &raw const b[0];
    b.clear();
    unsafe { *p }
}
spec! { ensures: ret == 1 }
pub fn cleared_cannot_prove_this() -> u32 {
    let mut b = vec![1u32];
    let p = &raw const b[0];
    b.clear();
    b.push(2);
    unsafe { *p }
}
"#,
    );
}

/// Nothing is known of what was freed, and nobody says that there is anything.
#[test]
fn nothing_is_read_where_something_was_freed() {
    none_is_proved(
        r#"
spec! { ensures: ret == 1 }
pub fn grown() -> u32 { let mut b = vec![1u32]; let p = &raw const b[0]; b.push(4); unsafe { *p } }
spec! { ensures: true }
pub fn reserved() -> u32 {
    let mut b = vec![1u32];
    let p = &raw const b[0];
    b.reserve(100);
    unsafe { *p }
}
spec! { ensures: true }
pub fn popped() -> u32 {
    let mut b = vec![Box::new(1u32)];
    let p = &raw const b[0];
    let c = b.pop().unwrap();
    drop(c);
    unsafe { **p }
}
spec! { ensures: ret == 1 }
pub fn dropped() -> u32 { let b = Box::new(1); let p = &raw const *b; drop(b); unsafe { *p } }
spec! { ensures: ret == 9 }
pub fn replaced() -> u32 {
    let mut b = Box::new(1);
    let p = &raw mut *b;
    b = Box::new(9);
    unsafe { *p + *b - *b }
}
spec! { ensures: ret == 1 }
pub fn on_one_path(k: bool) -> u32 {
    let b = Box::new(1);
    let p = &raw const *b;
    if k { drop(b); } else { std::mem::forget(b); }
    unsafe { *p }
}
spec! { ensures: ret == 0 }
pub fn in_a_loop(n: u32) -> u32 {
    let mut b = Box::new(0);
    let p = &raw mut *b;
    let mut i = 0;
    spec! { invariant: i <= n }
    while i < n { b = Box::new(1); i += 1; }
    unsafe { *p }
}
pub fn written() -> u32 { let b = Box::new(1); let p = &raw const *b; drop(b); unsafe { *p.cast_mut() = 2 }; 0 }
"#,
    );
}

/// A field of a `#[repr(packed)]` struct can be at any address.
#[test]
fn what_is_in_a_packed_struct_is_not_aligned() {
    none_is_proved(
        r#"
#[repr(packed)]
pub struct P { pub a: u8, pub b: u32 }
#[repr(C, packed(2))]
pub struct Q { pub a: u8, pub in_it: R }
pub struct R { pub b: u32 }
spec! { ensures: ret == p.b }
pub fn read(p: &P) -> u32 { let q = &raw const p.b; unsafe { *q } }
spec! { ensures: ret == 0 }
pub fn address(p: &P) -> usize { let q = &raw const p.b; q as usize % 4 }
spec! { ensures: ret == 0 }
pub fn further_in(p: &Q) -> usize { let q = &raw const p.in_it.b; q as usize % 4 }
spec! { ensures: ret == 0 }
pub fn of_a_variable(p: P) -> usize { let q = &raw const p.b; q as usize % 4 }
"#,
    );
    told_apart(
        r#"
#[repr(packed)]
pub struct P { pub a: u8, pub b: Box<u32>, pub c: u8 }
pub struct R { pub a: u8, pub b: u32 }
spec! { ensures: ret == 0 }
pub fn not_packed(p: &R) -> usize { let q = &raw const p.b; q as usize % 4 }
spec! { ensures: ret == p.c }
pub fn a_byte_is_where_it_is(p: &P) -> u8 { let q = &raw const p.c; unsafe { *q } }
"#,
    );
}

/// Nothing may be written where a `&` leads, or a variable that is not `mut`: not through a raw
/// pointer either, and no matter which way it was made.
#[test]
fn what_a_shared_reference_leads_to_is_not_written() {
    told_apart(
        r#"
#[allow(invalid_reference_casting, mutable_transmutes)]
pub mod through {
use core::ptr::{self, NonNull};
/// ensures: true
pub fn first_cannot_prove_this(xs: &[u32]) {
    if xs.len() > 0 { unsafe { xs.as_ptr().cast_mut().write(0) } }
}
/// ensures: xs.len() == 0 || xs[0] == 0
pub fn first(xs: &mut [u32]) { if xs.len() > 0 { unsafe { xs.as_mut_ptr().write(0) } } }
/// ensures: true
pub fn one_cannot_prove_this(x: &u32) { unsafe { *(x as *const u32 as *mut u32) = 5 } }
/// ensures: *x == 5
pub fn one(x: &mut u32) { unsafe { *(x as *mut u32 as *const u32 as *mut u32) = 5 } }
/// ensures: ret == 5
pub fn own_cannot_prove_this() -> u32 {
    let mut a = 1u32;
    a += 1;
    let r = &a;
    unsafe { *(r as *const u32 as *mut u32) = 5 }
    a
}
/// ensures: ret == 3
pub fn not_mut_cannot_prove_this() -> u32 {
    let x = 1u32;
    let p = &raw const x;
    unsafe { *p.cast_mut() = 3 }
    x
}
/// ensures: ret == 3
pub fn is_mut() -> u32 {
    let mut x = 1u32;
    let p = &raw const x;
    unsafe { *p.cast_mut() = 3 }
    x += 0;
    x
}
/// ensures: true
pub fn behind_a_vec_cannot_prove_this(v: &Vec<u32>) {
    if v.len() > 2 { unsafe { *v.as_ptr().add(2).cast_mut() = 5 } }
}
/// requires: v.len() > 2
/// ensures: ret == v[2]
pub fn behind_a_vec(v: &Vec<u32>) -> u32 { unsafe { *v.as_ptr().add(2).cast_mut() } }
/// ensures: true
pub fn whole_cannot_prove_this(xs: &[u32; 4]) {
    let p = xs as *const [u32; 4] as *mut [u32; 4];
    unsafe { (*p)[1] = 5 }
}
/// ensures: true
pub fn borrowed_cannot_prove_this(x: &u32) {
    let r = unsafe { &mut *(x as *const u32 as *mut u32) };
    *r = 6;
}
/// ensures: true
pub fn made_mut_cannot_prove_this(x: &u32) {
    let y: &mut u32 = unsafe { core::mem::transmute(x) };
    *y = 1;
}
/// ensures: true
pub fn swapped_cannot_prove_this(x: &u32, y: &mut u32) {
    unsafe { ptr::swap(x as *const u32 as *mut u32, y) }
}
/// ensures: true
pub fn non_null_cannot_prove_this(x: &u32) { unsafe { NonNull::from(x).write(7) } }
/// ensures: *x == 7
pub fn non_null(x: &mut u32) { unsafe { NonNull::from(x).write(7) } }
/// ensures: true
pub fn copied_cannot_prove_this(xs: &[u8], ys: &[u8]) {
    if xs.len() == ys.len() {
        unsafe { ptr::copy_nonoverlapping(xs.as_ptr(), ys.as_ptr() as *mut u8, xs.len()) }
    }
}
/// ensures: true
pub fn no_bytes(xs: &[u8]) { unsafe { xs.as_ptr().cast_mut().write_bytes(1, 0) } }
/// ensures: true
pub fn slice_cannot_prove_this(xs: &[u8]) {
    let s = unsafe { core::slice::from_raw_parts_mut(xs.as_ptr() as *mut u8, xs.len()) };
    if s.len() > 0 { s[0] = 0; }
}
pub struct Pair { a: u8, b: Box<u8> }
/// ensures: true
pub fn boxed_cannot_prove_this(p: &Pair) {
    let b: *const u8 = &*p.b;
    unsafe { *b.cast_mut() = 1 }
}
/// ensures: p.a == 1
pub fn field(p: &mut Pair) { let a = &raw mut p.a; unsafe { *a = 1 } }
/// ensures: true
pub fn text_cannot_prove_this() { unsafe { *("ab".as_ptr() as *mut u8) = 9 } }
static TWO: [u8; 2] = [1, 2];
/// ensures: true
pub fn fixed_cannot_prove_this() { unsafe { *(TWO.as_ptr() as *mut u8) = 9 } }
}
"#,
    );
    // Whether these may is not known here.
    none_is_proved(
        r#"
#[allow(invalid_reference_casting)]
pub mod through {
use std::sync::atomic::AtomicU8;
pub struct Both { a: AtomicU8, b: u8 }
/// ensures: true
pub fn generic<T: Copy>(x: &T, v: T) { unsafe { *(x as *const T as *mut T) = v } }
/// ensures: ret == 3
pub fn argument(x: u32) -> u32 { let p = &raw const x; unsafe { *p.cast_mut() = 3 }; x }
/// ensures: true
pub fn next_to_a_cell(x: &Both) { unsafe { (*(x as *const Both as *mut Both)).b = 1 } }
}
"#,
    );
}

#[test]
fn a_pointer_is_made_and_its_bytes_are_read_as_another_type() {
    told_apart(
        r#"
use std::{mem, ptr::NonNull};
spec! { requires: !s.is_empty(), ensures: ret == s[0] }
pub fn not_null(s: &mut [u8]) -> u8 {
    let p = unsafe { NonNull::new_unchecked(s.as_mut_ptr()) };
    unsafe { *p.as_ptr() }
}
spec! { ensures: true }
pub fn not_null_cannot_prove_this() -> NonNull<u8> {
    unsafe { NonNull::new_unchecked(std::ptr::null_mut()) }
}
spec! { ensures: ret }
pub fn some(x: &mut u8) -> bool { NonNull::new(x as *mut u8).is_some() }
spec! { ensures: ret }
pub fn some_cannot_prove_this(p: *mut u8) -> bool { NonNull::new(p).is_some() }

spec! { ensures: ret == x[0] as u16 | (x[1] as u16) << 8 }
pub fn copied(x: [u8; 2]) -> u16 { unsafe { mem::transmute_copy::<[u8; 2], u16>(&x) } }
// More than there is of it.
spec! { ensures: true }
pub fn copied_cannot_prove_this(x: u16) -> u32 { unsafe { mem::transmute_copy::<u16, u32>(&x) } }

spec! { ensures: true }
pub fn kept(p: &*const u8) -> *const u8 { p.clone().cast_mut().cast::<u8>() }
"#,
    );
    // Not each byte is a `bool`, and where a pointer that is given leads is not known.
    none_is_proved(
        r#"
spec! { ensures: true }
pub fn a_flag_cannot_prove_this(x: u8) -> bool { unsafe { std::mem::transmute_copy::<u8, bool>(&x) } }
spec! { ensures: true }
pub fn read_cannot_prove_this(p: *const u32) -> u8 { unsafe { *p.cast::<u8>() } }
"#,
    );
}

/// Where a pointer leads that a function is given is for a `valid(p, n)` to say. What its
/// address is can be asked all the same.
#[test]
fn a_pointer_from_outside_has_an_address() {
    told_apart(
        r#"
use std::ptr::NonNull;
spec! { ensures: ret == (p.is_null() && q.is_null()) }
pub fn both_null(p: *const u8, q: *const u8) -> bool { p.is_null() && p == q }
spec! { ensures: ret == p.is_null() }
pub fn both_null_cannot_prove_this(p: *const u8, q: *const u8) -> bool { p == q }

spec! { ensures: ret.is_some() == !p.is_null() }
pub fn checked(p: *mut u16) -> Option<NonNull<u16>> { NonNull::new(p) }
spec! { ensures: ret.is_some() }
pub fn checked_cannot_prove_this(p: *mut u16) -> Option<NonNull<u16>> { NonNull::new(p) }

spec! { ensures: !ret }
pub fn never_null(p: NonNull<u32>) -> bool { p.as_ptr().is_null() }
spec! { ensures: ret }
pub fn never_null_cannot_prove_this(p: NonNull<u32>) -> bool { p.as_ptr() as usize > 1 }

pub struct Between { pub from: *const u8, pub to: *const u8 }
spec! { ensures: ret == (b.from as usize <= b.to as usize) }
pub fn ordered(b: &Between) -> bool { b.from <= b.to }
spec! { ensures: ret }
pub fn ordered_cannot_prove_this(b: &Between) -> bool { b.from <= b.to }

// It can lead to what another argument leads to as well.
spec! { ensures: ret == ret }
pub fn elsewhere(x: &u8, p: *const u8) -> bool { std::ptr::eq(x, p) }
spec! { ensures: !ret }
pub fn elsewhere_cannot_prove_this(x: &u8, p: *const u8) -> bool { std::ptr::eq(x, p) }
spec! { ensures: ret == q[0] }
pub fn same(p: &[*const u8; 2], q: &[*const u8; 2], i: usize) -> *const u8 {
    if i < 2 && p[i] == q[0] { p[i] } else { q[0] }
}
spec! { ensures: ret == q[0] }
pub fn same_cannot_prove_this(p: &[*const u8; 2], q: &[*const u8; 2]) -> *const u8 { p[0] }
"#,
    );
    // Neither a proof nor a counterexample: nobody said what it takes to look through it.
    let unsaid = "
spec! { ensures: true }
pub fn read_cannot_prove_this(p: *const u32) -> u32 { unsafe { *p } }
spec! { ensures: true }
pub fn read_far_cannot_prove_this(p: *const u8) -> u8 { unsafe { p.add(3).read() } }
spec! { ensures: true }
pub fn written_cannot_prove_this(p: *mut u16) { unsafe { p.write(1) } }
spec! { ensures: true }
pub fn sliced_cannot_prove_this<'a>(p: *const u16, n: usize) -> &'a [u16] {
    unsafe { std::slice::from_raw_parts(p, n) }
}
spec! { ensures: true }
pub fn owned_cannot_prove_this(p: *mut u8) -> Box<u8> { unsafe { Box::from_raw(p) } }
spec! { ensures: true }
pub fn dropped_cannot_prove_this(p: *mut String) { unsafe { p.drop_in_place() } }
spec! { requires: v.len() > 0, ensures: ret == old(v[0]) }
pub fn aside_cannot_prove_this(v: &mut Vec<u8>, p: *mut u8) -> u8 {
    unsafe { *p = 3; }
    v[0]
}
";
    none_is_proved(unsaid);
    let names = unsaid.lines().filter_map(|l| l.strip_prefix("pub fn ")?.split(['(', '<']).next());
    for name in names {
        let Some(o) = verify_src(name, &format!("{SPEC}{unsaid}")) else { return };
        assert_eq!(verdict(&o), "incomplete", "{name}: {o}");
    }
}

/// Whoever gives a function two references can give it one place twice, and then there is one
/// value in it. Where that is not followed, what is only wrong because of it is not known to be.
#[test]
fn two_references_can_lead_to_one_place() {
    sorted(
        r#"
        pub struct P { x: u8, y: u32 }

        /// ensures: ret
        pub fn one_word(a: &u8, b: &u8) -> bool {
            !std::ptr::eq(a, b) || *a == *b
        }
        /// ensures: ret
        pub fn one_word_cannot_prove_this(a: &u8, b: &u8) -> bool {
            std::ptr::eq(a, b) || *a == *b
        }
        /// ensures: ret
        pub fn apart_cannot_prove_this(a: &u8, b: &u8) -> bool {
            !std::ptr::eq(a, b)
        }
        /// ensures: ret
        pub fn level_cannot_prove_this(a: &u8, b: &u8) -> bool {
            *a != *b || std::ptr::eq(a, b)
        }
        /// ensures: ret
        pub fn casts(a: &u8, b: &u8) -> bool {
            a as *const u8 != b as *const u8 || *a == *b
        }
        /// ensures: ret
        pub fn numbers(a: &u8, b: &u8) -> bool {
            a as *const u8 as usize != b as *const u8 as usize || *a == *b
        }
        /// ensures: ret
        pub fn structs(a: &P, b: &P) -> bool {
            !std::ptr::eq(a, b) || a.x == b.x && a.y == b.y
        }
        /// ensures: ret
        pub fn structs_cannot_prove_this(a: &P, b: &P) -> bool {
            !std::ptr::eq(a, b) || a.x == 0
        }
        /// ensures: ret
        pub fn options(a: &Option<u8>, b: &Option<u8>) -> bool {
            !std::ptr::eq(a, b) || a.is_some() == b.is_some()
        }
        /// ensures: ret
        pub fn behind(a: &&u8, b: &&u8) -> bool {
            !std::ptr::eq(*a, *b) || **a == **b
        }
        /// ensures: ret
        pub fn nothing_cannot_prove_this(a: &(), b: &()) -> bool {
            std::ptr::eq(a, b)
        }
        /// ensures: ret
        pub fn with_a_mut(a: &mut u8, b: &u8) -> bool {
            !std::ptr::eq(a, b)
        }

        /// ensures: ret
        pub fn slices_cannot_prove_this(a: &[u8], b: &[u8]) -> bool {
            a.is_empty() || b.is_empty() || a.as_ptr() == b.as_ptr() || a[0] == b[0]
        }

        // All of these are so.
        /// ensures: ret
        pub fn float_is_not_known(a: &f32, b: &f32) -> bool {
            !std::ptr::eq(a, b) || a.to_bits() == b.to_bits()
        }
        /// ensures: ret
        pub fn first_is_not_known(a: &[u8], b: &[u8]) -> bool {
            a.as_ptr() != b.as_ptr() || a.is_empty() || b.is_empty() || a[0] == b[0]
        }
        /// ensures: ret
        pub fn element_is_not_known(a: &[u8], b: &u8) -> bool {
            a.is_empty() || a.as_ptr() != b as *const u8 || a[0] == *b
        }
        /// ensures: ret
        pub fn field_is_not_known(a: &P, b: &P) -> bool {
            !std::ptr::eq(&a.x, &b.x) || a.y == b.y
        }
        /// ensures: ret
        pub fn second_is_not_known(a: &P, b: &u32) -> bool {
            !std::ptr::eq(&a.y, b) || a.y == *b
        }
        /// requires: valid(p, 1) && valid(q, 1)
        /// ensures: ret
        pub unsafe fn raw_is_not_known(p: *const u8, q: *const u8) -> bool {
            p != q || unsafe { *p == *q }
        }
        "#,
    );
}

/// `a[i]` is `a[j]` where `i` is `j`, and so it leads where that leads.
#[test]
fn an_element_leads_where_it_leads_by_any_index() {
    sorted(
        r#"
        pub struct P { x: u8, y: u32 }

        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn refs(a: &[&u8], i: usize, j: usize) -> bool {
            i != j || std::ptr::eq(a[i], a[j])
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn refs_cannot_prove_this(a: &[&u8], i: usize, j: usize) -> bool {
            i == j || !std::ptr::eq(a[i], a[j])
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn others_cannot_prove_this(a: &[&u8], i: usize, j: usize) -> bool {
            i == j || std::ptr::eq(a[i], a[j])
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn values(a: &[&u8], i: usize, j: usize) -> bool {
            !std::ptr::eq(a[i], a[j]) || *a[i] == *a[j]
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn numbers(a: &[&u8], i: usize, j: usize) -> bool {
            i != j || a[i] as *const u8 as usize == a[j] as *const u8 as usize
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn rows(a: &[&[u8]], i: usize, j: usize) -> bool {
            i != j || a[i].as_ptr() == a[j].as_ptr()
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn rows_cannot_prove_this(a: &[&[u8]], i: usize, j: usize) -> bool {
            i == j || a[i].as_ptr() == a[j].as_ptr()
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn fields(a: &[&P], i: usize, j: usize) -> bool {
            i != j || std::ptr::eq(&a[i].y, &a[j].y)
        }
        /// requires: i < a.len() && j < a.len()
        /// ensures: ret
        pub fn fields_cannot_prove_this(a: &[&P], i: usize, j: usize) -> bool {
            i == j || std::ptr::eq(&a[i].y, &a[j].y)
        }
        "#,
    );
}
