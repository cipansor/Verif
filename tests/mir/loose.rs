//! References that live longer than what they lead to, which only `unsafe` code can make.

use crate::support::*;

/// A reference to nothing is no value, so whoever returns one, or makes a copy of one, has
/// undefined behaviour without a look through it.
#[test]
fn no_reference_is_returned_to_what_is_gone() {
    sorted(
        r#"
pub fn of_a_box_cannot_prove_this<'a>(b: Box<u32>) -> &'a u32 {
    let p: *const u32 = &*b;
    unsafe { &*p }
}
pub fn of_a_variable_cannot_prove_this<'a>(n: u32) -> &'a u32 {
    let p: *const u32 = &n;
    unsafe { &*p }
}
pub fn of_some_elements_cannot_prove_this<'a>(v: Vec<u32>) -> &'a [u32] {
    let p: *const u32 = v.as_ptr();
    unsafe { core::slice::from_raw_parts(p, v.len()) }
}
pub fn without_a_raw_pointer_cannot_prove_this<'a>(n: u32) -> &'a u32 {
    unsafe { core::mem::transmute(&n) }
}
pub fn in_an_option_cannot_prove_this<'a>(b: Box<u32>) -> Option<&'a u32> {
    let p: *const u32 = &*b;
    Some(unsafe { &*p })
}
pub struct Of<'a> { pub r: &'a u32 }
pub fn in_a_struct_cannot_prove_this<'a>(b: Box<u32>) -> Of<'a> {
    let p: *const u32 = &*b;
    Of { r: unsafe { &*p } }
}
pub fn in_a_closure_cannot_prove_this<'a>(b: Box<u32>) -> impl Fn() -> u32 + 'a {
    let p: *const u32 = &*b;
    let r: &'a u32 = unsafe { &*p };
    move || *r
}
/// What nobody frees stays.
pub fn of_a_leaked_box<'a>(b: Box<u32>) -> &'a u32 {
    let p: *const u32 = Box::into_raw(b);
    unsafe { &*p }
}
pub fn of_leaked_elements<'a>(v: Vec<u32>) -> &'a [u32] {
    let v = core::mem::ManuallyDrop::new(v);
    let p: *const u32 = v.as_ptr();
    unsafe { core::slice::from_raw_parts(p, v.len()) }
}
/// One to no bytes needs none.
pub fn of_no_elements<'a>(v: Vec<u32>) -> &'a [u32] {
    let p = v.as_ptr();
    unsafe { core::slice::from_raw_parts(p, 0) }
}
pub fn of_no_bytes<'a>(b: Box<()>) -> &'a () {
    let p: *const () = &*b;
    unsafe { &*p }
}
/// A raw pointer can lead to anything.
pub fn a_pointer(b: Box<u32>) -> *const u32 {
    let p: *const u32 = &*b;
    p
}
"#,
    );
}

#[test]
fn no_reference_is_copied_to_what_is_gone() {
    sorted(
        r#"
pub fn gives_cannot_prove_this<'a>(b: Box<u32>) -> &'a u32 {
    let p: *const u32 = &*b;
    unsafe { &*p }
}
fn leaks<'a>(b: Box<u32>) -> &'a u32 {
    let p: *const u32 = &*b;
    core::mem::forget(b);
    unsafe { &*p }
}
fn looks_away(_r: &u32) -> u32 { 0 }
/// Nobody looks at what it gives here.
pub fn dropped_cannot_prove_this(n: u32) { let _r = gives_cannot_prove_this(Box::new(n)); }
pub fn dropped(n: u32) { let _r = leaks(Box::new(n)); }
pub fn copied_cannot_prove_this(b: Box<u32>) -> u32 {
    let p: *const u32 = &*b;
    let r = unsafe { &*p };
    drop(b);
    let _s = r;
    0
}
pub fn copied_before(b: Box<u32>) -> u32 {
    let p: *const u32 = &*b;
    let r = unsafe { &*p };
    let s = r;
    let n = *s;
    drop(b);
    n
}
pub fn passed_on_cannot_prove_this(b: Box<u32>) -> u32 {
    let p: *const u32 = &*b;
    let r: &u32 = unsafe { &*p };
    drop(b);
    looks_away(r)
}
pub struct W<'a> { r: &'a u32 }
/// The pointer is to the struct, and what is gone is what the struct leads to.
pub fn further_on_cannot_prove_this(n: u32) -> u32 {
    let z = 7;
    let mut w = W { r: &z };
    let p = &raw const w as *const W<'static>;
    let s;
    {
        let b = n;
        w.r = &b;
        s = unsafe { p.read() };
    }
    *s.r
}
/// ensures: ret == n
pub fn further_on(n: u32) -> u32 {
    let z = 7;
    let mut w = W { r: &z };
    let p = &raw const w as *const W<'static>;
    let b = n;
    w.r = &b;
    let s = unsafe { p.read() };
    *s.r
}
"#,
    );
}

/// At the head of a loop a reference is any there can be, and one of them can lead to what an
/// earlier round freed.
#[test]
fn no_reference_from_an_earlier_round_is_looked_through() {
    sorted(
        r#"
/// ensures: ret <= 7 || ret < n
pub fn to_a_box_cannot_prove_this(n: u32) -> u32 {
    let z = 7;
    let mut r: &u32 = &z;
    let mut i = 0;
    while i < n {
        let b = Box::new(i);
        let p: *const u32 = &*b;
        r = unsafe { &*p };
        i += 1;
    }
    *r
}
pub fn to_a_variable_cannot_prove_this(n: u32) -> u32 {
    let z = 7;
    let mut r: &u32 = &z;
    let mut i = 0;
    while i < n {
        let b = i;
        r = unsafe { core::mem::transmute::<&u32, &u32>(&b) };
        i += 1;
    }
    *r
}
pub fn in_an_option_cannot_prove_this(n: u32) -> u32 {
    let mut o: Option<&u32> = None;
    let mut i = 0;
    while i < n {
        let b = Box::new(i);
        let p: *const u32 = &*b;
        o = Some(unsafe { &*p });
        i += 1;
    }
    match o { Some(r) => *r, None => 0 }
}
pub fn in_a_row_cannot_prove_this(n: u32) -> u32 {
    let mut v: Vec<&u32> = Vec::new();
    let mut i = 0;
    while i < n {
        let b = Box::new(i);
        let p: *const u32 = &*b;
        v.push(unsafe { &*p });
        i += 1;
    }
    if v.len() > 0 { *v[0] } else { 0 }
}
pub fn collected_cannot_prove_this(n: u32) -> u32 {
    let mut v: Vec<&u32> = Vec::new();
    let mut i = 0;
    while i < n {
        let b = Box::new(i);
        let p: *const u32 = &*b;
        v = (0..3).map(|_| unsafe { &*p }).collect();
        i += 1;
    }
    if v.len() > 0 { *v[0] } else { 0 }
}
/// Each round has its own, and looks at no other.
pub fn of_its_own(n: u32) -> u32 {
    let z = 7;
    let mut r: &u32 = &z;
    let mut last = *r;
    let mut i = 0;
    while i < n {
        let b = Box::new(i);
        let p: *const u32 = &*b;
        r = unsafe { &*p };
        last = *r;
        i += 1;
    }
    last
}
/// All rounds have the same, which goes after the last one.
pub fn to_one_that_goes_later_cannot_prove_this(n: u32) -> u32 {
    let z = 7;
    let b = Box::new(n);
    let p: *const u32 = &*b;
    let mut r: &u32 = &z;
    let mut i = 0;
    while i < n {
        r = unsafe { &*p };
        i += 1;
    }
    drop(b);
    *r
}
pub fn to_one_that_goes_later(n: u32) -> u32 {
    let z = 7;
    let b = Box::new(n);
    let p: *const u32 = &*b;
    let mut r: &u32 = &z;
    let mut i = 0;
    while i < n {
        r = unsafe { &*p };
        i += 1;
    }
    let last = *r;
    drop(b);
    last
}
/// The library compares what is behind the reference.
pub fn compared_is_not_known(n: u32) -> bool {
    let mut t: &str = "abc";
    let mut i = 0;
    while i < n {
        let s = String::from("xyz");
        t = unsafe { &*(s.as_str() as *const str) };
        i += 1;
    }
    t == "xyz"
}
pub fn compared(n: u32) -> bool {
    let s = String::from("xyz");
    let mut t: &str = "abc";
    let mut i = 0;
    while i < n {
        t = unsafe { &*(s.as_str() as *const str) };
        i += 1;
    }
    t == "xyz"
}
pub fn to_what_stays(n: u32) -> u32 {
    let z = 7;
    let p: *const u32 = &z;
    let mut r: &u32 = &z;
    let mut i = 0;
    while i < n {
        r = unsafe { &*p };
        i += 1;
    }
    *r
}
"#,
    );
}

/// Of a call that is not run a reference comes back that can lead to all that it was given.
#[test]
fn no_reference_that_a_call_gave_is_looked_through_when_what_it_got_is_gone() {
    sorted(
        r#"
fn one_of<'a>(n: u32, r: &'a u32, q: &'a u32) -> &'a u32 {
    if n == 0 { r } else { one_of(n - 1, q, r) }
}
pub fn both_stay(n: u32) -> u32 {
    let (z, y) = (1, 2);
    *one_of(n, &z, &y)
}
pub fn one_is_dropped_cannot_prove_this(n: u32) -> u32 {
    let z = 1;
    let b = Box::new(n);
    let p: *const u32 = &*b;
    let r = one_of(n, &z, unsafe { &*p });
    drop(b);
    *r
}
pub fn one_is_dropped_after(n: u32) -> u32 {
    let z = 1;
    let b = Box::new(n);
    let p: *const u32 = &*b;
    let r = one_of(n, &z, unsafe { &*p });
    let had = *r;
    drop(b);
    had
}
pub fn elements_move_cannot_prove_this(mut v: Vec<u32>, n: u32) -> u32 {
    let z = 1;
    if v.is_empty() { return 0; }
    let r = one_of(n, &z, unsafe { &*v.as_ptr() });
    v.push(1);
    *r
}
pub fn elements_stay(v: &[u32], n: u32) -> u32 {
    let z = 1;
    if v.is_empty() { return 0; }
    let r = one_of(n, &z, unsafe { &*v.as_ptr() });
    *r
}
/// Each call has a box of its own.
fn further_cannot_prove_this<'a>(n: u32, r: &'a u32) -> &'a u32 {
    if n == 0 { return r; }
    let b = Box::new(n);
    let p: *const u32 = &*b;
    further_cannot_prove_this(n - 1, unsafe { &*p })
}
pub fn looked_at_cannot_prove_this(n: u32) -> u32 {
    let z = 1;
    *further_cannot_prove_this(n, &z)
}
"#,
    );
}

/// A pointer to the elements of a `Vec` that was made of a slice is one to the buffer that it has
/// then, and not to the `Vec`.
#[test]
fn a_pointer_that_was_made_of_a_slice_is_to_the_buffer() {
    sorted(
        r#"
pub fn pushed_cannot_prove_this(mut v: Vec<u32>) -> usize {
    let r: &[u32] = unsafe { &*(v.as_slice() as *const [u32]) };
    v.push(1);
    r.len()
}
pub fn pushed_after(mut v: Vec<u32>) -> usize {
    let r: &[u32] = unsafe { &*(v.as_slice() as *const [u32]) };
    let n = r.len();
    v.push(1);
    n
}
pub fn read_cannot_prove_this(mut v: Vec<u32>) -> u32 {
    let p = v.as_slice() as *const [u32];
    if v.is_empty() { return 0; }
    v.push(1);
    unsafe { (&(*p))[0] }
}
pub fn written(mut v: Vec<u32>) -> u32 {
    let p = v.as_mut_slice() as *mut [u32];
    if v.is_empty() { return 0; }
    unsafe { (&mut (*p))[0] = 7; }
    v[0]
}
pub fn of_a_text(s: String) {
    let p = s.as_str() as *const str;
    let n = unsafe { (&*p).len() };
    assert!(n == s.len());
}
pub fn of_a_text_cannot_prove_this(s: String) -> usize {
    let p = s.as_str() as *const str;
    drop(s);
    unsafe { (&*p).len() }
}
/// One to the `Vec` is to the same one after it got another buffer.
pub fn of_the_vec(mut v: Vec<u32>) {
    let p = &raw mut v;
    unsafe { (*p).push(1) };
    let n = unsafe { (*p).len() };
    assert!(n > 0);
}
"#,
    );
}

/// `transmute` makes a reference as long-lived as somebody says, without a raw pointer. It leads
/// into what a variable owns, which is somewhere else once it has left the variable.
#[test]
fn a_reference_goes_with_what_it_leads_to_and_not_with_the_variable() {
    sorted(
        r#"
use core::mem::transmute;
pub fn elements_dropped_cannot_prove_this(v: Vec<u32>) -> u32 {
    if v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&v[0]) };
    let w = v;
    drop(w);
    *r
}
pub fn elements_moved(v: Vec<u32>) -> u32 {
    if v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&v[0]) };
    let w = v;
    let n = *r;
    assert!(n == w[0]);
    drop(w);
    n
}
pub fn box_dropped_cannot_prove_this(b: Box<u32>) -> u32 {
    let r: &'static u32 = unsafe { transmute(&*b) };
    let w = b;
    drop(w);
    *r
}
pub fn box_moved(b: Box<u32>) -> u32 {
    let r: &'static u32 = unsafe { transmute(&*b) };
    let w = b;
    let n = *r;
    assert!(n == *w);
    drop(w);
    n
}
pub fn pushed_cannot_prove_this(mut v: Vec<u32>) -> u32 {
    if v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&v[0]) };
    v.push(1);
    *r
}
fn longer(r: &u32) -> &'static u32 { unsafe { transmute(r) } }
pub fn overwritten_cannot_prove_this(mut v: Vec<u32>) -> u32 {
    if v.is_empty() { return 0; }
    let r = longer(&v[0]);
    v = Vec::new();
    *r + v.len() as u32
}
fn one_of(n: u32, r: &u32, q: &u32) -> &'static u32 {
    if n == 0 { unsafe { transmute(r) } } else { one_of(n - 1, q, r) }
}
pub fn dropped_after_a_call_cannot_prove_this(v: Vec<u32>, n: u32) -> u32 {
    if v.is_empty() { return 0; }
    let z = 1;
    let r = one_of(n, &z, &v[0]);
    let w = v;
    drop(w);
    *r
}
pub fn taken_cannot_prove_this(b: &mut Option<Box<u32>>, n: u32) -> u32 {
    let z = 1;
    let r = match b { Some(b) => one_of(n, &z, &*b), None => return 0 };
    drop(b.take());
    *r
}
pub fn left_there(b: &mut Option<Box<u32>>, n: u32) -> u32 {
    let z = 1;
    let r = match b { Some(b) => one_of(n, &z, &*b), None => return 0 };
    *r
}
/// The buffer can stay where it is.
pub fn shrunk_is_not_known(v: &mut Vec<u32>, n: u32) -> u32 {
    if v.is_empty() { return 0; }
    let z = 1;
    let r = one_of(n, &z, &v[0]);
    v.shrink_to_fit();
    *r
}
pub fn further_in_cannot_prove_this(v: Vec<Vec<u32>>, n: u32) -> u32 {
    if v.is_empty() || v[0].is_empty() { return 0; }
    let z = 1;
    let r = one_of(n, &z, &v[0][0]);
    let w = v;
    drop(w);
    *r
}
"#,
    );
}

/// There are many ways to it: a list, a cell, a slice of all elements, a text, two that are
/// swapped, and one that gets a field.
#[test]
fn a_reference_that_lives_longer_is_followed_into_everything() {
    sorted(
        r#"
use core::mem::transmute;
use std::cell::RefCell;
pub struct N { v: u32, next: Option<Box<N>> }
pub fn list_cannot_prove_this(mut n: Box<N>) -> u32 {
    let mut at: &mut Box<N> = &mut n;
    while at.next.is_some() { at = at.next.as_mut().unwrap(); }
    let r: &'static u32 = unsafe { transmute(&at.v) };
    drop(n);
    *r
}
pub fn list_end(mut n: Box<N>) -> u32 {
    let mut at: &mut Box<N> = &mut n;
    while at.next.is_some() { at = at.next.as_mut().unwrap(); }
    let r: &'static u32 = unsafe { transmute(&at.v) };
    let x = *r;
    drop(n);
    x
}
pub fn list2_cannot_prove_this(mut n: Box<N>) -> u32 {
    let r: &'static u32;
    {
        let mut at: &mut Option<Box<N>> = &mut n.next;
        while let Some(x) = at { at = &mut x.next; }
        *at = Some(Box::new(N { v: 1, next: None }));
        r = unsafe { transmute(&at.as_ref().unwrap().v) };
    }
    n.next = None;
    *r
}
pub fn cell_cannot_prove_this(c: &RefCell<Vec<u32>>) -> u32 {
    if c.try_borrow_mut().is_err() { return 0; }
    let r: &'static u32 = { let b = c.borrow(); if b.is_empty() { return 0; } unsafe { transmute(&b[0]) } };
    c.replace(Vec::new());
    *r
}
pub fn cell2_is_not_known(c: &RefCell<Box<u32>>, d: &RefCell<Box<u32>>) -> u32 {
    if c.try_borrow_mut().is_err() || d.try_borrow_mut().is_err() { return 0; }
    let r: &'static u32 = { let b = c.borrow(); unsafe { transmute(&**b) } };
    *d.borrow_mut() = Box::new(1);
    *r
}
pub fn each_is_not_known(v: &mut Vec<u32>) -> usize {
    let it: std::slice::Iter<'static, u32> = unsafe { transmute(v.iter()) };
    it.for_each(|x| v.push(*x));
    v.len()
}
fn two(a: &mut u32, b: &mut &mut Vec<u32>) { *a = 1; b.push(1); }
fn rec_is_not_known(n: u32, a: &mut u32, b: &mut &mut Vec<u32>) { if n == 0 { *a = 1; b.push(1); } else { rec_is_not_known(n - 1, a, b) } }
struct P<'a> { a: u32, b: &'a mut Vec<u32> }
pub fn part_cannot_prove_this(v: &mut Vec<u32>, n: u32) -> u32 {
    if v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&v[0]) };
    let mut p = P { a: 0, b: v };
    rec_is_not_known(n, &mut p.a, &mut p.b);
    *r ^ p.a
}
pub fn while_cannot_prove_this(n: u32) -> u32 {
    let mut v = vec![1u32];
    let mut r: &'static u32 = &0;
    let mut i = 0; let mut s = 0;
    while i < n {
        s = *r;
        r = unsafe { transmute(&v[0]) };
        v = vec![i];
        i += 1;
    }
    s
}
pub fn swap(a: Vec<u32>, b: Vec<u32>) -> u32 {
    if a.is_empty() { return 0; }
    let (mut a, mut b) = (a, b);
    let r: &'static u32 = unsafe { transmute(&a[0]) };
    std::mem::swap(&mut a, &mut b);
    let x = *r;
    assert!(x == b[0]);
    x
}
pub fn swap_cannot_prove_this(a: Vec<u32>, b: Vec<u32>) -> u32 {
    if a.is_empty() { return 0; }
    let (mut a, mut b) = (a, b);
    let r: &'static u32 = unsafe { transmute(&a[0]) };
    std::mem::swap(&mut a, &mut b);
    drop(b);
    *r
}
pub fn swap2_cannot_prove_this(a: Vec<u32>, b: Vec<u32>) -> u32 {
    if a.is_empty() { return 0; }
    let (mut a, mut b) = (a, b);
    let r: &'static u32 = unsafe { transmute(&a[0]) };
    std::mem::swap(&mut a, &mut b);
    drop(a);
    assert!(*r == 0);
    *r
}
pub fn take_cannot_prove_this(mut a: Vec<u32>) -> u32 {
    if a.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&a[0]) };
    let _ = std::mem::take(&mut a);
    *r
}
pub fn text_cannot_prove_this(s: String) -> usize {
    let r: &'static str = unsafe { transmute(s.as_str()) };
    drop(s);
    r.chars().count()
}
pub fn opt_is_not_known(o: Option<String>) -> bool {
    let r: Option<&'static str> = unsafe { transmute(o.as_deref()) };
    drop(o);
    r == Some("a")
}

pub fn whole_is_not_known(v: Vec<u32>) -> usize {
    let r: &'static Vec<u32> = unsafe { transmute(&v) };
    drop(v);
    r.len()
}
pub fn whole2_is_not_known(v: String) -> usize {
    let r: &'static String = unsafe { transmute(&v) };
    let w = v;
    let n = r.len();
    drop(w);
    n
}
pub fn slice_cannot_prove_this(v: Vec<u32>) -> u32 {
    let r: &'static [u32] = unsafe { transmute(v.as_slice()) };
    drop(v);
    let mut s = 0u32;
    for x in r { s = s.wrapping_add(*x); }
    s
}
pub fn slice2_cannot_prove_this(v: Vec<u32>) -> u32 {
    let r: &'static [u32] = unsafe { transmute(&v[..]) };
    drop(v);
    if r.is_empty() { 0 } else { r[0] }
}
pub fn slice3_cannot_prove_this(v: Vec<u32>) -> u32 {
    let r: &[u32] = &v;
    let p: *const &[u32] = &r;
    let q: &'static [u32] = unsafe { *(p as *const &'static [u32]) };
    drop(v);
    if q.is_empty() { 0 } else { q[0] }
}
pub fn into_is_not_known(v: Vec<u32>) -> u32 {
    let mut r: std::slice::Iter<'static, u32> = unsafe { transmute((&v).into_iter()) };
    drop(v);
    match r.next() { Some(x) => *x, None => 0 }
}
pub fn text2(s: String) -> usize {
    let r: &'static str = unsafe { transmute(s.as_str()) };
    let w = s;
    let n = r.len();
    assert!(n == w.len());
    n
}
pub fn text3_cannot_prove_this(mut s: String) -> usize {
    let r: &'static str = unsafe { transmute(s.as_str()) };
    s.push('a');
    r.len()
}
"#,
    );
}

/// What a round makes and leaves in an array is no news in the next one.
#[test]
fn an_array_that_a_loop_fills_with_cells_is_settled() {
    sorted(
        r#"
use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::AtomicUsize;
pub struct C<T> { data: UnsafeCell<MaybeUninit<T>>, seq: AtomicUsize }
impl<T> C<T> {
    const fn new(n: usize) -> Self {
        C { data: UnsafeCell::new(MaybeUninit::uninit()), seq: AtomicUsize::new(n) }
    }
}
pub struct Q<T, const N: usize> { b: [C<T>; N], d: AtomicUsize }
impl<T, const N: usize> Q<T, N> {
    pub const fn filled() -> Self {
        let mut i = 0;
        let mut r: [C<T>; N] = [const { C::new(0) }; N];
        while i != N { r[i] = C::new(i); i += 1; }
        Q { b: r, d: AtomicUsize::new(0) }
    }
    pub const fn filled_too_far_cannot_prove_this() -> Self {
        let mut i = 0;
        let mut r: [C<T>; N] = [const { C::new(0) }; N];
        while i <= N { r[i] = C::new(i); i += 1; }
        Q { b: r, d: AtomicUsize::new(0) }
    }
}
/// requires: valid(p, 1)
pub unsafe fn look(p: *const u32) -> u32 { unsafe { *p } }
"#,
    );
}

/// What a call is given can be anywhere in it, and so can what it frees.
#[test]
fn what_a_call_frees_is_gone_for_who_called_it() {
    sorted(
        r#"
use core::mem::transmute;
pub struct H<'a> { v: &'a mut Vec<u32>, n: u32 }
pub struct O { v: Vec<u32>, n: u32 }
pub enum E<'a> { A(&'a mut Vec<u32>), B }
/// ensures: true
fn eat(h: H<'_>) { h.v.clear(); h.v.shrink_to_fit(); }
/// ensures: ret == 1
fn eat_mut(h: &mut H<'_>) -> u32 { h.v.clear(); h.v.shrink_to_fit(); 1 }
/// ensures: ret == 1
fn eat_box(h: Box<H<'_>>) -> u32 { h.v.clear(); h.v.shrink_to_fit(); 1 }
/// ensures: ret == 1
fn eat_own(o: O) -> u32 { let _ = o; 1 }
/// ensures: ret == 1
fn eat_enum(e: E<'_>) -> u32 { if let E::A(v) = e { v.clear(); v.shrink_to_fit(); } 1 }
pub fn a_is_not_known(h: H<'_>) -> u32 {
    if h.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h.v[0]) };
    eat(h);
    *r
}
pub fn b_is_not_known(mut h: H<'_>) -> u32 {
    if h.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h.v[0]) };
    eat_mut(&mut h);
    *r
}
pub fn c_is_not_known(h: Box<H<'_>>) -> u32 {
    if h.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h.v[0]) };
    eat_box(h);
    *r
}
pub fn d_cannot_prove_this(o: O) -> u32 {
    if o.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&o.v[0]) };
    eat_own(o);
    *r
}
pub fn e_is_not_known(e: E<'_>) -> u32 {
    let r: &'static u32 = match &e { E::A(v) if v.len() > 0 => unsafe { transmute(&v[0]) }, _ => return 0 };
    eat_enum(e);
    *r
}
pub fn f_is_not_known(hs: &mut [H<'_>]) -> u32 {
    if hs.len() < 2 || hs[1].v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&hs[1].v[0]) };
    eat_mut(&mut hs[1]);
    *r
}
pub fn g_is_not_known(hs: &mut [H<'_>], i: usize) -> u32 {
    if hs.len() < 2 || hs[1].v.is_empty() || i >= hs.len() { return 0; }
    let r: &'static u32 = unsafe { transmute(&hs[1].v[0]) };
    eat_mut(&mut hs[i]);
    *r
}
pub fn h_is_not_known(hs: &mut &mut H<'_>) -> u32 {
    if hs.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&hs.v[0]) };
    eat_mut(hs);
    *r
}
pub fn i_is_not_known(mut hs: Vec<H<'_>>) -> u32 {
    if hs.len() < 2 || hs[1].v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&hs[1].v[0]) };
    let h = hs.pop().unwrap();
    eat(h);
    *r
}
pub fn j(mut o: O) -> u32 {
    if o.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&o.v[0]) };
    o.n = 2;
    *r
}

/// ensures: ret == 1
fn eat_new(h: Box<H<'_>>) -> u32 { *h.v = Vec::new(); 1 }
pub fn c2_cannot_prove_this(h: Box<H<'_>>) -> u32 {
    if h.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h.v[0]) };
    eat_new(h);
    *r
}
pub fn c3_cannot_prove_this(v: &mut Vec<u32>) -> u32 {
    if v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&v[0]) };
    eat_new(Box::new(H { v, n: 1 }));
    *r
}
/// ensures: ret == 1
fn eat_opt(h: Option<Box<H<'_>>>) -> u32 { if let Some(h) = h { *h.v = Vec::new(); } 1 }
pub fn c4_cannot_prove_this(h: Box<H<'_>>) -> u32 {
    if h.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h.v[0]) };
    eat_opt(Some(h));
    *r
}
/// ensures: ret == 1
fn eat_vec_is_not_known(h: Vec<H<'_>>) -> u32 { for x in h { *x.v = Vec::new(); } 1 }
pub fn c5_cannot_prove_this(h: H<'_>) -> u32 {
    if h.v.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h.v[0]) };
    eat_vec_is_not_known(vec![h]);
    *r
}
/// ensures: ret == 1
fn eat_bb(h: Box<Box<Vec<u32>>>) -> u32 { drop(h); 1 }
pub fn c6_cannot_prove_this(h: Box<Box<Vec<u32>>>) -> u32 {
    if h.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h[0]) };
    eat_bb(h);
    *r
}
/// ensures: ret == 1
fn eat_mm(h: &mut &mut Vec<u32>) -> u32 { h.clear(); h.shrink_to_fit(); 1 }
pub fn c7_is_not_known(mut h: &mut Vec<u32>) -> u32 {
    if h.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h[0]) };
    eat_mm(&mut h);
    *r
}
pub fn c8(h: Box<Box<Vec<u32>>>) -> u32 {
    if h.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&h[0]) };
    let k: Box<Box<Vec<u32>>> = h;
    let n = *r;
    assert!(k[0] == n);
    n
}
"#,
    );
}

/// The same for calls that are not followed, but told what they do.
#[test]
fn what_a_call_frees_that_is_not_followed_is_gone_too() {
    sorted(
        r#"
use core::mem::transmute;
pub struct H<'a> { v: &'a mut Vec<u32>, n: u32 }
pub struct O { v: Vec<u32>, n: u32 }
pub enum E<'a> { A(&'a mut Vec<u32>), B }

/// ensures: ret == 1
/// decreases: k
fn eat_own_is_not_known(h: H<'_>, k: u32) -> u32 { if k == 0 { *h.v = Vec::new(); 1 } else { eat_own_is_not_known(h, k - 1) } }
pub fn own_cannot_prove_this(h: H<'_>, k: u32) -> u32 { if h.v.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h.v[0]) }; eat_own_is_not_known(h, k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_mutr_is_not_known(h: &mut H<'_>, k: u32) -> u32 { if k == 0 { *h.v = Vec::new(); 1 } else { eat_mutr_is_not_known(h, k - 1) } }
pub fn mutr_cannot_prove_this(mut h: H<'_>, k: u32) -> u32 { if h.v.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h.v[0]) }; eat_mutr_is_not_known(&mut h, k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_mutr2_is_not_known(h: &mut H<'_>, k: u32) -> u32 { if k == 0 { *h.v = Vec::new(); 1 } else { eat_mutr2_is_not_known(h, k - 1) } }
pub fn mutr2_cannot_prove_this(h: &mut H<'_>, k: u32) -> u32 { if h.v.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h.v[0]) }; eat_mutr2_is_not_known(h, k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_boxed_is_not_known(h: Box<H<'_>>, k: u32) -> u32 { if k == 0 { *h.v = Vec::new(); 1 } else { eat_boxed_is_not_known(h, k - 1) } }
pub fn boxed_cannot_prove_this(h: Box<H<'_>>, k: u32) -> u32 { if h.v.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h.v[0]) }; eat_boxed_is_not_known(h, k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_opt_is_not_known(h: Option<H<'_>>, k: u32) -> u32 { if k == 0 { if let Some(h) = h { *h.v = Vec::new(); } 1 } else { eat_opt_is_not_known(h, k - 1) } }
pub fn opt_cannot_prove_this(h: H<'_>, k: u32) -> u32 { if h.v.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h.v[0]) }; eat_opt_is_not_known(Some(h), k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_whole(h: O, k: u32) -> u32 { if k == 0 { drop(h); 1 } else { eat_whole(h, k - 1) } }
pub fn whole_cannot_prove_this(h: O, k: u32) -> u32 { if h.v.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h.v[0]) }; eat_whole(h, k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_bb(h: Box<Box<Vec<u32>>>, k: u32) -> u32 { if k == 0 { drop(h); 1 } else { eat_bb(h, k - 1) } }
pub fn bb_cannot_prove_this(h: Box<Box<Vec<u32>>>, k: u32) -> u32 { if h.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h[0]) }; eat_bb(h, k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_mm_is_not_known(h: &mut &mut Vec<u32>, k: u32) -> u32 { if k == 0 { **h = Vec::new(); 1 } else { eat_mm_is_not_known(h, k - 1) } }
pub fn mm_cannot_prove_this(mut h: &mut Vec<u32>, k: u32) -> u32 { if h.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h[0]) }; eat_mm_is_not_known(&mut h, k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_en_is_not_known(h: E<'_>, k: u32) -> u32 { if k == 0 { if let E::A(v) = h { *v = Vec::new(); } 1 } else { eat_en_is_not_known(h, k - 1) } }
pub fn en_cannot_prove_this(h: &mut Vec<u32>, k: u32) -> u32 { if h.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h[0]) }; eat_en_is_not_known(E::A(h), k); *r }

/// ensures: ret == 1
/// decreases: k
fn eat_tup_is_not_known(h: (u32, &mut Vec<u32>), k: u32) -> u32 { if k == 0 { *h.1 = Vec::new(); 1 } else { eat_tup_is_not_known(h, k - 1) } }
pub fn tup_cannot_prove_this(h: &mut Vec<u32>, k: u32) -> u32 { if h.is_empty() { return 0; } let r: &'static u32 = unsafe { transmute(&h[0]) }; eat_tup_is_not_known((1, h), k); *r }
"#,
    );
}

/// What is taken out through one reference is gone for all the others that lead into it, and not
/// for the one that it was taken out through.
#[test]
fn what_one_reference_takes_away_is_gone_for_the_others() {
    sorted(
        r#"
use core::mem::transmute;
pub struct N { v: u32, next: Option<Box<N>> }
type L = Option<Box<N>>;
fn end_is_not_known(n: u32, at: &mut L) -> &mut L { if n == 0 { return at } match at { Some(_) => end_is_not_known(n - 1, &mut at.as_mut().unwrap().next), None => at } }
fn val(at: &L) -> Option<&'static u32> { match at { Some(b) => Some(unsafe { transmute::<&u32, &'static u32>(&b.v) }), None => None } }
pub fn a_cannot_prove_this(mut n: N) -> u32 {
    let mut at = &mut n.next;
    while let Some(x) = at { at = &mut x.next; }
    *at = Some(Box::new(N { v: 1, next: None }));
    let r = val(at).unwrap();
    *at = None;
    *r
}
pub fn b(mut n: N) -> u32 {
    let Some(s) = val(&n.next) else { return 0 };
    let mut at = &mut n.next;
    let mut i = 0;
    while i < 3 && at.is_some() { at = &mut at.as_mut().unwrap().next; i += 1; }
    *at = None;
    *s
}
pub fn b2_cannot_prove_this(mut n: N, k: u32) -> u32 {
    let Some(s) = val(&n.next) else { return 0 };
    let mut at = &mut n.next;
    let mut i = 0;
    while i < k && at.is_some() { at = &mut at.as_mut().unwrap().next; i += 1; }
    *at = None;
    *s
}
pub fn b3_is_not_known(mut n: N, k: u32) -> u32 {
    let Some(s) = val(&n.next) else { return 0 };
    let mut at = &mut n.next;
    let mut i = 0;
    while i < k && at.is_some() { at = &mut at.as_mut().unwrap().next; i += 1; }
    if k > 20 { *at = None; }
    if k == 21 { *s } else { 0 }
}
pub fn c_cannot_prove_this(mut n: N, k: u32) -> u32 {
    let Some(s) = val(&n.next) else { return 0 };
    let at = end_is_not_known(k, &mut n.next);
    *at = None;
    *s
}
pub fn d_cannot_prove_this(mut n: N, k: u32, c: bool) -> u32 {
    let at = end_is_not_known(k, &mut n.next);
    let Some(s) = val(at) else { return 0 };
    if c { *at = None; }
    *s
}
pub fn e_cannot_prove_this(mut n: N, k: u32) -> u32 {
    let at = end_is_not_known(k, &mut n.next);
    let Some(s) = val(at) else { return 0 };
    let to = end_is_not_known(k, &mut n.next);
    *to = None;
    *s
}
pub fn f(mut n: N) -> u32 {
    let mut at = &mut n.next;
    while let Some(x) = at { at = &mut x.next; }
    *at = Some(Box::new(N { v: 1, next: None }));
    *at = Some(Box::new(N { v: 2, next: None }));
    let r = val(at).unwrap();
    *r
}
pub fn g_is_not_known(mut n: N, k: u32, c: bool) -> u32 {
    let at = end_is_not_known(k, &mut n.next);
    if c { *at = None; }
    *at = Some(Box::new(N { v: 3, next: None }));
    let r = val(at).unwrap();
    *r
}
pub fn h_cannot_prove_this(mut n: N, m: u32) -> u32 {
    let Some(s) = val(&n.next) else { return 0 };
    let mut i = 0;
    let mut t = 0;
    while i < m { t = *s; n.next = Some(Box::new(N { v: i, next: None })); i += 1; }
    t
}
pub fn i_cannot_prove_this(mut n: N, m: u32, k: u32) -> u32 {
    let mut i = 0;
    let mut t = 0;
    let at = end_is_not_known(k, &mut n.next);
    let Some(s) = val(at) else { return 0 };
    while i < m { t = *s; *at = None; i += 1; }
    t
}
pub fn j_cannot_prove_this(mut n: N, m: u32, k: u32) -> u32 {
    let mut i = 0;
    let at = end_is_not_known(k, &mut n.next);
    let Some(s) = val(at) else { return 0 };
    while i < m { *at = None; i += 1; }
    *s
}
pub fn l_cannot_prove_this(mut v: Vec<Box<u32>>, m: usize) -> u32 {
    if v.len() < 2 { return 0; }
    let r: &'static u32 = unsafe { transmute(&*v[1]) };
    let mut i = 0;
    while i < v.len() { v[i] = Box::new(1); i += 1; }
    *r
}
pub fn l2_cannot_prove_this(mut v: Vec<Box<u32>>) -> u32 {
    if v.len() < 2 { return 0; }
    let r: &'static u32 = unsafe { transmute(&*v[1]) };
    for x in v.iter_mut() { *x = Box::new(1); }
    *r
}
pub fn l3_cannot_prove_this(mut v: Vec<Box<u32>>) -> u32 {
    if v.len() < 2 { return 0; }
    let r: &'static u32 = unsafe { transmute(&*v[1]) };
    let x = v.swap_remove(1);
    drop(x);
    *r
}
pub fn l4(mut v: Vec<Box<u32>>) -> u32 {
    if v.len() < 2 { return 0; }
    let r: &'static u32 = unsafe { transmute(&*v[1]) };
    let x = v.swap_remove(1);
    let n = *r;
    assert!(n == *x);
    n
}
pub fn l5_is_not_known(mut v: Vec<String>) -> usize {
    if v.len() < 2 { return 0; }
    let r: &'static str = unsafe { transmute(v[1].as_str()) };
    v.pop();
    v.truncate(1);
    r.len()
}
pub fn l6_is_not_known(mut v: Vec<String>) -> usize {
    if v.len() < 2 { return 0; }
    let r: &'static str = unsafe { transmute(v[1].as_str()) };
    v.clear();
    r.len()
}
pub fn l7_is_not_known(mut v: Vec<String>) -> usize {
    if v.len() < 2 { return 0; }
    let r: &'static str = unsafe { transmute(v[1].as_str()) };
    v.retain(|_| false);
    r.len()
}
pub fn m_cannot_prove_this(v: &mut (Vec<u32>, u32)) -> u32 {
    if v.0.is_empty() { return 0; }
    let r: &'static u32 = unsafe { transmute(&v.0[0]) };
    *v = (Vec::new(), 1);
    *r
}
pub fn m2_cannot_prove_this(v: &mut Option<Box<u32>>) -> u32 {
    let r: &'static u32 = match v { Some(b) => unsafe { transmute(&**b) }, None => return 0 };
    let mut f = || { v.take(); };
    f();
    *r
}
pub fn m3_cannot_prove_this(v: Option<Box<u32>>) -> u32 {
    let r: &'static u32 = match &v { Some(b) => unsafe { transmute(&**b) }, None => return 0 };
    let f = move || v.is_some();
    let b = f();
    drop(f);
    *r + b as u32
}
"#,
    );
}

/// A reference that a function gave which is not followed can lead to all that it got, to what
/// that leads to, and to what another one of the kind can lead to.
#[test]
fn what_a_made_up_reference_can_stand_for_is_gone_when_that_is() {
    sorted(
        r#"
use core::mem::transmute;
pub struct N { v: u32, next: Option<Box<N>> }
type L = Option<Box<N>>;
fn end_is_not_known(n: u32, at: &mut L) -> &mut L { if n == 0 { return at } match at { Some(_) => end_is_not_known(n - 1, &mut at.as_mut().unwrap().next), None => at } }
fn first(k: u32, n: &N) -> &u32 { if k == 0 { &n.v } else { match &n.next { Some(b) => first(k - 1, b), None => &n.v } } }
fn pass(k: u32, n: &u32) -> &u32 { if k == 0 { n } else { pass(k - 1, n) } }
fn one<'a>(k: usize, n: &[&'a Vec<u32>]) -> &'a u32 { if k == 0 || n.is_empty() || n[0].is_empty() { &0 } else { if k == 5 { &n[0][0] } else { one(k - 1, n) } } }
fn far(n: &u32) -> &'static u32 { unsafe { transmute(n) } }
pub fn two_is_not_known(mut n: N, k: u32) -> u32 {
    let s = far(first(k, &n));
    let at = end_is_not_known(k, &mut n.next);
    *at = None;
    *s
}
pub fn two_kept_cannot_prove_this(mut n: N, k: u32) -> u32 {
    let s = far(first(k, &n));
    let at = end_is_not_known(k, &mut n.next);
    let t = *s;
    *at = None;
    assert!(t < 5);
    t
}
pub fn chain_cannot_prove_this(n: Box<N>, k: u32) -> u32 {
    let s = first(k, &n);
    let r = far(pass(k, s));
    drop(n);
    *r
}
pub fn chain(n: Box<N>, k: u32) -> u32 {
    let s = first(k, &n);
    let r = far(pass(k, s));
    let t = *r;
    drop(n);
    t
}
pub fn many_cannot_prove_this(a: Vec<u32>, b: Vec<u32>, n: usize, k: usize) -> u32 {
    let mut all: Vec<&Vec<u32>> = Vec::new();
    let mut i = 0;
    while i < n { all.push(if i % 2 == 0 { &a } else { &b }); i += 1; }
    let r = far(one(k, &all));
    drop(a);
    *r
}
pub fn many2_cannot_prove_this(a: Vec<u32>, b: Vec<u32>, n: usize) -> u32 {
    let mut all: Vec<&Vec<u32>> = Vec::new();
    let mut i = 0;
    while i < n { all.push(if i % 2 == 0 { &a } else { &b }); i += 1; }
    if all.len() < 9 || all[5].is_empty() { return 0; }
    let r = far(&all[5][0]);
    drop(b);
    *r
}
pub fn life_cannot_prove_this(k: u32) -> u32 {
    let mut r: &'static u32 = &1;
    let mut i = 0;
    while i < 2 {
        let x = [i; 2];
        if i == 0 { r = far(pass(k, &x[0])); } else { return *r + x[1]; }
        i += 1;
    }
    0
}
pub fn life2_cannot_prove_this(k: u32) -> u32 {
    let mut r: &'static u32 = &1;
    let mut i = 0;
    while i < 2 {
        let x = Box::new(i);
        if i == 0 { r = far(pass(k, &x)); } else { return *r + *x; }
        i += 1;
    }
    0
}
pub fn round_cannot_prove_this(mut v: Option<Box<u32>>, n: u32) -> u32 {
    let mut r: &'static u32 = &1;
    let mut i = 0;
    while i < n {
        if let Some(b) = &v { r = far(b); }
        v = None;
        i += 1;
    }
    *r
}
pub fn round2_cannot_prove_this(mut v: Option<Box<u32>>, n: u32) -> u32 {
    let mut r: &'static u32 = &1;
    let mut i = 0;
    while i < n {
        if let Some(b) = &v { r = far(b); }
        v = Some(Box::new(3));
        i += 1;
    }
    *r
}
"#,
    );
}

/// The elements of a `Vec` that a loop filled are made up as well, and lead to all that was put in.
#[test]
fn what_a_slice_of_references_leads_to_is_what_its_elements_do() {
    sorted(
        r#"
use core::mem::transmute;
fn one<'a>(k: usize, n: &[&'a Vec<u32>]) -> &'a u32 { if k == 0 || n.is_empty() || n[0].is_empty() { &0 } else { if k == 5 { &n[0][0] } else { one(k - 1, n) } } }
fn far(n: &u32) -> &'static u32 { unsafe { transmute(n) } }
pub fn m1_cannot_prove_this(a: Vec<u32>, b: Vec<u32>, n: usize, k: usize) -> u32 {
    let mut all: Vec<&Vec<u32>> = Vec::new();
    let mut i = 0;
    while i < n { all.push(if i % 2 == 0 { &a } else { &b }); i += 1; }
    let r = far(one(k, &all));
    drop(a);
    *r
}
pub fn m2_cannot_prove_this(a: Vec<u32>, k: usize) -> u32 {
    let all: Vec<&Vec<u32>> = vec![&a];
    let r = far(one(k, &all));
    drop(a);
    *r
}
pub fn m3_cannot_prove_this(a: Vec<u32>, k: usize) -> u32 {
    let r = far(one(k, &[&a]));
    drop(a);
    *r
}
pub fn m4_cannot_prove_this(a: Vec<u32>, b: Vec<u32>, n: usize, k: usize) -> u32 {
    let mut all: Vec<&Vec<u32>> = Vec::new();
    let mut i = 0;
    while i < n { all.push(&a); i += 1; }
    let r = far(one(k, &all));
    assert!(b.len() == 3);
    drop(a);
    *r
}
pub fn m5_cannot_prove_this(a: Vec<u32>, n: usize) -> u32 {
    let mut all: Vec<&Vec<u32>> = Vec::new();
    let mut i = 0;
    while i < n { all.push(&a); i += 1; }
    if all.is_empty() || all[0].is_empty() { return 0; }
    let r = far(&all[0][0]);
    drop(a);
    *r
}
"#,
    );
}

/// A struct with such a reference in it is as bad, but to look at a part that has none is not.
#[test]
fn no_value_with_a_reference_to_what_is_gone_is_returned_or_passed() {
    sorted(
        r#"
use core::mem::transmute;
fn pass(k: u32, n: &u32) -> &u32 { if k == 0 { n } else { pass(k - 1, n) } }
fn far(n: &u32) -> &'static u32 { unsafe { transmute(n) } }
pub struct P<'a> { a: &'a u32, b: Option<&'a u32> }
fn pair<'a>(k: u32, n: &'a u32, m: &'a u32) -> P<'a> { if k == 0 { P { a: n, b: Some(m) } } else { pair(k - 1, n, m) } }
fn far_p(n: P<'_>) -> P<'static> { unsafe { transmute(n) } }
pub fn a_cannot_prove_this(k: u32) -> &'static u32 { let x = 5; far(pass(k, &x)) }
pub fn b_cannot_prove_this(k: u32) -> P<'static> { let x = 5; let y = 6; far_p(pair(k, &x, &y)) }
pub fn c_cannot_prove_this(k: u32) -> P<'static> { let x = Box::new(5); let y = 6u32; let p = far_p(pair(k, &x, &1)); drop(x); p }
pub fn d_is_not_known(k: u32, out: &mut P<'static>) { let x = 5; *out = far_p(pair(k, &x, &1)); }
pub fn e_cannot_prove_this(k: u32) -> u32 { let x = Box::new(5); let p = far_p(pair(k, &x, &1)); drop(x); pair(k, p.a, &3).a + 1 }
pub fn f_cannot_prove_this(k: u32) -> u32 { let x = Box::new(5); let p = far_p(pair(k, &x, &1)); drop(x); let q = p; 1 + q.b.is_some() as u32 }
pub fn g(k: u32, x: &'static u32) -> P<'static> { let y = 6; let z = *pass(k, &y); if z == 7 { return far_p(pair(k, x, x)); } far_p(pair(k, x, &1)) }
pub fn h_is_not_known<T>(k: impl Fn(&'static u32) -> T, u: impl Fn(T)) { let x = Box::new(5); let t = k(far(&x)); drop(x); u(t) }
pub fn i_is_not_known<T>(k: impl Fn(&'static u32) -> T) -> T { let x = Box::new(5); let t = k(far(&x)); drop(x); t }
pub fn j_is_not_known(k: impl Fn(&'static u32) -> &'static u32) -> &'static u32 { let x = Box::new(5); let t = k(far(&x)); drop(x); t }
pub fn k_is_not_known(k: impl Fn(&'static u32) -> &'static u32, u: impl Fn(P<'static>)) { let x = Box::new(5); let t = k(far(&x)); drop(x); u(P { a: t, b: None }) }
pub fn l_cannot_prove_this(k: u32, u: impl Fn(P<'static>)) { let x = Box::new(5); let t = far_p(pair(k, &x, &1)); drop(x); u(t) }
pub fn m_is_not_known(k: u32, u: impl Fn(P<'static>)) { let x = Box::new(5); let t = far_p(pair(k, &x, &1)); u(t); drop(x); }
"#,
    );
}

/// Code of the caller that was told how long a reference lives can keep it. What it leads to has
/// to be there whenever such code can run again, and when the function is over.
#[test]
fn code_that_came_from_elsewhere_can_keep_a_reference() {
    sorted(
        r#"
use core::mem::transmute;
fn far(n: &u32) -> &'static u32 { unsafe { transmute(n) } }
pub fn kp_a_is_not_known<T>(k: impl Fn(&'static u32) -> T, u: impl Fn(T)) { let x = Box::new(5); let t = k(far(&x)); drop(x); u(t) }
pub fn kp_b_is_not_known<T>(k: impl Fn(&'static u32) -> T) -> T { let x = Box::new(5); let t = k(far(&x)); drop(x); t }
pub fn kp_c_is_not_known(mut k: impl FnMut(&'static u32)) { let x = Box::new(5); k(far(&x)); drop(x); k(&3) }
pub fn kp_d_is_not_known(k: &mut dyn FnMut(&'static u32)) { let x = 5; k(far(&x)); }
pub fn kp_e_is_not_known(mut k: impl FnMut(&'static u32), n: u32) { let mut i = 0; while i < n { let x = Box::new(i); k(far(&x)); i += 1; } }
pub fn kp_f_is_not_known<F>(mut k: F) where F: FnMut(&'static u32) { let x = Box::new(5); let p: *const u32 = &*x; k(unsafe { &*p }); drop(x); }
pub fn kp_g_is_not_known<'a, F: FnMut(&'a u32)>(mut k: F, z: &'a u32) { let x = Box::new(5); let p: *const u32 = &*x; k(unsafe { &*p }); k(z); drop(x); }
pub trait Keep { fn keep(&mut self, x: &'static u32); }
pub fn kp_h_is_not_known<K: Keep>(k: &mut K) { let x = Box::new(5); k.keep(far(&x)); drop(x); }
pub struct W(&'static u32);
pub fn kp_i_is_not_known(mut k: impl FnMut(W)) { let x = Box::new(5); k(W(far(&x))); drop(x); }
pub fn kp_j(mut k: impl FnMut(&'static u32), y: &'static u32) { let x = Box::new(5); let z = *far(&x); if z == 5 { k(y); } drop(x); k(y) }
pub fn kp_l(mut k: impl FnMut(&u32), y: &'static u32) { let x = Box::new(5); k(&x); drop(x); k(y) }
pub fn kp_m(mut k: impl FnMut(&'static u32)) { let x: &'static u32 = Box::leak(Box::new(5)); k(x); k(x) }
pub fn kp_n_is_not_known(k: &dyn Fn(&'static u32), n: u32) { let x = 5; kp_n2(k, far(&x), n) }
fn kp_n2(k: &dyn Fn(&'static u32), x: &'static u32, n: u32) { if n == 0 { k(x) } else { kp_n2(k, x, n - 1) } }
pub fn kh_h1_is_not_known<K: Keep>(k: &mut K) { let x = Box::new(5); k.keep(far(&x)); drop(x); }
pub fn kh_h2_is_not_known<K: Keep>(k: &mut K) { let x = Box::new(5); k.keep(far(&x)); drop(x); k.keep(&3); }
pub fn kh_h3_is_not_known<K: Keep>(k: &mut K) { let x = 5; k.keep(far(&x)); }
pub fn kh_h4_is_not_known<K: Keep>(mut k: K) { let x = Box::new(5); k.keep(far(&x)); drop(x); }
pub fn kh_h5_is_not_known(k: &mut impl FnMut(&'static u32)) { let x = Box::new(5); k(far(&x)); drop(x); }
"#,
    );
}

/// Code that has to do with a reference which lives for any time has none left when it returns.
#[test]
fn code_that_gets_a_reference_for_any_time_cannot_keep_it() {
    sorted(
        r#"
fn far<'b>(n: &u32) -> &'b u32 { unsafe { &*(n as *const u32) } }
pub fn a(mut k: impl FnMut(&u32)) { let x = Box::new(5); k(far(&*x)); drop(x); k(&3) }
pub fn b(k: &mut dyn FnMut(&u32)) { let x = 5; k(far(&x)); }
pub fn c<T>(k: impl for<'a> Fn(&'a u32) -> T, u: impl Fn(T)) { let x = Box::new(5); let t = k(far(&*x)); drop(x); u(t) }
pub fn d<T: Clone, F: FnMut(&T) -> bool>(v: Vec<T>, mut f: F) -> usize { let mut n = 0; for i in 0..v.len() { let p = unsafe { v.as_ptr().add(i) }; if f(unsafe { &*p }) { n += 1; } } drop(v); n }
"#,
    );
}

/// It is no error yet to leave one where the caller can find it, but it is one to look at it, and
/// the caller cannot know.
#[test]
fn a_reference_that_is_left_behind_is_not_known_to_be_good() {
    sorted(
        r#"
use std::cell::Cell;
pub fn behind_a_mut_is_not_known<'a>(b: Box<u32>, out: &mut &'a u32) {
    let p: *const u32 = &*b;
    *out = unsafe { &*p };
}
pub fn behind_a_mut<'a>(b: Box<u32>, out: &mut &'a u32) {
    let p: *const u32 = Box::into_raw(b);
    *out = unsafe { &*p };
}
pub fn in_a_cell_is_not_known<'a>(c: &Cell<&'a u32>, b: Box<u32>) {
    let p: *const u32 = &*b;
    c.set(unsafe { &*p });
}
pub fn in_a_cell<'a>(c: &Cell<&'a u32>, r: &'a u32) {
    let p: *const u32 = r;
    c.set(unsafe { &*p });
}
pub fn in_a_vec_is_not_known<'a>(v: &mut Vec<&'a u32>, b: Box<u32>) {
    let p: *const u32 = &*b;
    v.push(unsafe { &*p });
}
pub fn in_a_slice_is_not_known<'a>(v: &mut [&'a u32], b: Box<u32>) {
    let p: *const u32 = &*b;
    if v.len() > 3 { v[3] = unsafe { &*p }; }
}
pub fn put_back<'a>(v: &mut [&'a u32], b: Box<u32>) {
    let p: *const u32 = &*b;
    if v.len() > 3 {
        let had = v[3];
        v[3] = unsafe { &*p };
        v[3] = had;
    }
}
pub fn chars_is_not_known<'a>(s: String) -> core::str::Chars<'a> {
    let p: *const str = s.as_str();
    unsafe { (*p).chars() }
}
pub fn iter_is_not_known<'a>(s: Vec<u32>) -> core::slice::Iter<'a, u32> {
    let p: *const [u32] = s.as_slice();
    unsafe { (*p).iter() }
}
"#,
    );
}

/// A `Formatter` has no reference that was given to it, and neither has an error of the library. So
/// what a crate prints does not depend on a `transmute` that is somewhere else in it.
#[test]
fn what_is_printed_is_not_kept() {
    sorted(
        r#"
use std::fmt;
pub unsafe fn far<'a>(x: &u32) -> &'a u32 {
    unsafe { core::mem::transmute(x) }
}
#[derive(Debug)]
pub struct Pair {
    a: u32,
    b: u8,
}
#[derive(Debug)]
pub enum Any {
    None,
    One(u32),
    Named { a: u32 },
}
pub struct At(core::ptr::NonNull<u8>, u32);
impl fmt::Debug for At {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("At").field("a", &self.0).field("b", &self.1).finish()
    }
}
pub struct Shown<T>(T);
impl<T: fmt::Display> fmt::Display for Shown<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let x = &self.0;
        write!(f, "{}", x)?;
        x.fmt(f)
    }
}
pub fn parsed(s: &str) -> Result<u32, core::num::ParseIntError> {
    s.parse::<u32>()
}
pub struct Kept<'a>(&'a u32);
pub fn kept_cannot_prove_this<'a>(b: Box<u32>) -> Kept<'a> {
    let p: *const u32 = &*b;
    Kept(unsafe { &*p })
}
"#,
    );
}

/// A reference that a call gave, or that a round left, can be to one of several places. Any of them
/// may have been filled again, given away or written over since then, and by way of another one of
/// that kind as well.
#[test]
fn what_one_of_several_places_had_is_gone_with_any_of_them() {
    sorted(
        r#"
pub unsafe fn far<'a, T: ?Sized>(x: &T) -> &'a T {
    unsafe { core::mem::transmute(x) }
}
pub fn of_another_life_is_not_known(k: impl for<'b> Fn(&'b u32) -> &'b u32) -> u32 {
    let mut kept: Option<&u32> = None;
    let mut n = 0;
    for i in 0..2 {
        let x = i;
        if let Some(r) = kept {
            n ^= *r;
        }
        kept = Some(unsafe { far(k(&x)) });
    }
    n
}
pub fn by_way_of_one_is_not_known(n: u32, k: impl for<'b> Fn(&'b Vec<u32>) -> &'b u32) -> u32 {
    let mut a = vec![1];
    let mut b = vec![2];
    let (pa, pb): (*mut Vec<u32>, *mut Vec<u32>) = (&mut a, &mut b);
    let mut r = unsafe { &mut *pa };
    for i in 0..n {
        r = if i % 2 == 0 { unsafe { &mut *pb } } else { unsafe { &mut *pa } };
    }
    let e = k(unsafe { &*pa });
    *r = Vec::new();
    *e
}
pub fn by_way_of_others(n: u32, k: impl for<'b> Fn(&'b Vec<u32>) -> &'b u32) -> u32 {
    let mut a = vec![1];
    let mut b = vec![2];
    let mut c = vec![3];
    let (pa, pb): (*mut Vec<u32>, *mut Vec<u32>) = (&mut a, &mut b);
    let mut r = unsafe { &mut *pb };
    for i in 0..n {
        r = if i % 2 == 0 { unsafe { &mut *pb } } else { &mut c };
    }
    let e = k(unsafe { &*pa });
    *r = Vec::new();
    *e
}
pub fn over_what_it_had_is_not_known(
    n: u32,
    v: &mut Vec<u32>,
    k: impl for<'b> Fn(&'b Vec<u32>) -> &'b u32,
) -> u32 {
    let mut r: &u32 = &0;
    let mut s = 0;
    for i in 0..n {
        s ^= *r;
        r = unsafe { far(k(v)) };
        *v = vec![i];
    }
    s
}
pub fn over_what_it_had_before(
    n: u32,
    v: &mut Vec<u32>,
    k: impl for<'b> Fn(&'b Vec<u32>) -> &'b u32,
) -> u32 {
    let mut r: &u32 = &0;
    let mut s = 0;
    for i in 0..n {
        s ^= *r;
        *v = vec![i];
        r = unsafe { far(k(v)) };
    }
    s
}
pub fn in_one_of_a_row_is_not_known<'a>(i: usize, j: usize, r: &'a u32) -> [&'a u32; 4] {
    let x = Box::new(1);
    let mut a = [r; 4];
    if i < 4 && j < 4 {
        a[i] = unsafe { far(&*x) };
        a[j] = r;
    }
    a
}
"#,
    );
}

/// What a call gave, or a round left, is looked at as if it had a place of its own. It has for as
/// long as the reference is used, and a raw pointer does not say how long that is.
#[test]
fn a_raw_pointer_to_one_of_several_places_is_not_followed() {
    sorted(
        r#"
pub struct Own { pub n: u8 }
pub trait Tr {
    fn of<'a>(&self, o: &'a Own) -> &'a u8;
    fn of_mut<'a>(&self, o: &'a mut Own) -> &'a mut u8;
}
pub fn by_a_call_is_not_known<T: Tr>(t: &T, mut o: Own) {
    let p: *const u8 = t.of(&o);
    let a = unsafe { *p };
    o.n ^= 1;
    assert!(unsafe { *p } == a);
}
pub fn of_the_caller_is_not_known<T: Tr>(t: &T, o: &mut Own) {
    let p: *const u8 = t.of(o);
    let a = unsafe { *p };
    o.n ^= 1;
    assert!(unsafe { *p } == a);
}
pub fn of_the_caller_by_a_round_cannot_prove_this(x: &mut u8, n: u8) {
    let mut r: &u8 = &0;
    for i in 0..n {
        let p: *const u8 = r;
        let a = unsafe { *p };
        *x = i;
        assert!(unsafe { *p } == a);
        r = &*x;
    }
}
pub fn by_an_address_is_not_known<T: Tr>(t: &T, mut o: Own) {
    let p = t.of(&o) as *const u8 as usize;
    let a = unsafe { *(p as *const u8) };
    o.n ^= 1;
    assert!(unsafe { *(p as *const u8) } == a);
}
pub fn written_is_not_known<T: Tr>(t: &T, mut o: Own) {
    let p = &raw mut *t.of_mut(&mut o);
    unsafe { *p = 1 };
    o.n = 2;
    assert!(unsafe { *p } == 1);
}
pub fn by_a_round_cannot_prove_this(n: u8) {
    let mut x = 0;
    let mut r: &u8 = &0;
    for i in 0..n {
        let p: *const u8 = r;
        let a = unsafe { *p };
        x = i;
        assert!(unsafe { *p } == a);
        r = &x;
    }
}
pub fn freed_by_a_round_cannot_prove_this(n: u8) {
    let mut v = vec![0];
    let mut r: &u8 = &0;
    for i in 0..n {
        let p: *const u8 = r;
        let a = unsafe { *p };
        v = vec![i];
        assert!(unsafe { *p } == a);
        r = &v[0];
    }
}
pub fn after_all_rounds_cannot_prove_this(n: u8) {
    let mut x = 7;
    let y = 8;
    let mut r: &u8 = &y;
    for _ in 0..n { r = &x; }
    let p: *const u8 = r;
    let a = unsafe { *p };
    x = 1;
    assert!(unsafe { *p } == a && x == 1);
}
pub fn lent_by_a_round_cannot_prove_this(n: u8) {
    let (mut x, mut y) = (0, 0);
    let mut r = &mut y;
    for i in 0..n {
        let p: *mut u8 = r;
        unsafe { *p = 1 };
        x = 2;
        assert!(unsafe { *p } == 1);
        r = if i % 2 == 0 { &mut x } else { &mut y };
    }
}
pub fn seen_by_the_lender_cannot_prove_this(n: u8) {
    let (mut x, mut y) = (0, 0);
    let mut r = &mut y;
    for i in 0..n {
        let p: *mut u8 = r;
        let a = x;
        unsafe { *p = a ^ 1 };
        assert!(x == a);
        r = if i % 2 == 0 { &mut x } else { &mut y };
    }
}
pub fn lent_by_a_round(n: u8) -> u8 {
    let (mut x, mut y) = (0, 0);
    let mut r = &mut y;
    for i in 0..n {
        let p: *mut u8 = r;
        unsafe { *p = 1 };
        assert!(unsafe { *p } == 1);
        r = if i % 2 == 0 { &mut x } else { &mut y };
    }
    *r
}
pub fn told_apart(mut x: u8, c: bool) {
    let mut y = x;
    let p: *mut u8 = if c { &mut x } else { &mut y };
    unsafe { *p = 3 };
    assert!(if c { x == 3 } else { y == 3 });
}
"#,
    );
}

/// The same for a reference that lives longer than the compiler knows of: it is at its end where
/// something is written to one of the places.
#[test]
fn a_reference_ends_where_the_place_is_written() {
    sorted(
        r#"
use std::mem::transmute;
pub struct Own { pub n: u8 }
pub struct Has<'a>(&'a u8);
pub trait Tr {
    fn of<'a>(&self, o: &'a Own) -> &'a u8;
    fn of_mut<'a>(&self, o: &'a mut Own) -> &'a mut u8;
}
pub fn by_a_call_is_not_known<T: Tr>(t: &T, mut o: Own) {
    let r: &'static u8 = unsafe { transmute(t.of(&o)) };
    let a = *r;
    o.n ^= 1;
    assert!(*r == a);
}
pub fn of_the_caller_is_not_known<T: Tr>(t: &T, o: &mut Own) {
    let r: &'static u8 = unsafe { transmute(t.of(o)) };
    let a = *r;
    o.n ^= 1;
    assert!(*r == a);
}
pub fn by_a_copy_is_not_known<T: Tr>(t: &T, mut o: Own) {
    let r = t.of(&o);
    let c: &'static u8 = unsafe { std::ptr::read(&r as *const &u8 as *const &'static u8) };
    let a = *c;
    o.n ^= 1;
    assert!(*c == a);
}
pub fn inside_is_not_known<T: Tr>(t: &T, mut o: Own) {
    let s: Has<'static> = unsafe { transmute(Has(t.of(&o))) };
    let a = *s.0;
    o.n ^= 1;
    assert!(*s.0 == a);
}
pub fn written_through_is_not_known<T: Tr>(t: &T, mut o: Own) {
    let r: &'static mut u8 = unsafe { transmute(t.of_mut(&mut o)) };
    let a = o.n;
    *r = a ^ 1;
    assert!(o.n == a);
}
pub fn by_a_round_cannot_prove_this(n: u8) {
    let mut x = 0;
    let mut r: &'static u8 = &0;
    for i in 0..n {
        let a = *r;
        x = i;
        assert!(*r == a);
        r = unsafe { transmute(&x) };
    }
}
pub fn after_all_rounds_cannot_prove_this(n: u8) {
    let mut x = 7;
    let mut r: &'static u8 = &0;
    for _ in 0..n { r = unsafe { transmute(&x) }; }
    let a = *r;
    x = 1;
    assert!(*r == a && x == 1);
}
/// ensures: true
/// decreases: n
fn one_of<'a>(a: &'a mut u8, b: &'a mut u8, c: bool, n: u32) -> &'a mut u8 {
    if n > 0 { return one_of(a, b, c, n - 1); }
    (*a, *b) = (1, 1);
    if c { a } else { b }
}
pub fn by_a_contract_cannot_prove_this(mut x: u8, mut y: u8, c: bool, n: u32) {
    let r: &'static u8 = unsafe { transmute(&*one_of(&mut x, &mut y, c, n)) };
    let a = *r;
    (x, y) = (a ^ 1, a ^ 1);
    assert!(*r == a && x == y);
}
pub fn behind_a_raw_pointer_cannot_prove_this(mut x: u8, mut y: u8, c: bool, n: u32) {
    let p: *mut u8 = one_of(&mut x, &mut y, c, n);
    unsafe { *p = 1 };
    (x, y) = (2, 2);
    assert!(unsafe { *p } == 1 && x == y);
}
pub fn two_to_one_place_cannot_prove_this(n: u8) {
    let (mut x, mut y) = (0, 0);
    let mut r: &'static mut u8 = unsafe { transmute(&mut y) };
    let mut q = &mut y;
    for i in 0..n {
        let a = *r;
        *q = a ^ 1;
        assert!(*r == a);
        r = unsafe { transmute(&mut x) };
        q = if i > 3 { &mut x } else { &mut y };
    }
}
pub fn two_that_are_apart(x: &mut u8, y: &mut u8, n: u8) {
    let (mut a, mut b) = (x, y);
    let (mut c, mut d) = (0, 0);
    for i in 0..n {
        (*a, *b) = (1, 2);
        let p: *mut u8 = b;
        *a = 3;
        assert!(unsafe { *p } == 2);
        if i == 7 { (a, b) = (&mut c, &mut d); }
    }
}
pub fn nobody_writes<T: Tr>(t: &T, o: &Own) -> u8 {
    let r: &'static u8 = unsafe { transmute(t.of(o)) };
    let a = *r;
    assert!(*r == a);
    a
}
pub fn written_before(n: u8) -> u8 {
    let mut x = 0;
    let mut r: &'static u8 = &0;
    for i in 0..n {
        x = i;
        r = unsafe { transmute(&x) };
    }
    *r
}
pub fn the_most(v: &Vec<u8>) -> u8 {
    let mut r: &'static u8 = &0;
    for x in v {
        if *x > *r { r = unsafe { transmute(x) }; }
    }
    *r
}
"#,
    );
}

/// The elements of a `Vec` can have a place of their own, and a reference to one leads there and not
/// only to the variable that the `Vec` is in.
#[test]
fn a_reference_to_an_element_ends_where_it_is_written() {
    sorted(
        r#"
use std::mem::transmute;
pub trait Tr { fn one<'a>(&self, of: &'a [u8]) -> &'a u8; }
fn longer(r: &u8) -> &'static u8 { unsafe { transmute(r) } }
pub fn in_a_round_cannot_prove_this(n: u8) {
    let (mut v, mut r) = (vec![0u8; 4], &0);
    for i in 0..n {
        let a = *r;
        v.as_mut_slice()[1] = i;
        assert!(*r == a);
        r = unsafe { transmute::<&u8, &'static u8>(&v[1]) };
    }
}
pub fn after_the_rounds_cannot_prove_this(n: u8) {
    let (mut v, mut r) = (vec![0u8; 4], &0);
    v.as_mut_slice()[0] = 1;
    for _ in 0..n { r = unsafe { transmute::<&u8, &'static u8>(&v[1]) }; }
    let a = *r;
    v[1] = a ^ 1;
    assert!(*r == a);
}
pub fn by_a_call_is_not_known<T: Tr>(t: &T, mut v: Vec<u8>) {
    if v.len() < 2 { return; }
    v.as_mut_slice()[0] = 1;
    let r: &'static u8 = unsafe { transmute(t.one(&v)) };
    let a = *r;
    v[1] = a ^ 1;
    assert!(*r == a);
}
/// ensures: true
/// decreases: n
fn either<'a>(a: &'a u8, b: &'a u8, c: bool, n: u32) -> &'a u8 {
    if n > 0 { return either(a, b, c, n - 1); }
    if c { a } else { b }
}
pub fn by_a_contract_cannot_prove_this(mut v: Vec<u8>, c: bool, n: u32) {
    if v.len() < 2 { return; }
    v.as_mut_slice()[0] = 1;
    let r: &'static u8 = unsafe { transmute(either(&v[0], &v[1], c, n)) };
    let a = *r;
    (v[0], v[1]) = (a ^ 1, a ^ 1);
    assert!(*r == a);
}
pub fn of_another(n: u8) {
    let (mut v, w, mut r) = (vec![0u8; 4], vec![0u8; 4], &0);
    for i in 0..n {
        let a = *r;
        v.as_mut_slice()[1] = i;
        assert!(*r == a);
        r = unsafe { transmute::<&u8, &'static u8>(&w[1]) };
    }
}
"#,
    );
}

/// What is in a cell or an `Rc` can be written, replaced or freed by whoever has one. So a reference
/// that can lead there is not followed when it lives longer than the compiler knows of.
#[test]
fn a_reference_that_can_lead_into_a_cell_lives_no_longer() {
    sorted(
        r#"
use std::cell::{Cell, RefCell};
use std::mem::transmute;
use std::rc::Rc;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};
pub struct Own { pub n: u8, pub c: Cell<u8> }
pub trait Tr {
    fn on<'a>(&self, r: &'a u8) -> &'a u8;
    fn in_one<'a>(&self, c: &'a mut Cell<u8>) -> &'a u8;
    fn in_atomic<'a>(&self, c: &'a mut AtomicU8) -> &'a u8;
    fn in_field<'a>(&self, c: &'a mut Own) -> &'a u8;
    fn in_some<'a>(&self, c: &'a mut Vec<Cell<u8>>) -> &'a u8;
    fn if_any<'a>(&self, c: &'a mut Vec<Cell<u8>>) -> Option<&'a u8>;
    fn fill<'a>(&self, c: &'a mut Option<Cell<u8>>) -> &'a u8;
}
pub fn a_cell_is_not_known<T: Tr>(t: &T, mut c: Cell<u8>) {
    let r: &'static u8 = unsafe { transmute(t.in_one(&mut c)) };
    let a = *r;
    c.set(a ^ 1);
    assert!(*r == a);
}
pub fn an_atomic_is_not_known<T: Tr>(t: &T, c: &mut AtomicU8) {
    let r: &'static u8 = unsafe { transmute(t.in_atomic(c)) };
    let a = *r;
    c.store(a ^ 1, Relaxed);
    assert!(*r == a);
}
pub fn a_field_is_not_known<T: Tr>(t: &T, mut c: Own) {
    let r: &'static u8 = unsafe { transmute(t.in_field(&mut c)) };
    let a = *r;
    c.c.set(a ^ 1);
    assert!(*r == a);
}
pub fn some_cells_is_not_known<T: Tr>(t: &T, c: &mut Vec<Cell<u8>>) {
    let r: &'static u8 = unsafe { transmute(t.on(t.in_some(c))) };
    let a = *r;
    if let Some(c) = c.first() { c.set(a ^ 1); }
    assert!(*r == a);
}
pub fn if_any_is_not_known<T: Tr>(t: &T, c: &mut Vec<Cell<u8>>) {
    let r: Option<&'static u8> = unsafe { transmute(t.if_any(c)) };
    let Some(r) = r else { return };
    let a = *r;
    for c in c.iter() { c.set(a ^ 1); }
    assert!(*r == a);
}
pub fn a_new_one_is_not_known<T: Tr>(t: &T) {
    let mut c = None;
    let r: &'static u8 = unsafe { transmute(t.fill(&mut c)) };
    let a = *r;
    if let Some(c) = &c { c.set(a ^ 1); }
    assert!(*r == a);
}
pub fn returned_is_not_known<T: Tr>(t: &T, mut c: Cell<u8>) -> &'static u8 {
    unsafe { transmute(t.on(c.get_mut())) }
}
pub fn freed_is_not_known<T: Tr>(t: &T, x: u8) -> u8 {
    let c = Rc::new(x);
    let r: &'static u8 = unsafe { transmute(t.on(&c)) };
    drop(c);
    *r
}
pub fn replaced_is_not_known<T: Tr>(t: &T, mut c: Rc<u8>) {
    let r: &'static u8 = unsafe { transmute(t.on(&c)) };
    let a = *r;
    *Rc::make_mut(&mut c) = a ^ 1;
    assert!(*r == a);
}
pub fn in_a_round_is_not_known(n: u8) {
    let (mut c, mut r) = (Cell::new(0), &0u8);
    for i in 0..n {
        let p: *const u8 = r;
        let a = unsafe { *p };
        c.set(i);
        assert!(unsafe { *p } == a);
        r = c.get_mut();
    }
}
pub fn after_the_rounds_is_not_known(n: u8) {
    let (mut c, mut r) = (RefCell::new(0), &0u8);
    for _ in 0..n { r = c.get_mut(); }
    let p: *const u8 = r;
    let a = unsafe { *p };
    c.replace(a ^ 1);
    assert!(unsafe { *p } == a);
}
/// ensures: true
/// decreases: n
fn either<'a>(a: &'a u8, b: &'a u8, c: bool, n: u32) -> &'a u8 {
    if n > 0 { return either(a, b, c, n - 1); }
    if c { a } else { b }
}
pub fn by_a_contract_is_not_known(mut c: Cell<u8>, which: bool, n: u32) {
    let g = c.get_mut();
    let r: *const u8 = either(g, g, which, n);
    let a = unsafe { *r };
    c.set(a ^ 1);
    assert!(unsafe { *r } == a);
}
pub fn no_longer<T: Tr>(t: &T, c: &mut Vec<Cell<u8>>) -> u8 {
    let r = t.in_some(c);
    let a = *r;
    assert!(*r == a);
    a
}
pub fn in_no_cell<T: Tr>(t: &T, x: u8) {
    let r: &'static u8 = unsafe { transmute(t.on(&x)) };
    let a = *r;
    assert!(*r == a);
}
"#,
    );
}

/// An `Entry` is followed where no reference in the program can live longer than the compiler
/// knows of. What safe code does with a raw pointer, and what rustc does with that of a box, makes
/// none.
#[test]
fn what_lets_no_reference_live_longer() {
    let is_followed = |beside: &str| {
        let src = format!(
            "{beside}
             /// ensures: true
             pub fn asked(m: &mut std::collections::HashMap<u8, u8>) {{ *m.entry(1).or_insert(2) = 3; }}"
        );
        verify_all_src(&src).map(|all| pick(&all, "asked").is_verified())
    };
    let none = [
        "pub fn f(a: u8, b: u8) -> Vec<u8> { vec![a, b] }",
        "pub struct S { of: Box<(Vec<u8>, u8)> }
         pub fn f(s: &mut S, v: Vec<u8>) { s.of.0 = v; s.of.1 = 2; }",
        "pub fn f(a: &[u8], b: &[u8]) -> bool { std::ptr::eq(a, b) }",
        "pub fn f(s: &mut std::collections::HashSet<*const u8>, a: &[u8]) -> bool { s.insert(a.as_ptr()) }",
        "pub fn f(m: &mut std::collections::HashMap<*const u8, u8>, a: &[u8]) { m.entry(a.as_ptr()).or_default(); }",
        "pub fn f(a: &[u8]) -> usize { a.as_ptr() as usize }",
    ];
    let some = [
        "pub fn f(a: *const u8) -> u8 { unsafe { *a } }",
        "pub fn f(a: &mut Box<u8>) { let p = &raw mut **a; unsafe { *p = 1; } }",
        "pub fn f(a: *const Vec<u8>) -> Vec<u8> { unsafe { std::ptr::read(a) } }",
        "pub fn f(a: *mut Vec<u8>) { unsafe { std::ptr::drop_in_place(a) } }",
        "pub fn f(a: *mut u8) -> Box<u8> { unsafe { Box::from_raw(a) } }",
        "pub fn f<'a>(a: *const u8) -> Option<&'a u8> { unsafe { a.as_ref() } }",
        "pub fn f<'a>(a: std::ptr::NonNull<u8>) -> &'a u8 { unsafe { a.as_ref() } }",
        "pub fn f(a: &u8) -> &'static u8 { unsafe { std::mem::transmute(a) } }",
        "pub fn f(s: &std::collections::HashSet<*const u8>) -> u8 {
             s.first_one().map_or(0, |p| unsafe { *p })
         }
         trait First { fn first_one(&self) -> Option<*const u8>; }
         impl First for std::collections::HashSet<*const u8> {
             fn first_one(&self) -> Option<*const u8> { self.iter().next().copied() }
         }",
    ];
    for (all, expected) in [(&none[..], true), (&some[..], false)] {
        for beside in all {
            let Some(found) = is_followed(beside) else { return };
            assert_eq!(found, expected, "{beside}");
        }
    }
}
