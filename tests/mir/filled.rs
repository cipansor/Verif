//! Memory that is written bit by bit before it is read: a row of `MaybeUninit` that a loop
//! fills, what is behind a `Vec` up to its `set_len`, and a struct whose invariant says how much
//! of its row was written.
//!
//! What must not be read is in `unwritten.rs`.

use crate::support::{SPEC, none_is_proved, pick, rustc, told_apart, verify_all_src};

#[test]
fn a_loop_fills_a_row() {
    told_apart(
        r#"
use std::mem::MaybeUninit;
/// ensures: true
pub fn by_index() -> u32 {
    let mut a = [MaybeUninit::<u32>::uninit(); 100];
    for i in 0..100 { a[i].write(i as u32); }
    unsafe { a[50].assume_init() }
}
/// ensures: true
pub fn as_a_whole() -> [u32; 100] {
    let mut a = [MaybeUninit::<u32>::uninit(); 100];
    for x in a.iter_mut() { x.write(3); }
    unsafe { std::mem::transmute(a) }
}
/// ensures: true
pub fn through_a_pointer() -> [u32; 100] {
    let mut a = MaybeUninit::<[u32; 100]>::uninit();
    let p = a.as_mut_ptr() as *mut u32;
    let mut i = 0;
    while i < 100 { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { a.assume_init() }
}
/// ensures: true
pub fn as_far_as_it_came(xs: &[u32]) -> u32 {
    let mut a = [MaybeUninit::<u32>::uninit(); 100];
    let mut n = 0;
    for x in xs { if n == 100 { break; } a[n].write(*x); n += 1; }
    let s = unsafe { std::slice::from_raw_parts(a.as_ptr() as *const u32, n) };
    if n > 0 { s[n - 1] } else { 0 }
}
/// ensures: true
pub fn from_behind(n: usize) -> u32 {
    let mut a = [MaybeUninit::<u32>::uninit(); 100];
    let mut i = 100;
    while i > 0 { i -= 1; a[i].write(3); }
    unsafe { a[if n < 100 { n } else { 0 }].assume_init() }
}
/// ensures: true
pub fn of_any_length<T: Copy, const N: usize>(x: T) -> [T; N] {
    let mut a = [const { MaybeUninit::<T>::uninit() }; N];
    let mut i = 0;
    while i < N { a[i].write(x); i += 1; }
    unsafe { (&a as *const [MaybeUninit<T>; N]).cast::<[T; N]>().read() }
}
/// ensures: true
pub fn as_far_as_it_came_cannot_prove_this(xs: &[u32]) -> u32 {
    let mut a = [MaybeUninit::<u32>::uninit(); 100];
    let mut n = 0;
    for x in xs { if n == 100 { break; } if *x != 7 { a[n].write(*x); } n += 1; }
    let s = unsafe { std::slice::from_raw_parts(a.as_ptr() as *const u32, n) };
    if n > 0 { s[n - 1] } else { 0 }
}
/// ensures: true
pub fn one_too_few_cannot_prove_this() -> [u32; 5] {
    let mut a = MaybeUninit::<[u32; 5]>::uninit();
    let p = a.as_mut_ptr() as *mut u32;
    let mut i = 0;
    while i < 4 { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { a.assume_init() }
}
"#,
    );
    // The loop is too long to go round, and what was guessed of it is no proof.
    none_is_proved(&format!(
        "{SPEC}{}",
        r#"
use std::mem::MaybeUninit;
pub fn one_too_few_of_many_cannot_prove_this() -> [u32; 100] {
    let mut a = MaybeUninit::<[u32; 100]>::uninit();
    let p = a.as_mut_ptr() as *mut u32;
    let mut i = 0;
    while i < 99 { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { a.assume_init() }
}
pub fn emptied_again_cannot_prove_this(n: usize) -> u32 {
    let mut a = [MaybeUninit::<u32>::uninit(); 100];
    for i in 0..100 { a[i].write(1); if i > 0 && i == n { a[i - 1] = MaybeUninit::uninit(); } }
    unsafe { a[if n < 100 { n } else { 0 }].assume_init(); a[50].assume_init() }
}
pub fn another_row_cannot_prove_this() -> u32 {
    let mut a = [MaybeUninit::<u32>::uninit(); 100];
    let b = [MaybeUninit::<u32>::uninit(); 100];
    for i in 0..100 { a[i].write(1); }
    unsafe { b[50].assume_init() }
}
"#
    ));
}

#[test]
fn a_loop_fills_what_is_behind_a_vec() {
    told_apart(
        r#"
/// requires: n <= 100
/// ensures: ret.len() == n
pub fn by_index(n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let p = v.as_mut_ptr();
    let mut i = 0;
    while i < n { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { v.set_len(n); }
    v
}
/// ensures: ret.len() == xs.len()
pub fn asked_each_time(xs: &[u32]) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::with_capacity(xs.len());
    for (i, x) in xs.iter().enumerate() { unsafe { v.as_mut_ptr().add(i).write(*x); } }
    unsafe { v.set_len(xs.len()); }
    v
}
/// ensures: ret.len() == xs.len()
pub fn by_a_pointer_that_goes_on(xs: &[u32]) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::with_capacity(xs.len());
    let mut p = v.as_mut_ptr();
    for x in xs { unsafe { p.write(*x); p = p.add(1); } }
    unsafe { v.set_len(xs.len()); }
    v
}
/// requires: v.len() < 1000 && xs.len() < 1000
/// ensures: v.len() == old(v.len()) + xs.len()
pub fn behind_what_there_is(v: &mut Vec<u32>, xs: &[u32]) {
    v.reserve(xs.len());
    let mut n = v.len();
    let p = v.as_mut_ptr();
    for x in xs { unsafe { p.add(n).write(*x); } n += 1; }
    unsafe { v.set_len(n); }
}
/// requires: n <= 100
/// ensures: ret.len() == n
pub fn longer_each_time(n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    while v.len() < n { let l = v.len(); unsafe { v.as_mut_ptr().add(l).write(1); v.set_len(l + 1); } }
    v
}
/// requires: v.len() < 1000 && xs.len() < 1000
/// ensures: v.len() == old(v.len()) + xs.len()
pub fn one_too_far_cannot_prove_this(v: &mut Vec<u32>, xs: &[u32]) {
    v.reserve(xs.len());
    let mut n = v.len();
    let p = v.as_mut_ptr();
    for x in xs { n += 1; unsafe { p.add(n).write(*x); } }
    unsafe { v.set_len(n); }
}
/// requires: n <= 5
/// ensures: ret.len() < 5
pub fn too_long_cannot_prove_this(n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    for i in 0..n { unsafe { v.as_mut_ptr().add(i).write(1); } }
    unsafe { v.set_len(n); }
    v
}
"#,
    );
}

#[test]
fn what_a_loop_leaves_out_behind_a_vec_was_not_written() {
    none_is_proved(&format!(
        "{SPEC}{}",
        r#"
/// requires: n <= 100
pub fn one_too_few_cannot_prove_this(n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let p = v.as_mut_ptr();
    let mut i = 0;
    while i + 1 < n { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { v.set_len(n); }
    v
}
/// requires: n <= 100
pub fn all_but_one_cannot_prove_this(n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let p = v.as_mut_ptr();
    let mut i = 0;
    while i < n { unsafe { if i != 7 { p.add(i).write(1); } } i += 1; }
    unsafe { v.set_len(n); }
    v
}
/// requires: n <= 100
pub fn another_one_cannot_prove_this(n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let p = v.as_mut_ptr();
    let mut i = 0;
    while i < n { unsafe { p.add(i).write(1); } i += 1; }
    let mut w: Vec<u8> = Vec::with_capacity(n);
    unsafe { w.set_len(n); }
    w
}
/// requires: n <= 100
pub fn from_the_middle_cannot_prove_this(n: usize, k: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let p = v.as_mut_ptr();
    let mut i = k;
    while i < n { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { v.set_len(n); }
    v
}
/// requires: n <= 100
pub fn begun_again_cannot_prove_this(n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        unsafe { v.as_mut_ptr().add(i).write(1); }
        i += 1;
        if i == 5 { v = Vec::with_capacity(n); }
    }
    unsafe { v.set_len(n); }
    v
}
pub fn popped_cannot_prove_this(n: usize) -> u32 {
    let mut v = vec![Box::new(1u32), Box::new(2)];
    unsafe { v.set_len(1); }
    let mut i = 0;
    while i < n { v.pop(); i += 1; }
    unsafe { v.set_len(2); }
    let x = *v[0];
    std::mem::forget(v);
    x
}
pub fn moved_cannot_prove_this(n: usize) -> u32 {
    let mut v = vec![1u32, 2];
    v.clear();
    let mut i = 0;
    while i < n { v.shrink_to_fit(); v.reserve(2); i += 1; }
    unsafe { v.set_len(2); }
    v[0]
}
pub fn copied_cannot_prove_this() -> u32 {
    let mut v = vec![1u32, 2];
    v.clear();
    let mut w = v.clone();
    w.reserve(2);
    unsafe { w.set_len(2); }
    w[0]
}
"#
    ));
}

/// A vector in an array, as in `arrayvec` and `heapless`, for elements of any type and any
/// capacity. Its invariant says that all of the elements in it were written.
#[test]
fn a_struct_can_say_how_much_of_it_was_written() {
    told_apart(
        r#"
use std::mem::MaybeUninit;
/// invariant: self.len <= CAP
/// invariant: written(self.xs[..self.len])
pub struct ArrayVec<T, const CAP: usize> { len: usize, xs: [MaybeUninit<T>; CAP] }
impl<T, const CAP: usize> ArrayVec<T, CAP> {
    pub fn new() -> Self {
        ArrayVec { len: 0, xs: [const { MaybeUninit::uninit() }; CAP] }
    }
    /// ensures: ret.is_ok() == (old(self.len) < CAP)
    pub fn push(&mut self, x: T) -> Result<(), T> {
        if self.len == CAP { return Err(x); }
        self.xs[self.len].write(x);
        self.len += 1;
        Ok(())
    }
    /// ensures: ret.is_some() == (old(self.len) > 0)
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 { return None; }
        self.len -= 1;
        Some(unsafe { self.xs[self.len].assume_init_read() })
    }
    /// ensures: ret.len() == self.len
    pub fn as_slice(&self) -> &[T] {
        unsafe { std::slice::from_raw_parts(self.xs.as_ptr() as *const T, self.len) }
    }
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        unsafe { std::slice::from_raw_parts_mut(self.xs.as_mut_ptr() as *mut T, self.len) }
    }
    pub fn get(&self, i: usize) -> Option<&T> { self.as_slice().get(i) }
    pub fn swap_remove(&mut self, i: usize) -> Option<T> {
        if i >= self.len { return None; }
        self.len -= 1;
        let n = self.len;
        self.xs.swap(i, n);
        Some(unsafe { self.xs[n].assume_init_read() })
    }
    pub fn push_cannot_prove_this(&mut self, x: T) -> Result<(), T> {
        if self.len == CAP { return Err(x); }
        self.len += 1;
        Ok(())
    }
    pub fn pop_cannot_prove_this(&mut self) -> Option<T> {
        if self.len == CAP { return None; }
        Some(unsafe { self.xs[self.len].assume_init_read() })
    }
    pub fn grow_cannot_prove_this(&mut self, n: usize) { if n <= CAP { self.len = n; } }
}
impl<const CAP: usize> ArrayVec<u32, CAP> {
    /// ensures: old(self.len) == CAP || self.as_slice()[old(self.len)] == x
    pub fn push_one(&mut self, x: u32) { let _ = self.push(x); }
    /// ensures: old(self.len) == CAP || self.as_slice()[old(self.len)] == 7
    pub fn push_one_cannot_prove_this(&mut self, x: u32) { let _ = self.push(x); }
    /// requires: self.len > 0
    /// ensures: ret == self.as_slice()[self.len - 1]
    pub fn last(&self) -> u32 { self.as_slice()[self.len - 1] }
    pub fn sum(&self) -> u32 {
        let mut s = 0u32;
        for x in self.as_slice() { s = s.wrapping_add(*x); }
        s
    }
    /// ensures: self.len == CAP
    pub fn fill(&mut self, x: u32) { while self.push(x).is_ok() {} }
    pub fn from(xs: &[u32]) -> Self {
        let mut a = Self::new();
        for x in xs { if a.push(*x).is_err() { break; } }
        a
    }
}
"#,
    );
}

/// The same without an invariant, where each function asks for it.
#[test]
fn a_function_can_ask_for_what_was_written() {
    told_apart(
        r#"
use std::mem::MaybeUninit;
/// requires: n <= xs.len() && written(xs[..n]) && n > 0
pub fn the_first(xs: &[MaybeUninit<u32>], n: usize) -> u32 { unsafe { xs[0].assume_init() } }
/// requires: n <= xs.len() && written(xs[..n])
pub fn all(xs: &[MaybeUninit<u32>], n: usize) -> u32 {
    let mut s = 0u32;
    for x in &xs[..n] { s = s.wrapping_add(unsafe { x.assume_init() }); }
    s
}
/// ensures: written(xs)
pub fn clear(xs: &mut [MaybeUninit<u32>]) { for x in xs { x.write(0); } }
/// ensures: true
pub fn both() -> u32 {
    let mut a = [MaybeUninit::uninit(); 20];
    clear(&mut a);
    the_first(&a, 20)
}
/// requires: n < xs.len() && written(xs[..n])
pub fn one_too_far_cannot_prove_this(xs: &[MaybeUninit<u32>], n: usize) -> u32 {
    unsafe { xs[n].assume_init() }
}
/// ensures: written(xs)
pub fn but_the_first_cannot_prove_this(xs: &mut [MaybeUninit<u32>]) {
    if !xs.is_empty() { xs[0] = MaybeUninit::uninit(); }
}
/// ensures: true
pub fn not_asked_cannot_prove_this() -> u32 {
    let a = [MaybeUninit::uninit(); 20];
    the_first(&a, 20)
}
"#,
    );
}

/// What a closure does that is undefined is said to be that, and no panic.
#[test]
fn undefined_behaviour_in_a_closure_is_no_panic() {
    if rustc().is_none() {
        return;
    }
    let source = r#"
use std::mem::MaybeUninit;
spec! { ensures: true }
pub fn any(xs: &[MaybeUninit<u32>]) -> bool { xs.iter().any(|x| unsafe { x.assume_init() } == 3) }
"#;
    let outcomes = verify_all_src(&format!("{SPEC}{source}")).expect("there is a compiler");
    let any = pick(&outcomes, "any").to_string();
    assert!(any.starts_with("FAILED: undefined behaviour: a value is read"), "{any}");
}
