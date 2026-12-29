//! What `unsafe` code does with raw pointers, and what it must not do.
//!
//! Each function that keeps to what the documentation calls safety is proved, and beside it is
//! one that does nearly the same and does not.

use crate::support::*;
use verif::mir::verify::FnOutcome;

const USES: &str =
    "use std::mem::{self, ManuallyDrop, MaybeUninit};\nuse std::ptr::{self, NonNull};\n";

#[test]
fn a_raw_pointer_walks_over_a_slice() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { requires: xs.len() <= 3, ensures: ret <= 765 }
pub fn few(xs: &[u8]) -> u32 {
    let mut p = xs.as_ptr();
    let end = unsafe { p.add(xs.len()) };
    let mut s = 0;
    while p != end { unsafe { s += *p as u32; p = p.add(1); } }
    s
}
spec! { requires: xs.len() <= 3, ensures: ret <= 764 }
pub fn few_cannot_prove_this(xs: &[u8]) -> u32 {
    let mut p = xs.as_ptr();
    let end = unsafe { p.add(xs.len()) };
    let mut s = 0;
    while p != end { unsafe { s += *p as u32; p = p.add(1); } }
    s
}
spec! { requires: xs.len() < 1000, ensures: ret == xs.iter().map(|x| *x as u32).sum::<u32>() }
pub fn any(xs: &[u8]) -> u32 {
    let mut p = xs.as_ptr();
    let end = unsafe { p.add(xs.len()) };
    let mut s = 0u32;
    /// invariant: p <= end && end.offset_from(p) as usize <= xs.len()
    /// invariant: s == xs[..p.offset_from(xs.as_ptr()) as usize].iter().map(|x| *x as u32).sum::<u32>()
    /// variant: end.offset_from(p)
    while p != end { unsafe { s += *p as u32; p = p.add(1); } }
    s
}
spec! { requires: xs.len() < 1000, ensures: ret == xs.iter().map(|x| *x as u32).sum::<u32>() }
pub fn any_cannot_prove_this(xs: &[u8]) -> u32 {
    let mut p = xs.as_ptr();
    let end = unsafe { p.add(xs.len()) };
    let mut s = 0u32;
    /// invariant: p <= end && end.offset_from(p) as usize <= xs.len()
    /// invariant: s == xs[..p.offset_from(xs.as_ptr()) as usize].iter().map(|x| *x as u32).sum::<u32>()
    /// variant: end.offset_from(p)
    while p <= end { unsafe { s += *p as u32; p = p.add(1); } }
    s
}
spec! { ensures: xs.iter().all(|x| *x == 0) }
pub fn cleared(xs: &mut [u32]) {
    let (n, p) = (xs.len(), xs.as_mut_ptr());
    let mut i = 0;
    /// invariant: i <= n && n == xs.len() && xs[..i].iter().all(|x| *x == 0)
    while i < n { unsafe { *p.add(i) = 0 } i += 1; }
}
spec! { ensures: xs.iter().all(|x| *x == 0) }
pub fn cleared_cannot_prove_this(xs: &mut [u32]) {
    let (n, p) = (xs.len(), xs.as_mut_ptr());
    let mut i = 0;
    /// invariant: i <= n && n == xs.len() && xs[..i].iter().all(|x| *x == 0)
    while i < n { unsafe { *p.add(i) = 1 } i += 1; }
}
spec! { ensures: ret == 0 }
pub fn overwritten_cannot_prove_this(n: usize) -> u8 {
    let mut a = [0u8; 4];
    let p = a.as_mut_ptr();
    let mut i = 0;
    spec! { invariant: i <= n }
    while i < n { unsafe { *p.add(i % 4) = 1 } i += 1; }
    a[0]
}
"#
    ));
}

#[test]
fn what_is_behind_a_raw_pointer_is_read_and_written() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { ensures: if i < xs.len() { xs[i] == v } else { true } }
pub fn put(xs: &mut [u16], i: usize, v: u16) {
    if i < xs.len() { unsafe { *xs.as_mut_ptr().add(i) = v } }
}
spec! { ensures: if i < xs.len() { xs[i] == v } else { true } }
pub fn put_cannot_prove_this(xs: &mut [u16], i: usize, v: u16) {
    if i <= xs.len() { unsafe { *xs.as_mut_ptr().add(i) = v } }
}
spec! { requires: xs.len() > 0, ensures: ret == xs[0] }
pub fn first(xs: &[u8]) -> u8 { unsafe { *xs.get_unchecked(0) } }
spec! { ensures: true }
pub fn first_cannot_prove_this(xs: &[u8]) -> u8 { unsafe { *xs.get_unchecked(0) } }
spec! {
    requires: xs.len() >= 4,
    ensures: ret == (xs[0] as u32) | (xs[1] as u32) << 8 | (xs[2] as u32) << 16 | (xs[3] as u32) << 24,
}
pub fn number(xs: &[u8]) -> u32 { unsafe { xs.as_ptr().cast::<u32>().read_unaligned() } }
spec! { requires: xs.len() >= 4, ensures: true }
pub fn number_cannot_prove_this(xs: &[u8]) -> u32 { unsafe { xs.as_ptr().cast::<u32>().read() } }
spec! { requires: xs.len() >= 4, ensures: ret[2] == xs[2] }
pub fn array(xs: &[u8]) -> [u8; 4] { unsafe { *(xs.as_ptr() as *const [u8; 4]) } }
spec! { requires: xs.len() >= 3, ensures: ret[2] == xs[2] }
pub fn array_cannot_prove_this(xs: &[u8]) -> [u8; 4] { unsafe { *(xs.as_ptr() as *const [u8; 4]) } }
spec! { ensures: ret == xs[3] }
pub fn part(xs: &[u8; 8]) -> u8 { let p = xs as *const [u8; 8] as *const u8; unsafe { *p.offset(3) } }
spec! { ensures: true }
pub fn part_cannot_prove_this(xs: &[u8; 8]) -> u8 {
    let p = xs as *const [u8; 8] as *const u8;
    unsafe { *p.offset(8) }
}
spec! { ensures: ret.0 == 9 && ret.1 == 2 }
pub fn field(mut t: (u8, u16)) -> (u8, u16) {
    t.1 = 2;
    let p = &raw mut t.0;
    unsafe { *p = 9 }
    t
}
spec! { ensures: ret.1 == 9 }
pub fn field_cannot_prove_this(mut t: (u8, u16)) -> (u8, u16) {
    t.1 = 2;
    let p = &raw mut t.0;
    unsafe { *p = 9 }
    t
}
"#
    ));
}

#[test]
fn slices_are_made_of_raw_parts() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { requires: n <= xs.len(), ensures: ret.len() == xs.len() - n && (ret.len() == 0 || ret[0] == xs[n]) }
pub fn rest(xs: &[u8], n: usize) -> &[u8] {
    unsafe { std::slice::from_raw_parts(xs.as_ptr().add(n), xs.len() - n) }
}
spec! { requires: n <= xs.len(), ensures: true }
pub fn rest_cannot_prove_this(xs: &[u8], n: usize) -> &[u8] {
    unsafe { std::slice::from_raw_parts(xs.as_ptr().add(n), xs.len()) }
}
spec! {
    requires: m <= xs.len(),
    ensures: ret.0.len() == m && ret.1.len() == xs.len() - m && ret.1.iter().all(|x| xs.contains(x)),
}
pub fn split(xs: &mut [u8], m: usize) -> (&mut [u8], &mut [u8]) {
    let (n, p) = (xs.len(), xs.as_mut_ptr());
    unsafe {
        (std::slice::from_raw_parts_mut(p, m), std::slice::from_raw_parts_mut(p.add(m), n - m))
    }
}
spec! { ensures: true }
pub fn split_cannot_prove_this(xs: &mut [u8], m: usize) -> (&mut [u8], &mut [u8]) {
    let (n, p) = (xs.len(), xs.as_mut_ptr());
    unsafe {
        (std::slice::from_raw_parts_mut(p, m), std::slice::from_raw_parts_mut(p.add(m), n - m))
    }
}
spec! { ensures: ret as usize == xs.len() }
pub fn far(xs: &[u8]) -> isize { let r = xs.as_ptr_range(); unsafe { r.end.offset_from(r.start) } }
spec! { ensures: if ret { true } else { xs.len() == 0 } }
pub fn some(xs: &[u8]) -> bool { let r = xs.as_ptr_range(); r.start != r.end }
spec! { ensures: ret }
pub fn some_cannot_prove_this(xs: &[u8]) -> bool { let r = xs.as_ptr_range(); r.start != r.end }
"#
    ));
}

#[test]
fn values_are_copied_behind_raw_pointers() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { ensures: *a == old(*b) && *b == old(*a) }
pub fn swapped(a: &mut u8, b: &mut u8) {
    unsafe { let t = ptr::read(a); ptr::copy_nonoverlapping(b, a, 1); ptr::write(b, t); }
}
spec! { ensures: *a == old(*b) && *b == old(*a) }
pub fn swapped_cannot_prove_this(a: &mut u8, b: &mut u8) {
    unsafe { ptr::copy_nonoverlapping(b, a, 1); let t = ptr::read(a); ptr::write(b, t); }
}
spec! { ensures: if xs.len() > 1 && ys.len() > 1 { ys[1] == xs[1] } else { true } }
pub fn copied(xs: &[u8], ys: &mut [u8]) {
    let n = xs.len().min(ys.len());
    unsafe { ptr::copy_nonoverlapping(xs.as_ptr(), ys.as_mut_ptr(), n) }
}
spec! { ensures: true }
pub fn copied_cannot_prove_this(xs: &[u8], ys: &mut [u8]) {
    unsafe { ptr::copy_nonoverlapping(xs.as_ptr(), ys.as_mut_ptr(), ys.len()) }
}
spec! { ensures: if xs.len() > 2 { xs[1] == old(xs[2]) } else { true } }
pub fn shifted(xs: &mut [u8]) {
    let n = xs.len();
    if n > 1 { unsafe { ptr::copy(xs.as_ptr().add(1), xs.as_mut_ptr(), n - 1) } }
}
spec! { ensures: true }
pub fn shifted_cannot_prove_this(xs: &mut [u8]) {
    let n = xs.len();
    if n > 1 { unsafe { ptr::copy_nonoverlapping(xs.as_ptr().add(1), xs.as_mut_ptr(), n - 1) } }
}
spec! { ensures: ret == xs.len() }
pub fn of_any_type<T>(xs: &mut [T]) -> usize {
    let p = xs.as_mut_ptr();
    if xs.len() > 1 { unsafe { ptr::swap(p, p.add(1)) } }
    xs.len()
}
"#
    ));
}

#[test]
fn a_vec_is_filled_through_a_raw_pointer() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { ensures: ret.len() == 2 && ret[0] == a && ret[1] == b }
pub fn two(a: u8, b: u8) -> Vec<u8> {
    let mut v = Vec::with_capacity(2);
    unsafe { let p: *mut u8 = v.as_mut_ptr(); p.write(a); p.add(1).write(b); v.set_len(2); }
    v
}
spec! { ensures: ret.len() == xs.len() && ret[..] == xs[..] }
pub fn copied(xs: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(xs.len());
    unsafe { ptr::copy_nonoverlapping(xs.as_ptr(), v.as_mut_ptr(), xs.len()); v.set_len(xs.len()); }
    v
}
spec! { ensures: ret.len() == old(v.len()) + 1 && ret[old(v.len())] == x }
pub fn pushed(mut v: Vec<u8>, x: u8) -> Vec<u8> {
    v.reserve(1);
    let n = v.len();
    unsafe { v.as_mut_ptr().add(n).write(x); v.set_len(n + 1); }
    v
}
spec! { ensures: true }
pub fn pushed_cannot_prove_this(mut v: Vec<u8>, x: u8) -> Vec<u8> {
    let n = v.len();
    unsafe { v.as_mut_ptr().add(n).write(x); v.set_len(n + 1); }
    v
}
spec! {
    requires: v.len() < v.capacity(),
    ensures: ret.len() == v.len() + 1 && ret[v.len()] == x && ret.capacity() == v.capacity(),
}
pub fn within(mut v: Vec<u8>, x: u8) -> Vec<u8> {
    let n = v.len();
    unsafe { v.as_mut_ptr().add(n).write(x); v.set_len(n + 1); }
    v
}
spec! { ensures: ret == 1 }
pub fn stays() -> u8 {
    let mut v = Vec::with_capacity(4);
    v.push(1u8);
    let p = v.as_ptr();
    v.push(3);
    unsafe { *p }
}
spec! { ensures: true }
pub fn stays_cannot_prove_this() -> u8 {
    let mut v = vec![1u8, 2];
    let p = v.as_ptr();
    v.push(3);
    unsafe { *p }
}
spec! { requires: n <= v.len(), ensures: ret.len() == n }
pub fn cut(mut v: Vec<u8>, n: usize) -> Vec<u8> { unsafe { v.set_len(n) } v }
"#
    ));
}

#[test]
fn what_is_not_written_is_not_read() {
    told_apart(&format!(
        "{USES}{}",
        r#"
pub struct Two { a: u32, b: u32 }
spec! { ensures: ret == 4 }
pub fn fields() -> u32 {
    let mut m = MaybeUninit::<Two>::uninit();
    let p = m.as_mut_ptr();
    unsafe { (&raw mut (*p).a).write(1); (&raw mut (*p).b).write(3); let v = m.assume_init(); v.a + v.b }
}
spec! { ensures: ret == 5 }
pub fn number() -> u32 {
    let mut a = MaybeUninit::<u32>::uninit();
    unsafe { a.as_mut_ptr().write(5); a.assume_init() }
}
spec! { ensures: ret[0] == 0 && ret[1] == 1 && ret[2] == 2 }
pub fn array() -> [u8; 3] {
    let mut a = [MaybeUninit::<u8>::uninit(); 3];
    for i in 0..3 { a[i].write(i as u8); }
    unsafe { [a[0].assume_init(), a[1].assume_init(), a[2].assume_init()] }
}
"#
    ));
}

/// Two that own the same, of which each is dropped, are found however they were made.
#[test]
fn nothing_is_freed_twice() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { ensures: ret == 1 }
pub fn one_of_two() -> u32 {
    let b = Box::new(1);
    let c = unsafe { ptr::read(&b) };
    mem::forget(b);
    *c
}
spec! { ensures: true }
pub fn one_of_two_cannot_prove_this() {
    let b = Box::new(1);
    let c = unsafe { ptr::read(&b) };
    drop(b);
    drop(c);
}
spec! { ensures: true }
pub fn buffer_cannot_prove_this() {
    let b = vec![1u8];
    let c = unsafe { ptr::read(&b) };
    drop(b);
    drop(c);
}
spec! { ensures: ret <= 10 }
pub fn text(s: String) -> usize {
    let s = ManuallyDrop::new(s);
    let t = unsafe { ptr::read(&*s) };
    let n = t.len();
    drop(t);
    n.min(10)
}
spec! { ensures: true }
pub fn text_cannot_prove_this(s: String) { let t = unsafe { ptr::read(&s) }; drop(t); }
spec! { ensures: ret == 1 }
pub fn taken() -> u32 {
    let mut b = ManuallyDrop::new(Box::new(1));
    let c = unsafe { ManuallyDrop::take(&mut b) };
    *c
}
spec! { ensures: true }
pub fn taken_cannot_prove_this() {
    let mut b = ManuallyDrop::new(Box::new(1));
    unsafe { drop(ManuallyDrop::take(&mut b)); drop(ManuallyDrop::take(&mut b)) }
}
spec! { ensures: true }
pub fn dropped_cannot_prove_this() {
    let mut b = ManuallyDrop::new(Box::new(1));
    unsafe { ManuallyDrop::drop(&mut b); ManuallyDrop::drop(&mut b) }
}
spec! { ensures: ret == 1 }
pub fn after_it_cannot_prove_this() -> u32 {
    let mut b = ManuallyDrop::new(Box::new(1));
    unsafe { ManuallyDrop::drop(&mut b); }
    **b
}
spec! { ensures: ret == 8 }
pub fn there_and_back() -> u32 {
    let p = Box::into_raw(Box::new(7));
    unsafe { *p += 1; let b = Box::from_raw(p); *b }
}
spec! { ensures: true }
pub fn there_and_back_cannot_prove_this() {
    let p = Box::into_raw(Box::new(7));
    unsafe { drop(Box::from_raw(p)); drop(Box::from_raw(p)); }
}
spec! { ensures: ret == 2 }
pub fn parts() -> usize {
    let mut v = ManuallyDrop::new(vec![1u8, 2]);
    let (p, len, cap) = (v.as_mut_ptr(), v.len(), v.capacity());
    let w = unsafe { Vec::from_raw_parts(p, len, cap) };
    w.len()
}
spec! { ensures: true }
pub fn parts_cannot_prove_this() {
    let mut b = vec![1u8];
    let x = unsafe { Vec::from_raw_parts(b.as_mut_ptr(), 1, b.capacity()) };
    drop(x);
}
spec! { ensures: true }
pub fn variable_cannot_prove_this() { let mut x = 3; unsafe { drop(Box::from_raw(&raw mut x)) } }
"#
    ));
}

/// The elements of a `Vec` are looked at as well, however long it is: which ones it has still, and
/// which were cut off, written over or moved to another place.
#[test]
fn an_element_is_not_freed_twice() {
    sorted(
        r#"
use core::mem::ManuallyDrop;
use core::{mem, ptr};
use std::cell::RefCell;
unsafe fn dup(b: &Box<u32>) -> Box<u32> {
    unsafe { ptr::read(b) }
}
pub fn over(mut v: Vec<Box<u32>>, b: Box<u32>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        mem::forget(mem::replace(&mut v[1], b));
        drop(x);
    }
}
pub fn over_cannot_prove_this(mut v: Vec<Box<u32>>, b: Box<u32>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        mem::forget(mem::replace(&mut v[2], b));
        drop(x);
    }
}
pub fn over_at(mut v: Vec<Box<u32>>, b: Box<u32>, i: usize) {
    if i < v.len() {
        let x = unsafe { dup(&v[i]) };
        mem::forget(mem::replace(&mut v[i], b));
        drop(x);
    }
}
pub fn over_other_cannot_prove_this(mut v: Vec<Box<u32>>, b: Box<u32>, i: usize, j: usize) {
    if i < v.len() && j < v.len() {
        let x = unsafe { dup(&v[i]) };
        mem::forget(mem::replace(&mut v[j], b));
        drop(x);
    }
}
pub fn cut(mut v: Vec<Box<u32>>) {
    let n = v.len();
    if n > 0 {
        let x = unsafe { dup(&v[n - 1]) };
        unsafe { v.set_len(n - 1) }
        drop(x);
    }
}
pub fn cut_cannot_prove_this(mut v: Vec<Box<u32>>) {
    let n = v.len();
    if n > 1 {
        let x = unsafe { dup(&v[n - 2]) };
        unsafe { v.set_len(n - 1) }
        drop(x);
    }
}
pub fn inserted_cannot_prove_this(mut v: Vec<Box<u32>>, b: Box<u32>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        v.insert(0, b);
        drop(x);
    }
}
pub fn inserted_then_cut(mut v: Vec<Box<u32>>, b: Box<u32>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        v.insert(0, b);
        mem::forget(v.remove(2));
        drop(x);
    }
}
pub fn inserted_then_cut_cannot_prove_this(mut v: Vec<Box<u32>>, b: Box<u32>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        v.insert(0, b);
        mem::forget(v.remove(1));
        drop(x);
    }
}
pub fn removed(mut v: Vec<Box<u32>>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        mem::forget(v.remove(1));
        drop(x);
    }
}
pub fn removed_cannot_prove_this(mut v: Vec<Box<u32>>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        mem::forget(v.remove(0));
        drop(x);
    }
}
pub fn turned(mut v: Vec<Box<u32>>) {
    let n = v.len();
    if n > 0 {
        let x = unsafe { dup(&v[0]) };
        v.reverse();
        unsafe { v.set_len(n - 1) }
        drop(x);
    }
}
pub fn turned_cannot_prove_this(mut v: Vec<Box<u32>>) {
    let n = v.len();
    if n > 1 {
        let x = unsafe { dup(&v[n - 1]) };
        v.reverse();
        unsafe { v.set_len(n - 1) }
        drop(x);
    }
}
pub fn swapped(mut v: Vec<Box<u32>>, i: usize) {
    let n = v.len();
    if i < n {
        let x = unsafe { dup(&v[i]) };
        v.swap(i, n - 1);
        unsafe { v.set_len(n - 1) }
        drop(x);
    }
}
pub fn swapped_cannot_prove_this(mut v: Vec<Box<u32>>, i: usize) {
    let n = v.len();
    if i < n {
        let x = unsafe { dup(&v[i]) };
        v.swap(0, n - 1);
        unsafe { v.set_len(n - 1) }
        drop(x);
    }
}
pub fn chosen(mut v: Vec<Box<u32>>, c: bool, b: Box<u32>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        if c {
            mem::forget(mem::replace(&mut v[1], b));
        }
        if c {
            drop(x)
        } else {
            mem::forget(x)
        }
    }
}
pub fn chosen_cannot_prove_this(mut v: Vec<Box<u32>>, c: bool, b: Box<u32>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        if c {
            mem::forget(mem::replace(&mut v[1], b));
        }
        drop(x)
    }
}
pub fn returned_cannot_prove_this(v: Vec<Box<u32>>) -> Vec<Box<u32>> {
    if v.len() > 2 {
        drop(unsafe { dup(&v[1]) });
    }
    v
}
pub fn left_behind_cannot_prove_this(v: &mut Vec<Box<u32>>) {
    if v.len() > 2 {
        drop(unsafe { dup(&v[1]) });
    }
}
pub fn appended_to_is_not_known(mut v: Vec<Box<u32>>, mut w: Vec<Box<u32>>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        w.append(&mut v);
        drop(x);
    }
}
pub fn appended_and_kept_is_not_known(mut v: Vec<Box<u32>>, mut w: Vec<Box<u32>>) {
    if v.len() > 2 {
        let x = unsafe { dup(&v[1]) };
        w.append(&mut v);
        drop(v);
        mem::forget(w);
        drop(x);
    }
}
pub fn first_cannot_prove_this(v: Vec<Box<u32>>) {
    if v.len() > 1 {
        let x = unsafe { ptr::read(&v[0]) };
        drop(x);
    }
    drop(v);
}
pub fn only_one_cannot_prove_this(a: Box<u32>) {
    let v = vec![a];
    let x = unsafe { ptr::read(&v[0]) };
    drop(x);
    drop(v);
}
pub fn last_of_two_cannot_prove_this(a: Box<u32>, b: Box<u32>) {
    let v = vec![a, b];
    let x = unsafe { ptr::read(&v[1]) };
    drop(x);
}
pub fn pushed_cannot_prove_this(a: Box<u32>, n: usize) {
    let mut v = Vec::new();
    v.push(a);
    let p = v.as_ptr();
    if n == 7 {
        let x = unsafe { ptr::read(p) };
        drop(x);
    }
}
pub fn only_one_is_cut(a: Box<u32>) {
    let mut v = vec![a];
    let x = unsafe { ptr::read(&v[0]) };
    drop(x);
    unsafe { v.set_len(0) }
}
pub fn only_one_is_kept(a: Box<u32>) {
    let v = ManuallyDrop::new(vec![a]);
    let x = unsafe { ptr::read(&v[0]) };
    drop(x);
}
pub fn in_an_array_cannot_prove_this(a: Box<u32>) {
    let v = [a];
    let x = unsafe { ptr::read(&v[0]) };
    drop(x);
}
pub fn in_a_cell_is_not_known(a: Box<u32>) {
    let v = RefCell::new(a);
    let x = unsafe { ptr::read(&*v.borrow()) };
    drop(x);
}
pub fn iterated_is_not_known(a: Box<u32>) {
    let v = vec![a];
    let p = &raw const v[0];
    let mut it = v.into_iter();
    let x = unsafe { ptr::read(p) };
    drop(x);
    drop(it);
}
pub fn any_one_cannot_prove_this(a: Vec<Box<u32>>, i: usize) {
    if i < a.len() {
        let x = unsafe { ptr::read(&a[i]) };
        drop(x);
    }
}
pub fn one_in_one_cannot_prove_this(a: Vec<Vec<Box<u32>>>) {
    if a.len() > 1 && a[1].len() > 1 {
        let x = unsafe { ptr::read(&a[1][1]) };
        drop(x);
    }
}
"#,
    );
}

/// What a closure frees that the library calls is freed, where it is called at all.
#[test]
fn what_a_closure_frees_is_gone() {
    let of = |name: &str, args: &str, body: &str| {
        format!(
            "/// ensures: true\npub fn {name}_cannot_prove_this(b: Box<u8>, {args}) -> u8 {{\n    \
             let p: *const u8 = &*b;\n    {body}\n    unsafe {{ *p }}\n}}\n"
        )
    };
    let gone = [
        ("moved_in", "x: Option<u8>", "let _ = x.map(move |v| { drop(b); v });"),
        ("set", "x: Option<u8>", "let mut o = Some(b); let _ = x.map(|v| { o = None; v });"),
        ("then", "x: bool", "let mut o = Some(b); x.then(|| o = None);"),
    ];
    none_is_proved(&gone.map(|(name, args, body)| of(name, args, body)).concat());
    told_apart(
        "/// requires: x.is_none()\n/// ensures: ret == old(*b)\n\
         pub fn kept(b: Box<u8>, x: Option<u8>) -> u8 {\n    \
             let p: *const u8 = &*b;\n    let mut o = Some(b);\n    \
             let _ = x.map(|v| { o = None; v });\n    unsafe { *p }\n}\n\
         /// requires: x.is_some()\n/// ensures: ret == old(*b)\n\
         pub fn kept_cannot_prove_this(b: Box<u8>, x: Option<u8>) -> u8 {\n    \
             let p: *const u8 = &*b;\n    let mut o = Some(b);\n    \
             let _ = x.map(|v| { o = None; v });\n    unsafe { *p }\n}\n",
    );
}

/// A function of the library frees what it throws away, and what is in the closures and the
/// iterators that it is given.
#[test]
fn what_the_library_frees_is_gone() {
    let of = |name: &str, args: &str, body: &str| {
        format!(
            "/// ensures: true\npub fn {name}_cannot_prove_this(b: Box<u8>, {args}) -> u8 {{\n    \
             let p: *const u8 = &*b;\n    {body}\n    unsafe {{ *p }}\n}}\n"
        )
    };
    let gone = [
        ("other", "", "let _ = Some(1).ok_or(b);"),
        ("and", "", "let _ = Some(b).and(None::<u8>);"),
        ("filtered", "", "let _x = Some(b).filter(|x| **x > 3);"),
        ("inserted", "c: Box<u8>", "let mut o = Some(b); o.insert(c);"),
        ("taken", "", "let mut o = Some(b); o.take_if(|x| **x > 3);"),
        ("larger", "c: Box<u8>", "let _m = b.max(c);"),
        ("counted", "", "let _ = vec![b].into_iter().count();"),
        ("drained", "", "let mut v = vec![b]; v.drain(..);"),
        ("sifted", "", "let _ = [b].into_iter().filter(|_| false).count();"),
        ("cleared", "", "let mut v = vec![b]; v.clear();"),
        ("cut", "", "let mut v = vec![b]; v.truncate(0);"),
        ("retained", "", "let mut v = vec![b]; v.retain(|_| false);"),
        // What a closure holds, called or not.
        ("mapped", "x: Option<u8>", "let _ = x.map(move |v| v ^ *b);"),
        ("given", "x: Option<u8>", "let _ = x.and_then(|_| Some(b));"),
        ("found", "x: &[u8]", "let _ = x.iter().any(move |v| *v == *b);"),
        ("summed", "x: &[u8]", "let _ = x.iter().map(move |v| *v ^ *b).max();"),
        ("walked", "x: &[u8]", "for _ in x.iter().map(move |v| *v ^ *b) {}"),
        ("kept_some", "x: &mut Vec<u8>", "x.retain(move |v| *v == *b);"),
        ("halved", "x: &[u8]", "let _ = x.partition_point(move |v| *v < *b);"),
        ("looked_for", "x: &str", "let _ = x.find(move |c: char| c as u32 == *b as u32);"),
        ("each", "x: [u8; 3]", "let _ = x.map(move |v| v == *b);"),
        ("wrapped", "", "let o = Some(move || *b); let _ = o.map(|f| f());"),
        ("in_some", "", "let _ = Some(move || *b).and(Some(1));"),
        // An iterator that nobody asks.
        ("unasked", "", "{ let _i = [b].into_iter(); }"),
        ("unasked_map", "x: &[u8]", "{ let _i = x.iter().map(move |v| *v ^ *b); }"),
        // One of two boxes, of which the other is in no place yet.
        ("either", "x: Option<u8>", "let r = x.map(|_| b).unwrap_or(Box::new(1)); drop(r);"),
        (
            "inner",
            "x: Option<u8>",
            "let r = x.map(|_| b); let _ = r.or_else(|| Some(Box::new(1)));",
        ),
    ];
    none_is_proved(&gone.map(|(name, args, body)| of(name, args, body)).concat());
    told_apart(
        "/// ensures: ret == old(*b)\n\
         pub fn kept(b: Box<u8>, x: Option<u8>, s: &[u8]) -> u8 {\n    \
             let p: *const u8 = &*b;\n    let _ = x.map(|v| v ^ *b);\n    \
             let i = s.iter().map(move |v| *v ^ *b);\n    let r = unsafe { *p };\n    \
             let _ = i.count();\n    r\n}\n\
         /// ensures: ret == old(*b)\n\
         pub fn kept_cannot_prove_this(b: Box<u8>, x: Option<u8>) -> u8 {\n    \
             let p: *const u8 = &*b;\n    let _ = x.map(move |v| v ^ *b);\n    \
             unsafe { *p }\n}\n\
         /// requires: *b > 3\n/// ensures: ret == old(*b)\n\
         pub fn still_there(b: Box<u8>) -> u8 {\n    \
             let p: *const u8 = &*b;\n    let _o = Some(b).filter(|x| **x > 3);\n    \
             unsafe { *p }\n}\n\
         /// requires: *b > 3\n/// ensures: ret > 4\n\
         pub fn still_there_cannot_prove_this(b: Box<u8>) -> u8 {\n    \
             let p: *const u8 = &*b;\n    let _o = Some(b).filter(|x| **x > 3);\n    \
             unsafe { *p }\n}\n\
         /// requires: x.is_some()\n/// ensures: ret == old(*c)\n\
         pub fn other(b: Box<u8>, c: Box<u8>, x: Option<Box<u8>>) -> u8 {\n    \
             let p: *const u8 = &*c;\n    let q: *const u8 = &*b;\n    \
             let _z = unsafe { *q };\n    let _r = x.unwrap_or_else(move || b);\n    \
             unsafe { *p }\n}\n\
         /// requires: x.is_some()\n/// ensures: ret == old(*c)\n\
         pub fn other_cannot_prove_this(b: Box<u8>, c: Box<u8>, x: Option<Box<u8>>) -> u8 {\n    \
             let p: *const u8 = &*c;\n    let _r = x.unwrap_or_else(move || c);\n    \
             unsafe { *p }\n}\n",
    );
}

/// What is left where something was read from is looked at only as far as it is known, and
/// nothing that was freed is given back.
#[test]
fn what_is_handed_over_has_one_owner() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { ensures: ret == 1 }
pub fn longer() -> usize {
    let b = vec![1u8];
    let mut c = unsafe { ptr::read(&b) };
    mem::forget(b);
    c.push(2);
    c.pop();
    c.len()
}
spec! { ensures: ret == 1 }
pub fn moved_cannot_prove_this() -> u32 {
    let b = Box::new(1);
    let p = &raw const b;
    drop(b);
    unsafe { **p }
}
spec! { ensures: ret.0 == 5 && ret.1.len() == 1 }
pub fn both() -> (u32, Vec<u32>) {
    let p = (Box::new(5u32), vec![7u32]);
    let q = unsafe { ptr::read(&p) };
    mem::forget(p);
    (*q.0, q.1)
}
spec! { ensures: true }
pub fn returned_cannot_prove_this() -> Box<u32> {
    let b = Box::new(5);
    let c = unsafe { ptr::read(&b) };
    drop(c);
    b
}
spec! { ensures: true }
pub fn left_cannot_prove_this(x: &mut Box<u32>) { let c = unsafe { ptr::read(x) }; drop(c); }
spec! { ensures: x.len() == old(x.len()) }
pub fn put_back(x: &mut Vec<u32>) {
    let mut c = unsafe { ptr::read(x) };
    if c.len() > 0 { c[0] = 7; }
    unsafe { ptr::write(x, c) }
}
spec! { ensures: x.len() == old(x.len()) }
pub fn put_back_cannot_prove_this(x: &mut Vec<u32>) {
    let mut c = unsafe { ptr::read(x) };
    c.push(1);
    unsafe { ptr::write(x, c) }
}
spec! { ensures: ret == 3 }
pub fn exchanged(a: &mut Box<u32>, b: &mut Box<u32>) -> u32 { **a = 3; unsafe { ptr::swap(a, b) } **b }
spec! { ensures: ret == 3 }
pub fn exchanged_cannot_prove_this(a: &mut Box<u32>, b: &mut Box<u32>) -> u32 {
    **a = 3;
    unsafe { ptr::swap(a, b) }
    **a
}
"#
    ));
}

/// Two values have two addresses while both are there. Where the one ends the other can begin.
#[test]
fn addresses_differ_as_far_as_rust_promises() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { ensures: ret }
pub fn one_can_be_written(x: &u32, y: &mut u32) -> bool { x as *const u32 != y as *const u32 }
spec! { ensures: ret }
pub fn none_can_cannot_prove_this(x: &u32, y: &u32) -> bool { x as *const u32 != y as *const u32 }
spec! { ensures: ret }
pub fn ends_cannot_prove_this() -> bool {
    let (a, b) = ([1u8; 2], [2u8; 2]);
    let p = unsafe { a.as_ptr().add(2) };
    p != b.as_ptr()
}
spec! { ensures: if i > 3 { true } else { ret } }
pub fn inside(x: &mut [u8; 4], y: &[u8; 4], i: usize) -> bool {
    i > 3 || unsafe { x.as_mut_ptr().add(i) as *const u8 != y.as_ptr() }
}
spec! { ensures: ret }
pub fn inside_cannot_prove_this(x: &mut [u8; 4], y: &[u8; 4], i: usize) -> bool {
    i > 4 || unsafe { x.as_mut_ptr().add(i) as *const u8 != y.as_ptr() }
}
spec! { ensures: if x.len() > 0 && y.len() > 0 { ret } else { true } }
pub fn slices(x: &mut [u8], y: &[u8]) -> bool { x.as_mut_ptr() as *const u8 != y.as_ptr() }
spec! { ensures: ret }
pub fn slices_cannot_prove_this(x: &mut [u8], y: &[u8]) -> bool { x.as_mut_ptr() as *const u8 != y.as_ptr() }
spec! { ensures: ret }
pub fn vecs(x: Vec<u8>, y: Vec<u8>) -> bool { x.len() == 0 || y.len() == 0 || x.as_ptr() != y.as_ptr() }
spec! { ensures: ret }
pub fn vecs_cannot_prove_this(x: &Vec<u8>, y: &Vec<u8>) -> bool {
    x.len() == 0 || y.len() == 0 || x.as_ptr() != y.as_ptr()
}
spec! { ensures: ret }
pub fn boxes() -> bool {
    let (x, y) = (Box::into_raw(Box::new(1u32)), Box::into_raw(Box::new(1u32)));
    let r = x != y;
    unsafe { drop(Box::from_raw(y)); drop(Box::from_raw(x)) };
    r
}
spec! { ensures: ret }
pub fn boxes_cannot_prove_this() -> bool {
    let x = Box::into_raw(Box::new(1u32));
    unsafe { drop(Box::from_raw(x)) };
    let y = Box::into_raw(Box::new(1u32));
    let r = x != y;
    unsafe { drop(Box::from_raw(y)) };
    r
}
spec! { ensures: ret }
pub fn variables() -> bool { let (x, y) = (1u8, 1u8); &raw const x != &raw const y }
spec! { ensures: ret }
pub fn variables_cannot_prove_this() -> bool {
    let p = { let x = 1u8; &raw const x };
    let y = 1u8;
    p != &raw const y
}
"#
    ));
}

#[test]
fn null_and_dangling_pointers_are_not_followed() {
    told_apart(&format!(
        "{USES}{}",
        r#"
spec! { ensures: ret }
pub fn null() -> bool { let p: *const u8 = ptr::null(); p.is_null() }
pub struct Node { v: u32, next: *mut Node }
spec! { ensures: ret == 3 }
pub fn list() -> u32 {
    let mut a = Node { v: 1, next: ptr::null_mut() };
    let mut b = Node { v: 2, next: &mut a };
    let mut p: *mut Node = &mut b;
    let mut s = 0;
    while !p.is_null() { unsafe { s += (*p).v; p = (*p).next; } }
    s
}
spec! { ensures: true }
pub fn list_cannot_prove_this() -> u32 {
    let mut a = Node { v: 1, next: ptr::null_mut() };
    let b = Node { v: 2, next: &mut a };
    unsafe { let c = (*b.next).next; (*c).v }
}
spec! { ensures: ret == 3 && *x == 3 }
pub fn non_null(x: &mut u32) -> u32 {
    let p = NonNull::from(&mut *x);
    unsafe { *p.as_ptr() = 3; *p.as_ref() }
}
spec! { ensures: ret == 3 }
pub fn same(x: &mut u32) -> u32 { let p = NonNull::from(&mut *x); let q = p; if p == q { 3 } else { 4 } }
spec! { ensures: true }
pub fn variable_cannot_prove_this() -> i32 { let p = { let x = 5; &raw const x }; unsafe { *p } }
"#
    ));
}

/// A read whose value nothing uses is a read. An optimized function has lost it.
#[test]
fn what_is_read_for_nothing_is_read() {
    told_apart(
        r#"
spec! { ensures: ret == 3 }
pub fn last(a: &[u8; 4]) -> u8 { let p = a.as_ptr(); unsafe { *p.add(3); } 3 }
spec! { ensures: ret == 3 }
pub fn end_cannot_prove_this(a: &[u8; 4]) -> u8 { let p = a.as_ptr(); unsafe { *p.add(4); } 3 }
spec! { ensures: ret == 3 }
pub fn compared_cannot_prove_this(a: &[u8; 4]) -> u8 { let p = a.as_ptr(); unsafe { *p.add(4) == 1; } 3 }
spec! { requires: valid(p, 1), ensures: ret == 3 }
pub fn given(p: *const u8) -> u8 { unsafe { *p; } 3 }
"#,
    );
    none_is_proved(
        r#"
pub struct Two { a: u8 }
spec! { ensures: ret == 3 }
pub fn any_cannot_prove_this(p: *const u8) -> u8 { unsafe { *p; } 3 }
spec! { ensures: ret == 3 }
pub fn cast_cannot_prove_this(p: *const u8) -> u8 { unsafe { *p as u32; } 3 }
spec! { ensures: ret == 3 }
pub fn block_cannot_prove_this(p: *const u8) -> u8 { unsafe { { *p }; } 3 }
spec! { ensures: ret == 3 }
pub fn lent_cannot_prove_this(p: *const u32) -> u8 { unsafe { &*p; } 3 }
spec! { ensures: ret == 3 }
pub fn array_cannot_prove_this(p: *const u8) -> u8 { unsafe { [*p; 3]; } 3 }
spec! { ensures: ret == 3 }
pub fn part_cannot_prove_this(p: *const u8) -> u8 { unsafe { Two { a: *p }; } 3 }
"#,
    );
}

/// Whether these go wrong is not certain, and that is no reason to say that they do not.
#[test]
fn what_may_go_wrong_is_not_proved() {
    none_is_proved(&format!(
        "{USES}{}",
        r#"
pub struct Two { a: u32, b: u32 }
spec! { ensures: ret.len() == 2 }
pub fn two_cannot_prove_this(a: u8) -> Vec<u8> {
    let mut v = Vec::with_capacity(2);
    unsafe { let p: *mut u8 = v.as_mut_ptr(); p.write(a); v.set_len(2); }
    v
}
spec! { ensures: ret == xs.len() }
pub fn of_any_type_cannot_prove_this<T>(xs: &mut [T]) -> usize {
    let p = xs.as_mut_ptr();
    if xs.len() > 0 { unsafe { ptr::swap(p, p.add(1)) } }
    xs.len()
}
spec! { ensures: ret == 2 }
pub fn longer_cannot_prove_this() -> usize {
    let mut b = Vec::with_capacity(4);
    b.push(1u8);
    let mut c = unsafe { ptr::read(&b) };
    c.push(2);
    mem::forget(c);
    b.len()
}
spec! { ensures: true }
pub fn fields_cannot_prove_this() -> u32 {
    let mut m = MaybeUninit::<Two>::uninit();
    let p = m.as_mut_ptr();
    unsafe { (&raw mut (*p).a).write(1); let v = m.assume_init(); v.a ^ v.b }
}
spec! { ensures: true }
pub fn number_cannot_prove_this() -> u32 { let a = MaybeUninit::<u32>::uninit(); unsafe { a.assume_init() } }
spec! { ensures: true }
pub fn dangling_cannot_prove_this() -> u32 { let p = NonNull::<u32>::dangling(); unsafe { *p.as_ptr() } }
spec! { requires: n <= v.capacity(), ensures: ret.len() == n }
pub fn cut_cannot_prove_this(mut v: Vec<u8>, n: usize) -> Vec<u8> { unsafe { v.set_len(n) } v }
spec! { ensures: ret == 1 }
pub fn moved_buffer_cannot_prove_this() -> usize {
    let b = vec![1];
    let p = &raw const b;
    let c = b;
    let n = c.len();
    drop(c);
    unsafe { (*p).len() + n - 1 }
}
"#
    ));
}

#[test]
fn sizes_are_as_known_as_rust_makes_them() {
    told_apart(
        r#"
use std::mem::{MaybeUninit, align_of, size_of};
pub struct S { a: u32, b: *const u8 }
spec! { ensures: ret % 8 == 0 && ret >= 8 }
pub fn of_a_struct() -> usize { size_of::<S>() }
spec! { ensures: ret < 12 }
pub fn of_a_struct_cannot_prove_this() -> usize { size_of::<S>() }
spec! { ensures: ret >= 4 }
pub fn of_an_enum() -> usize { size_of::<Option<u32>>() }
spec! { ensures: ret == 4 }
pub fn of_an_enum_cannot_prove_this() -> usize { size_of::<Option<u32>>() }
spec! { ensures: ret }
pub fn of_a_parameter<T>() -> bool { size_of::<T>() % align_of::<T>() == 0 }
spec! { ensures: ret }
pub fn of_a_parameter_cannot_prove_this<T>() -> bool { size_of::<T>() > 0 }
fn inner<T>() -> usize { size_of::<T>() }
spec! { ensures: ret }
pub fn one_type<T>() -> bool { inner::<T>() == size_of::<T>() }
spec! { ensures: ret }
pub fn one_type_cannot_prove_this<T, U>() -> bool { inner::<U>() == size_of::<T>() }
spec! { ensures: ret }
pub fn of_an_array<T>() -> bool { size_of::<[T; 4]>() == 4 * size_of::<T>() }
pub trait Holds { type Item; }
fn item<A: Holds>() -> usize { size_of::<A::Item>() }
spec! { ensures: ret }
pub fn of_an_item<A: Holds>() -> bool { item::<A>() == size_of::<A::Item>() }
spec! { ensures: ret }
pub fn of_an_item_cannot_prove_this<A: Holds>() -> bool { size_of::<A::Item>() > 0 }
spec! { ensures: ret }
pub fn of_another_item_cannot_prove_this<A: Holds, B: Holds>() -> bool { item::<A>() == item::<B>() }
spec! { ensures: ret }
pub fn of_a_wrapper<T>() -> bool { size_of::<MaybeUninit<T>>() == size_of::<T>() }
spec! { ensures: ret == 8 }
pub fn of_an_option() -> usize { size_of::<Option<&u32>>() }
spec! { ensures: ret == 8 }
pub fn of_an_option_cannot_prove_this() -> usize { size_of::<Option<*const u32>>() }
spec! { ensures: ret == 16 }
pub fn of_a_slice() -> usize { size_of::<Option<&[u32]>>() }
"#,
    );
}

/// `#[repr(…)]` says where the fields are, and Rust says nothing of it without one.
#[test]
fn a_repr_says_where_the_fields_are() {
    told_apart(
        r#"
use std::mem::{align_of, size_of};
#[repr(C)]
pub struct InOrder { a: u8, b: u32, c: u16 }
#[repr(packed)]
pub struct Packed { a: u8, b: u32 }
#[repr(C, packed(2))]
pub struct ByTwo { a: u8, b: u32 }
#[repr(transparent)]
pub struct Same(u32);
#[repr(C, align(16))]
pub struct Wide { a: u8 }
#[repr(u16)]
pub enum Tag { A, B }
#[repr(C)]
pub struct Rgb<T> { r: T, g: T, b: T }
spec! { ensures: ret == 12 }
pub fn in_order() -> usize { size_of::<InOrder>() }
spec! { ensures: ret == 8 }
pub fn in_order_cannot_prove_this() -> usize { size_of::<InOrder>() }
spec! { ensures: ret == 5 }
pub fn packed() -> usize { size_of::<Packed>() }
spec! { ensures: ret == 8 }
pub fn packed_cannot_prove_this() -> usize { size_of::<Packed>() }
spec! { ensures: ret == (6, 2) }
pub fn by_two() -> (usize, usize) { (size_of::<ByTwo>(), align_of::<ByTwo>()) }
spec! { ensures: ret == 4 }
pub fn the_same() -> usize { size_of::<Same>() }
spec! { ensures: ret == (16, 16) }
pub fn wide() -> (usize, usize) { (size_of::<Wide>(), align_of::<Wide>()) }
spec! { ensures: ret == 1 }
pub fn wide_cannot_prove_this() -> usize { size_of::<Wide>() }
spec! { ensures: ret == 2 }
pub fn tag() -> usize { size_of::<Tag>() }
spec! { ensures: ret }
pub fn three<T>() -> bool { size_of::<Rgb<T>>() == size_of::<[T; 3]>() }
spec! { ensures: ret }
pub fn three_cannot_prove_this<T>() -> bool { size_of::<Rgb<T>>() == size_of::<[T; 2]>() }
spec! { ensures: ret == p.b }
pub fn at_any_address(p: &Packed) -> u32 { let q = &raw const p.b; unsafe { q.read_unaligned() } }
spec! { ensures: ret == p.b }
pub fn at_any_address_cannot_prove_this(p: &Packed) -> u32 { let q = &raw const p.b; unsafe { q.read() } }
"#,
    );
    none_is_proved(
        r#"
use std::mem::size_of;
pub struct AnyOrder { a: u8, b: u32, c: u16 }
#[cfg_attr(there, repr(C))]
pub struct Perhaps { a: u8, b: u32, c: u16 }
spec! { ensures: ret == 8 }
pub fn any_order() -> usize { size_of::<AnyOrder>() }
spec! { ensures: ret == 12 }
pub fn perhaps() -> usize { size_of::<Perhaps>() }
"#,
    );
}

/// What the compiler is told to take as true is known after it, and has to be shown before.
#[test]
fn what_the_compiler_is_promised_has_to_hold() {
    told_apart(
        r#"
use std::hint::{assert_unchecked, unreachable_unchecked};
/// requires: n < xs.len()
/// ensures: ret == xs[n]
pub fn index(xs: &[u8], n: usize) -> u8 { unsafe { assert_unchecked(n < xs.len()) }; xs[n] }
/// requires: n <= xs.len()
/// ensures: true
pub fn index_cannot_prove_this(xs: &[u8], n: usize) -> u8 {
    unsafe { assert_unchecked(n < xs.len()) };
    if n < xs.len() { xs[n] } else { 0 }
}
/// ensures: ret == a / 2
pub fn arm(a: u8) -> u8 {
    match a % 2 { 0 => a / 2, 1 => a >> 1, _ => unsafe { unreachable_unchecked() } }
}
/// ensures: true
pub fn arm_cannot_prove_this(a: u8) -> u8 {
    match a % 3 { 0 => a / 2, 1 => a >> 1, _ => unsafe { unreachable_unchecked() } }
}
/// requires: a.is_some() && b.is_ok()
/// ensures: Some(ret.0) == a && Ok(ret.1) == b
pub fn good(a: Option<u8>, b: Result<u8, u16>) -> (u8, u8) {
    unsafe { (a.unwrap_unchecked(), b.unwrap_unchecked()) }
}
/// requires: a.is_some()
/// ensures: true
pub fn good_cannot_prove_this(a: Option<u8>, b: Result<u8, u16>) -> (u8, u8) {
    unsafe { (a.unwrap_unchecked(), b.unwrap_unchecked()) }
}
/// requires: b.is_err()
/// ensures: Err(ret) == b
pub fn bad(b: Result<u8, u16>) -> u16 { unsafe { b.unwrap_err_unchecked() } }
/// ensures: true
pub fn bad_cannot_prove_this(b: Result<u8, u16>) -> u16 { unsafe { b.unwrap_err_unchecked() } }
"#,
    );
    // One of the crate that has the name promises nothing.
    none_is_proved(
        r#"
mod own { pub unsafe fn assert_unchecked(_: bool) {} }
/// ensures: ret < 20
pub fn of_the_crate(a: u8) -> u8 { unsafe { own::assert_unchecked(a < 20) }; a }
"#,
    );
}

/// How rustc lays a type out is up to it, and no input of the function. A size that it can
/// choose is not said to be wrong, nor to be right, and one that it does not choose is wrong.
#[test]
fn a_size_that_rustc_chooses_is_not_an_input() {
    let src = r#"
use std::mem::size_of;
pub struct One(u32);
pub struct Two(u32, u8);
/// ensures: ret == 24
pub fn of_the_library() -> usize { size_of::<Vec<u8>>() }
/// ensures: ret == 1
pub fn of_an_option() -> usize { size_of::<Option<bool>>() }
/// ensures: ret == 0
pub fn one_way_only() -> usize { if size_of::<One>() != 4 { panic!("odd") } 0 }
/// ensures: ret == 0
pub fn an_index(i: usize) -> u8 { if size_of::<One>() != 4 { [0; 4][i] } else { 0 } }
/// requires: a == 4
/// ensures: ret == 0
pub fn needs(a: usize) -> usize { a - 4 }
/// ensures: ret == 0
pub fn a_call() -> usize { needs(size_of::<One>()) }
/// ensures: ret == 8
pub fn wrong_of_a_parameter<T>() -> usize { size_of::<T>() }
/// ensures: ret == 4
pub fn wrong_of_an_option() -> usize { size_of::<Option<bool>>() }
/// ensures: true
pub fn wrong_for_another_input(n: usize) { assert!(n != size_of::<Option<bool>>() || n > 8); }
/// ensures: ret == 0
pub fn wrong_call() -> usize { needs(size_of::<Two>()) }
/// ensures: ret > 0
pub fn wrong_beside_one(i: usize) -> usize { let n = size_of::<Two>(); assert!(i < 3); n }
/// ensures: ret > 0
pub fn wrong_after_a_way(i: usize) -> usize {
    let n = size_of::<Two>();
    if n < 9 { assert!(i < 3); }
    n
}
/// ensures: ret <= x.len() * 8
pub fn wrong_of_a_slice(x: &[Two]) -> usize { x.len() * size_of::<Two>() + 1 }
"#;
    // Which input the last one is wrong for hangs on that too.
    for name in [
        "of_the_library",
        "of_an_option",
        "one_way_only",
        "an_index",
        "a_call",
        "wrong_for_another_input",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        let open = "is laid out is for rustc to choose";
        assert!(matches!(o, FnOutcome::Incomplete { .. }) && o.to_string().contains(open), "{o}");
    }
    for name in [
        "wrong_of_a_parameter",
        "wrong_of_an_option",
        "wrong_call",
        "wrong_beside_one",
        "wrong_after_a_way",
        "wrong_of_a_slice",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(matches!(o, FnOutcome::Failed { .. }), "{name}: {o}");
    }
}

/// What rustc chooses, as it is chosen here, beside what the rustc that builds this test chose.
#[test]
fn the_sizes_of_today_are_those_of_rustc() {
    use std::mem::{align_of, size_of};
    macro_rules! sizes {
        ({ $($item:item)* } $($ty:ty),* $(,)?) => {{
            $(#[allow(dead_code)] $item)*
            let items = concat!($(stringify!($item), "\n"),*);
            (items, vec![$((stringify!($ty), size_of::<$ty>(), align_of::<$ty>())),*])
        }};
    }
    let (items, all) = sizes! {
        {
        struct Mixed(u8, u32, u16, u64, u8);
        struct Nest(Mixed, u8, [u16; 3]);
        struct One(u32);
        enum Kind { A, B, C }
        enum Alone { A }
        enum Below { A = -1, B = 127 }
        #[repr(Rust, packed(2))] struct Packed(u8, u32, u16);
        #[repr(align(64))] struct Far(u8, u32);
        struct Of<T>(T, u8);
        enum Tree { Leaf(u32), Fork(Box<Tree>, Box<Tree>), Not(Box<Tree>) }
        enum Some8 { No, This(u8, u32), That(u16), Both(u8, u16, u8) }
        enum Room { A(u32, u8), B(u64), C([u8; 5]) }
        enum Only { It(u8, u32) }
        enum Text { Short(u8, [u8; 7]), Long(String), Kind(Kind, bool) }
        enum Within { A(Some8), B(Room, u8), C }
        }
        Mixed, Nest, Kind, Alone, Below, Packed, Far, Of<u32>, Of<u64>, (u8, u16, u8),
        (u8, (u32, u8)), Option<u32>, Option<u8>, Option<f64>, Vec<u8>, String,
        std::ops::Range<u32>, [Mixed; 3], [(u8, u16); 5], Option<*const u32>, Option<*mut [u8]>,
        Option<(u8, u32)>, Option<One>, Option<bool>, Option<Kind>, Result<u8, u32>,
        Option<std::num::NonZeroU32>, Option<Vec<u8>>, Option<Box<u8>>, Option<char>,
        Tree, Some8, Room, Only, Text, Within, Option<Tree>, Option<Some8>, Option<Room>,
        Result<Tree, u8>, Result<u64, String>, Result<(), u8>, [Tree; 2], (Some8, u8),
    };
    for (ty, size, align) in all {
        let src = format!(
            "{items}\n\
             /// ensures: ret == {size}\npub fn it_is() -> usize {{ std::mem::size_of::<{ty}>() }}\n\
             /// ensures: ret == {}\npub fn it_is_not() -> usize {{ std::mem::size_of::<{ty}>() }}",
            // A tag can be where a part has no value. Where that is not known, there is one more
            // `align` for each enum in another one.
            size + 4 * align
        );
        let Some(o) = verify_src("it_is", &src) else { return };
        assert!(!matches!(o, FnOutcome::Failed { .. }), "`{ty}` has {size} bytes: {o}");
        let Some(o) = verify_src("it_is_not", &src) else { return };
        let said = match ty {
            "Option<std::num::NonZeroU32>" => !o.is_verified(),
            _ => matches!(o, FnOutcome::Failed { .. }),
        };
        assert!(said, "`{ty}` has {size} bytes: {o}");
    }
}

/// A reference to no bytes at all needs nothing to be where it leads, so it is as good after
/// what was there is freed.
#[test]
fn a_reference_to_no_bytes_outlives_what_was_there() {
    sorted(
        r#"
pub fn to_a_unit() -> u32 {
    let b = Box::new(());
    let p: *const () = &*b;
    let r = unsafe { &*p };
    drop(b);
    let () = *r;
    1
}
pub struct Mark;
pub struct Marks { a: (), b: Mark }
pub fn to_a_struct_of_none() -> u32 {
    let b = Box::new(Marks { a: (), b: Mark });
    let p: *const Marks = &*b;
    let r = unsafe { &*p };
    drop(b);
    let _a = &r.a;
    let _b = &r.b;
    1
}
/// How many there are is not asked yet of what nothing is left of. It is no error.
pub fn to_no_elements_is_not_known(v: Vec<u32>) -> usize {
    if !v.is_empty() {
        return 0;
    }
    let r = unsafe { core::slice::from_raw_parts(v.as_ptr(), v.len()) };
    drop(v);
    r.len()
}
pub fn to_an_array_of_none_is_not_known() -> usize {
    let r: &[u32];
    {
        let b = Box::new([1u32; 0]);
        let p: *const [u32; 0] = &*b;
        r = unsafe { &*p };
    }
    r.len()
}
pub fn to_some_elements_cannot_prove_this(v: Vec<u32>) -> usize {
    if v.is_empty() {
        return 0;
    }
    let r = unsafe { core::slice::from_raw_parts(v.as_ptr(), v.len()) };
    drop(v);
    r.len()
}
pub fn to_an_array_of_some_cannot_prove_this() -> usize {
    let r: &[u32];
    {
        let b = Box::new([1u32; 3]);
        let p: *const [u32; 3] = &*b;
        r = unsafe { &*p };
    }
    r.len()
}
pub fn to_an_array_of_some_or_none_cannot_prove_this(c: bool) -> usize {
    let r: &[u32];
    if c {
        let b = Box::new([1u32; 3]);
        let p: *const [u32; 3] = &*b;
        r = unsafe { &*p };
    } else {
        let b = Box::new([1u32; 0]);
        let p: *const [u32; 0] = &*b;
        r = unsafe { &*p };
    }
    r.len()
}
/// Whoever calls it can take a type that has some.
pub fn to_any_cannot_prove_this<T: Copy>(x: T) -> T {
    let b = Box::new(x);
    let p: *const T = &*b;
    let r = unsafe { &*p };
    drop(b);
    *r
}
"#,
    );
}
