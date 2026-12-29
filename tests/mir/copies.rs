//! Copies of values that own something, which only `unsafe` code can make: who drops one of them
//! has dropped the other one too.

use crate::support::*;
use verif::mir::verify::FnOutcome;

/// `T` can stand for a `Box`, so the same holds of it as of one.
#[test]
fn what_is_read_out_is_not_dropped_where_it_was() {
    sorted(
        r#"
use core::ptr;
pub fn a_parameter_cannot_prove_this<T>(t: T) {
    let u = unsafe { ptr::read(&t) };
    drop(u);
}
pub fn a_parameter<T>(t: T) {
    let u = unsafe { ptr::read(&t) };
    core::mem::forget(t);
    drop(u);
}
pub fn a_copy<T: Copy>(t: T) {
    let u = unsafe { ptr::read(&t) };
    drop(u);
    drop(t);
}
pub trait Plain: Copy {}
pub fn a_copy_by_another_trait<T: Plain>(t: T) {
    let u = unsafe { ptr::read(&t) };
    drop(u);
}
pub fn a_text_cannot_prove_this(t: String) {
    let u = unsafe { ptr::read(&t) };
    drop(u);
}
pub fn an_element_cannot_prove_this<T>(v: Vec<T>) {
    if v.len() > 1 {
        drop(unsafe { ptr::read(&v[0]) });
    }
}
pub fn of_an_array_cannot_prove_this<T>(x: [T; 3]) -> T {
    unsafe { ptr::read(&x[1]) }
}
pub struct Two<T> {
    pub a: T,
    pub b: T,
}
pub fn a_field_cannot_prove_this<T>(x: Two<T>) -> T {
    unsafe { ptr::read(&x.a) }
}
pub fn an_option_cannot_prove_this<T>(x: Option<T>) {
    drop(unsafe { ptr::read(&x) });
}
pub fn an_option<T>(x: Option<T>) -> Option<T> {
    let y = unsafe { ptr::read(&x) };
    core::mem::forget(x);
    y
}
pub fn a_function_is_not_known<T, F: Fn() -> T>(f: F) {
    let g = unsafe { ptr::read(&f) };
    g();
}
pub fn a_function<T, F: Fn() -> T>(f: F) -> T {
    let g = unsafe { ptr::read(&f) };
    core::mem::forget(f);
    g()
}
pub fn by_its_bytes_cannot_prove_this<T>(a: T) {
    let b: T = unsafe { core::mem::transmute_copy(&a) };
    drop(b);
}
pub fn over_another_cannot_prove_this<T>(mut a: T, b: T) {
    unsafe {
        ptr::copy_nonoverlapping(&b, &mut a, 1);
    }
}
pub fn in_a_place_cannot_prove_this<T>(mut a: T) {
    unsafe { ptr::drop_in_place(&mut a) }
}
pub fn given_on_is_not_known<T>(v: T, f: impl Fn(T)) {
    f(unsafe { ptr::read(&v) });
}
pub fn given_on<T>(v: T, f: impl Fn(T)) {
    f(v);
}
fn copied_is_not_known<T>(x: &T) -> T {
    unsafe { ptr::read(x) }
}
pub fn by_a_function_cannot_prove_this<T>(x: T) {
    drop(copied_is_not_known(&x));
}
"#,
    );
}

/// Wherever the copy is put, it is the same value.
#[test]
fn a_copy_that_is_put_somewhere_is_one_still() {
    sorted(
        r#"
use core::ptr;
pub fn a_box_cannot_prove_this<T>(x: T) {
    drop(Box::new(unsafe { ptr::read(&x) }));
}
pub fn an_option_cannot_prove_this<T>(x: T) {
    drop(Some(unsafe { ptr::read(&x) }));
}
pub fn a_vec_cannot_prove_this<T>(x: T) {
    drop(vec![unsafe { ptr::read(&x) }]);
}
pub fn an_rc_cannot_prove_this<T>(x: T) {
    drop(std::rc::Rc::new(unsafe { ptr::read(&x) }));
}
pub fn a_cell_cannot_prove_this<T>(x: T) {
    drop(core::cell::RefCell::new(unsafe { ptr::read(&x) }));
}
pub fn a_closure_cannot_prove_this<T>(x: T) {
    let y = unsafe { ptr::read(&x) };
    let f = move || drop(y);
    f();
}
pub fn a_variable_cannot_prove_this<T>(x: T, mut z: T) {
    let y = unsafe { ptr::read(&x) };
    drop(core::mem::replace(&mut z, y));
}
pub fn behind_a_mut_cannot_prove_this<T>(x: T, z: &mut Option<T>) {
    *z = Some(unsafe { ptr::read(&x) });
}
pub fn in_a_vec_behind_a_mut_cannot_prove_this<T>(x: T, z: &mut Vec<T>) {
    z.push(unsafe { ptr::read(&x) });
}
/// Whoever gets two that are one drops it twice.
pub fn both_in_a_vec_cannot_prove_this<T>(x: T) -> Vec<T> {
    let y = unsafe { ptr::read(&x) };
    vec![x, y]
}
pub fn both_cannot_prove_this<T>(x: T) -> (T, T) {
    let y = unsafe { ptr::read(&x) };
    (x, y)
}
pub fn both_of_an_option_cannot_prove_this<T>(x: Option<T>) -> [Option<T>; 2] {
    let y = unsafe { ptr::read(&x) };
    [x, y]
}
"#,
    );
}

/// What a function leaves behind a reference is dropped by who has it, and what it returns by who
/// called it. An `unsafe` one says what it does.
#[test]
fn what_is_lent_is_not_given_away() {
    sorted(
        r#"
use core::{mem::ManuallyDrop, ptr};
pub fn returned_is_not_known<T>(t: &T) -> T {
    unsafe { ptr::read(t) }
}
pub fn returned_when_it_can_be_copied<T: Copy>(t: &T) -> T {
    unsafe { ptr::read(t) }
}
pub fn a_box_is_not_known(t: &Box<u32>) -> Box<u32> {
    unsafe { ptr::read(t) }
}
pub fn a_vec_is_not_known(t: &Vec<u32>) -> Vec<u32> {
    unsafe { ptr::read(t) }
}
pub fn dropped_cannot_prove_this<T>(t: &mut T) {
    unsafe { drop(ptr::read(t)) }
}
pub fn dropped_there_cannot_prove_this<T>(t: &mut T) {
    unsafe { ptr::drop_in_place(t) }
}
/// # Safety
/// Nobody may use what is behind `t` after that.
pub unsafe fn told_to_return<T>(t: &T) -> T {
    unsafe { ptr::read(t) }
}
/// # Safety
/// Nobody may use what is behind `t` after that.
pub unsafe fn told_to_drop(t: &mut Box<u32>) {
    unsafe { ptr::drop_in_place(t) }
}
pub fn by_one_that_was_told_cannot_prove_this<T>(t: T) {
    unsafe { drop(told_to_return(&t)) }
}
/// Everybody can look at what is in it.
pub fn in_a_manually_drop_is_not_known(t: &mut ManuallyDrop<Box<u32>>) {
    unsafe { ManuallyDrop::drop(t) }
}
pub fn out_of_a_manually_drop_is_not_known<T>(t: &mut ManuallyDrop<T>) -> T {
    unsafe { ManuallyDrop::take(t) }
}
pub fn given_in_a_manually_drop_is_not_known(t: Box<u32>) -> ManuallyDrop<Box<u32>> {
    let mut t = ManuallyDrop::new(t);
    unsafe { ManuallyDrop::drop(&mut t) }
    t
}
/// # Safety
/// Nobody may use what is in `t` after that.
pub unsafe fn told_to_take<T>(t: &mut ManuallyDrop<T>) -> T {
    unsafe { ManuallyDrop::take(t) }
}
pub fn replaced<T>(x: T, y: &mut T) -> T {
    unsafe {
        let r = ptr::read(y);
        ptr::write(y, x);
        r
    }
}
/// This drops what was there.
pub fn assigned_cannot_prove_this<T>(x: T, y: &mut T) -> T {
    unsafe {
        let r = ptr::read(y);
        *y = x;
        r
    }
}
pub fn swapped<T>(a: &mut T, b: &mut T) {
    unsafe {
        let t = ptr::read(a);
        ptr::copy_nonoverlapping(b, a, 1);
        ptr::write(b, t);
    }
}
pub fn swapped_by_half_is_not_known<T>(a: &mut T, b: &mut T) {
    unsafe {
        let t = ptr::read(a);
        ptr::copy_nonoverlapping(b, a, 1);
        drop(t);
    }
}
"#,
    );
}

#[test]
fn what_nobody_drops_by_itself_is_dropped_once_by_hand() {
    sorted(
        r#"
use core::{
    mem::{ManuallyDrop, MaybeUninit},
    ptr,
};
pub fn taken<T>(v: T) -> T {
    let m = ManuallyDrop::new(v);
    unsafe { ptr::read(&*m) }
}
pub fn taken_twice_cannot_prove_this<T>(v: T) -> T {
    let m = ManuallyDrop::new(v);
    drop(unsafe { ptr::read(&*m) });
    ManuallyDrop::into_inner(m)
}
pub fn dropped_and_taken_cannot_prove_this<T>(mut m: ManuallyDrop<T>) -> T {
    unsafe { ManuallyDrop::drop(&mut m) }
    ManuallyDrop::into_inner(m)
}
pub struct Two<T> {
    pub a: T,
    pub b: T,
}
pub fn field_by_field<T>(x: Two<T>) -> (T, T) {
    let x = ManuallyDrop::new(x);
    unsafe { (ptr::read(&x.a), ptr::read(&x.b)) }
}
pub fn one_field_twice_cannot_prove_this<T>(x: Two<T>) -> [T; 2] {
    let x = ManuallyDrop::new(x);
    unsafe { [ptr::read(&x.a), ptr::read(&x.a)] }
}
pub fn turned<T>(x: [T; 3]) -> [T; 3] {
    let x = ManuallyDrop::new(x);
    unsafe { [ptr::read(&x[2]), ptr::read(&x[1]), ptr::read(&x[0])] }
}
pub fn turned_wrongly_cannot_prove_this<T>(x: [T; 3]) -> [T; 3] {
    let x = ManuallyDrop::new(x);
    unsafe { [ptr::read(&x[2]), ptr::read(&x[1]), ptr::read(&x[1])] }
}
pub fn whichever<T>(a: T, b: T, c: bool) -> T {
    let (a, b) = (ManuallyDrop::new(a), ManuallyDrop::new(b));
    unsafe {
        if c {
            drop(ptr::read(&*b));
            ptr::read(&*a)
        } else {
            drop(ptr::read(&*a));
            ptr::read(&*b)
        }
    }
}
pub fn whichever_cannot_prove_this<T>(a: T, b: T, c: bool) -> T {
    let (a, b) = (ManuallyDrop::new(a), ManuallyDrop::new(b));
    unsafe {
        drop(ptr::read(&*a));
        if c {
            ptr::read(&*a)
        } else {
            ptr::read(&*b)
        }
    }
}
pub fn out_of_a_maybe_uninit<T>(t: T) {
    let m = MaybeUninit::new(t);
    unsafe { drop(m.assume_init_read()) }
}
pub fn twice_out_of_one_cannot_prove_this<T>(t: T) {
    let m = MaybeUninit::new(t);
    unsafe {
        drop(m.assume_init_read());
        drop(m.assume_init());
    }
}
pub fn a_vec_of_its_parts<T>(v: Vec<T>) -> Vec<T> {
    let mut v = ManuallyDrop::new(v);
    let (p, n, c) = (v.as_mut_ptr(), v.len(), v.capacity());
    unsafe { Vec::from_raw_parts(p, n, c) }
}
pub fn two_of_its_parts_cannot_prove_this<T>(mut v: Vec<T>) -> [Vec<T>; 2] {
    let (p, n, c) = (v.as_mut_ptr(), v.len(), v.capacity());
    let w = unsafe { Vec::from_raw_parts(p, n, c) };
    [v, w]
}
"#,
    );
}

/// An element is told from the others by its index.
#[test]
fn an_element_is_in_one_place_of_a_row() {
    sorted(
        r#"
use core::ptr;
pub fn popped<T>(v: &mut Vec<T>) -> Option<T> {
    let n = v.len();
    if n == 0 {
        return None;
    }
    unsafe {
        v.set_len(n - 1);
        Some(ptr::read(v.as_ptr().add(n - 1)))
    }
}
pub fn popped_and_left_is_not_known<T>(v: &mut Vec<T>) -> Option<T> {
    let n = v.len();
    if n == 0 {
        return None;
    }
    unsafe { Some(ptr::read(v.as_ptr().add(n - 1))) }
}
pub fn popped_but_another_one_is_not_known<T>(v: &mut Vec<T>) -> Option<T> {
    let n = v.len();
    if n < 2 {
        return None;
    }
    unsafe {
        v.set_len(n - 1);
        Some(ptr::read(v.as_ptr().add(n - 2)))
    }
}
pub fn removed<T>(v: &mut Vec<T>, i: usize) -> Option<T> {
    let n = v.len();
    if i >= n {
        return None;
    }
    unsafe {
        let p = v.as_mut_ptr().add(i);
        let r = ptr::read(p);
        ptr::copy(p.add(1), p, n - i - 1);
        v.set_len(n - 1);
        Some(r)
    }
}
pub fn removed_and_one_is_there_twice_cannot_prove_this<T>(v: &mut Vec<T>, i: usize) -> Option<T> {
    let n = v.len();
    if i >= n {
        return None;
    }
    unsafe {
        let p = v.as_mut_ptr().add(i);
        let r = ptr::read(p);
        ptr::copy(p.add(1), p, n - i - 1);
        Some(r)
    }
}
pub fn removed_by_a_swap<T>(v: &mut Vec<T>, i: usize) -> Option<T> {
    let n = v.len();
    if i >= n {
        return None;
    }
    unsafe {
        let p = v.as_mut_ptr();
        let r = ptr::read(p.add(i));
        if i != n - 1 {
            ptr::copy_nonoverlapping(p.add(n - 1), p.add(i), 1);
        }
        v.set_len(n - 1);
        Some(r)
    }
}
pub fn swapped<T>(v: &mut [T], i: usize, j: usize) {
    if i < v.len() && j < v.len() {
        unsafe {
            let p = v.as_mut_ptr();
            let t = ptr::read(p.add(i));
            ptr::copy(p.add(j), p.add(i), 1);
            ptr::write(p.add(j), t);
        }
    }
}
pub fn swapped_by_half_cannot_prove_this<T>(v: &mut [T], i: usize, j: usize) {
    if i < v.len() && j < v.len() {
        unsafe {
            let p = v.as_mut_ptr();
            let t = ptr::read(p.add(i));
            ptr::copy(p.add(j), p.add(i), 1);
            core::mem::forget(t);
        }
    }
}
pub fn put_in_two_places<T>(v: &mut [T], i: usize, j: usize, x: T, y: T) {
    if i < v.len() && j < v.len() && i != j {
        unsafe {
            let p = v.as_mut_ptr();
            drop(ptr::read(p.add(i)));
            ptr::write(p.add(i), x);
            drop(ptr::read(p.add(j)));
            ptr::write(p.add(j), y);
        }
    }
}
pub fn put_in_two_places_and_dropped_twice_cannot_prove_this(
    v: &mut [Box<u32>],
    i: usize,
    j: usize,
    x: Box<u32>,
    y: Box<u32>,
) {
    if i < v.len() && j < v.len() && i != j {
        unsafe {
            let p = v.as_mut_ptr();
            drop(ptr::read(p.add(i)));
            ptr::write(p.add(i), x);
            let (a, b) = (ptr::read(p.add(j)), ptr::read(p.add(j)));
            drop(a);
            drop(b);
            ptr::write(p.add(j), y);
        }
    }
}
pub fn maybe_one_and_the_same_cannot_prove_this<T>(v: &mut [T], i: usize, j: usize) {
    if i < v.len() && j < v.len() {
        unsafe {
            drop((ptr::read(&v[i]), ptr::read(&v[j])));
        }
    }
}
"#,
    );
}

/// There are more of them than there are names. Each round has to leave everything with one owner.
#[test]
fn a_loop_leaves_each_value_with_one_owner() {
    sorted(
        r#"
use core::ptr;
pub fn each_is_dropped_is_not_known(mut v: Vec<Box<u32>>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
        }
        i += 1;
    }
}
pub fn each_is_dropped_and_there_is_not_known(v: Vec<Box<u32>>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
        }
        i += 1;
    }
}
pub fn each_of_any_type_is_dropped_is_not_known<T>(mut v: Vec<T>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
        }
        i += 1;
    }
}
pub fn each_of_any_type_is_dropped_and_there_is_not_known<T>(v: Vec<T>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
        }
        i += 1;
    }
}
pub fn the_last_one_is_not_known<T>(v: &mut [T], b: T) {
    if v.len() < 100 {
        return;
    }
    let mut last = b;
    for i in 0..v.len() {
        last = unsafe { ptr::read(&v[i]) };
    }
    drop(last);
}
pub fn one_after_the_other_goes_up<T>(v: &mut [T]) {
    let mut i = 1;
    while i < v.len() {
        unsafe {
            let t = ptr::read(&v[i]);
            ptr::copy_nonoverlapping(&v[i - 1], &mut v[i], 1);
            ptr::write(&mut v[i - 1], t);
        }
        i += 1;
    }
}
pub fn all_again<T: Copy>(v: &[T]) -> Vec<T> {
    let mut out = Vec::new();
    for i in 0..v.len() {
        out.push(unsafe { ptr::read(&v[i]) });
    }
    out
}
pub fn all_again_cannot_prove_this<T>(v: Vec<T>) -> Vec<T> {
    let mut out = Vec::new();
    for i in 0..v.len() {
        out.push(unsafe { ptr::read(&v[i]) });
    }
    out
}
pub fn none_is_kept<T>(v: Vec<T>) {
    for x in v.iter() {
        core::mem::forget(unsafe { ptr::read(x) });
    }
}
"#,
    );
}

/// Of a call that is answered by a contract nobody knows whether it made a copy. A safe function
/// was shown to make none that is left.
#[test]
fn an_unsafe_function_can_keep_a_copy() {
    sorted(
        r#"
use core::ptr;
/// ensures: true
/// decreases: n
/// # Safety
/// Nobody may use what is behind `t` after that.
pub unsafe fn again_is_not_known<T>(t: &T, n: u32) -> T {
    if n == 0 {
        return unsafe { ptr::read(t) };
    }
    unsafe {
        drop(again_is_not_known(t, n - 1));
        again_is_not_known(t, n - 1)
    }
}
/// ensures: ret.len() == n as usize + x.len()
/// decreases: n
pub fn longer(x: Vec<Box<u32>>, n: u32) -> Vec<Box<u32>> {
    if n == 0 {
        return x;
    }
    let mut v = longer(x, n - 1);
    v.push(Box::new(n));
    v
}
pub fn a_longer_one(x: Vec<Box<u32>>, n: u32) -> Vec<Box<u32>> {
    let v = longer(x, n);
    let w = unsafe { ptr::read(&v) };
    core::mem::forget(v);
    w
}
pub fn a_longer_one_cannot_prove_this(x: Vec<Box<u32>>, n: u32) -> Vec<Box<u32>> {
    let v = longer(x, n);
    let w = unsafe { ptr::read(&v) };
    drop(v);
    w
}
"#,
    );
}

/// What is in a `MaybeUninit` has a name as well, written or not.
#[test]
fn what_is_written_in_parts_is_a_whole() {
    sorted(
        r#"
use core::{mem::MaybeUninit, ptr};
pub fn both<T>(x: T, y: T) -> [T; 2] {
    let mut m = MaybeUninit::<[T; 2]>::uninit();
    let p = m.as_mut_ptr() as *mut T;
    unsafe {
        p.write(x);
        p.add(1).write(y);
        m.assume_init()
    }
}
pub fn one_cannot_prove_this<T>(x: T) -> [T; 2] {
    let mut m = MaybeUninit::<[T; 2]>::uninit();
    let p = m.as_mut_ptr() as *mut T;
    unsafe {
        p.write(x);
        m.assume_init()
    }
}
pub fn one_twice_cannot_prove_this<T>(x: T) -> [T; 2] {
    let mut m = MaybeUninit::<[T; 2]>::uninit();
    let p = m.as_mut_ptr() as *mut T;
    unsafe {
        p.write(ptr::read(&x));
        p.add(1).write(x);
        m.assume_init()
    }
}
pub fn in_a_row<T>(x: T, i: usize) -> T {
    let mut m = [const { MaybeUninit::<T>::uninit() }; 4];
    if i >= 4 {
        return x;
    }
    m[i].write(x);
    unsafe { m[i].assume_init_read() }
}
pub fn in_a_row_twice_cannot_prove_this<T>(x: T, i: usize) -> Option<[T; 2]> {
    let mut m = [const { MaybeUninit::<T>::uninit() }; 4];
    if i >= 4 {
        return None;
    }
    m[i].write(x);
    unsafe { Some([m[i].assume_init_read(), m[i].assume_init_read()]) }
}
pub fn in_a_row_beside_it_cannot_prove_this<T>(x: T, i: usize) -> Option<T> {
    let mut m = [const { MaybeUninit::<T>::uninit() }; 4];
    if i >= 3 {
        return None;
    }
    m[i].write(x);
    unsafe { Some(m[i + 1].assume_init_read()) }
}
pub fn when_there_was_one<T>(x: Option<T>) -> Option<T> {
    let mut m = MaybeUninit::<T>::uninit();
    let is = x.is_some();
    if let Some(x) = x {
        m.write(x);
    }
    if is {
        Some(unsafe { m.assume_init_read() })
    } else {
        None
    }
}
pub fn when_somebody_says_so_cannot_prove_this<T>(x: Option<T>, is: bool) -> Option<T> {
    let mut m = MaybeUninit::<T>::uninit();
    if let Some(x) = x {
        m.write(x);
    }
    if is {
        Some(unsafe { m.assume_init_read() })
    } else {
        None
    }
}
pub fn not_looked_at<T>(m: MaybeUninit<T>) -> MaybeUninit<T> {
    unsafe { ptr::read(&m) }
}
pub fn looked_at_cannot_prove_this<T>(m: MaybeUninit<T>) -> T {
    unsafe { m.assume_init_read() }
}
/// One can have another one in it.
pub struct Nested(pub MaybeUninit<Box<Nested>>);
pub fn of_itself_cannot_prove_this(n: Nested) -> Box<Nested> {
    unsafe { n.0.assume_init() }
}
"#,
    );
}

/// An `Rc` has a share in what it leads to, and a copy of it has not another one. What is in a cell
/// is owned by it.
#[test]
fn a_share_and_a_cell_are_not_copied_either() {
    sorted(
        r#"
use core::{
    cell::{Cell, RefCell},
    ptr,
};
use std::{
    collections::HashMap,
    rc::{Rc, Weak},
    sync::{Arc, Mutex},
};
pub fn an_rc_is_not_known<T>(b: Rc<T>) {
    drop(unsafe { ptr::read(&b) });
}
pub fn an_arc_is_not_known<T>(b: Arc<T>) {
    drop(unsafe { ptr::read(&b) });
}
pub fn a_weak_is_not_known<T>(b: Weak<T>) {
    drop(unsafe { ptr::read(&b) });
}
pub fn one_of_a_number_is_not_known(b: Rc<u32>) {
    drop(unsafe { ptr::read(&b) });
}
pub fn in_an_option_is_not_known<T>(b: Option<Rc<T>>) {
    drop(unsafe { ptr::read(&b) });
}
pub fn in_a_tuple_is_not_known<T>(b: Rc<T>) -> (Rc<T>, Rc<T>) {
    let j = unsafe { ptr::read(&b) };
    (b, j)
}
pub fn in_an_array_is_not_known<T>(b: Rc<T>) -> [Rc<T>; 2] {
    let j = unsafe { ptr::read(&b) };
    [b, j]
}
pub fn behind_a_mut_is_not_known<T>(b: Rc<T>, o: &mut Vec<Rc<T>>) {
    let j = unsafe { ptr::read(&b) };
    o.push(b);
    o.push(j);
}
pub fn a_lent_one_is_not_known<T>(b: &Rc<T>) -> Rc<T> {
    unsafe { ptr::read(b) }
}
pub fn a_clone<T>(b: &Rc<T>) -> Rc<T> {
    Rc::clone(b)
}
pub fn a_clone_of_a_copy_of_something_else<T>(b: &Rc<T>, x: u32) -> (Rc<T>, u32) {
    (Rc::clone(b), unsafe { ptr::read(&x) })
}
pub fn a_cell_is_not_known<T>(m: Cell<Option<T>>) {
    drop(unsafe { ptr::read(&m) });
}
pub fn a_ref_cell_is_not_known<T>(m: RefCell<T>) {
    drop(unsafe { ptr::read(&m) });
}
pub fn a_mutex_is_not_known<T>(m: Mutex<T>) {
    drop(unsafe { ptr::read(&m) });
}
pub fn a_map_is_not_known(m: HashMap<u32, u32>) {
    drop(unsafe { ptr::read(&m) });
}
pub fn an_iterator_is_not_known<T>(m: std::vec::IntoIter<T>) {
    drop(unsafe { ptr::read(&m) });
}
pub fn a_closure_is_not_known<T>(b: T) {
    let f = move || drop(b);
    drop(unsafe { ptr::read(&f) });
}
"#,
    );
}

/// Code that is not here can drop what it is given, and look at what it is lent.
#[test]
fn others_are_given_each_value_once() {
    sorted(
        r#"
use core::{mem::ManuallyDrop, ops::Add, ptr};
pub trait Bring {
    type A;
    fn get(self) -> Self::A;
    fn see(&self) -> u32;
    fn both(self, o: Self);
    fn change(&mut self, o: &mut Self);
}
pub fn used_twice_is_not_known<X: Bring>(x: X) -> X::A {
    let y = unsafe { ptr::read(&x) };
    drop(y.get());
    x.get()
}
pub fn used_and_dropped_is_not_known<X: Bring>(x: X) -> X::A {
    let y = unsafe { ptr::read(&x) };
    y.get()
}
pub fn used<X: Bring>(x: X) -> X::A {
    let y = unsafe { ptr::read(&x) };
    core::mem::forget(x);
    y.see();
    y.get()
}
pub fn both_at_once_is_not_known<X: Bring>(x: X) {
    let y = unsafe { ptr::read(&x) };
    x.both(y)
}
pub fn both_to_change_is_not_known<X: Bring>(mut x: X) {
    let mut y = ManuallyDrop::new(unsafe { ptr::read(&x) });
    x.change(&mut y);
}
pub fn seen_after_it_was_dropped_cannot_prove_this<X: Bring>(x: X) -> u32 {
    let y = ManuallyDrop::new(unsafe { ptr::read(&x) });
    drop(x);
    y.see()
}
pub fn seen_before<X: Bring>(x: X) -> u32 {
    let y = ManuallyDrop::new(unsafe { ptr::read(&x) });
    let n = x.see();
    drop(x);
    n
}
pub fn seen_in_the_other_is_not_known<X: Bring>(x: X) -> u32 {
    let y = ManuallyDrop::new(unsafe { ptr::read(&x) });
    let n = y.see();
    drop(x);
    n
}
pub fn made_into_another_twice_is_not_known<X: Into<u32>>(x: X) -> u32 {
    let y = unsafe { ptr::read(&x) };
    let _: u32 = y.into();
    x.into()
}
pub fn added_to_itself_is_not_known<X: Add<Output = X>>(x: X) -> X {
    let y = unsafe { ptr::read(&x) };
    x + y
}
pub fn added_to_itself<X: Add<Output = X> + Copy>(x: X) -> X {
    let y = unsafe { ptr::read(&x) };
    x + y
}
pub fn called_twice_is_not_known<X: FnOnce()>(x: X) {
    let y = unsafe { ptr::read(&x) };
    x();
    y();
}
pub fn called<X: FnOnce()>(x: X) {
    let y = ManuallyDrop::new(x);
    (unsafe { ptr::read(&*y) })();
}
pub fn compared_and_dropped_cannot_prove_this<X: PartialEq>(x: X) -> bool {
    let y = unsafe { ptr::read(&x) };
    x == y
}
pub fn compared_is_not_known<X: PartialEq>(x: X) -> bool {
    let y = ManuallyDrop::new(unsafe { ptr::read(&x) });
    x == *y
}
pub fn compared<X: PartialEq>(x: X, z: X) -> bool {
    let y = ManuallyDrop::new(unsafe { ptr::read(&x) });
    z == x
}
pub fn returned_with_it_cannot_prove_this<X: Bring>(x: X) -> [X::A; 2] {
    let a = x.get();
    let b = unsafe { ptr::read(&a) };
    [a, b]
}
"#,
    );
}

/// Of an array and a `Vec` with a length that nobody knows, an element is known by where it came
/// from.
#[test]
fn a_row_that_is_copied_has_one_owner() {
    sorted(
        r#"
use core::{
    mem::{self, ManuallyDrop},
    ptr,
};
pub fn all_of_a_vec_cannot_prove_this<T>(b: Vec<T>) -> Vec<T> {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    a
}
pub fn all_of_a_vec<T>(mut b: Vec<T>) -> Vec<T> {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        b.set_len(0);
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    a
}
pub fn the_end_of_a_vec<T>(b: &mut Vec<T>, k: usize) -> Vec<T> {
    let n = b.len();
    if k > n {
        return Vec::new();
    }
    let mut a = Vec::with_capacity(n - k);
    unsafe {
        b.set_len(k);
        ptr::copy_nonoverlapping(b.as_ptr().add(k), a.as_mut_ptr(), n - k);
        a.set_len(n - k);
    }
    a
}
pub fn one_too_many_cannot_prove_this<T>(mut b: Vec<T>, k: usize) -> Vec<T> {
    let n = b.len();
    if k > n || k == 0 {
        return b;
    }
    let mut a = Vec::with_capacity(n - k);
    unsafe {
        b.set_len(k);
        ptr::copy_nonoverlapping(b.as_ptr().add(k - 1), a.as_mut_ptr(), n - k);
        a.set_len(n - k);
    }
    a
}
pub fn it_has_them_still_is_not_known<T>(b: &mut Vec<T>, k: usize) -> Vec<T> {
    let n = b.len();
    if k > n {
        return Vec::new();
    }
    let mut a = Vec::with_capacity(n - k);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr().add(k), a.as_mut_ptr(), n - k);
        a.set_len(n - k);
    }
    a
}
pub fn an_array_cannot_prove_this<T, const N: usize>(a: [T; N]) -> [T; N] {
    unsafe { ptr::read(&a) }
}
pub fn an_array<T, const N: usize>(a: [T; N]) -> [T; N] {
    let b = unsafe { ptr::read(&a) };
    mem::forget(a);
    b
}
pub fn an_array_in_an_option_cannot_prove_this<T, const N: usize>(
    b: Option<[T; N]>,
) -> Option<[T; N]> {
    unsafe { ptr::read(&b) }
}
pub fn an_array_twice_cannot_prove_this<T, const N: usize>(a: [T; N]) -> ([T; N], [T; N]) {
    let b = unsafe { ptr::read(&a) };
    (a, b)
}
pub fn an_array_to_a_vec<T, const N: usize>(b: [T; N]) -> Vec<T> {
    let b = ManuallyDrop::new(b);
    let mut a = Vec::with_capacity(N);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), N);
        a.set_len(N);
    }
    a
}
pub fn two_of_an_array<T, const N: usize>(mut a: [T; N]) -> [T; N] {
    if N > 1 {
        unsafe {
            let x = ptr::read(&a[0]);
            let y = ptr::read(&a[1]);
            ptr::write(&mut a[1], x);
            ptr::write(&mut a[0], y);
        }
    }
    a
}
pub fn one_of_an_array_cannot_prove_this<T, const N: usize>(mut a: [T; N]) -> [T; N] {
    if N > 1 {
        unsafe {
            let old = ptr::read(&a[0]);
            ptr::write(&mut a[1], old);
        }
    }
    a
}
"#,
    );
}

/// A vector in an array, as crates without a heap have one.
const VECTOR: &str = r#"
use core::{mem::{self, ManuallyDrop, MaybeUninit}, ptr};
pub struct V<T, const N: usize> {
    len: usize,
    buf: [MaybeUninit<T>; N],
}
impl<T, const N: usize> V<T, N> {
    pub fn new() -> Self {
        V { len: 0, buf: [const { MaybeUninit::uninit() }; N] }
    }
    pub fn push(&mut self, x: T) -> Result<(), T> {
        if self.len == N {
            return Err(x);
        }
        self.buf[self.len] = MaybeUninit::new(x);
        self.len += 1;
        Ok(())
    }
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(unsafe { ptr::read(self.buf[self.len].as_ptr()) })
    }
    pub fn set(&mut self, x: T) {
        if self.len > 0 {
            unsafe { ptr::drop_in_place(self.buf[0].as_mut_ptr()) }
            self.buf[0] = MaybeUninit::new(x);
        }
    }
    pub fn swap_remove(&mut self, i: usize) -> Option<T> {
        if i >= self.len {
            return None;
        }
        unsafe {
            let x = ptr::read(self.buf[i].as_ptr());
            self.len -= 1;
            if i != self.len {
                let y = ptr::read(self.buf[self.len].as_ptr());
                self.buf[i] = MaybeUninit::new(y);
            }
            Some(x)
        }
    }
    pub fn from_array<const M: usize>(value: [T; M]) -> Result<Self, [T; M]> {
        if M > N {
            return Err(value);
        }
        let mut v = V::new();
        let value = ManuallyDrop::new(value);
        unsafe { ptr::copy_nonoverlapping(value.as_ptr(), v.buf.as_mut_ptr() as *mut T, M) }
        v.len = M;
        Ok(v)
    }
    pub fn insert_first(&mut self, x: T) {
        if self.len < N {
            unsafe {
                let p = self.buf.as_mut_ptr() as *mut T;
                ptr::copy(p, p.add(1), self.len);
                ptr::write(p, x);
            }
            self.len += 1;
        }
    }
    pub fn remove_first(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        unsafe {
            let p = self.buf.as_mut_ptr() as *mut T;
            let x = ptr::read(p);
            self.len -= 1;
            ptr::copy(p.add(1), p, self.len);
            Some(x)
        }
    }
    pub fn truncate(&mut self, k: usize) {
        if k < self.len {
            let n = self.len;
            self.len = k;
            unsafe {
                ptr::drop_in_place(ptr::slice_from_raw_parts_mut((self.buf.as_mut_ptr() as *mut T).add(k), n - k))
            }
        }
    }
    pub fn moved(self) -> Self {
        let len = self.len;
        let buf = unsafe { ptr::read(&self.buf) };
        mem::forget(self);
        V { len, buf }
    }
}
impl<T, const N: usize> Drop for V<T, N> {
    fn drop(&mut self) {
        self.truncate(0)
    }
}
"#;

/// Nobody says that what the array has in front of `len` is written, and is there.
#[test]
fn a_vector_in_an_array_needs_no_contract() {
    sorted(VECTOR);
}

/// What an invariant says is written is what the struct owns: a method takes it to be there, so
/// it is not enough that something was there once, or that somebody else has it too.
#[test]
fn what_a_struct_says_is_written_is_its_own() {
    let said = "/// invariant: self.len <= N\n/// invariant: written(self.buf[..self.len])\n";
    let more = r#"
impl<T, const N: usize> V<T, N> {
    pub fn peek_is_not_known(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        Some(unsafe { ptr::read(self.buf[self.len - 1].as_ptr()) })
    }
    pub fn peek_behind_a_ref_is_not_known(&self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        Some(unsafe { self.buf[0].assume_init_read() })
    }
    pub fn peek_at_one_that_is_copied(&self) -> Option<T>
    where
        T: Copy,
    {
        if self.len == 0 {
            return None;
        }
        Some(unsafe { self.buf[0].assume_init_read() })
    }
    pub fn one_in_two_places_is_not_known(&mut self) {
        if self.len > 1 {
            unsafe {
                let x = ptr::read(self.buf[0].as_ptr());
                self.buf[1] = MaybeUninit::new(x);
            }
        }
    }
    pub fn dropped_there_is_not_known(&mut self) {
        if self.len > 1 {
            unsafe { ptr::drop_in_place(self.buf[0].as_mut_ptr()) }
        }
    }
    pub fn dropped_after_the_end(&mut self) {
        if self.len > 1 {
            self.len -= 1;
            unsafe { ptr::drop_in_place(self.buf[self.len].as_mut_ptr()) }
        }
    }
    pub fn all_dropped_there_is_not_known(&mut self) {
        let n = self.len;
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(self.buf.as_mut_ptr() as *mut T, n))
        }
    }
    pub fn dropped_but_for_one_is_not_known(&mut self, k: usize) {
        if k < self.len {
            let n = self.len;
            self.len = k + 1;
            unsafe {
                ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
                    (self.buf.as_mut_ptr() as *mut T).add(k),
                    n - k,
                ))
            }
        }
    }
    pub fn of_an_array_that_is_dropped_is_not_known<const M: usize>(value: [T; M]) -> Self {
        let mut v = V::new();
        if M <= N {
            unsafe { ptr::copy_nonoverlapping(value.as_ptr(), v.buf.as_mut_ptr() as *mut T, M) }
            v.len = M;
        }
        v
    }
    pub fn another_one_is_not_known(&self) -> Self {
        V { len: self.len, buf: unsafe { ptr::read(&self.buf) } }
    }
    pub fn both_is_not_known(self) -> (Self, Self) {
        let other = unsafe { ptr::read(&self) };
        (other, self)
    }
    pub fn given_out_is_not_known(self, f: impl Fn(Self)) {
        let other = unsafe { ptr::read(&self) };
        f(other);
        f(self);
    }
    pub fn nothing_where_one_was_cannot_prove_this(&mut self) {
        if self.len > 0 {
            self.buf[0] = MaybeUninit::uninit();
        }
    }
}
"#;
    sorted(&(VECTOR.replace("pub struct V", &format!("{said}pub struct V")) + more));
}

/// A clause can say it of one case only, and two can say it of the same.
#[test]
fn what_is_written_can_hang_on_something() {
    sorted(
        r#"
use core::{mem::MaybeUninit, ptr};
/// invariant: !self.full || written(self.x)
pub struct Slot<T> {
    full: bool,
    x: MaybeUninit<T>,
}
impl<T> Slot<T> {
    pub fn take(&mut self) -> Option<T> {
        if !self.full {
            return None;
        }
        self.full = false;
        Some(unsafe { ptr::read(self.x.as_ptr()) })
    }
    pub fn take_and_keep_is_not_known(&mut self) -> Option<T> {
        if !self.full {
            return None;
        }
        Some(unsafe { ptr::read(self.x.as_ptr()) })
    }
    pub fn put(&mut self, x: T) -> Option<T> {
        let old = self.take();
        self.x = MaybeUninit::new(x);
        self.full = true;
        old
    }
    pub fn put_without_a_word_cannot_prove_this(&mut self, x: T) {
        self.x = MaybeUninit::uninit();
        self.full = true;
        drop(x);
    }
}
/// invariant: written(self.x[..1])
/// invariant: written(self.x[..2])
pub struct Pair<T> {
    x: [MaybeUninit<T>; 4],
}
impl<T> Pair<T> {
    pub fn turned(&mut self) {
        unsafe {
            let a = ptr::read(self.x[0].as_ptr());
            let b = ptr::read(self.x[1].as_ptr());
            self.x[0] = MaybeUninit::new(b);
            self.x[1] = MaybeUninit::new(a);
        }
    }
    pub fn the_same_is_not_known(&mut self) {
        unsafe {
            let a = ptr::read(self.x[0].as_ptr());
            self.x[1] = MaybeUninit::new(a);
        }
    }
}
"#,
    );
}

/// A row that was copied is known as a whole, and one of its elements by itself: it is the same one
/// that the row has at that index.
#[test]
fn one_of_a_row_and_the_row_have_one_owner() {
    sorted(
        r#"
use core::{
    mem::{self, ManuallyDrop},
    ptr,
};
pub fn the_first_as_well_cannot_prove_this<T>(v: Vec<T>) -> Option<(Vec<T>, T)> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let v = ManuallyDrop::new(v);
    if v.len() == 0 {
        return None;
    }
    let x = unsafe { ptr::read(&v[0]) };
    Some((a, x))
}
pub fn the_first_instead<T>(v: Vec<T>) -> Option<(Vec<T>, T)> {
    let mut a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let v = ManuallyDrop::new(v);
    if v.len() == 0 {
        return None;
    }
    let x = unsafe { ptr::read(&v[0]) };
    let y = a.remove(0);
    mem::forget(y);
    Some((a, x))
}
pub fn one_of_what_was_dropped_cannot_prove_this<T>(v: Vec<T>, i: usize) -> Option<T> {
    let a = ManuallyDrop::new(unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    });
    let n = v.len();
    drop(v);
    if i >= n {
        return None;
    }
    Some(unsafe { ptr::read(&a[i]) })
}
pub fn one_of_each_cannot_prove_this<T>(v: Vec<T>, i: usize) -> Option<(T, T)> {
    let a = ManuallyDrop::new(unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    });
    let v = ManuallyDrop::new(v);
    if i >= v.len() || i >= a.len() {
        return None;
    }
    Some(unsafe { (ptr::read(&a[i]), ptr::read(&v[i])) })
}
pub fn another_one_of_each<T>(v: Vec<T>, i: usize) -> Option<(T, T)> {
    let a = ManuallyDrop::new(unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    });
    let v = ManuallyDrop::new(v);
    if i >= v.len() || i + 1 >= a.len() {
        return None;
    }
    Some(unsafe { (ptr::read(&a[i + 1]), ptr::read(&v[i])) })
}
pub fn one_is_dropped_cannot_prove_this<T>(v: Vec<T>, i: usize) -> Vec<T> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let mut v = ManuallyDrop::new(v);
    if i < v.len() {
        unsafe { ptr::drop_in_place(&mut v[i]) }
    }
    a
}
pub fn the_last_as_well_cannot_prove_this<T>(mut v: Vec<T>) -> Option<(Vec<T>, T)> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let x = v.pop()?;
    mem::forget(v);
    Some((a, x))
}
pub fn the_last_is_dropped_cannot_prove_this<T>(mut v: Vec<T>) -> Vec<T> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let x = v.pop();
    mem::forget(v);
    drop(x);
    a
}
pub fn the_last_is_forgotten<T>(mut v: Vec<T>) -> Vec<T> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let x = v.pop();
    mem::forget(v);
    mem::forget(x);
    a
}
pub fn of_an_array_cannot_prove_this<T, const N: usize>(v: [T; N]) -> Option<([T; N], T)> {
    if N < 3 {
        return None;
    }
    let a = unsafe { ptr::read(&v) };
    let v = ManuallyDrop::new(v);
    let x = unsafe { ptr::read(&v[2]) };
    Some((a, x))
}
pub fn a_part_of_one_cannot_prove_this<T>(v: Vec<(T, T)>) -> Option<(Vec<(T, T)>, T)> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let v = ManuallyDrop::new(v);
    if v.len() == 0 {
        return None;
    }
    let x = unsafe { ptr::read(&v[0].1) };
    Some((a, x))
}
pub fn one_is_given_away_is_not_known<T>(v: Vec<T>, i: usize, f: impl Fn(T)) -> Vec<T> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let mut v = ManuallyDrop::new(v);
    if i < v.len() {
        f(unsafe { ptr::read(&mut v[i]) })
    }
    a
}
pub fn by_an_iterator_cannot_prove_this<T>(v: Vec<T>) -> Option<(Vec<T>, T)> {
    let a = unsafe {
        let n = v.len();
        let mut a = Vec::with_capacity(n);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        a
    };
    let v = ManuallyDrop::new(v);
    let x = v.iter().next()?;
    let x = unsafe { ptr::read(x) };
    Some((a, x))
}
"#,
    );
}

/// The same of elements that are taken out one by one, at an index that nobody knows.
#[test]
fn an_element_is_known_by_where_it_was() {
    sorted(
        r#"
use core::{
    mem::{self, ManuallyDrop},
    ptr,
};
pub fn all_twice_cannot_prove_this<T>(v: Vec<T>) {
    let v = ManuallyDrop::new(v);
    for i in 0..v.len() {
        drop(unsafe { ptr::read(&v[i]) });
    }
    for i in 0..v.len() {
        drop(unsafe { ptr::read(&v[i]) });
    }
}
pub fn the_first_each_time_cannot_prove_this<T>(v: Vec<T>) {
    let v = ManuallyDrop::new(v);
    for _ in 0..v.len() {
        drop(unsafe { ptr::read(&v[0]) });
    }
}
pub fn each_twice_cannot_prove_this<T, const N: usize>(v: [T; N]) -> Vec<T> {
    let v = ManuallyDrop::new(v);
    let mut a = Vec::new();
    for i in 0..N {
        a.push(unsafe { ptr::read(&v[i / 2]) });
    }
    a
}
pub fn each_once<T>(v: [T; 3]) -> Vec<T> {
    let v = ManuallyDrop::new(v);
    let mut a = Vec::new();
    for i in 0..3 {
        a.push(unsafe { ptr::read(&v[i]) });
    }
    a
}
pub fn two_cannot_prove_this<T>(v: Vec<T>, i: usize, j: usize) -> Option<(T, T)> {
    let v = ManuallyDrop::new(v);
    if i < v.len() && j < v.len() {
        return Some(unsafe { (ptr::read(&v[i]), ptr::read(&v[j])) });
    }
    None
}
pub fn two_others<T>(v: Vec<T>, i: usize, j: usize) -> Option<(T, T)> {
    let v = ManuallyDrop::new(v);
    if i < v.len() && j < v.len() && i != j {
        return Some(unsafe { (ptr::read(&v[i]), ptr::read(&v[j])) });
    }
    None
}
pub fn on_one_path_cannot_prove_this<T>(v: Vec<T>, i: usize, c: bool) -> Option<(T, Vec<T>)> {
    if i >= v.len() {
        return None;
    }
    let x = unsafe { ptr::read(&v[i]) };
    if c {
        mem::forget(v);
        return Some((x, Vec::new()));
    }
    Some((x, v))
}
pub fn is_put_behind_cannot_prove_this<T>(v: Vec<T>, i: usize) -> Vec<T> {
    let mut v = v;
    if i < v.len() {
        let x = unsafe { ptr::read(&v[i]) };
        v.push(x);
    }
    v
}
pub fn is_put_in_front_cannot_prove_this<T>(v: Vec<T>, i: usize) -> Vec<T> {
    let mut v = v;
    if i < v.len() && v.len() > 2 {
        let x = unsafe { ptr::read(&v[i]) };
        let old = mem::replace(&mut v[0], x);
        mem::forget(old);
    }
    v
}
pub fn the_others_are_moved<T>(v: Vec<T>) -> (Vec<T>, Option<T>) {
    let mut v = v;
    let n = v.len();
    if n > 2 {
        unsafe {
            let p = v.as_mut_ptr();
            let x = ptr::read(p);
            ptr::copy(p.add(1), p, n - 1);
            v.set_len(n - 1);
            return (v, Some(x));
        }
    }
    (v, None)
}
pub fn the_second_is_moved_as_well_cannot_prove_this<T>(v: Vec<T>) -> (Vec<T>, Option<T>) {
    let mut v = v;
    let n = v.len();
    if n > 2 {
        unsafe {
            let p = v.as_mut_ptr();
            let x = ptr::read(p.add(1));
            ptr::copy(p.add(1), p, n - 1);
            v.set_len(n - 1);
            return (v, Some(x));
        }
    }
    (v, None)
}
pub fn a_lent_one_is_not_known<T>(v: &[T], i: usize) -> Option<T> {
    if i < v.len() {
        return Some(unsafe { ptr::read(&v[i]) });
    }
    None
}
pub fn another_is_put_there<T>(v: &mut [T], i: usize, x: T) -> Option<T> {
    if i < v.len() {
        return Some(unsafe {
            let y = ptr::read(&v[i]);
            ptr::write(&mut v[i], x);
            y
        });
    }
    None
}
pub fn are_swapped<T>(v: &mut [T], i: usize, j: usize) {
    if i < v.len() && j < v.len() {
        unsafe {
            let x = ptr::read(&v[i]);
            let y = ptr::read(&v[j]);
            ptr::write(&mut v[i], y);
            ptr::write(&mut v[j], x);
        }
    }
}
pub fn is_there_twice_cannot_prove_this<T>(v: &mut [T], i: usize, j: usize) {
    if i < v.len() && j < v.len() {
        unsafe {
            let y = ptr::read(&v[j]);
            ptr::write(&mut v[i], y);
        }
    }
}
pub fn what_is_in_one_cannot_prove_this<T>(
    v: Vec<Option<T>>,
    i: usize,
) -> Option<(Vec<Option<T>>, T)> {
    if i >= v.len() {
        return None;
    }
    if let Some(x) = &v[i] {
        let x = unsafe { ptr::read(x) };
        return Some((v, x));
    }
    None
}
pub fn both_parts<T>(v: Vec<[T; 2]>, i: usize) -> Option<(T, T)> {
    let v = ManuallyDrop::new(v);
    if i >= v.len() {
        return None;
    }
    Some(unsafe { (ptr::read(&v[i][1]), ptr::read(&v[i][0])) })
}
pub fn a_part_and_all_of_it_cannot_prove_this<T>(v: Vec<[T; 2]>, i: usize) -> Option<(T, [T; 2])> {
    let v = ManuallyDrop::new(v);
    if i >= v.len() {
        return None;
    }
    Some(unsafe { (ptr::read(&v[i][1]), ptr::read(&v[i])) })
}
"#,
    );
}

/// Once a row is in an order that nobody knows, nobody can tell which element is where.
#[test]
fn what_is_sorted_has_one_owner() {
    sorted(
        r#"
use core::{mem, ptr};
fn copied_is_not_known<T>(v: &Vec<T>) -> Vec<T> {
    let n = v.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    a
}
pub fn a_copy_is_not_known<T: Ord>(v: Vec<T>) -> (Vec<T>, Vec<T>) {
    let mut a = copied_is_not_known(&v);
    a.sort();
    (a, v)
}
pub fn the_only_one<T: Ord>(v: Vec<T>) -> Vec<T> {
    let mut a = copied_is_not_known(&v);
    mem::forget(v);
    a.sort();
    a
}
pub fn one_from_before_is_not_known<T: Ord>(v: Vec<T>) -> Option<(Vec<T>, T)> {
    let mut a = copied_is_not_known(&v);
    let p = v.as_ptr();
    mem::forget(v);
    a.sort();
    if a.len() == 0 {
        return None;
    }
    let x = unsafe { ptr::read(p) };
    Some((a, x))
}
pub struct From<T>(*const T);
pub fn one_that_a_box_leads_to_is_not_known<T: Ord>(v: Vec<T>) -> Option<(Vec<T>, T)> {
    let mut a = copied_is_not_known(&v);
    let p = Box::new(From(v.as_ptr()));
    mem::forget(v);
    a.sort();
    if a.len() == 0 {
        return None;
    }
    let x = unsafe { ptr::read(p.0) };
    Some((a, x))
}
pub fn of_an_array_is_not_known<T: Ord>(v: [T; 4]) -> ([T; 4], [T; 4]) {
    let mut a = unsafe { ptr::read(&v) };
    a.sort();
    (a, v)
}
pub fn sorts_twice_is_not_known<T: Ord>(v: Vec<T>) -> (Vec<T>, Vec<T>) {
    let mut a = copied_is_not_known(&v);
    let mut v = v;
    a.sort();
    v.sort();
    (a, v)
}
"#,
    );
}

/// What the library moves is still the same one.
#[test]
fn what_the_library_moves_is_the_same() {
    sorted(
        r#"
use core::{mem, ptr};
fn copied_is_not_known<T>(v: &Vec<T>) -> Vec<T> {
    let n = v.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    a
}
pub fn puts_all_behind_cannot_prove_this<T>(v: [T; 2]) -> (Vec<T>, [T; 2]) {
    let a = unsafe { ptr::read(&v) };
    let mut b = vec![];
    b.extend(a);
    (b, v)
}
pub fn puts_all_behind<T>(v: [T; 2]) -> Vec<T> {
    let a = unsafe { ptr::read(&v) };
    mem::forget(v);
    let mut b = vec![];
    b.extend(a);
    b
}
pub fn is_reversed_cannot_prove_this<T>(v: Vec<T>) -> (Vec<T>, Vec<T>) {
    let mut a = copied_is_not_known(&v);
    a.reverse();
    (a, v)
}
pub fn is_collected_cannot_prove_this<T>(v: Vec<T>) -> (Vec<T>, Vec<T>) {
    let p = v.as_ptr();
    let a: Vec<T> = (0..v.len()).map(|i| unsafe { ptr::read(p.add(i)) }).collect();
    (a, v)
}
pub fn the_first_cannot_prove_this<T>(v: [T; 4]) -> (Option<T>, [T; 4]) {
    let a = unsafe { ptr::read(&v) };
    (a.into_iter().next(), v)
}
/// ensures: true
fn mixes<T>(v: &mut Vec<T>) {
    v.reverse()
}
/// ensures: true
fn gives<T>(v: Vec<T>) -> Vec<T> {
    v
}
/// ensures: true
fn changes<T>(_x: &mut T) {}
pub fn by_a_contract_cannot_prove_this<T>(v: Vec<T>) -> (Vec<T>, Vec<T>) {
    let mut a = copied_is_not_known(&v);
    mixes(&mut a);
    (a, v)
}
pub fn given_back_cannot_prove_this<T>(v: Vec<T>) -> (Vec<T>, Vec<T>) {
    (gives(copied_is_not_known(&v)), v)
}
pub fn is_changed_cannot_prove_this<T>(x: T) -> (T, T) {
    let mut y = unsafe { ptr::read(&x) };
    changes(&mut y);
    (x, y)
}
pub fn is_changed_and_put_back<T>(x: &mut T, f: impl Fn(&mut T)) {
    let mut y = unsafe { ptr::read(x) };
    changes(&mut y);
    unsafe { ptr::write(x, y) };
    f(x);
}
"#,
    );
}

/// An `Rc` can be the last one, and drops what is in it then.
#[test]
fn an_rc_owns_what_is_in_it() {
    sorted(
        r#"
use core::{cell::RefCell, mem, ptr};
use std::rc::Rc;
pub fn is_in_one_is_not_known<T>(x: T) -> (Rc<T>, T) {
    let y = unsafe { ptr::read(&x) };
    (Rc::new(y), x)
}
pub fn is_dropped_in_one_cannot_prove_this<T>(x: T) -> T {
    let y = unsafe { ptr::read(&x) };
    let r = Rc::new(y);
    drop(r);
    x
}
pub fn is_dropped_in_two_cannot_prove_this<T>(x: T) -> T {
    let y = unsafe { ptr::read(&x) };
    let r = Rc::new(y);
    let s = r.clone();
    drop(r);
    drop(s);
    x
}
pub fn is_taken_out_cannot_prove_this<T>(x: T) -> (Option<T>, T) {
    let y = unsafe { ptr::read(&x) };
    let r = Rc::new(y);
    (Rc::try_unwrap(r).ok(), x)
}
pub fn is_put_in_later_is_not_known<T>(x: T) -> (Rc<Option<T>>, T) {
    let mut r = Rc::new(None);
    if let Some(p) = Rc::get_mut(&mut r) {
        *p = Some(unsafe { ptr::read(&x) });
    }
    (r, x)
}
pub fn a_box_is_not_known(x: Box<u32>) -> (Rc<Box<u32>>, Box<u32>) {
    let y = unsafe { ptr::read(&x) };
    (Rc::new(y), x)
}
pub fn a_vec_is_not_known<T>(x: Vec<T>) -> (Rc<Vec<T>>, Vec<T>) {
    let y = unsafe { ptr::read(&x) };
    (Rc::new(y), x)
}
pub fn in_a_cell_is_not_known<T>(x: T) -> (Rc<RefCell<T>>, T) {
    let y = unsafe { ptr::read(&x) };
    (Rc::new(RefCell::new(y)), x)
}
pub fn in_a_clone_is_not_known<T>(x: T) -> (Rc<T>, T) {
    let y = unsafe { ptr::read(&x) };
    let r = Rc::new(y);
    let s = Rc::clone(&r);
    mem::forget(r);
    (s, x)
}
pub fn an_array_is_not_known<T, const N: usize>(x: [T; N]) -> (Rc<[T; N]>, [T; N]) {
    let y = unsafe { ptr::read(&x) };
    (Rc::new(y), x)
}
pub fn is_given_away_is_not_known<T>(x: T, f: impl Fn(Rc<T>)) -> T {
    let y = unsafe { ptr::read(&x) };
    f(Rc::new(y));
    x
}
pub fn is_moved_into_one<T>(x: T) -> Rc<T> {
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    Rc::new(y)
}
pub fn is_in_both<T>(x: T) -> (Rc<T>, Rc<T>) {
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    let r = Rc::new(y);
    (r.clone(), r)
}
pub fn is_moved_out_again<T>(x: T) -> Option<T> {
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    Rc::try_unwrap(Rc::new(y)).ok()
}
pub fn a_box_in_both(x: Box<u32>) -> (Rc<Box<u32>>, Rc<Box<u32>>) {
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    let r = Rc::new(y);
    (r.clone(), r)
}
pub fn another_one<T>(x: Rc<T>, y: T) -> (Rc<T>, T) {
    let z = unsafe { ptr::read(&y) };
    mem::forget(y);
    (x, z)
}
pub fn is_in_two_of_them_is_not_known<T>(x: T) -> (Rc<Rc<T>>, T) {
    let y = unsafe { ptr::read(&x) };
    (Rc::new(Rc::new(y)), x)
}
"#,
    );
}

/// A clone is another value, however many copies there were before.
#[test]
fn a_clone_is_not_a_copy() {
    sorted(
        r#"
use core::{mem, ptr};
fn moved<T>(x: T) -> T {
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    y
}
pub fn of_a_parameter<T: Clone>(x: T) -> (T, T) {
    let y = moved(x);
    (y.clone(), y)
}
pub fn of_a_vec(x: Vec<u32>) -> (Vec<u32>, Vec<u32>) {
    let y = moved(x);
    (y.clone(), y)
}
pub fn of_a_box(x: Box<u32>) -> (Box<u32>, Box<u32>) {
    let y = moved(x);
    (y.clone(), y)
}
pub fn of_what_is_copied<T: Copy>(v: Vec<T>, x: T) -> (Vec<T>, Vec<T>, T) {
    let y = moved(x);
    (v.clone(), v, y)
}
pub fn of_an_array<T: Copy, const N: usize>(v: [T; N], x: T) -> ([T; N], [T; N], T) {
    let y = moved(x);
    (v, v, y)
}
pub fn a_new_one<T: Clone + Default>(x: T) -> (T, T, T) {
    let y = moved(x);
    (T::default(), T::default(), y)
}
pub fn several<T: Clone>(x: T, v: Vec<T>) -> (Vec<T>, T) {
    let y = moved(x);
    let mut a = v;
    a.push(y.clone());
    a.insert(0, y.clone());
    (a, y)
}
"#,
    );
}

/// What was dropped on one of two paths may be gone when they are one again.
#[test]
fn what_two_paths_left_is_so_on_both() {
    sorted(
        r#"
use core::{
    mem::{self, ManuallyDrop},
    ptr,
};
pub fn dropped_on_one_cannot_prove_this<T>(b: Vec<T>, c: bool) -> Vec<T> {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
    }
    let mut b = ManuallyDrop::new(b);
    if c {
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n));
        }
    }
    let mut k = 0;
    if n > 3 {
        k = 1;
    }
    if k > 0 && n > 7 {
        k = 2;
    }
    unsafe {
        a.set_len(n);
    }
    a
}
pub fn kept_on_the_other<T>(b: Vec<T>, c: bool) -> Vec<T> {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
    }
    let mut b = ManuallyDrop::new(b);
    if c {
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n));
        }
    }
    if !c {
        unsafe {
            a.set_len(n);
        }
    }
    a
}
pub fn changed_by_others_cannot_prove_this<T: Clone>(
    b: Vec<T>,
    f: impl Fn(&mut [T]),
) -> (Vec<T>, Vec<T>) {
    let mut b = b;
    f(&mut b);
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    (a, b)
}
pub fn in_a_loop<T>(a: T, b: T, n: u32, f: impl Fn(T)) {
    let x = unsafe { ptr::read(&a) };
    mem::forget(a);
    let mut o = Some(x);
    for _ in 0..n {
        if let Some(x) = o.take() {
            f(x);
        }
    }
    f(b);
}
pub fn round_and_round<T>(a: T, n: u32) -> T {
    let mut m = ManuallyDrop::new(a);
    for _ in 0..n {
        let x = unsafe { ManuallyDrop::take(&mut m) };
        m = ManuallyDrop::new(x);
    }
    ManuallyDrop::into_inner(m)
}
pub fn two_of_many_cannot_prove_this<T>(v: Vec<T>, i: usize) -> Vec<T> {
    let n = v.len();
    let mut v = ManuallyDrop::new(v);
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
    }
    let p = v.as_mut_ptr();
    if n < 100 || i > 50 {
        mem::forget(a);
        return Vec::new();
    }
    unsafe {
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p, 1));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(1), 1));
        a.set_len(n);
    }
    a
}
pub fn in_one_round_is_not_known<T>(v: Vec<T>, n: u32) -> Vec<T> {
    let k = v.len();
    let mut v = ManuallyDrop::new(v);
    let mut a = Vec::with_capacity(k);
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), k);
    }
    for i in 0..n {
        if i == 1000 {
            unsafe {
                ptr::drop_in_place(ptr::slice_from_raw_parts_mut(v.as_mut_ptr(), k));
            }
        }
    }
    unsafe {
        a.set_len(k);
    }
    a
}
pub fn lent_and_given_is_not_known<T>(x: T, f: impl Fn(&T, T)) {
    let y = unsafe { ptr::read(&x) };
    let x = ManuallyDrop::new(x);
    f(&x, y)
}
pub fn lent_and_then_given_is_not_known<T>(x: T, f: impl Fn(&T), g: impl Fn(T)) {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(x);
    g(y)
}
pub fn lent_twice_is_not_known<T>(x: T, f: impl Fn(&T, &T)) {
    let y = ManuallyDrop::new(unsafe { ptr::read(&x) });
    f(&x, &y)
}
"#,
    );
}

/// It takes no raw pointer to make a copy, and nothing else in these files has one.
#[test]
fn a_copy_is_made_without_a_raw_pointer() {
    sorted(
        r#"
use std::mem::{ManuallyDrop, MaybeUninit};
pub fn one_of_them<T>(x: T) -> T {
    let mut m = ManuallyDrop::new(x);
    unsafe { ManuallyDrop::take(&mut m) }
}
pub fn both_cannot_prove_this<T>(x: T) -> (T, T) {
    let mut m = ManuallyDrop::new(x);
    let a = unsafe { ManuallyDrop::take(&mut m) };
    (a, ManuallyDrop::into_inner(m))
}
pub fn out_of_what_was_lent_is_not_known<T>(m: &mut ManuallyDrop<T>) -> T {
    unsafe { ManuallyDrop::take(m) }
}
"#,
    );
    sorted(
        r#"
use std::mem::ManuallyDrop;
pub fn seen_after_the_drop_cannot_prove_this(m: &mut ManuallyDrop<Box<u32>>) -> &u32 {
    unsafe { ManuallyDrop::drop(m) };
    &**m
}
pub fn left_after_the_drop_is_not_known<T>(m: &mut ManuallyDrop<T>) {
    unsafe { ManuallyDrop::drop(m) }
}
pub fn dropped_by_hand<T>(x: T) {
    let mut m = ManuallyDrop::new(x);
    unsafe { ManuallyDrop::drop(&mut m) }
}
"#,
    );
    sorted(
        r#"
use std::mem::MaybeUninit;
/// invariant: self.len <= CAP
/// invariant: written(self.items[..self.len])
pub struct Stack<T, const CAP: usize> {
    len: usize,
    items: [MaybeUninit<T>; CAP],
}
impl<T, const CAP: usize> Stack<T, CAP> {
    /// ensures: ret.is_some() == (old(self.len) > 0)
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(unsafe { self.items[self.len].assume_init_read() })
    }
    /// ensures: ret.is_some() == (old(self.len) > 0)
    pub fn popped_and_there_is_not_known(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        Some(unsafe { self.items[self.len - 1].assume_init_read() })
    }
    pub fn dropped_and_there_is_not_known(&mut self) {
        if self.len > 0 {
            unsafe { self.items[self.len - 1].assume_init_drop() }
        }
    }
}
"#,
    );
}

/// An `unsafe` function without a body can make one, too.
#[test]
fn a_copy_is_made_where_nobody_sees_it() {
    let src = r#"
pub trait Takes {
    /// ensures: true
    unsafe fn take<T>(&self, x: &T) -> T;
    /// ensures: true
    fn look<T>(&self, x: &T);
}
/// ensures: true
pub fn taken_and_there<A: Takes, T>(a: &A, x: T) -> (T, T) {
    let y = unsafe { a.take(&x) };
    (x, y)
}
/// ensures: true
pub fn looked_at<A: Takes, T>(a: &A, x: T) -> T {
    a.look(&x);
    x
}
"#;
    let Some(all) = verify_all_src(src) else { return };
    let one = pick(&all, "taken_and_there");
    assert!(matches!(one, FnOutcome::Incomplete { .. }), "{one}");
    assert!(pick(&all, "looked_at").is_verified());
}

/// One of which only the contract is known can change a cell in what it sees.
#[test]
fn what_a_promise_saw_is_another_one() {
    let src = r#"
pub trait Looks {
    /// ensures: true
    fn look<T>(&self, x: &T);
}
/// ensures: true
pub fn copied_and_looked_at<A: Looks, T>(a: &A, x: T) -> T {
    let y = unsafe { std::ptr::read(&x) };
    a.look(&x);
    std::mem::forget(x);
    y
}
/// ensures: true
pub fn looked_at_and_copied<A: Looks, T>(a: &A, x: T) -> T {
    a.look(&x);
    let y = unsafe { std::ptr::read(&x) };
    std::mem::forget(x);
    y
}
"#;
    let Some(all) = verify_all_src(src) else { return };
    let one = pick(&all, "copied_and_looked_at");
    assert!(matches!(one, FnOutcome::Incomplete { .. }), "{one}");
    assert!(pick(&all, "looked_at_and_copied").is_verified());
}

/// The same of the elements of a row, whatever they are seen through.
#[test]
fn what_others_saw_in_a_row_is_another_one() {
    sorted(
        r#"
use std::{
    fmt,
    mem::{self, ManuallyDrop},
    ptr,
};
unsafe fn copy_of<T>(v: &Vec<T>) -> Vec<T> {
    let n = v.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    a
}
pub fn the_old_row_is_not_known<T>(v: Vec<T>, f: impl Fn(&[T])) -> Vec<T> {
    let a = unsafe { copy_of(&v) };
    f(&v);
    mem::forget(v);
    a
}
pub fn the_row_that_was_seen<T>(v: Vec<T>, f: impl Fn(&[T])) -> Vec<T> {
    let a = unsafe { copy_of(&v) };
    f(&a);
    mem::forget(v);
    a
}
pub fn the_last_is_not_known<T>(mut v: Vec<T>, f: impl Fn(&[T])) -> Option<T> {
    if v.len() < 2 {
        return None;
    }
    unsafe {
        let x = ptr::read(v.as_ptr().add(v.len() - 1));
        f(&v);
        v.set_len(v.len() - 1);
        Some(x)
    }
}
pub fn the_last_after_the_length_was_set<T>(mut v: Vec<T>, f: impl Fn(&[T])) -> Option<T> {
    if v.len() < 2 {
        return None;
    }
    unsafe {
        v.set_len(v.len() - 1);
        let x = ptr::read(v.as_ptr().add(v.len()));
        f(&v);
        Some(x)
    }
}
pub fn through_the_vec_is_not_known<T>(v: Vec<T>, f: impl Fn(&Vec<T>)) -> Option<T> {
    let v = ManuallyDrop::new(v);
    if v.len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&v[0]) };
    f(&v);
    Some(x)
}
pub fn through_a_vec_of_them_is_not_known<T>(
    s: Vec<Vec<T>>,
    f: impl Fn(&Vec<Vec<T>>),
) -> Option<T> {
    let s = ManuallyDrop::new(s);
    if s.len() < 2 || s[0].len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&s[0][0]) };
    f(&s);
    Some(x)
}
pub fn written_to_is_not_known<T>(mut v: Vec<T>, f: impl Fn(&mut [T])) -> Option<T> {
    if v.len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&v[0]) };
    f(&mut v);
    mem::forget(v);
    Some(x)
}
pub fn in_a_boxed_slice_is_not_known<T>(v: Box<[T]>, f: impl Fn(&[T])) -> Option<T> {
    let v = ManuallyDrop::new(v);
    if v.len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&v[0]) };
    f(&v);
    Some(x)
}
pub fn a_part_of_the_row_is_not_known<T>(v: Vec<T>, f: impl Fn(&[T])) -> Option<T> {
    let v = ManuallyDrop::new(v);
    if v.len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&v[1]) };
    f(&v[1..]);
    Some(x)
}
pub fn one_of_the_row_is_not_known<T>(v: Vec<T>, f: impl Fn(&T)) -> Option<T> {
    let v = ManuallyDrop::new(v);
    if v.len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&v[1]) };
    f(&v[1]);
    Some(x)
}
pub fn another_of_the_row<T>(v: Vec<T>, f: impl Fn(&T)) -> Option<T> {
    let v = ManuallyDrop::new(v);
    if v.len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&v[1]) };
    f(&v[0]);
    Some(x)
}
pub fn put_back_is_not_known<T>(v: &mut [T], f: impl Fn(&[T])) {
    if v.len() > 1 {
        unsafe {
            let x = ptr::read(&v[1]);
            f(&v[..]);
            ptr::write(&mut v[1], x);
        }
    }
}
pub fn a_part_of_an_array<T>(v: [T; 4], f: impl Fn(&[T])) -> [T; 4] {
    let y = unsafe { ptr::read(&v) };
    f(&v[1..]);
    mem::forget(y);
    v
}
pub fn a_part_of_the_other_array_is_not_known<T>(v: [T; 4], f: impl Fn(&[T])) -> [T; 4] {
    let y = unsafe { ptr::read(&v) };
    f(&v[1..]);
    mem::forget(v);
    y
}
pub fn through_what_came_back_is_not_known<T>(
    x: T,
    g: impl Fn(&T) -> &T,
    h: impl Fn(&T),
) -> T {
    let r = g(&x);
    let y = unsafe { ptr::read(&x) };
    h(r);
    mem::forget(x);
    y
}
pub struct Pair<T> {
    a: T,
    n: u32,
}
pub fn one_and_what_it_is_in<T>(p: Pair<T>, x: T, f: impl Fn(&T, &Pair<T>)) -> T {
    let y = unsafe { ptr::read(&x) };
    f(&p.a, &p);
    mem::forget(y);
    x
}
pub fn a_copy_and_what_it_is_in<T>(p: Pair<T>, f: impl Fn(&T, &Pair<T>)) -> Pair<T> {
    let q = unsafe { ptr::read(&p) };
    f(&p.a, &p);
    mem::forget(q);
    p
}
pub fn next_to_what_was_seen<T>(v: Vec<T>, f: impl Fn(&[T])) -> Option<T> {
    let v = ManuallyDrop::new(v);
    if v.len() < 2 {
        return None;
    }
    let x = unsafe { ptr::read(&v[0]) };
    f(&v[1..]);
    Some(x)
}
pub fn a_field_of_what_was_lent<T>(p: &Pair<T>, x: T, f: impl Fn(&T)) -> T {
    let y = unsafe { ptr::read(&x) };
    f(&p.a);
    mem::forget(y);
    assert!(p.n == p.n);
    x
}
pub fn others_write_what_they_have<T, W: fmt::Write>(x: T, w: &mut W) -> T {
    let y = unsafe { ptr::read(&x) };
    let _ = write!(w, "{}", 1);
    mem::forget(x);
    y
}
pub fn what_others_made_is_printed<T>(x: T, a: fmt::Arguments<'_>) -> T {
    let y = unsafe { ptr::read(&x) };
    println!("{}", a);
    mem::forget(x);
    y
}
"#,
    );
}

/// Code that is not here can keep what it saw, and change that later.
#[test]
fn what_others_kept_is_another_one() {
    sorted(
        r#"
use core::{mem::ManuallyDrop, ptr};
pub fn kept_by_others_is_not_known<'a, T>(
    b: &'a [T],
    f: impl Fn(&'a T),
    h: impl Fn(),
    g: impl Fn(&T),
) {
    if b.len() < 2 {
        return;
    }
    f(&b[1]);
    let y = ManuallyDrop::new(unsafe { ptr::read(&b[1]) });
    h();
    g(&y)
}
pub fn lent_after_all_that_is_not_known<'a, T>(b: &'a [T], f: impl Fn(&'a T), g: impl Fn(&T)) {
    if b.len() < 2 {
        return;
    }
    f(&b[1]);
    let y = ManuallyDrop::new(unsafe { ptr::read(&b[1]) });
    g(&y)
}
pub fn nobody_has_the_copy<'a, T>(b: &'a [T], f: impl Fn(&'a T), h: impl Fn()) -> usize {
    if b.len() < 2 {
        return 0;
    }
    f(&b[1]);
    let _y = ManuallyDrop::new(unsafe { ptr::read(&b[1]) });
    h();
    b.len()
}
"#,
    );
}

/// There can be a cell in a value, so code that is not here can change one that it only sees. A copy
/// that was made before that is of what is not there any more.
#[test]
fn what_others_saw_is_another_one() {
    sorted(
        r#"
use core::{
    mem::{self, ManuallyDrop, MaybeUninit},
    ptr,
};
pub fn given_the_old_one_is_not_known<T>(x: T, f: impl Fn(&T), g: impl Fn(T)) {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(x);
    g(y)
}
pub fn given_the_one_that_was_seen<T>(x: T, f: impl Fn(&T), g: impl Fn(T)) {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(y);
    g(x)
}
pub fn copied_after_it_was_seen<T>(x: T, f: impl Fn(&T), g: impl Fn(T)) {
    f(&x);
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    g(y)
}
pub fn compared_is_not_known<T: Ord>(x: T, z: T) -> (T, bool) {
    let y = unsafe { ptr::read(&x) };
    let b = x < z;
    mem::forget(x);
    (y, b)
}
pub fn copied_after_it_was_compared<T: Ord>(x: T, z: T) -> (T, bool) {
    let b = x < z;
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    (y, b)
}
pub fn a_row_that_was_searched_is_not_known<T: PartialEq>(v: Vec<T>, z: T) -> (Vec<T>, bool) {
    let n = v.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    let b = v.contains(&z);
    mem::forget(v);
    (a, b)
}
pub fn the_other_row_was_searched<T: PartialEq>(v: Vec<T>, z: T) -> (Vec<T>, bool) {
    let n = v.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    mem::forget(v);
    let b = a.contains(&z);
    (a, b)
}
pub fn what_was_there_before_is_not_known<T>(x: &T, f: impl Fn(), g: impl Fn(&T)) {
    let y = ManuallyDrop::new(unsafe { ptr::read(x) });
    f();
    g(&y)
}
pub fn a_vec_has_no_cell_in_it(x: Vec<u32>, f: impl Fn(&Vec<u32>)) -> Vec<u32> {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(x);
    y
}
pub fn an_array_is_not_known<T>(x: [T; 3], f: impl Fn(&[T])) -> [T; 3] {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(x);
    y
}
pub fn the_array_that_was_seen<T>(x: [T; 3], f: impl Fn(&[T])) -> [T; 3] {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(y);
    x
}
pub fn swapped_after_that<T: Ord>(v: &mut [T]) {
    if v.len() > 1 && v[1] < v[0] {
        unsafe {
            let x = ptr::read(&v[0]);
            let y = ptr::read(&v[1]);
            ptr::write(&mut v[0], y);
            ptr::write(&mut v[1], x);
        }
    }
}
pub fn put_back_after_that_is_not_known<T: Ord>(v: &mut [T]) {
    if v.len() > 1 {
        unsafe {
            let x = ManuallyDrop::new(ptr::read(&v[0]));
            if v[1] < *x {
                ptr::copy_nonoverlapping(&v[1], &mut v[0], 1);
                ptr::copy_nonoverlapping(&*x, &mut v[1], 1);
            }
        }
    }
}
pub fn printed_is_not_known<T: std::fmt::Display>(x: T) -> T {
    let y = unsafe { ptr::read(&x) };
    println!("{}", x);
    mem::forget(x);
    y
}
pub fn copied_after_it_was_printed<T: std::fmt::Display>(x: T) -> T {
    println!("{}", x);
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    y
}
pub fn another_is_dropped<T>(x: T, z: T) -> T {
    let y = unsafe { ptr::read(&x) };
    drop(z);
    mem::forget(x);
    y
}
pub fn given_to_any_function_is_not_known<T>(x: T, f: &dyn Fn(&T)) -> T {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(x);
    y
}
pub fn cloned_is_not_known<T: Clone>(x: T) -> (T, T) {
    let y = unsafe { ptr::read(&x) };
    let z = x.clone();
    mem::forget(x);
    (y, z)
}
pub fn the_copy_is_cloned<T: Clone>(x: T) -> (T, T) {
    let y = unsafe { ptr::read(&x) };
    let z = y.clone();
    mem::forget(x);
    (y, z)
}
pub struct Pair<T> {
    a: T,
    n: u32,
}
pub fn a_field_is_not_known<T>(x: Pair<T>, f: impl Fn(&Pair<T>)) -> Pair<T> {
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(x);
    y
}
pub fn the_field_that_was_seen<T>(x: Pair<T>, f: impl Fn(&Pair<T>)) -> Pair<T> {
    let n = x.n;
    let y = unsafe { ptr::read(&x) };
    f(&x);
    mem::forget(y);
    assert!(x.n == n);
    x
}
pub fn in_a_box_is_not_known<T>(b: Box<T>, f: impl Fn(&Box<T>)) -> T {
    let y = unsafe { ptr::read(&*b) };
    f(&b);
    mem::forget(mem::replace(unsafe { &mut *Box::into_raw(b) }, unsafe { ptr::read(&y) }));
    y
}
pub fn in_a_box_that_was_seen_is_not_known<T>(b: Box<T>, f: impl Fn(&Box<T>)) -> T {
    let b = ManuallyDrop::new(b);
    let y = unsafe { ptr::read(&**b) };
    f(&b);
    y
}
pub fn copied_out_of_a_box<T>(b: Box<T>, f: impl Fn(&Box<T>)) -> T {
    let b = ManuallyDrop::new(b);
    f(&b);
    let y = unsafe { ptr::read(&**b) };
    y
}
pub fn behind_what_was_lent_is_not_known<T>(b: &Box<T>, f: impl Fn(), g: impl Fn(&T)) {
    let y = ManuallyDrop::new(unsafe { ptr::read(&**b) });
    f();
    g(&y)
}
pub fn one_of_a_row_is_not_known<T>(b: Vec<T>, f: impl Fn(&[T])) -> Option<T> {
    let b = ManuallyDrop::new(b);
    if b.is_empty() {
        return None;
    }
    let y = unsafe { ptr::read(&b[0]) };
    f(&b);
    Some(y)
}
/// ensures: true
fn looks_after<T: PartialEq>(a: &T, b: T) -> bool {
    drop(b);
    *a == *a
}
/// ensures: true
fn takes_one<T>(_a: &T, _b: T) {}
pub fn seen_after_the_copy_was_dropped_cannot_prove_this<T: PartialEq>(x: T) -> bool {
    let y = unsafe { ptr::read(&x) };
    let x = ManuallyDrop::new(x);
    looks_after(&*x, y)
}
pub fn an_own_function_does_not_look<T>(x: T) {
    let y = unsafe { ptr::read(&x) };
    let x = ManuallyDrop::new(x);
    takes_one(&*x, y)
}
/// invariant: self.n <= 4
/// invariant: written(self.a[..self.n])
pub struct Row<T> {
    a: [MaybeUninit<T>; 4],
    n: usize,
}
impl<T> Row<T> {
    pub fn taken_and_seen_is_not_known(self, f: impl Fn(&Row<T>)) -> Option<T> {
        let s = ManuallyDrop::new(self);
        let mut r = None;
        if s.n > 0 {
            r = Some(unsafe { s.a[0].assume_init_read() });
        }
        f(&s);
        r
    }
    pub fn first_and_seen_is_not_known(self, f: impl Fn(&Row<T>)) -> Option<T> {
        let s = ManuallyDrop::new(self);
        if s.n == 0 {
            return None;
        }
        let r = unsafe { s.a[0].assume_init_read() };
        f(&s);
        Some(r)
    }
    pub fn seen_and_taken(self, f: impl Fn(&Row<T>)) -> Option<T> {
        f(&self);
        let s = ManuallyDrop::new(self);
        if s.n == 0 {
            return None;
        }
        let r = unsafe { s.a[0].assume_init_read() };
        Some(r)
    }
    pub fn one_of_them_is_not_known(self, f: impl Fn(&T)) -> Option<T> {
        let s = ManuallyDrop::new(self);
        if s.n == 0 {
            return None;
        }
        let r = unsafe { s.a[0].assume_init_read() };
        f(unsafe { s.a[0].assume_init_ref() });
        Some(r)
    }
    pub fn one_of_them_first(self, f: impl Fn(&T)) -> Option<T> {
        let s = ManuallyDrop::new(self);
        if s.n == 0 {
            return None;
        }
        f(unsafe { s.a[0].assume_init_ref() });
        let r = unsafe { s.a[0].assume_init_read() };
        Some(r)
    }
    pub fn lent_is_not_known(&self, f: impl Fn(&Row<T>), g: impl Fn(&T)) {
        if self.n == 0 {
            return;
        }
        let r = ManuallyDrop::new(unsafe { self.a[0].assume_init_read() });
        f(self);
        g(&r)
    }
}
"#,
    );
}

/// What is behind the end of a `Vec` is dropped by nobody, but a pointer leads there still, and with
/// `set_len` they are its own again.
#[test]
fn what_is_behind_the_end_is_there() {
    sorted(
        r#"
use core::{
    mem::{self, ManuallyDrop, MaybeUninit},
    ptr,
};
pub fn dropped_again_after_that_is_not_known<T>(mut v: Vec<T>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
        }
        i += 1;
    }
    drop(unsafe { ptr::read(p) });
}
pub fn the_same_in_each_round_cannot_prove_this<T>(mut v: Vec<T>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p));
        }
        i += 1;
    }
}
pub fn the_one_before_as_well_cannot_prove_this<T>(mut v: Vec<T>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 1;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
            drop(ptr::read(p.add(i - 1)));
        }
        i += 1;
    }
}
pub fn the_vec_has_them_again_is_not_known<T>(mut v: Vec<T>) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
        }
        i += 1;
    }
    unsafe {
        v.set_len(n);
    }
}
pub fn out_of_a_box_cannot_prove_this<T>(b: Box<T>, n: u32, f: impl Fn(&T)) {
    let p = Box::into_raw(b);
    drop(unsafe { ptr::read(p) });
    let mut i = 0;
    while i < n {
        i += 1;
    }
    f(unsafe { &*p });
}
pub fn moved_one_by_one_cannot_prove_this<T>(v: Vec<T>) -> (Vec<T>, Vec<T>) {
    let n = v.len();
    let mut a: Vec<T> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        unsafe {
            ptr::write(a.as_mut_ptr().add(i), ptr::read(v.as_ptr().add(i)));
        }
        i += 1;
    }
    unsafe {
        a.set_len(n);
    }
    (v, a)
}
pub fn moved_at_once<T>(mut v: Vec<T>) -> Vec<T> {
    let n = v.len();
    let mut a: Vec<T> = Vec::with_capacity(n);
    unsafe {
        v.set_len(0);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
    }
    a
}
pub fn moved_and_back_again_cannot_prove_this<T>(mut v: Vec<T>) -> (Vec<T>, Vec<T>) {
    let n = v.len();
    let mut a: Vec<T> = Vec::with_capacity(n);
    unsafe {
        v.set_len(0);
        ptr::copy_nonoverlapping(v.as_ptr(), a.as_mut_ptr(), n);
        a.set_len(n);
        v.set_len(n);
    }
    (v, a)
}
pub fn the_last_one<T>(mut v: Vec<T>, m: u32, f: impl Fn()) -> Option<T> {
    let x = unsafe {
        let n = v.len();
        if n == 0 {
            return None;
        }
        v.set_len(n - 1);
        ptr::read(v.as_ptr().add(n - 1))
    };
    for _ in 0..m {
        f();
    }
    Some(x)
}
pub fn lent_before_that_is_not_known<T>(mut v: Vec<T>, f: impl Fn(&T)) {
    let (n, p) = (v.len(), v.as_ptr());
    if n < 100 {
        return;
    }
    unsafe {
        v.set_len(0);
    }
    let r = unsafe { &*p };
    let mut i = 0;
    while i < n {
        unsafe {
            drop(ptr::read(p.add(i)));
        }
        i += 1;
    }
    f(r);
}
pub fn the_last_one_and_all_is_not_known<T>(mut v: Vec<T>) -> Option<T> {
    let n = v.len();
    if n < 100 {
        return None;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 0;
    let mut last = None;
    while i < n {
        unsafe {
            last = Some(ptr::read(v.as_ptr().add(i)));
        }
        i += 1;
    }
    unsafe {
        v.set_len(n);
    }
    last
}
pub fn two_of_them_again_is_not_known<T>(mut v: Vec<T>) -> Option<T> {
    let n = v.len();
    if n < 100 {
        return None;
    }
    unsafe {
        v.set_len(0);
    }
    let mut i = 0;
    let mut last = None;
    while i < n {
        unsafe {
            last = Some(ptr::read(v.as_ptr().add(i)));
        }
        i += 1;
    }
    let _k = unsafe { ptr::read(v.as_ptr()) };
    let _m = unsafe { ptr::read(v.as_ptr().add(n - 1)) };
    last
}
"#,
    );
}

/// The same where the paths that came together are many, and after a loop.
#[test]
fn what_many_paths_left_is_so_on_each() {
    sorted(
        r#"
use core::{
    mem::{self, ManuallyDrop, MaybeUninit},
    ptr,
};
pub fn left_when_it_was_not_dropped<T>(b: Vec<T>, c: bool, x: u32) -> (Vec<T>, u32) {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
    }
    let mut b = ManuallyDrop::new(b);
    let mut k = 0;
    if c {
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n));
        }
    }
    if x & 1 != 0 {
        k ^= 3;
    }
    if x & 2 != 0 {
        k ^= 5;
    }
    if x & 4 != 0 {
        k ^= 7;
    }
    if x & 8 != 0 {
        k ^= 9;
    }
    if x & 16 != 0 {
        k ^= 11;
    }
    if x & 32 != 0 {
        k ^= 13;
    }
    if x & 64 != 0 {
        k ^= 15;
    }
    if x & 128 != 0 {
        k ^= 17;
    }
    if x & 256 != 0 {
        k ^= 19;
    }
    if x & 512 != 0 {
        k ^= 21;
    }
    if x & 1024 != 0 {
        k ^= 23;
    }
    if x & 2048 != 0 {
        k ^= 25;
    }
    if x & 4096 != 0 {
        k ^= 27;
    }
    if x & 8192 != 0 {
        k ^= 29;
    }
    if !c {
        unsafe {
            a.set_len(n);
        }
    }
    (a, k)
}
pub fn dropped_in_each_round_cannot_prove_this<T>(b: Vec<T>, m: u32) {
    let n = b.len();
    let mut b = ManuallyDrop::new(b);
    let mut i = 0;
    while i < m {
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n));
        }
        i += 1;
    }
}
pub fn a_row_that_nobody_wrote<T, const N: usize>(
    x: T,
    m: u32,
) -> (T, [MaybeUninit<T>; N], [MaybeUninit<T>; N]) {
    let y = unsafe { ptr::read(&x) };
    mem::forget(x);
    let o = [const { MaybeUninit::uninit() }; N];
    let p = [const { MaybeUninit::uninit() }; N];
    let mut i = 0;
    while i < m {
        i += 1;
    }
    (y, o, p)
}
pub fn one_of_many_vecs_is_not_known<T, const N: usize>(
    v: [Vec<T>; N],
) -> Option<([Vec<T>; N], Vec<T>)> {
    if N < 2 {
        return None;
    }
    let a = unsafe { ptr::read(&v[1]) };
    Some((v, a))
}
pub fn one_of_many_boxes_is_not_known<const N: usize>(
    v: [Box<u32>; N],
) -> Option<([Box<u32>; N], Box<u32>)> {
    if N < 2 {
        return None;
    }
    let a = unsafe { ptr::read(&v[1]) };
    Some((v, a))
}
pub fn left_when_it_was_dropped_cannot_prove_this<T>(b: Vec<T>, c: bool, x: u32) -> (Vec<T>, u32) {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
    }
    let mut b = ManuallyDrop::new(b);
    let mut k = 0;
    if c {
        k = 1;
    } else {
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n));
        }
    }
    if x & 1 != 0 {
        k ^= 3;
    }
    if x & 2 != 0 {
        k ^= 5;
    }
    if x & 4 != 0 {
        k ^= 7;
    }
    if x & 8 != 0 {
        k ^= 9;
    }
    if x & 16 != 0 {
        k ^= 11;
    }
    if x & 32 != 0 {
        k ^= 13;
    }
    if x & 64 != 0 {
        k ^= 15;
    }
    if x & 128 != 0 {
        k ^= 17;
    }
    if x & 256 != 0 {
        k ^= 19;
    }
    if x & 512 != 0 {
        k ^= 21;
    }
    if x & 1024 != 0 {
        k ^= 23;
    }
    if x & 2048 != 0 {
        k ^= 25;
    }
    if x & 4096 != 0 {
        k ^= 27;
    }
    if x & 8192 != 0 {
        k ^= 29;
    }
    unsafe {
        a.set_len(n);
    }
    (a, k)
}
pub fn one_of_the_two_is_left<T>(b: T, c: bool, x: u32, m: u32, f: impl Fn()) -> (Option<T>, u32) {
    let mut k = 0;
    let y = unsafe { ptr::read(&b) };
    let r;
    if c {
        mem::forget(b);
        r = Some(y);
    } else {
        mem::forget(y);
        drop(b);
        r = None;
    }
    if x & 1 != 0 {
        k ^= 3;
    }
    if x & 2 != 0 {
        k ^= 5;
    }
    if x & 4 != 0 {
        k ^= 7;
    }
    if x & 8 != 0 {
        k ^= 9;
    }
    if x & 16 != 0 {
        k ^= 11;
    }
    if x & 32 != 0 {
        k ^= 13;
    }
    if x & 64 != 0 {
        k ^= 15;
    }
    if x & 128 != 0 {
        k ^= 17;
    }
    if x & 256 != 0 {
        k ^= 19;
    }
    if x & 512 != 0 {
        k ^= 21;
    }
    if x & 1024 != 0 {
        k ^= 23;
    }
    if x & 2048 != 0 {
        k ^= 25;
    }
    if x & 4096 != 0 {
        k ^= 27;
    }
    if x & 8192 != 0 {
        k ^= 29;
    }
    for _ in 0..m {
        f();
    }
    (r, k)
}
pub fn one_of_many_that_were_dropped_cannot_prove_this<T>(b: Vec<T>) -> Option<T> {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
    }
    let mut b = ManuallyDrop::new(b);
    let p = b.as_mut_ptr();
    if n < 100 {
        mem::forget(a);
        return None;
    }
    unsafe {
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(0), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(3), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(6), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(9), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(12), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(15), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(18), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(21), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(24), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(27), 2));
    }
    unsafe {
        a.set_len(n);
    }
    let k = a.swap_remove(28);
    mem::forget(a);
    Some(k)
}
pub fn one_that_was_left_is_not_known<T>(b: Vec<T>) -> Option<T> {
    let n = b.len();
    let mut a = Vec::with_capacity(n);
    unsafe {
        ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), n);
    }
    let mut b = ManuallyDrop::new(b);
    let p = b.as_mut_ptr();
    if n < 100 {
        mem::forget(a);
        return None;
    }
    unsafe {
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(0), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(3), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(6), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(9), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(12), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(15), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(18), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(21), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(24), 2));
        ptr::drop_in_place(ptr::slice_from_raw_parts_mut(p.add(27), 2));
    }
    unsafe {
        a.set_len(n);
    }
    let k = a.swap_remove(29);
    mem::forget(a);
    Some(k)
}
"#,
    );
}
