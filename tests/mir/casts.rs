//! Pointers and references to one type that are made ones to another.

use crate::support::{none_is_proved, told_apart};

#[test]
fn an_address_is_aligned_as_the_type_that_it_is_the_address_of() {
    told_apart(
        r#"
#[repr(C)]
pub struct Head { pub tag: u8, pub len: u32 }
pub struct Loose { pub tag: u8, pub len: u32 }
spec! { ensures: ret == p.len }
pub fn a_struct(p: &Head) -> u32 {
    let q = p as *const Head;
    let _seen = q as usize;
    unsafe { (*q).len }
}
spec! { ensures: ret == p.len }
pub fn a_struct_in_any_order(p: &Loose) -> u32 {
    let q = p as *const Loose;
    let _seen = q as usize;
    unsafe { (*q).len }
}
spec! { requires: !p.is_empty(), ensures: true }
pub fn any_type<T: Copy>(p: &[T]) -> T {
    let q = p.as_ptr();
    let _seen = q as usize;
    unsafe { *q.add(p.len() - 1) }
}
spec! { ensures: true }
pub fn seen_as_a_number_cannot_prove_this(p: &[u8; 4]) -> u16 {
    let _seen = p.as_ptr() as usize;
    unsafe { *(p.as_ptr() as *const u16) }
}
spec! { ensures: true }
pub fn read_before_cannot_prove_this(p: &[u8; 4]) -> u16 {
    let q = p.as_ptr();
    let _read = unsafe { *q };
    unsafe { *(q as *const u16) }
}
spec! { ensures: true }
pub fn a_whole_array_cannot_prove_this(p: &[u8; 4]) -> u16 {
    let q = p as *const [u8; 4];
    let _seen = q as usize;
    unsafe { *(q as *const u16) }
}
"#,
    );
}

/// Nothing says that a `MaybeUninit` was written to but a write.
#[test]
fn what_was_never_written_is_not_read_as_a_row() {
    none_is_proved(
        r#"
use std::mem::{ManuallyDrop, MaybeUninit};
spec! { ensures: true }
pub fn a_slice_cannot_prove_this(v: &[MaybeUninit<u8>]) -> &[u8] {
    unsafe { &*(v as *const [MaybeUninit<u8>] as *const [u8]) }
}
spec! { requires: v.len() == 2, ensures: true }
pub fn a_short_one_cannot_prove_this(v: &[MaybeUninit<u8>]) -> &[u8] {
    unsafe { &*(v as *const [MaybeUninit<u8>] as *const [u8]) }
}
spec! { ensures: true }
pub fn rows_cannot_prove_this(v: &[[MaybeUninit<u8>; 2]]) -> &[[u8; 2]] {
    unsafe { &*(v as *const [[MaybeUninit<u8>; 2]] as *const [[u8; 2]]) }
}
spec! { ensures: true }
pub fn owners_cannot_prove_this(v: &[MaybeUninit<Vec<u8>>]) -> &[Vec<u8>] {
    unsafe { &*(v as *const [MaybeUninit<Vec<u8>>] as *const [Vec<u8>]) }
}
spec! { ensures: true }
pub fn a_vec_cannot_prove_this(v: Vec<MaybeUninit<u8>>) -> Vec<u8> {
    let mut v = ManuallyDrop::new(v);
    unsafe { Vec::from_raw_parts(v.as_mut_ptr() as *mut u8, v.len(), v.capacity()) }
}
spec! { ensures: true }
pub fn a_box_cannot_prove_this(v: Box<[MaybeUninit<u8>]>) -> Box<[u8]> {
    unsafe { Box::from_raw(Box::into_raw(v) as *mut [u8]) }
}
"#,
    );
    told_apart(
        r#"
use std::mem::{ManuallyDrop, MaybeUninit};
spec! { ensures: ret[0] == x && ret[1] == 1 }
pub fn both_written(x: u8) -> [u8; 2] {
    let mut a = [MaybeUninit::<u8>::uninit(); 2];
    a[0].write(x);
    a[1].write(1);
    unsafe { *(&a as *const [MaybeUninit<u8>; 2] as *const [u8; 2]) }
}
spec! { ensures: ret[1] == x }
pub fn both_written_cannot_prove_this(x: u8) -> [u8; 2] {
    let mut a = [MaybeUninit::<u8>::uninit(); 2];
    a[0].write(x);
    a[1].write(1);
    unsafe { *(&a as *const [MaybeUninit<u8>; 2] as *const [u8; 2]) }
}
spec! { ensures: ret.len() == old(v.len()) && (0..ret.len()).all(|k| ret[k] == old(v)[k]) }
pub fn the_same_vec(v: Vec<u8>) -> Vec<u8> {
    let mut v = ManuallyDrop::new(v);
    unsafe { Vec::from_raw_parts(v.as_mut_ptr(), v.len(), v.capacity()) }
}
spec! { ensures: ret.is_empty() }
pub fn the_same_vec_cannot_prove_this(v: Vec<u8>) -> Vec<u8> {
    let mut v = ManuallyDrop::new(v);
    unsafe { Vec::from_raw_parts(v.as_mut_ptr(), v.len(), v.capacity()) }
}
"#,
    );
}
