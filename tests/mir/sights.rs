//! Values that are looked at as another type with the same bytes.

use crate::support::{none_is_proved, told_apart};

const PIXELS: &str = r#"
use std::slice;
#[repr(C)]
#[derive(Clone, Copy, PartialEq)]
pub struct Rgb<T> { pub r: T, pub g: T, pub b: T }
#[repr(C)]
#[derive(Clone, Copy, PartialEq)]
pub struct Rgba<T, A = T> { pub r: T, pub g: T, pub b: T, pub a: A }
"#;

#[test]
fn a_struct_is_its_fields_in_a_row() {
    told_apart(&format!(
        "{PIXELS}{}",
        r#"
spec! { ensures: ret[0] == p.r && ret[1] == p.g && ret[2] == p.b }
pub fn as_array(p: Rgb<u8>) -> [u8; 3] { unsafe { *(&p as *const Rgb<u8> as *const [u8; 3]) } }
spec! { ensures: ret.r == p[0] && ret.g == p[1] && ret.b == p[2] }
pub fn of_array(p: [u8; 3]) -> Rgb<u8> { unsafe { *(p.as_ptr() as *const Rgb<u8>) } }
spec! { ensures: *p == (Rgb { r: old(p).r, g: x, b: old(p).b }) }
pub fn written(p: &mut Rgb<u8>, x: u8) {
    unsafe { (*(p as *mut Rgb<u8> as *mut [u8; 3]))[1] = x }
}
spec! { requires: i < 3, ensures: if i == 0 { p.r == x } else { p.r == old(p).r } }
pub fn written_at(p: &mut Rgb<u8>, i: usize, x: u8) {
    unsafe { *(p as *mut Rgb<u8> as *mut u8).add(i) = x }
}
spec! { ensures: ret.r == p.r && ret.g == p.g && ret.b == p.b }
pub fn the_beginning(p: Rgba<u8, u32>) -> Rgb<u8> { unsafe { *(&p as *const _ as *const Rgb<u8>) } }
spec! { ensures: p.a == old(p).a && p.r == q.r && p.b == q.b }
pub fn the_beginning_written(p: &mut Rgba<u8, u32>, q: Rgb<u8>) {
    unsafe { *(p as *mut _ as *mut Rgb<u8>) = q }
}
spec! { ensures: ret == y }
pub fn two_ways(p: &mut Rgb<u8>, x: u8, y: u8) -> u8 {
    let a = p as *mut Rgb<u8> as *mut u8;
    let b = a as *mut [u8; 3];
    unsafe {
        *a.add(2) = x;
        (*b)[2] = y;
        *a.add(2)
    }
}
spec! { ensures: ret.r as u8 == p.r }
pub fn with_a_sign(p: &Rgb<u8>) -> Rgb<i8> { unsafe { *(p as *const Rgb<u8> as *const Rgb<i8>) } }
spec! { ensures: p.r == x && p.g == x && p.b == x }
pub fn filled(p: &mut Rgb<u8>, x: u8) {
    unsafe { slice::from_raw_parts_mut(p as *mut Rgb<u8> as *mut u8, 3) }.fill(x)
}

spec! { ensures: ret[0] == p.g }
pub fn as_array_cannot_prove_this(p: Rgb<u8>) -> [u8; 3] {
    unsafe { *(&p as *const Rgb<u8> as *const [u8; 3]) }
}
spec! { ensures: ret.b == p[1] }
pub fn of_array_cannot_prove_this(p: [u8; 3]) -> Rgb<u8> {
    unsafe { *(p.as_ptr() as *const Rgb<u8>) }
}
spec! { ensures: p.r == x }
pub fn written_cannot_prove_this(p: &mut Rgb<u8>, x: u8) {
    unsafe { (*(p as *mut Rgb<u8> as *mut [u8; 3]))[1] = x }
}
spec! { requires: i < 3, ensures: p.r == old(p).r }
pub fn written_at_cannot_prove_this(p: &mut Rgb<u8>, i: usize, x: u8) {
    unsafe { *(p as *mut Rgb<u8> as *mut u8).add(i) = x }
}
spec! { requires: i <= 3, ensures: true }
pub fn outside_cannot_prove_this(p: &mut Rgb<u8>, i: usize, x: u8) {
    unsafe { *(p as *mut Rgb<u8> as *mut u8).add(i) = x }
}
spec! { ensures: p.g == old(p).g }
pub fn the_beginning_written_cannot_prove_this(p: &mut Rgba<u8, u32>, q: Rgb<u8>) {
    unsafe { *(p as *mut _ as *mut Rgb<u8>) = q }
}
spec! { ensures: ret == x }
pub fn two_ways_cannot_prove_this(p: &mut Rgb<u8>, x: u8, y: u8) -> u8 {
    let a = p as *mut Rgb<u8> as *mut u8;
    let b = a as *mut [u8; 3];
    unsafe {
        *a.add(2) = x;
        (*b)[2] = y;
        *a.add(2)
    }
}
spec! { ensures: ret.r >= 0 }
pub fn with_a_sign_cannot_prove_this(p: &Rgb<u8>) -> Rgb<i8> {
    unsafe { *(p as *const Rgb<u8> as *const Rgb<i8>) }
}
spec! { ensures: p.b == old(p).b }
pub fn filled_cannot_prove_this(p: &mut Rgb<u8>, x: u8) {
    unsafe { slice::from_raw_parts_mut(p as *mut Rgb<u8> as *mut u8, 3) }.fill(x)
}
"#
    ));
}

#[test]
fn a_slice_is_one_of_groups_of_its_elements() {
    told_apart(&format!(
        "{PIXELS}{}",
        r#"
spec! { ensures: ret.len() == v.len() / 3 && (0..ret.len()).all(|i| ret[i].g == v[3 * i + 1]) }
pub fn grouped(v: &[u8]) -> &[Rgb<u8>] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const _, v.len() / 3) }
}
spec! {
    requires: v.len() < 1000,
    ensures: ret.len() == 3 * v.len() && (0..v.len()).all(|i| ret[3 * i] == v[i].r),
}
pub fn flat(v: &[Rgb<u8>]) -> &[u8] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const _, v.len() * 3) }
}
spec! {
    requires: v.len() < 1000,
    ensures: ret.len() == 4 * v.len() && (0..v.len()).all(|k| ret[4 * k + 3] == v[k][3]),
}
pub fn flat_rows(v: &[[u8; 4]]) -> &[u8] {
    unsafe { slice::from_raw_parts(v.as_ptr().cast(), v.len() * 4) }
}
spec! { ensures: ret.len() == v.len() && (0..v.len()).all(|k| ret[k] as u16 == v[k]) }
pub fn with_signs(v: &[u16]) -> &[i16] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const i16, v.len()) }
}
spec! { ensures: (0..v.len()).all(|k| ret[k] == v[k].to_bits()) }
pub fn bits(v: &[f32]) -> &[u32] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const u32, v.len()) }
}
spec! {
    requires: v.len() < 1000 && i < 3 * v.len(),
    ensures: i % 3 != 1 || (v[i / 3].g == x && v[i / 3].r == old(v)[i / 3].r),
}
pub fn written(v: &mut [Rgb<u8>], i: usize, x: u8) {
    let n = v.len() * 3;
    let p = unsafe { slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, n) };
    p[i] = x;
}
spec! { requires: v.len() < 1000, ensures: (0..v.len()).all(|k| v[k].g == 0 && v[k].b == 0) }
pub fn cleared(v: &mut [Rgb<u8>]) {
    let n = v.len() * 3;
    unsafe { slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, n) }.fill(0)
}
spec! { ensures: (0..v.len() / 3 * 3).all(|k| v[k] == [q.r, q.g, q.b][k % 3]) }
pub fn painted(v: &mut [u8], q: Rgb<u8>) {
    unsafe { slice::from_raw_parts_mut(v.as_mut_ptr() as *mut Rgb<u8>, v.len() / 3) }.fill(q)
}

spec! { ensures: (0..ret.len()).all(|i| ret[i].g == v[3 * i + 2]) }
pub fn grouped_cannot_prove_this(v: &[u8]) -> &[Rgb<u8>] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const _, v.len() / 3) }
}
spec! { requires: v.len() < 1000, ensures: (0..v.len()).all(|i| ret[3 * i] == v[i].g) }
pub fn flat_cannot_prove_this(v: &[Rgb<u8>]) -> &[u8] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const _, v.len() * 3) }
}
spec! { requires: v.len() < 1000, ensures: true }
pub fn too_long_cannot_prove_this(v: &[Rgb<u8>]) -> &[u8] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const _, v.len() * 3 + 1) }
}
spec! { requires: v.len() < 1000, ensures: (0..v.len()).all(|k| ret[4 * k + 2] == v[k][3]) }
pub fn flat_rows_cannot_prove_this(v: &[[u8; 4]]) -> &[u8] {
    unsafe { slice::from_raw_parts(v.as_ptr().cast(), v.len() * 4) }
}
spec! { ensures: (0..v.len()).all(|k| ret[k] >= 0) }
pub fn with_signs_cannot_prove_this(v: &[u16]) -> &[i16] {
    unsafe { slice::from_raw_parts(v.as_ptr() as *const i16, v.len()) }
}
spec! { requires: v.len() < 1000 && i < 3 * v.len(), ensures: i % 3 != 1 || v[i / 3].r == x }
pub fn written_cannot_prove_this(v: &mut [Rgb<u8>], i: usize, x: u8) {
    let n = v.len() * 3;
    let p = unsafe { slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, n) };
    p[i] = x;
}
spec! { requires: v.len() < 1000, ensures: (0..v.len()).all(|k| v[k].g == 1) }
pub fn cleared_cannot_prove_this(v: &mut [Rgb<u8>]) {
    let n = v.len() * 3;
    unsafe { slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, n) }.fill(0)
}
spec! { ensures: (0..v.len()).all(|k| v[k] == [q.r, q.g, q.b][k % 3]) }
pub fn painted_cannot_prove_this(v: &mut [u8], q: Rgb<u8>) {
    unsafe { slice::from_raw_parts_mut(v.as_mut_ptr() as *mut Rgb<u8>, v.len() / 3) }.fill(q)
}
"#
    ));
}

#[test]
fn a_value_is_a_slice_of_one() {
    told_apart(&format!(
        "{PIXELS}{}",
        r#"
spec! { ensures: ret.len() == 1 && ret[0] == *x }
pub fn alone(x: &u32) -> &[u32] { slice::from_ref(x) }
spec! { ensures: x.g == 7 && x.r == old(x).r }
pub fn a_field(x: &mut Rgb<u8>) { slice::from_mut(&mut x.g).fill(7) }
spec! { ensures: ret == x }
pub fn by_hand(x: u32) -> u32 { unsafe { slice::from_raw_parts(&x, 1)[0] } }

spec! { ensures: ret[0] == 0 }
pub fn alone_cannot_prove_this(x: &u32) -> &[u32] { slice::from_ref(x) }
spec! { ensures: x.r == 7 }
pub fn a_field_cannot_prove_this(x: &mut Rgb<u8>) { slice::from_mut(&mut x.g).fill(7) }
spec! { ensures: true }
pub fn by_hand_cannot_prove_this(x: u32) -> u32 { unsafe { slice::from_raw_parts(&x, 2)[0] } }
"#
    ));
}

#[test]
fn a_struct_is_another_one_with_the_same_fields() {
    told_apart(
        r#"
#[repr(C)]
#[derive(Clone, Copy, PartialEq)]
pub struct Gray<T, A = T> { pub v: T, pub a: A }
#[repr(C)]
#[derive(Clone, Copy, PartialEq)]
pub struct Light<T, A = T> { pub light: T, pub alpha: A }
impl<T, A> std::ops::Deref for Gray<T, A> {
    type Target = Light<T, A>;
    fn deref(&self) -> &Light<T, A> { unsafe { &*(self as *const Self).cast() } }
}
spec! { ensures: ret == p.a }
pub fn through_deref(p: &Gray<u8, u32>) -> u32 { p.alpha }
spec! { ensures: ret.light[1] as u16 == p.v[1] && ret.alpha == p.a }
pub fn with_signs(p: &Gray<[u16; 2], u32>) -> &Light<[i16; 2], u32> {
    unsafe { &*(p as *const _ as *const Light<[i16; 2], u32>) }
}
spec! { ensures: p.v == x && p.a == old(p).a }
pub fn written(p: &mut Gray<u8, u32>, x: u8) {
    unsafe { &mut *(p as *mut _ as *mut Light<u8, u32>) }.light = x;
}
spec! { ensures: ret.len() == v.len() && (0..v.len()).all(|i| ret[i].alpha == v[i].a) }
pub fn row(v: &[Gray<u8, u32>]) -> &[Light<u8, u32>] {
    unsafe { std::slice::from_raw_parts(v.as_ptr().cast(), v.len()) }
}

spec! { ensures: ret == p.v as u32 }
pub fn through_deref_cannot_prove_this(p: &Gray<u8, u32>) -> u32 { p.alpha }
spec! { ensures: ret.light[1] >= 0 }
pub fn with_signs_cannot_prove_this(p: &Gray<[u16; 2], u32>) -> &Light<[i16; 2], u32> {
    unsafe { &*(p as *const _ as *const Light<[i16; 2], u32>) }
}
spec! { ensures: p.a as u8 == x }
pub fn written_cannot_prove_this(p: &mut Gray<u8, u32>, x: u8) {
    unsafe { &mut *(p as *mut _ as *mut Light<u8, u32>) }.light = x;
}
spec! { ensures: (0..v.len()).all(|i| ret[i].alpha == v[i].v as u32) }
pub fn row_cannot_prove_this(v: &[Gray<u8, u32>]) -> &[Light<u8, u32>] {
    unsafe { std::slice::from_raw_parts(v.as_ptr().cast(), v.len()) }
}
spec! { ensures: true }
pub fn a_longer_row_cannot_prove_this(v: &[Gray<u8, u32>]) -> &[Light<u8, u32>] {
    unsafe { std::slice::from_raw_parts(v.as_ptr().cast(), v.len() + 1) }
}
"#,
    );
}

/// Nothing is promised of these, and nothing is said of them.
#[test]
fn what_is_not_laid_out_by_a_promise_is_not_taken_apart() {
    none_is_proved(
        r#"
use std::mem::MaybeUninit;
#[derive(Clone, Copy)]
pub struct Loose { pub r: u8, pub g: u8, pub b: u8 }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Mixed { pub a: u8, pub b: u32, pub c: u8 }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Flags { pub a: u8, pub b: u8 }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Turned { pub b: u32, pub a: u8 }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Pair { pub a: u8, pub b: u32 }
#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct Packed { pub a: u8, pub b: u32 }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Truth { pub a: bool, pub b: u32 }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Truths { pub a: bool, pub b: bool }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Maybe { pub a: MaybeUninit<u8>, pub b: MaybeUninit<u8> }
spec! { ensures: ret[0] == p.r }
pub fn loose_cannot_prove_this(p: Loose) -> [u8; 3] {
    unsafe { *(&p as *const Loose as *const [u8; 3]) }
}
spec! { ensures: true }
pub fn mixed_cannot_prove_this(p: Mixed) -> [u8; 3] {
    unsafe { *(&p as *const Mixed as *const [u8; 3]) }
}
spec! { ensures: true }
pub fn truths_cannot_prove_this(p: Flags) -> Truths {
    unsafe { *(&p as *const Flags as *const Truths) }
}
spec! { ensures: ret.a == p.a }
pub fn turned_cannot_prove_this(p: Pair) -> Turned { unsafe { *(&p as *const _ as *const Turned) } }
spec! { ensures: ret.a == p.a }
pub fn packed_cannot_prove_this(p: Pair) -> Packed { unsafe { *(&p as *const _ as *const Packed) } }
spec! { ensures: ret.b == p.b }
pub fn truth_cannot_prove_this(p: Pair) -> Truth { unsafe { *(&p as *const _ as *const Truth) } }
spec! { ensures: true }
pub fn unwritten_cannot_prove_this(p: Maybe) -> [u8; 2] {
    unsafe { *(&p as *const Maybe as *const [u8; 2]) }
}
spec! { ensures: true }
pub fn aligned_cannot_prove_this(p: &[u8; 4]) -> u16 { unsafe { *(p.as_ptr() as *const u16) } }
"#,
    );
}

/// A `transmute` is one more way to look at the same bytes.
#[test]
fn a_transmute_to_what_is_laid_out_alike_keeps_the_parts() {
    told_apart(&format!(
        "{PIXELS}{}",
        r#"
use std::mem::transmute;
spec! { ensures: ret[0] == p.r && ret[2] == p.b }
pub fn by_value(p: Rgb<u8>) -> [u8; 3] { unsafe { transmute(p) } }
spec! { ensures: ret.len() == v.len() && (0..v.len()).all(|k| ret[k] as u8 == v[k]) }
pub fn a_slice(v: &[u8]) -> &[i8] { unsafe { transmute(v) } }
spec! { ensures: p.g == x && p.r == old(p).r }
pub fn written(p: &mut Rgb<u8>, x: u8) {
    let a: &mut [u8; 3] = unsafe { transmute(p) };
    a[1] = x;
}

spec! { ensures: ret[0] == p.g }
pub fn by_value_cannot_prove_this(p: Rgb<u8>) -> [u8; 3] { unsafe { transmute(p) } }
spec! { ensures: v.is_empty() || ret[0] >= 0 }
pub fn a_slice_cannot_prove_this(v: &[u8]) -> &[i8] { unsafe { transmute(v) } }
spec! { ensures: p.r == x }
pub fn written_cannot_prove_this(p: &mut Rgb<u8>, x: u8) {
    let a: &mut [u8; 3] = unsafe { transmute(p) };
    a[1] = x;
}
spec! { ensures: true }
pub fn longer_cannot_prove_this(v: &[u8; 4]) -> &[u8; 8] { unsafe { transmute(v) } }
"#
    ));
}
