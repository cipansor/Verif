//! Pointers and references to one type that are made ones to another.

use crate::support::{SPEC, none_is_proved, told_apart, verify_all_src};
use verif::mir::verify::FnOutcome;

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

/// Of a struct that rustc lays out it is known what its address is a multiple of at least.
#[test]
fn an_address_is_a_multiple_of_what_its_type_asks_for() {
    let types = "#[repr(align(8))]\npub struct Eight(pub u8);\n\
                 #[repr(align(64))]\n#[derive(Clone, Copy)]\npub enum Line { X, Y(u8) }\n\
                 pub struct Around(pub u8, pub Eight);\n\
                 pub struct Bytes { pub a: u8, pub b: [u8; 3] }\n\
                 pub struct Mixed { pub a: u8, pub b: Option<u64>, pub c: Vec<u8> }\n";
    let all = [
        ("Eight", 8),
        ("Line", 64),
        ("Around", 8),
        ("Mixed", 8),
        ("(u8, u32)", 4),
        ("Option<u32>", 4),
        ("[Around; 2]", 8),
    ];
    let mut src = types.to_string();
    for (i, (ty, to)) in all.into_iter().enumerate() {
        src += &format!(
            "/// ensures: ret == 0\n\
             pub fn f{i}(p: &{ty}) -> usize {{ (p as *const {ty}) as usize % {to} }}\n\
             /// ensures: ret == 0\n\
             pub fn e{i}(p: &[{ty}], k: usize) -> usize {{\n    \
             if k < p.len() {{ (&raw const p[k]) as usize % {to} }} else {{ 0 }}\n}}\n\
             /// ensures: ret == 1\n\
             pub fn f{i}_cannot_prove_this(p: &{ty}) -> usize {{ (p as *const {ty}) as usize % {to} }}\n"
        );
    }
    // Of these there is one at any address.
    for (i, ty) in ["Bytes", "(u8, bool)", "[u8; 8]", "u8", "[Bytes]"].into_iter().enumerate() {
        src += &format!(
            "/// ensures: ret == 0\n\
             pub fn g{i}_cannot_prove_this(p: &{ty}) -> usize {{\n    \
             (p as *const {ty} as *const u8) as usize % 2\n}}\n"
        );
    }
    told_apart(&src);
}

/// Whether it is a multiple of more is up to rustc, and where it puts a field as well: that
/// there is an input for which it is not would be made up.
#[test]
fn what_rustc_may_align_further_is_left_open() {
    let src = r#"
#[repr(align(8))]
pub struct Eight(pub [u8; 64]);
pub struct Loose { pub len: u32, pub of: [u8; 8] }
#[repr(C)]
pub struct Placed { pub len: u64, pub of: [u8; 8] }
spec! { ensures: true }
pub fn alone(p: &Eight) -> u64 { unsafe { (p.0.as_ptr() as *const u64).read() } }
spec! { ensures: true }
pub fn beside(p: &Loose) -> u32 { unsafe { *(p.of.as_ptr() as *const u32) } }
spec! { ensures: ret == 0 }
pub fn a_text(p: &String) -> usize { (p as *const String) as usize % 8 }
spec! { ensures: ret == 0 }
pub fn any<Q>(p: &Q) -> usize { (p as *const Q) as usize % 2 }
spec! { ensures: ret == 0 }
pub fn an_enum(p: &Option<u8>) -> usize { (p as *const Option<u8>) as usize % 2 }
spec! { ensures: true }
pub fn placed(p: &Placed) -> u64 { unsafe { (p.of.as_ptr() as *const u64).read() } }
spec! { ensures: true }
pub fn placed_too_far(p: &Placed) -> u32 { unsafe { (p.of.as_ptr().add(2) as *const u32).read() } }
spec! { ensures: ret == 0 }
pub fn whatever_it_is_a_multiple_of<Q>(p: &Q) -> usize { (p as *const Q) as usize / 4096 % 2 }
"#;
    let Some(outcomes) = verify_all_src(&format!("{SPEC}{src}")) else { return };
    for (name, o) in outcomes {
        let is = match name.as_str() {
            "placed" => o.is_verified(),
            "placed_too_far" | "whatever_it_is_a_multiple_of" => {
                matches!(o, FnOutcome::Failed { .. })
            }
            _ => matches!(o, FnOutcome::Incomplete { .. }),
        };
        assert!(is, "`{name}`: {o}");
    }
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

/// `transmute` makes a value of the same bytes, which have to be one of the type.
#[test]
fn bytes_are_only_made_a_value_that_there_is() {
    told_apart(
        r#"
use std::mem::{ManuallyDrop, MaybeUninit, transmute};
#[derive(Clone, Copy, PartialEq)]
#[repr(i8)]
pub enum Sign { Below = -1, None = 0, Above = 1 }
spec! { requires: x == 255 || x == 1, ensures: (ret == Sign::Below) == (x == 255) }
pub fn an_enum(x: u8) -> Sign { unsafe { transmute(x) } }
spec! { ensures: ret as i8 == s as i8 }
pub fn a_number(s: Sign) -> u8 { unsafe { transmute(s) } }
spec! { requires: x < 2, ensures: ret == (x == 1) }
pub fn a_truth(x: u8) -> bool { unsafe { transmute(x) } }
spec! { requires: x < 0xD800, ensures: ret as u32 == x }
pub fn a_letter(x: u32) -> char { unsafe { transmute(x) } }
spec! { ensures: ret == c as u32 }
pub fn of_a_letter(c: char) -> u32 { unsafe { transmute(c) } }
spec! { ensures: ret.len() == v.len() && (v.is_empty() || ret[0] == v[0]) }
pub fn lasting<'a>(v: &'a [u8]) -> &'static [u8] { unsafe { transmute(v) } }
spec! { ensures: ret.len() == v.len() }
pub fn of_a_text(v: &str) -> &[u8] { unsafe { transmute(v) } }
spec! { ensures: ret.len() == v.len() }
pub fn less_known(v: &mut [u8]) -> &mut [MaybeUninit<u8>] { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn of_any_type<T>(v: &T) -> &ManuallyDrop<T> { unsafe { transmute(v) } }

spec! { ensures: ret == Sign::None }
pub fn an_enum_cannot_prove_this(x: u8) -> Sign { unsafe { transmute(x) } }
spec! { ensures: ret == 0 }
pub fn a_number_cannot_prove_this(s: Sign) -> u8 { unsafe { transmute(s) } }
spec! { ensures: true }
pub fn a_truth_cannot_prove_this(x: u8) -> bool { unsafe { transmute(x) } }
spec! { ensures: true }
pub fn a_letter_cannot_prove_this(x: u32) -> char { unsafe { transmute(x) } }
spec! { ensures: true }
pub fn shared_cannot_prove_this(v: &[u8]) -> &mut [u8] {
    #[allow(mutable_transmutes)]
    unsafe { transmute(v) }
}
"#,
    );
    none_is_proved(
        r#"
use std::mem::{MaybeUninit, transmute};
#[derive(Clone, Copy)]
pub struct Of<T> { pub x: T }
spec! { ensures: v.is_empty() || ret[0] >= 0 }
pub fn signed_cannot_prove_this(v: &[u8]) -> &[i8] { unsafe { transmute(v) } }
spec! { ensures: ret.len() == v.len() }
pub fn wider_cannot_prove_this(v: &[u8]) -> &[u16] { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn longer_cannot_prove_this(v: &[u8; 4]) -> &[u8; 8] { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn text_cannot_prove_this(v: &[u8]) -> &str { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn inside_cannot_prove_this(v: Of<u8>) -> Of<bool> { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn behind_cannot_prove_this(v: &Of<u8>) -> &Of<bool> { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn pair_cannot_prove_this(v: [u8; 2]) -> [bool; 2] { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn address_cannot_prove_this(v: usize) -> &'static u8 { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn unwritten_cannot_prove_this(v: MaybeUninit<u8>) -> u8 { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn unwritten_row_cannot_prove_this(v: &[MaybeUninit<u8>]) -> &[u8] { unsafe { transmute(v) } }
spec! { ensures: true }
pub fn any_cannot_prove_this<T: Copy>(v: &T) -> &[T; 1] { unsafe { transmute(v) } }
"#,
    );
}

/// What is written to one field of a `union` need not be a value of another one.
#[test]
fn what_is_read_out_of_a_union_is_not_known() {
    none_is_proved(
        r#"
#[repr(C)]
#[derive(Clone, Copy)]
pub union Bytes { pub number: u8, pub truth: bool, pub letter: char }
#[repr(C)]
pub union Any<T: Copy> { pub value: T, pub byte: u8 }
pub struct Beside { pub bytes: Bytes, pub n: u8 }
spec! { ensures: true }
pub fn a_truth_cannot_prove_this(x: u8) -> bool {
    let b = Bytes { number: x };
    unsafe { b.truth }
}
spec! { ensures: true }
pub fn given_cannot_prove_this(b: Bytes) -> char { unsafe { b.letter } }
spec! { ensures: true }
pub fn inside_cannot_prove_this(b: &Beside) -> bool { unsafe { b.bytes.truth } }
spec! { ensures: true }
pub fn borrowed_cannot_prove_this(b: &Bytes) -> &bool { unsafe { &b.truth } }
spec! { ensures: true }
pub fn of_any_type_cannot_prove_this<T: Copy>(x: u8) -> T {
    let any = Any::<T> { byte: x };
    unsafe { any.value }
}
"#,
    );
    told_apart(
        r#"
#[derive(Clone, Copy)]
pub union Bytes { pub number: u8, pub truth: bool }
pub struct Beside { pub bytes: Bytes, pub n: u8 }
spec! { ensures: ret == b.n }
pub fn beside_it(b: &Beside) -> u8 { b.n }
spec! { ensures: ret == 0 }
pub fn beside_it_cannot_prove_this(b: &Beside) -> u8 { b.n }
"#,
    );
}

/// What is known of the address of a part is how far it is from where the whole begins, or no
/// more than that it is somewhere in it.
#[test]
fn a_field_is_where_its_struct_has_it() {
    told_apart(
        r#"
#[repr(C)]
pub struct Fixed { pub a: u8, pub b: u32, pub c: u16 }
pub struct Loose { pub a: u8, pub b: u32, pub c: u16 }
#[repr(C, packed)]
pub struct Tight { pub a: u8, pub b: u32 }
spec! { ensures: ret }
pub fn where_it_is(p: &Fixed) -> bool {
    &p.b as *const u32 as usize == p as *const Fixed as usize + 4
}
spec! { ensures: ret }
pub fn in_a_row(p: &[Fixed], i: usize) -> bool {
    i >= p.len() || &p[i].c as *const u16 as usize == p.as_ptr() as usize + 12 * i + 8
}
spec! { ensures: ret }
pub fn in_a_row_of_rows(p: &[[u8; 4]], i: usize) -> bool {
    i >= p.len() || &p[i][1] as *const u8 as usize == p.as_ptr() as usize + 4 * i + 1
}
spec! { ensures: ret }
pub fn without_a_gap(p: &Tight) -> bool {
    &raw const p.b as usize == p as *const Tight as usize + 1
}
spec! { ensures: ret }
pub fn not_the_same(p: &Loose) -> bool { &p.a as *const u8 != &p.c as *const u16 as *const u8 }
spec! { ensures: ret }
pub fn not_the_same_number(p: &(u8, u8)) -> bool {
    &p.0 as *const u8 as usize != &p.1 as *const u8 as usize
}
spec! { ensures: ret }
pub fn two_values(a: &mut u8, b: &mut u8) -> bool {
    a as *mut u8 as usize != b as *mut u8 as usize
}

spec! { ensures: ret }
pub fn where_it_is_cannot_prove_this(p: &Fixed) -> bool {
    &p.c as *const u16 as usize == p as *const Fixed as usize + 6
}
spec! { ensures: ret }
pub fn in_a_row_cannot_prove_this(p: &[Fixed], i: usize) -> bool {
    i >= p.len() || &p[i].b as *const u32 as usize % 8 == 4
}
spec! { ensures: ret }
pub fn in_a_row_of_rows_cannot_prove_this(p: &[[u8; 4]], i: usize) -> bool {
    i >= p.len() || &p[i][1] as *const u8 as usize == p.as_ptr() as usize + 4 * i
}
spec! { ensures: ret }
pub fn without_a_gap_cannot_prove_this(p: &Tight) -> bool { &raw const p.b as usize % 4 == 0 }
spec! { ensures: ret }
pub fn two_values_cannot_prove_this(a: &u8, b: &u8) -> bool {
    a as *const u8 as usize != b as *const u8 as usize
}
spec! { ensures: ret }
pub fn of_any_type_cannot_prove_this<T>(a: &mut T, b: &mut T) -> bool {
    a as *mut T as usize != b as *mut T as usize
}
"#,
    );
    // Rust can have the fields of these in any order, so nobody can say that it is wrong.
    let left_open = r#"
pub struct Loose { pub a: u8, pub b: u32 }
spec! { ensures: ret }
pub fn first_cannot_prove_this(p: &Loose) -> bool {
    &p.a as *const u8 as usize == p as *const Loose as usize
}
spec! { ensures: ret }
pub fn after_cannot_prove_this(p: &Loose) -> bool {
    (&p.a as *const u8 as usize) < (&p.b as *const u32 as usize)
}
"#;
    none_is_proved(left_open);
    for (name, outcome) in verify_all_src(&format!("{SPEC}{left_open}")).unwrap_or_default() {
        assert!(!matches!(outcome, FnOutcome::Failed { .. }), "`{name}` may hold: {outcome}");
    }
}

/// The first byte is the lowest one on every machine that these tests run on.
#[cfg(target_endian = "little")]
#[test]
fn numbers_are_made_of_others_that_are_wider_or_narrower() {
    told_apart(
        r#"
use std::mem::transmute;
#[repr(C)] pub struct Rgba { r: u8, g: u8, b: u8, a: u8 }

spec! { ensures: ret == x[0] as u32 | (x[1] as u32) << 8 | (x[2] as u32) << 16 | (x[3] as u32) << 24 }
pub fn of_bytes(x: [u8; 4]) -> u32 { unsafe { transmute(x) } }
spec! { ensures: ret[0] as u64 | (ret[1] as u64) << 32 == x }
pub fn to_halves(x: u64) -> [u32; 2] { unsafe { transmute(x) } }
spec! { ensures: ret[1] == (x[1] & 0xffff) as i16 && ret[2] == (x[1] >> 16) as i16 }
pub fn in_between(x: [u32; 2]) -> [i16; 4] {
    let x: [i16; 4] = unsafe { transmute(x) };
    [x[0], x[2], x[3], x[1]]
}
spec! { ensures: ret.g == (x >> 8) as u8 && ret.a == (x >> 24) as u8 }
pub fn to_fields(x: u32) -> Rgba { unsafe { transmute(x) } }
spec! { ensures: ret[1] == x >> 32 && ret[0] == x & 0xffff_ffff }
pub fn of_a_float(x: u64) -> [u64; 2] {
    let halves: [f32; 2] = unsafe { transmute(x) };
    [halves[0].to_bits() as u64, halves[1].to_bits() as u64]
}

spec! { ensures: ret == x[3] as u32 | (x[2] as u32) << 8 | (x[1] as u32) << 16 | (x[0] as u32) << 24 }
pub fn of_bytes_cannot_prove_this(x: [u8; 4]) -> u32 { unsafe { transmute(x) } }
spec! { ensures: ret[1] as u64 | (ret[0] as u64) << 32 == x }
pub fn to_halves_cannot_prove_this(x: u64) -> [u32; 2] { unsafe { transmute(x) } }
spec! { ensures: ret.a == (x >> 8) as u8 }
pub fn to_fields_cannot_prove_this(x: u32) -> Rgba { unsafe { transmute(x) } }
"#,
    );
    none_is_proved(
        r#"
use std::mem::{MaybeUninit, transmute};
use std::num::NonZeroU16;
#[repr(C)] #[derive(Clone, Copy)] pub struct Gap { a: u8, b: u16 }
spec! { ensures: true }
pub fn truths_cannot_prove_this(x: u32) -> [bool; 4] { unsafe { transmute(x) } }
spec! { ensures: true }
pub fn letters_cannot_prove_this(x: u64) -> [char; 2] { unsafe { transmute(x) } }
spec! { ensures: true }
pub fn not_zero_cannot_prove_this(x: u32) -> [NonZeroU16; 2] { unsafe { transmute(x) } }
spec! { ensures: true }
pub fn unwritten_cannot_prove_this(x: [MaybeUninit<u8>; 4]) -> u32 { unsafe { transmute(x) } }
spec! { ensures: true }
pub fn a_gap_cannot_prove_this(x: Gap) -> u32 { unsafe { transmute(x) } }
spec! { ensures: ret.0 == x as u32 }
pub fn any_order_cannot_prove_this(x: u64) -> (u32, u32) { unsafe { transmute(x) } }
"#,
    );
}
