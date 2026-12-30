//! What was never written: a `MaybeUninit` that a loop leaves empty, and one that a value is lent
//! as.

use crate::support::{SPEC, none_is_proved, pick, sorted, verify_all_src};

/// Where something was written, that is so after a loop, and after a copy to somewhere else and
/// back.
#[test]
fn what_was_written_is_a_value() {
    let source = r#"
use std::mem::MaybeUninit;
use std::ptr::copy_nonoverlapping;
spec! { ensures: true }
pub fn all_of_it() -> [u8; 4] {
    let mut a = MaybeUninit::<[u8; 4]>::uninit();
    let p = a.as_mut_ptr() as *mut u8;
    for i in 0..4 { unsafe { p.add(i).write(i as u8); } }
    unsafe { a.assume_init() }
}
spec! { ensures: true }
pub fn stays(n: usize) -> u32 {
    let a = MaybeUninit::new(1u32);
    let mut i = 0;
    while i < n { i += 1; }
    unsafe { a.assume_init() }
}
spec! { ensures: true }
pub fn another(n: usize) -> Option<u32> {
    let mut a = MaybeUninit::new(Some(1u32));
    let mut i = 0;
    while i < n { if i == 7 { a = MaybeUninit::new(None); } i += 1; }
    unsafe { a.assume_init() }
}
spec! { ensures: true }
pub fn a_part(n: usize) -> (u32, bool) {
    let mut a = MaybeUninit::new((1u32, true));
    let mut i = 0;
    while i < n { if i == 7 { unsafe { (*a.as_mut_ptr()).1 = false; } } i += 1; }
    unsafe { a.assume_init() }
}
spec! { ensures: true }
pub fn elements(n: usize) -> [u8; 4] {
    let mut a = MaybeUninit::new([1u8; 4]);
    let p = a.as_mut_ptr() as *mut u8;
    let mut i = 0;
    while i < n && i < 4 { unsafe { p.add(i).write(2); } i += 1; }
    unsafe { a.assume_init() }
}
spec! { ensures: true }
pub fn lent(s: &mut [u8]) -> u8 {
    let row = unsafe { &mut *(s as *mut [u8] as *mut [MaybeUninit<u8>]) };
    for x in row.iter_mut() { x.write(1); }
    if s.is_empty() { 0 } else { s[0] }
}
spec! { ensures: true }
pub fn there_and_back(s: &[u8], d: &mut [u8]) {
    if s.len() > 100 || d.len() != s.len() { return; }
    let mut t = [MaybeUninit::<u8>::uninit(); 100];
    unsafe {
        copy_nonoverlapping(s.as_ptr(), t.as_mut_ptr() as *mut u8, s.len());
        copy_nonoverlapping(t.as_ptr() as *const u8, d.as_mut_ptr(), d.len());
    }
}
spec! { ensures: true }
pub fn exchanged<T>(a: &mut T, b: &mut T) {
    let mut t = MaybeUninit::<T>::uninit();
    unsafe {
        copy_nonoverlapping(a, t.as_mut_ptr(), 1);
        copy_nonoverlapping(b, a, 1);
        copy_nonoverlapping(t.as_ptr(), b, 1);
    }
}
"#;
    let Some(outcomes) = verify_all_src(&format!("{SPEC}{source}")) else { return };
    assert_eq!(outcomes.len(), 8);
    for (name, o) in &outcomes {
        assert!(o.is_verified(), "`{name}`: {o}");
    }
}

/// A loop that writes only a part of a `MaybeUninit`, or takes away what was in it, does not
/// leave a value.
#[test]
fn a_loop_can_leave_nothing() {
    let after = |name: &str, ty: &str, first: &str, body: &str| {
        format!(
            "spec! {{ ensures: true }}\n\
             pub fn {name}(n: usize) -> {ty} {{\n    \
                 let mut a = MaybeUninit::<{ty}>::{first};\n    let mut i = 0;\n    \
                 while i < n {{ if i == 7 {{ {body} }} i += 1; }}\n    \
                 unsafe {{ a.assume_init() }}\n}}\n"
        )
    };
    let empty = "a = MaybeUninit::uninit();";
    let loops = [
        after("number", "u32", "new(1)", empty),
        after("truth", "bool", "new(true)", empty),
        after("option", "Option<u32>", "uninit()", "a.write(None);"),
        after("pair", "(u32, u32)", "new((1, 2))", empty),
        after("array", "[u32; 3]", "new([1, 2, 3])", empty),
        after("long", "[u8; 40]", "new([0; 40])", empty),
        after("in_a_call", "u32", "new(1)", "empty(&mut a);"),
        after(
            "one_field",
            "(u32, bool)",
            "new((1, true))",
            "a = MaybeUninit::uninit(); unsafe { (*a.as_mut_ptr()).1 = false; }",
        ),
        after(
            "one_element",
            "[u8; 16]",
            "uninit()",
            "unsafe { (a.as_mut_ptr() as *mut u8).add(3).write(1); }",
        ),
    ];
    let source = r#"
use std::mem::MaybeUninit;
fn empty(a: &mut MaybeUninit<u32>) { *a = MaybeUninit::uninit(); }
spec! { ensures: true }
pub fn half() -> [u8; 16] {
    let mut a = MaybeUninit::<[u8; 16]>::uninit();
    let p = a.as_mut_ptr() as *mut u8;
    let mut i = 0;
    while i < 8 { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { a.assume_init() }
}
spec! { ensures: true }
pub fn as_many(n: usize) -> u8 {
    let mut a = MaybeUninit::<[u8; 16]>::uninit();
    let p = a.as_mut_ptr() as *mut u8;
    let mut i = 0;
    /// invariant: i <= 16
    while i < n && i < 16 { unsafe { p.add(i).write(1); } i += 1; }
    unsafe { p.add(15).read() }
}
pub struct Slot { held: MaybeUninit<u32>, at: usize }
spec! { ensures: true }
pub fn in_a_struct(n: usize) -> u32 {
    let mut a = Slot { held: MaybeUninit::new(1), at: 0 };
    while a.at < n { if a.at == 7 { a.held = MaybeUninit::uninit(); } a.at += 1; }
    unsafe { a.held.assume_init() }
}
spec! { ensures: true }
pub fn in_a_box(n: usize) -> u32 {
    let mut a = Box::new(MaybeUninit::new(1));
    let mut i = 0;
    while i < n { if i == 7 { *a = MaybeUninit::uninit(); } i += 1; }
    unsafe { a.assume_init_read() }
}
spec! { ensures: true }
pub fn by_a_pointer(n: usize) -> u32 {
    let mut a = MaybeUninit::<u32>::new(1);
    let p = a.as_mut_ptr();
    let mut i = 0;
    while i < n { if i == 7 { a = MaybeUninit::uninit(); } i += 1; }
    unsafe { p.read() }
}
fn all_the_time(a: &mut MaybeUninit<u32>, n: usize) {
    let mut i = 0;
    while i < n { if i == 7 { *a = MaybeUninit::uninit(); } i += 1; }
}
spec! { ensures: true }
pub fn a_loop_in_a_call(n: usize) -> u32 {
    let mut a = MaybeUninit::new(1);
    all_the_time(&mut a, n);
    unsafe { a.assume_init() }
}
"#;
    none_is_proved(&format!("{source}{}", loops.concat()));
}

/// A pointer to a `MaybeUninit` can be made of one to a value. Nothing may be put there that was
/// not written, whoever does it.
#[test]
fn a_value_is_not_emptied_through_a_pointer() {
    none_is_proved(
        r#"
use std::mem::{MaybeUninit, transmute};
use std::ptr::{NonNull, copy, copy_nonoverlapping, replace};
type Empty<T> = MaybeUninit<T>;
spec! { ensures: true }
pub fn written() -> u32 {
    let mut x = 1u32;
    unsafe { (&mut x as *mut u32).cast::<Empty<u32>>().write(Empty::uninit()); }
    x
}
spec! { ensures: true }
pub fn assigned() -> u32 {
    let mut x = 1u32;
    let y = unsafe { &mut *(&mut x as *mut u32 as *mut Empty<u32>) };
    *y = Empty::uninit();
    x
}
spec! { ensures: true }
pub fn transmuted() -> u32 {
    let mut x = 1u32;
    let y: &mut Empty<u32> = unsafe { transmute(&mut x) };
    *y = Empty::uninit();
    x
}
spec! { ensures: true }
pub fn swapped() -> u32 {
    let mut x = 1u32;
    let y = unsafe { &mut *(&mut x as *mut u32 as *mut Empty<u32>) };
    std::mem::swap(y, &mut Empty::uninit());
    x
}
spec! { ensures: true }
pub fn replaced() -> u32 {
    let mut x = 1u32;
    unsafe { replace(&mut x as *mut u32 as *mut Empty<u32>, Empty::uninit()); }
    x
}
spec! { ensures: true }
pub fn by_a_non_null() -> u32 {
    let mut x = 1u32;
    let y = NonNull::from(&mut x).cast::<Empty<u32>>();
    unsafe { *y.as_ptr() = Empty::uninit(); }
    x
}
spec! { ensures: true }
pub fn an_element() -> u32 {
    let mut x = [1u32; 3];
    let y = unsafe { &mut *(&mut x[..] as *mut [u32] as *mut [Empty<u32>]) };
    y[1] = Empty::uninit();
    x[1]
}
spec! { ensures: true }
pub fn a_field() -> u32 {
    let mut x = (1u32, 2u32);
    unsafe { *(&mut x.1 as *mut u32 as *mut Empty<u32>) = Empty::uninit(); }
    x.1
}
spec! { ensures: true }
pub fn in_an_option() -> Option<u32> {
    let mut x = Some(2u32);
    if let Some(x) = &mut x {
        unsafe { *(x as *mut u32 as *mut Empty<u32>) = Empty::uninit(); }
    }
    x
}
spec! { ensures: true }
pub fn of_the_caller(x: &mut u32) {
    unsafe { *(x as *mut u32 as *mut Empty<u32>) = Empty::uninit(); }
}
spec! { ensures: true }
pub fn in_a_vec(v: &mut Vec<u32>) {
    let p = v.as_mut_ptr() as *mut Empty<u32>;
    if v.len() > 0 { unsafe { p.write(Empty::uninit()); } }
}
spec! { ensures: true }
pub fn in_a_box(b: &mut Box<u32>) {
    let p: *mut u32 = &mut **b;
    unsafe { *(p as *mut Empty<u32>) = Empty::uninit(); }
}
spec! { ensures: true }
pub fn each(s: &mut [u32]) {
    let row = unsafe { &mut *(s as *mut [u32] as *mut [Empty<u32>]) };
    for x in row.iter_mut() { *x = Empty::uninit(); }
}
spec! { ensures: true }
pub fn in_a_loop(n: usize) -> u32 {
    let mut x = 1u32;
    let y = &mut x as *mut u32 as *mut Empty<u32>;
    let mut i = 0;
    while i < n { unsafe { *y = Empty::uninit(); } i += 1; }
    x
}
spec! { ensures: true }
pub fn by_what_is_given(f: impl Fn(&mut [Empty<u32>])) -> u32 {
    let mut x = [1u32; 3];
    f(unsafe { &mut *(&mut x[..] as *mut [u32] as *mut [Empty<u32>]) });
    x[1]
}
spec! { ensures: true }
pub fn copied() -> [u8; 4] {
    let mut x = [1u8; 4];
    let y = Empty::<[u8; 4]>::uninit();
    unsafe { copy_nonoverlapping(y.as_ptr(), &mut x, 1); }
    x
}
spec! { ensures: true }
pub fn bytes_copied(x: &mut [u8; 4]) {
    let y = [const { Empty::<u8>::uninit() }; 4];
    unsafe { copy(y.as_ptr() as *const u8, x.as_mut_ptr(), 4); }
}
spec! { ensures: true }
pub fn one_more(s: &[u8], d: &mut [u8]) {
    if s.len() > 99 || d.len() != s.len() + 1 { return; }
    let mut t = [Empty::<u8>::uninit(); 100];
    unsafe {
        copy_nonoverlapping(s.as_ptr(), t.as_mut_ptr() as *mut u8, s.len());
        copy_nonoverlapping(t.as_ptr() as *const u8, d.as_mut_ptr(), d.len());
    }
}
"#,
    );
}

/// What a function with a contract gets as a row of `MaybeUninit` it may leave empty.
#[test]
fn a_call_can_leave_nothing() {
    let source = r#"
use std::mem::MaybeUninit;
spec! { ensures: true }
fn may_empty(row: &mut [MaybeUninit<u8>]) { if row.len() > 1 { row[1] = MaybeUninit::uninit(); } }
spec! { ensures: true }
fn may_empty_one(x: &mut MaybeUninit<u8>) { *x = MaybeUninit::uninit(); }
spec! { ensures: true }
pub fn a_row() -> u8 {
    let mut x = [1u8; 3];
    may_empty(unsafe { &mut *(&mut x[..] as *mut [u8] as *mut [MaybeUninit<u8>]) });
    x[1]
}
spec! { ensures: true }
pub fn one() -> u8 {
    let mut x = 1u8;
    may_empty_one(unsafe { &mut *(&mut x as *mut u8 as *mut MaybeUninit<u8>) });
    x
}
spec! { ensures: true }
pub fn an_element() -> u8 {
    let mut x = [MaybeUninit::new(1u8); 3];
    may_empty(&mut x);
    unsafe { x[1].assume_init() }
}
"#;
    let Some(outcomes) = verify_all_src(&format!("{SPEC}{source}")) else { return };
    for (name, o) in &outcomes {
        assert_eq!(o.is_verified(), name.starts_with("may_empty"), "`{name}`: {o}");
    }
    assert!(pick(&outcomes, "a_row").to_string().contains("where a value has to be"));
}

/// What is dropped where it is was written there before.
#[test]
fn nothing_is_dropped_that_was_not_written() {
    sorted(
        r#"
use core::{mem::MaybeUninit, ptr};
pub fn a_box_cannot_prove_this() {
    let mut m = MaybeUninit::<Box<u32>>::uninit();
    unsafe { m.assume_init_drop() }
}
pub fn a_parameter_cannot_prove_this<T>() {
    let mut m = MaybeUninit::<T>::uninit();
    unsafe { m.assume_init_drop() }
}
pub fn by_a_pointer_cannot_prove_this<T>() {
    let mut m = MaybeUninit::<T>::uninit();
    unsafe { ptr::drop_in_place(m.as_mut_ptr()) }
}
pub fn after_it_was_written<T>(x: T) {
    let mut m = MaybeUninit::<T>::uninit();
    m.write(x);
    unsafe { ptr::drop_in_place(m.as_mut_ptr()) }
}
pub fn in_the_same_place<T>(x: T, i: usize) {
    let mut m = [const { MaybeUninit::<T>::uninit() }; 4];
    if i < 4 {
        m[i].write(x);
        unsafe { m[i].assume_init_drop() }
    }
}
pub fn in_another_place_cannot_prove_this<T>(x: T, i: usize) {
    let mut m = [const { MaybeUninit::<T>::uninit() }; 4];
    if i < 4 {
        m[i].write(x);
        unsafe { m[0].assume_init_drop() }
    }
}
"#,
    );
}
