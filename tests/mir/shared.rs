//! What there is one of for the whole program: a `static`, and an atomic that other threads
//! have as well.

use crate::support::{none_is_proved, sorted, told_apart};

#[test]
fn a_static_that_nobody_can_write_to_has_its_value() {
    told_apart(
        r#"
static TABLE: [u8; 4] = [1, 2, 3, 4];
static NAMES: &[&str] = &["a", "bc"];
const fn squares() -> [u16; 8] {
    let mut a = [0; 8];
    let mut i = 0;
    while i < 8 { a[i] = (i * i) as u16; i += 1; }
    a
}
static SQUARES: [u16; 8] = squares();
pub mod inner { pub static TABLE: [u8; 4] = [9; 4]; }

/// ensures: ret == 3
pub fn third() -> u8 { TABLE[2] }
/// ensures: ret == 4
pub fn third_cannot_prove_this() -> u8 { TABLE[2] }
/// requires: i < 4
/// ensures: ret as usize == i + 1
pub fn any(i: usize) -> u8 { TABLE[i] }
/// requires: i <= 4
pub fn any_cannot_prove_this(i: usize) -> u8 { TABLE[i] }
/// ensures: ret == 9
pub fn other(i: usize) -> u8 { inner::TABLE[i % 4] }
/// ensures: ret == 3
pub fn other_cannot_prove_this() -> u8 { inner::TABLE[2] }
/// ensures: ret == 2
pub fn name() -> usize { NAMES[1].len() }
/// ensures: ret == 1
pub fn name_cannot_prove_this() -> usize { NAMES[1].len() }
/// requires: i < 8
/// ensures: ret as usize == i * i
pub fn square(i: usize) -> u16 { SQUARES[i] }
/// requires: i < 8
/// ensures: ret as usize == i * 2
pub fn square_cannot_prove_this(i: usize) -> u16 { SQUARES[i] }
"#,
    );
    none_is_proved(
        r#"
static mut COUNT: u32 = 5;
static LOCK: std::sync::Mutex<u32> = std::sync::Mutex::new(5);
/// ensures: ret == 5
pub fn count() -> u32 { unsafe { COUNT } }
/// ensures: ret == 5
pub fn locked() -> u32 { *LOCK.lock().unwrap() }
"#,
    );
}

/// A loop that fills a table is run to its end, however long the table is. What a trait leaves open
/// can be any number, and the loop for it is as long as that.
#[test]
fn a_table_that_a_loop_fills_has_its_values() {
    sorted(
        r#"
const fn letters(more: bool) -> [bool; 256] {
    let mut t = [false; 256];
    let mut i = 0usize;
    while i < 256 {
        let c = i as u8;
        t[i] = c.is_ascii_alphabetic() || more && matches!(c, b'_' | b'.');
        i += 1;
    }
    t
}
static WORD: [bool; 256] = letters(true);
const PLAIN: [bool; 256] = letters(false);
/// ensures: !ret || b < 128
pub fn in_word(b: u8) -> bool { WORD[b as usize] }
/// ensures: !ret || b != 46
pub fn in_word_cannot_prove_this(b: u8) -> bool { WORD[b as usize] }
/// ensures: ret == (b >= 65 && b <= 90 || b >= 97 && b <= 122)
pub fn is_plain(b: u8) -> bool { PLAIN[b as usize] }

const fn sums_is_not_known<const N: usize>() -> [u32; N] {
    let mut t = [0; N];
    let mut i = 1;
    while i < N { t[i] = t[i - 1] + i as u32; i += 1; }
    t
}
const SUMS: [u32; 40] = sums_is_not_known::<40>();
/// requires: i < 40
/// ensures: ret <= 780
pub fn sum(i: usize) -> u32 { SUMS[i] }
/// requires: i < 40
/// ensures: ret < 780
pub fn sum_cannot_prove_this(i: usize) -> u32 { SUMS[i] }

pub trait Size {
    const N: usize;
    const LAST: usize = { let mut i = 0; while i < Self::N { i += 1; } i };
}
pub struct Big;
impl Size for Big { const N: usize = 300; }
/// ensures: ret == 300
pub fn of_big() -> usize { Big::LAST }
/// ensures: ret == 299
pub fn of_big_cannot_prove_this() -> usize { Big::LAST }
/// ensures: ret < 50
pub fn of_any_is_not_known<T: Size>() -> usize { T::LAST }
"#,
    );
}

#[test]
fn an_atomic_that_others_have_can_be_anything_each_time() {
    told_apart(
        r#"
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
/// ensures: ret == ret
pub fn count(a: &AtomicUsize) -> usize { a.fetch_add(1, Ordering::Relaxed).wrapping_add(1) }
/// ensures: ret == ret
pub fn count_cannot_prove_this(a: &AtomicUsize) -> usize { a.fetch_add(1, Ordering::Relaxed) + 1 }
/// ensures: ret % 2 == 0
pub fn even(a: &AtomicU32) -> u32 { a.load(Ordering::Acquire) & !1 }
/// ensures: ret == 0
pub fn twice_cannot_prove_this(a: &AtomicU32) -> u32 {
    a.load(Ordering::Acquire) ^ a.load(Ordering::Acquire)
}
/// ensures: ret == 5
pub fn stored_cannot_prove_this(a: &AtomicU32) -> u32 {
    a.store(5, Ordering::Release);
    a.load(Ordering::Acquire)
}
fn order(load: bool) -> Ordering { if load { Ordering::Acquire } else { Ordering::Release } }
/// ensures: true
pub fn ordered(a: &AtomicU32) { a.store(1, order(false)); let _ = a.load(order(true)); }
/// ensures: true
pub fn ordered_cannot_prove_this(a: &AtomicU32) { a.store(1, order(true)); }
/// ensures: ret.is_err() || !ret.unwrap()
/// ensures: ret.is_ok() || ret.unwrap_err()
pub fn take(a: &AtomicBool) -> Result<bool, bool> {
    a.compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
}
/// ensures: ret.is_ok() || ret.unwrap_err()
pub fn take_cannot_prove_this(a: &AtomicBool) -> Result<bool, bool> {
    a.compare_exchange_weak(false, true, Ordering::AcqRel, Ordering::Acquire)
}
/// requires: xs.len() > 0
/// ensures: ret == ret
pub fn one_of(xs: &[AtomicU32], i: usize) -> u32 { xs[i % xs.len()].load(Ordering::SeqCst) }
/// ensures: ret == ret
pub fn one_of_cannot_prove_this(xs: &[AtomicU32], i: usize) -> u32 { xs[i].load(Ordering::SeqCst) }
"#,
    );
}

/// What a function made, was given by value or has a `&mut` to is an atomic that no other thread
/// has, until such code is given a `&` to it.
#[test]
fn what_is_in_an_atomic_that_nobody_else_has_is_known() {
    sorted(
        r#"
use std::sync::atomic::*;
/// ensures: ret == 3
pub fn counted() -> u32 { let a = AtomicU32::new(1); a.fetch_add(2, Ordering::Relaxed); a.load(Ordering::SeqCst) }
/// ensures: ret == 2
pub fn counted_cannot_prove_this() -> u32 { let a = AtomicU32::new(1); a.fetch_add(2, Ordering::Relaxed); a.load(Ordering::SeqCst) }
fn next(a: &AtomicU32) -> u32 { a.fetch_add(1, Ordering::Relaxed) }
/// ensures: ret == 1
pub fn by_callee() -> u32 { let a = AtomicU32::new(0); next(&a); next(&a) }
/// ensures: ret == n
pub fn in_a_loop(n: u32) -> u32 { let a = AtomicU32::new(0); let mut i = 0; while i < n { next(&a); i += 1; } a.into_inner() }
/// ensures: ret == n + 1
pub fn in_a_loop_cannot_prove_this(n: u32) -> u32 { let a = AtomicU32::new(0); let mut i = 0; while i < n { next(&a); i += 1; } a.into_inner() }
/// ensures: ret == 0
pub fn shown_is_not_known(f: impl Fn(&AtomicU32)) -> u32 { let a = AtomicU32::new(0); f(&a); a.load(Ordering::SeqCst) }
/// ensures: ret == 0
pub fn shown_later(f: impl Fn(&AtomicU32)) -> u32 { let a = AtomicU32::new(0); let r = a.load(Ordering::SeqCst); f(&a); r }
/// ensures: ret == 0
pub fn stored_after_is_not_known(f: impl Fn(&AtomicU32)) -> u32 { let a = AtomicU32::new(0); f(&a); a.store(0, Ordering::Relaxed); a.load(Ordering::SeqCst) }
/// ensures: ret == 0
pub fn not_shown(f: impl Fn(u32)) -> u32 { let a = AtomicU32::new(0); f(3); a.load(Ordering::SeqCst) }
pub struct Counter { n: AtomicUsize, most: usize }
/// ensures: ret == (5, 5, -7, 9, 1)
pub fn all_of_them() -> (i32, i32, i32, i32, i32) {
    let a = AtomicI32::new(5);
    let b = a.swap(-7, Ordering::AcqRel);
    let c = a.fetch_max(9, Ordering::AcqRel);
    let d = a.fetch_min(1, Ordering::AcqRel);
    (b, 5, c, d, a.load(Ordering::Acquire))
}
/// ensures: ret == (Ok(5), Err(6), 6)
pub fn exchanged() -> (Result<i32, i32>, Result<i32, i32>, i32) {
    let a = AtomicI32::new(5);
    let x = a.compare_exchange(5, 6, Ordering::SeqCst, Ordering::Relaxed);
    let y = a.compare_exchange(5, 7, Ordering::SeqCst, Ordering::Relaxed);
    (x, y, a.into_inner())
}
/// ensures: ret.is_ok()
pub fn weakly_cannot_prove_this() -> Result<i32, i32> {
    let a = AtomicI32::new(5);
    a.compare_exchange_weak(5, 6, Ordering::SeqCst, Ordering::Relaxed)
}
/// ensures: ret == 6 || ret == 5
pub fn weakly() -> i32 {
    let a = AtomicI32::new(5);
    let _ = a.compare_exchange_weak(5, 6, Ordering::SeqCst, Ordering::Relaxed);
    a.into_inner()
}
/// ensures: ret == ((x & y) | z) ^ !(x & z)
pub fn bits(x: u8, y: u8, z: u8) -> u8 {
    let a = AtomicU8::new(x);
    a.fetch_and(y, Ordering::Relaxed); a.fetch_or(z, Ordering::Relaxed);
    let b = AtomicU8::from(x);
    b.fetch_nand(z, Ordering::Relaxed);
    a.fetch_xor(b.load(Ordering::Relaxed), Ordering::Relaxed);
    a.load(Ordering::Relaxed)
}
/// ensures: ret == !(x && y)
pub fn flags(x: bool, y: bool) -> bool {
    let a = AtomicBool::new(x);
    a.fetch_nand(y, Ordering::Relaxed);
    a.load(Ordering::Relaxed)
}
/// ensures: ret == 0
pub fn by_default() -> usize { AtomicUsize::default().into_inner() }
pub fn wrong_order_cannot_prove_this(b: bool) -> u8 { AtomicU8::new(1).load(if b { Ordering::Release } else { Ordering::Acquire }) }
const C: AtomicU32 = AtomicU32::new(7);
/// ensures: ret == 14
pub fn of_a_constant() -> u32 { C.fetch_add(1, Ordering::Relaxed); C.load(Ordering::Relaxed) + C.load(Ordering::Relaxed) }
/// ensures: ret == 0
pub fn stored_away_is_not_known(p: &AtomicPtr<AtomicU32>) -> u32 {
    let a = AtomicU32::new(0);
    p.store(&a as *const AtomicU32 as *mut AtomicU32, Ordering::Release);
    a.load(Ordering::SeqCst)
}
/// ensures: ret == 5
pub fn of_a_pointer() -> u32 {
    let mut x = 5; let a = AtomicPtr::new(&raw mut x);
    unsafe { *a.load(Ordering::Relaxed) }
}
/// ensures: ret == 5
pub fn of_a_pointer_swapped() -> u32 {
    let (mut x, mut y) = (5, 6); let a = AtomicPtr::new(&raw mut y);
    let was = a.swap(&raw mut x, Ordering::Relaxed);
    unsafe { *was = 9; *a.load(Ordering::Relaxed) }
}
/// ensures: ret == 0
pub fn a_row(i: usize) -> u32 {
    let a = [const { AtomicU32::new(0) }; 4];
    if i >= 4 { return 0; }
    a[i].load(Ordering::Relaxed)
}
/// ensures: ret == v.len()
pub fn counts(v: &[u32]) -> usize { let a = AtomicUsize::new(0); v.iter().for_each(|_| { a.fetch_add(1, Ordering::Relaxed); }); a.into_inner() }
/// ensures: ret == 3
pub fn through_mut(mut x: AtomicU32) -> u32 { *x.get_mut() = 3; let y = &x; y.load(Ordering::Relaxed) }
/// ensures: ret == 1
pub fn swapped() -> u32 { let mut a = AtomicU32::new(0); let mut b = AtomicU32::new(1); std::mem::swap(&mut a, &mut b); b.store(9, Ordering::Relaxed); a.into_inner() }
fn make() -> AtomicU32 { AtomicU32::new(4) }
/// ensures: ret == 4
pub fn made() -> u32 { make().load(Ordering::Relaxed) }
/// ensures: ret == 0
pub fn first_or_second_cannot_prove_this(b: bool) -> u32 {
    let (x, y) = (AtomicU32::new(0), AtomicU32::new(0));
    let r = if b { &x } else { &y };
    r.store(4, Ordering::Relaxed);
    x.load(Ordering::Relaxed)
}
/// ensures: ret == if b { 4 } else { 0 }
pub fn first_or_second(b: bool) -> u32 {
    let (x, y) = (AtomicU32::new(0), AtomicU32::new(0));
    let r = if b { &x } else { &y };
    r.store(4, Ordering::Relaxed);
    x.load(Ordering::Relaxed)
}
/// ensures: ret == 4
pub fn one_shown_is_not_known(b: bool, f: impl Fn(&AtomicU32)) -> u32 {
    let (x, y) = (AtomicU32::new(4), AtomicU32::new(4));
    f(&y);
    let r = if b { &x } else { &y };
    r.load(Ordering::Relaxed)
}
/// ensures: ret == 0
pub fn threads_is_not_known() -> u32 { let a = AtomicU32::new(0); std::thread::scope(|s| { s.spawn(|| a.store(3, Ordering::Relaxed)); }); a.into_inner() }
/// ensures: a.load(Ordering::Relaxed) <= old(a.load(Ordering::Relaxed)) + 1
/// requires: a.load(Ordering::Relaxed) < 100
pub fn at_most(a: &mut AtomicU32, b: bool) { if b { a.fetch_add(1, Ordering::Relaxed); } }
/// ensures: ret <= 1
pub fn at_most_used() -> u32 { let mut a = AtomicU32::new(0); at_most(&mut a, true); a.into_inner() }
/// ensures: ret == 0
pub fn by_closure_is_not_known(f: impl Fn(&dyn Fn())) -> u32 { let a = AtomicU32::new(0); f(&|| { a.fetch_add(1, Ordering::Relaxed); }); a.into_inner() }
/// ensures: ret == 1
pub fn leaked_is_not_known(f: impl Fn(&'static AtomicU32)) -> u32 { let a: &'static AtomicU32 = Box::leak(Box::new(AtomicU32::new(1))); f(a); f(a); a.load(Ordering::Relaxed) }
/// ensures: ret == 0
pub fn elements_is_not_known(v: &mut [AtomicU32]) -> u32 { if v.is_empty() { return 0; } v[0].store(0, Ordering::Relaxed); v[0].load(Ordering::Relaxed) }
"#,
    );
    none_is_proved(
        r#"
use std::sync::atomic::{AtomicU32, Ordering};
/// ensures: a.load(Ordering::Relaxed) == 1
pub fn shared(a: &AtomicU32) { a.store(1, Ordering::Relaxed); }
/// ensures: !std::ptr::eq(a, b)
pub fn apart(a: &AtomicU32, b: &AtomicU32) {}
/// ensures: ret
pub fn are_apart(a: &AtomicU32, b: &AtomicU32) -> bool { !std::ptr::eq(a, b) }
"#,
    );
}

#[test]
fn a_static_atomic_is_only_known_at_the_start() {
    told_apart(
        r#"
use std::sync::atomic::{AtomicU64, Ordering};
pub struct Stats { hits: AtomicU64, most: usize }
static NEXT: AtomicU64 = AtomicU64::new(1);
static STATS: Stats = Stats { hits: AtomicU64::new(0), most: 3 };
/// ensures: ret == ret
pub fn next() -> u64 { NEXT.fetch_add(1, Ordering::Relaxed) }
/// ensures: ret == 2
pub fn next_cannot_prove_this() -> u64 { NEXT.fetch_add(1, Ordering::Relaxed) }
/// ensures: ret == xs[3]
pub fn beside(xs: &[u8; 4]) -> u8 {
    STATS.hits.fetch_add(1, Ordering::Relaxed);
    xs[STATS.most]
}
/// ensures: ret == xs[2]
pub fn beside_cannot_prove_this(xs: &[u8; 4]) -> u8 {
    STATS.hits.fetch_add(1, Ordering::Relaxed);
    xs[STATS.most]
}
"#,
    );
    // Each of these is right the first time, and wrong only if somebody else writes there.
    none_is_proved(
        r#"
use std::sync::atomic::{AtomicU64, Ordering};
static NEXT: AtomicU64 = AtomicU64::new(1);
/// ensures: ret == 1
pub fn first() -> u64 { NEXT.fetch_add(1, Ordering::Relaxed) }
/// ensures: ret == 2
pub fn second() -> u64 {
    NEXT.fetch_add(1, Ordering::Relaxed);
    NEXT.load(Ordering::Relaxed)
}
"#,
    );
}

/// What only goes wrong for a value that somebody else has to write is not reported as a bug.
#[test]
fn what_another_function_writes_to_a_static_is_not_made_up() {
    use crate::support::{pick, verify_all_src};
    let Some(outcomes) = verify_all_src(
        r#"
use std::sync::atomic::{AtomicU8, Ordering};
pub static STATE: AtomicU8 = AtomicU8::new(0);
/// ensures: ret < 3
pub fn state() -> u8 {
    match STATE.load(Ordering::Acquire) { 0 => 0, 1 => 1, 2 => 2, _ => unreachable!() }
}
/// ensures: ret < 3
pub fn started() -> u8 {
    match STATE.load(Ordering::Acquire) { 1 => 1, 2 => 2, _ => unreachable!() }
}
/// ensures: ret < 3
pub fn stored() -> u8 {
    STATE.store(1, Ordering::Release);
    match STATE.load(Ordering::Acquire) { 1 => 1, 2 => 2, _ => unreachable!() }
}
"#,
    ) else {
        return;
    };
    use verif::mir::verify::FnOutcome::{Failed, Incomplete};
    assert!(matches!(pick(&outcomes, "state"), Incomplete { .. }));
    assert!(matches!(pick(&outcomes, "started"), Failed { .. }));
    assert!(matches!(pick(&outcomes, "stored"), Incomplete { .. }));
}

/// The id of a `static` says more of its path than the item does, and where another one has the
/// same name, it is not taken for that one.
#[test]
fn a_static_is_found_by_the_path_in_its_id() {
    told_apart(
        r#"
pub static ONE: u8 = 1;
pub mod outer {
    static ONE: u8 = 2;
    pub mod inner { pub static ONE: u8 = 3; pub static ONLY: u8 = 4; }
    /// ensures: ret == 2
    pub fn second() -> u8 { ONE }
    /// ensures: ret == 1
    pub fn second_cannot_prove_this() -> u8 { ONE }
    /// ensures: ret == 3
    pub fn third() -> u8 { inner::ONE }
    /// ensures: ret == 2
    pub fn third_cannot_prove_this() -> u8 { inner::ONE }
    /// ensures: ret == 4
    pub fn only() -> u8 { inner::ONLY }
}
/// ensures: ret == 1
pub fn first() -> u8 { ONE }
/// ensures: ret == 5
pub fn own() -> u8 { static ONE: u8 = 5; ONE }
/// ensures: ret == 1
pub fn own_cannot_prove_this() -> u8 { static ONE: u8 = 5; ONE }
"#,
    );
    // An item of an `impl` is printed under another path, and here `both` is two things.
    none_is_proved(
        r#"
pub static ONE: u8 = 1;
pub struct S;
impl S {
    /// ensures: ret == 1
    pub fn method() -> u8 { static ONE: u8 = 2; ONE }
}
pub mod both { pub static ONE: u8 = 3; }
/// ensures: ret == 1 || ret == 3
pub fn both() -> u8 { static ONE: u8 = 4; ONE }
"#,
    );
}

/// A raw pointer that goes into an atomic is one that another thread can take out, and write there.
#[test]
fn what_a_pointer_in_an_atomic_leads_to_can_change() {
    sorted(
        r#"
use std::cell::Cell;
use std::sync::atomic::*;
static P: AtomicPtr<u32> = AtomicPtr::new(std::ptr::null_mut());
static F: AtomicBool = AtomicBool::new(false);
/// ensures: ret == 5
pub fn leaked_is_not_known() -> u32 {
    let b: *mut u32 = Box::into_raw(Box::new(5));
    P.store(b, Ordering::Release);
    if F.load(Ordering::Acquire) { unsafe { *b } } else { 5 }
}
/// ensures: ret == 5
pub fn given_is_not_known(p: &AtomicPtr<u32>, f: &AtomicBool) -> u32 {
    let b: *mut u32 = Box::into_raw(Box::new(5));
    p.store(b, Ordering::Release);
    if f.load(Ordering::Acquire) { unsafe { *b } } else { 5 }
}
/// ensures: ret == 5
pub fn by_mut_is_not_known(p: &AtomicPtr<u32>, f: &AtomicBool, x: &'static mut u32) -> u32 {
    *x = 5;
    let b: *mut u32 = x;
    p.store(b, Ordering::Release);
    if f.load(Ordering::Acquire) { unsafe { *b } } else { 5 }
}
/// ensures: ret == 5
pub fn cell_is_not_known(p: &AtomicPtr<Cell<u32>>, f: &AtomicBool) -> u32 {
    let b: *mut Cell<u32> = Box::into_raw(Box::new(Cell::new(5)));
    p.store(b, Ordering::Release);
    if f.load(Ordering::Acquire) { unsafe { (*b).get() } } else { 5 }
}
/// ensures: ret == 5
pub fn moved_away_is_not_known(p: &AtomicPtr<[u32; 2]>, f: &AtomicBool) -> u32 {
    let b: *mut [u32; 2] = Box::into_raw(Box::new([5; 2]));
    p.store(b, Ordering::Release);
    if f.load(Ordering::Acquire) { unsafe { (*b)[1] } } else { 5 }
}
/// ensures: ret == 5
pub fn nothing_is_stored() -> u32 {
    let b: *mut u32 = Box::into_raw(Box::new(5));
    P.store(std::ptr::null_mut(), Ordering::Release);
    if F.load(Ordering::Acquire) { unsafe { *b } } else { 5 }
}
"#,
    );
}

/// Whoever is given an address as a number can make a pointer of it. One that is only looked at
/// with `addr`, or made of a `&`, gives no right to write there.
#[test]
fn what_is_at_an_address_that_was_given_away_can_change() {
    sorted(
        r#"
use std::cell::Cell;
use std::sync::atomic::*;
/// ensures: ret == 5
pub fn number_to_code_is_not_known(f: impl Fn(usize)) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    f(p as usize);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn number_stored_is_not_known(a: &AtomicUsize, g: &AtomicBool) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    a.store(p as usize, Ordering::Release);
    if g.load(Ordering::Acquire) { unsafe { *p } } else { 5 }
}
/// ensures: ret == 5
pub fn number_swapped_is_not_known(a: &AtomicUsize, g: &AtomicBool) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    a.fetch_add(p as usize, Ordering::Release);
    if g.load(Ordering::Acquire) { unsafe { *p } } else { 5 }
}
/// ensures: ret == 5
pub fn pointer_to_code_is_not_known(f: impl Fn(*mut u32)) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    f(p);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn number_plus_is_not_known(f: impl Fn(usize)) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    let n = (p as usize) ^ 1;
    f(n);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn number_in_struct_is_not_known(f: impl Fn(&(u8, usize))) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    f(&(1, p as usize));
    unsafe { *p }
}
/// ensures: ret == 5
pub fn exposed_is_not_known(f: impl Fn(usize)) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    f(p.expose_provenance());
    unsafe { *p }
}
/// ensures: ret == 5
pub fn vec_is_not_known(f: impl Fn(usize)) -> u8 {
    let mut v = vec![5u8, 5];
    let p = v.as_mut_ptr();
    f(p as usize);
    v[1]
}
/// ensures: ret == 5
pub fn in_a_loop_is_not_known(f: impl Fn(usize), n: u32) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    let mut a = 0;
    let mut r = 5;
    let mut i = 0;
    while i < n { f(a); r = unsafe { *p }; a = p as usize; i += 1; }
    r
}
/// ensures: ret == 5
pub fn on_one_way_is_not_known(f: impl Fn(usize), n: u32) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    let mut a = 0;
    if n > 3 { a = p as usize; }
    f(a);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn a_cell_is_not_known(f: impl Fn(usize)) -> u32 {
    let x = std::cell::Cell::new(5u32);
    let p: *const std::cell::Cell<u32> = &x;
    f(p as usize);
    x.get()
}
/// ensures: ret == 5
pub fn addr(f: impl Fn(usize)) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    f(p.addr());
    unsafe { *p }
}
/// ensures: ret == 5
pub fn only_read(f: impl Fn(usize)) -> u32 {
    let x = 5u32;
    let p = &raw const x;
    f(p as usize);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn only_shared(f: impl Fn(usize)) -> u32 {
    let mut x = 4u32;
    x += 1;
    let p: *const u32 = &x;
    f(p as usize);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn number_in_a_cell_is_not_known(c: &Cell<usize>, f: impl Fn()) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    c.set(p as usize);
    f();
    unsafe { *p }
}
"#,
    );
}

/// The same where the function that does it is not looked into.
#[test]
fn what_a_callee_gave_the_address_of_can_change() {
    sorted(
        r#"
use std::sync::atomic::*;
static P: AtomicPtr<u32> = AtomicPtr::new(std::ptr::null_mut());
/// decreases: n
/// ensures: *x == old(*x)
fn number(x: &mut u32, n: u32) -> usize { if n == 0 { return x as *mut u32 as usize; } number(x, n - 1) }
/// ensures: ret == 5
pub fn by_a_contract_is_not_known(f: impl Fn(usize), k: u32) -> u32 {
    let mut x = 5u32;
    let n = number(&mut x, k);
    f(n);
    x
}
/// decreases: n
/// ensures: *x == old(*x)
fn stores_said(x: &mut u32, n: u32) { if n == 0 { P.store(x, Ordering::Release); return; } stores_said(x, n - 1) }
/// ensures: ret == 5
pub fn by_a_store_is_not_known(f: impl Fn(), k: u32) -> u32 {
    let mut x = 5u32;
    stores_said(&mut x, k);
    f();
    x
}
"#,
    );
}

/// The same as for a `Cell`: after a loop a reference can lead to each atomic that there is.
#[test]
fn a_reference_that_a_loop_replaced_leads_to_any_atomic() {
    sorted(
        r#"
use std::sync::atomic::{AtomicU32, Ordering};
/// ensures: ret == 0
pub fn moved_at_cannot_prove_this(n: u32) -> u32 {
    let a = AtomicU32::new(0); let b = AtomicU32::new(0);
    let mut r = &b; let mut i = 0;
    while i < n { r = if i % 2 == 0 { &a } else { &b }; i += 1; }
    r.store(1, Ordering::Relaxed);
    a.load(Ordering::Relaxed)
}
/// ensures: ret == 0
pub fn moved_at_2_cannot_prove_this(n: u32) -> u32 {
    let a = AtomicU32::new(0); let b = AtomicU32::new(0);
    let mut v = vec![&b]; let mut i = 0;
    while i < n { v.push(&a); i += 1; }
    let k = v.len() - 1;
    v[k].store(1, Ordering::Relaxed);
    a.load(Ordering::Relaxed)
}
/// ensures: ret == 0
pub fn moved_at_3_cannot_prove_this(n: u32) -> u32 {
    let a = AtomicU32::new(0); let b = AtomicU32::new(0);
    let mut v = [&b, &b]; let mut i = 0;
    while i < n { v[(i % 2) as usize] = &a; i += 1; }
    v[1].store(1, Ordering::Relaxed);
    a.load(Ordering::Relaxed)
}
/// decreases: n
fn pick_at_is_not_known<'a>(a: &'a AtomicU32, b: &'a AtomicU32, n: u32) -> &'a AtomicU32 { if n == 0 { a } else { pick_at_is_not_known(b, a, n - 1) } }
/// ensures: ret == 0
pub fn picked_at_cannot_prove_this(n: u32) -> u32 { let (a, b) = (AtomicU32::new(0), AtomicU32::new(0)); pick_at_is_not_known(&a, &b, n).store(1, Ordering::Relaxed); a.load(Ordering::Relaxed) }
"#,
    );
}
