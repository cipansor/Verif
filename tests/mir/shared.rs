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
    // Nobody else has these, so to say that they can be anything would be wrong as well.
    none_is_proved(
        r#"
use std::sync::atomic::{AtomicU32, Ordering};
pub struct Own { n: AtomicU32 }
/// ensures: ret == 5
pub fn own() -> u32 { let a = AtomicU32::new(6); a.load(Ordering::Relaxed) }
/// ensures: ret == 1
pub fn alone(o: &mut Own) -> u32 { *o.n.get_mut() = 0; o.n.load(Ordering::SeqCst) }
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
