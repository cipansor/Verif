//! What a `static` that only the crate writes to can have: which functions a pointer in it leads to,
//! and which numbers are there.
#![cfg(target_arch = "x86_64")]

use crate::support::{none_is_proved, pick, told_apart, verify_all_src};
use verif::mir::verify::FnOutcome;

const HEAD: &str = r#"
use std::mem::transmute;
use std::sync::atomic::{AtomicPtr, Ordering::Relaxed};
type Raw = *mut ();
type Real = unsafe fn(u8) -> u8;
fn call(p: Raw, x: u8) -> u8 { unsafe { transmute::<Raw, fn(u8) -> u8>(p)(x) } }
"#;

/// What a crate writes that looks at the processor once: `$plain` is what runs without `avx2`.
const PICKS: &str = r#"
macro_rules! picks {
    ($fnty:ty, $x:ident, $plain:expr) => {{
        static FN: AtomicPtr<()> = AtomicPtr::new(detect as Raw);
        #[target_feature(enable = "avx2")]
        unsafe fn wide($x: u8) -> u8 { $x }
        unsafe fn plain($x: u8) -> u8 { $plain }
        unsafe fn detect($x: u8) -> u8 {
            let fun = if std::is_x86_feature_detected!("avx2") { wide as Real } else { plain as Real };
            FN.store(fun as Raw, Relaxed);
            fun($x)
        }
        let fun = FN.load(Relaxed);
        transmute::<Raw, $fnty>(fun)($x)
    }};
}
"#;

#[test]
fn a_function_that_is_picked_once_is_one_of_those_that_are_stored() {
    told_apart(&format!(
        "{HEAD}{PICKS}{}",
        r#"
/// ensures: ret == x
pub fn picked(x: u8) -> u8 { unsafe { picks!(unsafe fn(u8) -> u8, x, x) } }
/// ensures: ret == x
pub fn picked_cannot_prove_this(x: u8) -> u8 { unsafe { picks!(unsafe fn(u8) -> u8, x, x / 2) } }
/// ensures: ret <= x
pub fn either(x: u8) -> u8 { unsafe { picks!(unsafe fn(u8) -> u8, x, x / 2) } }
/// ensures: ret == x
pub fn written_out(x: u8) -> u8 {
    static FN: AtomicPtr<()> = AtomicPtr::new(detect as Raw);
    #[target_feature(enable = "avx2")]
    unsafe fn wide(x: u8) -> u8 { x }
    unsafe fn plain(x: u8) -> u8 { x }
    unsafe fn detect(x: u8) -> u8 {
        let fun = if std::is_x86_feature_detected!("avx2") { wide as Real } else { plain as Real };
        FN.store(fun as Raw, Relaxed);
        unsafe { fun(x) }
    }
    unsafe { transmute::<Raw, Real>(FN.load(Relaxed))(x) }
}
pub mod other {
    use super::*;
    static FN: AtomicPtr<()> = AtomicPtr::new(same as Raw);
    fn same(x: u8) -> u8 { x }
    fn next(x: u8) -> u8 { x.wrapping_add(1) }
    pub fn set() { FN.store(next as Raw, Relaxed); }
    /// ensures: ret == x || ret == x.wrapping_add(1)
    pub fn get(x: u8) -> u8 { call(FN.load(Relaxed), x) }
    /// ensures: ret == x.wrapping_add(1)
    pub fn get_cannot_prove_this(x: u8) -> u8 { call(FN.load(Relaxed), x) }
}
pub mod twice {
    use super::*;
    static FN: AtomicPtr<()> = AtomicPtr::new(same as Raw);
    fn same(x: u8) -> u8 { x }
    fn next(x: u8) -> u8 { x.wrapping_add(1) }
    fn far(x: u8) -> u8 { x.wrapping_add(2) }
    fn set() { FN.store(next as Raw, Relaxed); }
    pub fn both() { set(); FN.store(far as Raw, Relaxed); }
    /// ensures: ret.wrapping_sub(x) <= 2
    pub fn get(x: u8) -> u8 { call(FN.load(Relaxed), x) }
}
"#
    ));
    // That the program has got to where another one is there is not known.
    none_is_proved(&format!(
        "{HEAD}{}",
        r#"
static FN: AtomicPtr<()> = AtomicPtr::new(same as Raw);
fn same(x: u8) -> u8 { x }
fn next(x: u8) -> u8 { x.wrapping_add(1) }
fn far(x: u8) -> u8 { x.wrapping_add(2) }
fn set() { FN.store(next as Raw, Relaxed); }
pub fn both() { set(); FN.store(far as Raw, Relaxed); }
/// ensures: ret == x
pub fn none(x: u8) -> u8 { call(FN.load(Relaxed), x) }
/// ensures: ret.wrapping_sub(x) <= 1
pub fn one(x: u8) -> u8 { call(FN.load(Relaxed), x) }
/// ensures: ret.wrapping_sub(x) != 1
pub fn another(x: u8) -> u8 { call(FN.load(Relaxed), x) }
"#
    ));
}

/// What was not looked for before it was stored is not there on every processor.
#[test]
fn a_function_that_is_stored_unseen_is_only_for_some_processors() {
    let src = format!(
        "{HEAD}{}",
        r#"
/// ensures: ret == x
pub fn unseen(x: u8) -> u8 {
    static FN: AtomicPtr<()> = AtomicPtr::new(detect as Raw);
    #[target_feature(enable = "avx2")]
    unsafe fn wide(x: u8) -> u8 { x }
    unsafe fn detect(x: u8) -> u8 {
        if x > 3 { FN.store(wide as Real as Raw, Relaxed); }
        x
    }
    unsafe { transmute::<Raw, Real>(FN.load(Relaxed))(x) }
}
/// ensures: ret == x
pub fn seen(x: u8) -> u8 {
    static FN: AtomicPtr<()> = AtomicPtr::new(detect as Raw);
    #[target_feature(enable = "avx2")]
    unsafe fn wide(x: u8) -> u8 { x }
    unsafe fn detect(x: u8) -> u8 {
        if std::is_x86_feature_detected!("avx2") { FN.store(wide as Real as Raw, Relaxed); }
        x
    }
    unsafe { transmute::<Raw, Real>(FN.load(Relaxed))(x) }
}
"#
    );
    let Some(outcomes) = verify_all_src(&src) else { return };
    let needs = |name: &str| match pick(&outcomes, name) {
        FnOutcome::Verified { processor, .. } => processor.join(" "),
        o => panic!("`{name}`: {o}"),
    };
    assert_eq!((needs("unseen"), needs("seen")), ("avx2".into(), String::new()));
}

/// All that these say is true of the function that the `static` begins with, and each has another
/// that can be there, or can be there for all that is known.
#[test]
fn a_static_that_others_can_write_to_leads_anywhere() {
    let get = "/// ensures: ret == x\npub fn get(x: u8) -> u8 { call(FN.load(Relaxed), x) }";
    let one = |sight: &str, more: &str| {
        format!(
            "{HEAD}\n{sight} static FN: AtomicPtr<()> = AtomicPtr::new(same as Raw);
fn same(x: u8) -> u8 {{ x }}\nfn next(x: u8) -> u8 {{ x.wrapping_add(1) }}\n{more}\n{get}\n"
        )
    };
    for (sight, more) in [
        ("", "pub fn set() { FN.store(next as Raw, Relaxed); }"),
        ("pub", ""),
        ("#[unsafe(no_mangle)]", ""),
        ("", "pub fn give() -> &'static AtomicPtr<()> { &FN }"),
        ("", "pub static GIVEN: &AtomicPtr<()> = &FN;"),
        ("", "pub fn give(to: &mut &'static AtomicPtr<()>) { *to = &FN; }"),
        ("", "pub fn give() -> *mut Raw { FN.as_ptr() }"),
        ("", "pub fn set(p: Raw) { FN.store(p, Relaxed); }"),
        ("", "pub fn set() { FN.swap(next as Raw, Relaxed); }"),
        (
            "",
            "pub fn set() { let _ = FN.compare_exchange(same as Raw, next as Raw, Relaxed, Relaxed); }",
        ),
        ("", "pub fn set() { let at = &FN; at.store(next as Raw, Relaxed); }"),
        (
            "",
            "fn put(at: &AtomicPtr<()>) { at.store(next as Raw, Relaxed); }\npub fn set() { put(&FN); }",
        ),
        ("", "pub fn set() { let f = || FN.store(next as Raw, Relaxed); f(); }"),
        (
            "",
            "pub fn set<T: Default + Into<usize>>() { \
              FN.store(if T::default().into() > 3 { next as Raw } else { same as Raw }, Relaxed); }",
        ),
        (
            "",
            "pub trait Tr { fn set(); }\nimpl Tr for u8 { fn set() { FN.store(next as Raw, Relaxed); } }",
        ),
        (
            "",
            "pub struct S;\nimpl Drop for S { fn drop(&mut self) { FN.store(next as Raw, Relaxed); } }",
        ),
        ("", "pub fn set() { for _ in 0..3 { FN.store(next as Raw, Relaxed); } }"),
    ] {
        none_is_proved(&one(sight, more));
    }
    // Without any of these it is the only one.
    told_apart(&format!(
        "{}\n/// ensures: ret == x / 2\npub fn get_cannot_prove_this(x: u8) -> u8 {{ \
         call(FN.load(Relaxed), x) }}",
        one("", "")
    ));
}

/// A function that is called as one of another type is undefined, whatever it does.
#[test]
fn a_function_is_only_called_as_what_it_is() {
    none_is_proved(&format!(
        "{HEAD}{}",
        r#"
static FN: AtomicPtr<()> = AtomicPtr::new(same as Raw);
fn same(x: u8) -> u8 { x }
/// ensures: ret == x
pub fn of_a_sign(x: i8) -> i8 { unsafe { transmute::<Raw, fn(i8) -> i8>(FN.load(Relaxed))(x) } }
/// ensures: ret == x
pub fn of_c(x: u8) -> u8 { unsafe { transmute::<Raw, extern "C" fn(u8) -> u8>(FN.load(Relaxed))(x) } }
/// ensures: ret == x
pub fn of_more(x: u8) -> u8 { unsafe { transmute::<Raw, fn(u8, u8) -> u8>(FN.load(Relaxed))(x, 1) } }
/// ensures: ret == 0
pub fn as_a_number(x: u8) -> usize { FN.load(Relaxed) as usize }
"#
    ));
}

/// The dump prints where a function is in full where it is made a pointer, and nowhere else.
#[test]
fn a_function_is_known_by_its_path_as_a_pointer() {
    told_apart(
        r#"
pub mod inner {
    pub fn half(x: u8) -> u8 { x / 2 }
    pub fn ap(f: fn(u8) -> u8, x: u8) -> u8 { f(x) }
    /// ensures: ret == x / 2
    pub fn by_cast(x: u8) -> u8 { let f = half as fn(u8) -> u8; f(x) }
    /// ensures: ret == x / 2
    pub fn by_let(x: u8) -> u8 { let f: fn(u8) -> u8 = half; f(x) }
    /// ensures: ret == x / 2
    pub fn by_arg(x: u8) -> u8 { ap(half, x) }
    /// ensures: ret == x
    pub fn by_arg_cannot_prove_this(x: u8) -> u8 { ap(half, x) }
    /// ensures: ret == x
    pub fn within(x: u8) -> u8 { fn deep(x: u8) -> u8 { x } let f = deep as fn(u8) -> u8; f(x) }
    /// ensures: ret == x / 2
    pub fn within_cannot_prove_this(x: u8) -> u8 {
        fn deep(x: u8) -> u8 { x }
        let f = deep as fn(u8) -> u8;
        f(x)
    }
}
"#,
    );
}

/// A number that is only stored by the crate is one of those that it stores, and a processor on
/// which there is one has what was asked for before that.
#[test]
fn a_number_in_a_static_is_one_of_those_that_are_stored() {
    let picks = r#"
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering::*};
#[derive(Clone, Copy)]
pub enum Kind { Small, Wide }
#[target_feature(enable = "avx2")]
unsafe fn wide(x: u8) -> u8 { x }
fn encode(k: Option<Kind>) -> u8 {
    match k { None => 1, Some(Kind::Small) => 2, Some(Kind::Wide) => 3 }
}
fn decode(k: u8) -> Option<Kind> {
    match k { 1 => None, 2 => Some(Kind::Small), 3 => Some(Kind::Wide), _ => unreachable!() }
}
fn look() -> Option<Kind> {
    if std::is_x86_feature_detected!("avx2") { return Some(Kind::Wide); }
    if std::is_x86_feature_detected!("ssse3") { Some(Kind::Small) } else { None }
}
fn kind() -> Option<Kind> {
    static CACHE: AtomicU8 = AtomicU8::new(0);
    match CACHE.load(Relaxed) {
        0 => { let k = look(); CACHE.store(encode(k), Relaxed); k }
        code => decode(code),
    }
}
"#;
    told_apart(&format!(
        "{picks}{}",
        r#"
/// ensures: ret == x
pub fn run(x: u8) -> u8 { match kind() { Some(Kind::Wide) => unsafe { wide(x) }, _ => x } }
/// ensures: ret == x
pub fn run_cannot_prove_this(x: u8) -> u8 {
    match kind() { Some(Kind::Wide) => unsafe { wide(x) }, _ => x / 2 }
}
static NEVER: AtomicBool = AtomicBool::new(false);
/// ensures: !ret
pub fn never() -> bool { NEVER.load(Relaxed) }
/// ensures: ret
pub fn never_cannot_prove_this() -> bool { NEVER.load(Relaxed) }
static MODE: AtomicU8 = AtomicU8::new(4);
pub fn set(wide: bool) { MODE.store(if wide { 8 } else { 4 }, Relaxed) }
/// ensures: ret == 4 || ret == 8
pub fn mode() -> u8 { MODE.load(Relaxed) }
/// ensures: ret == 8
pub fn mode_cannot_prove_this() -> u8 { MODE.load(Relaxed) }
"#
    ));
    let src = format!(
        "{picks}{}",
        r#"
/// ensures: ret == x
pub fn sure(x: u8) -> u8 { match kind() { Some(Kind::Wide) => unsafe { wide(x) }, _ => x } }
/// ensures: ret == x
pub fn unsure(x: u8) -> u8 { match kind() { Some(Kind::Small) => unsafe { wide(x) }, _ => x } }
"#
    );
    if let Some(outcomes) = verify_all_src(&src) {
        let needs = |name: &str| match pick(&outcomes, name) {
            FnOutcome::Verified { processor, .. } => processor.join(" "),
            o => panic!("`{name}`: {o}"),
        };
        assert_eq!((needs("sure"), needs("unsure")), (String::new(), "avx2".into()));
    }
    // Each of these can have another number at some time.
    none_is_proved(
        r#"
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering::*};
static MODE: AtomicU8 = AtomicU8::new(4);
pub fn set(wide: bool) { MODE.store(if wide { 8 } else { 4 }, Relaxed) }
/// ensures: ret == 4
pub fn mode() -> u8 { MODE.load(Relaxed) }
static GIVEN: AtomicU8 = AtomicU8::new(4);
pub fn give(x: u8) { GIVEN.store(x, Relaxed) }
/// ensures: ret == 4
pub fn given() -> u8 { GIVEN.load(Relaxed) }
static COUNT: AtomicUsize = AtomicUsize::new(0);
/// ensures: ret == 0
pub fn count() -> usize { COUNT.fetch_add(1, Relaxed) }
static SUM: AtomicUsize = AtomicUsize::new(0);
/// ensures: ret == 0
pub fn sum() -> usize { let now = SUM.load(Relaxed); SUM.store(now + 1, Relaxed); now }
static PAIR: AtomicU8 = AtomicU8::new(4);
pub fn set_pair(x: bool) { PAIR.store(5, Relaxed); if x { PAIR.store(6, Relaxed) } }
/// ensures: ret <= 5
pub fn pair() -> u8 { PAIR.load(Relaxed) }
static OPEN: AtomicU8 = AtomicU8::new(4);
pub fn open() -> &'static AtomicU8 { &OPEN }
/// ensures: ret == 4
pub fn opened() -> u8 { OPEN.load(Relaxed) }
pub static SEEN: AtomicU8 = AtomicU8::new(4);
/// ensures: ret == 4
pub fn seen() -> u8 { SEEN.load(Relaxed) }
static ROW: [AtomicU8; 2] = [AtomicU8::new(4), AtomicU8::new(4)];
pub fn set_row() { ROW[1].store(5, Relaxed) }
/// ensures: ret == 4
pub fn row(i: usize) -> u8 { ROW[i % 2].load(Relaxed) }
"#,
    );
}
