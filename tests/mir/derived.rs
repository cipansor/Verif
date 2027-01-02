//! What `#[derive]` and macros make, which `--all-functions` checks too, and what the library
//! does with each part of a value.

use crate::driver::verdicts;
use crate::support::{
    Files, none_is_proved, pick, probe_opts, rustc, sorted, told_apart, verify_all_src,
};
use verif::mir::verify::{FnOutcome, MirOptions};

/// The verdicts on every function of a source, whether it has a contract or not.
fn on_every_function(source: &str) -> Option<Vec<String>> {
    rustc()?;
    let files = Files::new(&[("f.rs", source)]);
    let every = MirOptions { all_functions: true, ..probe_opts() };
    Some(verdicts(&files.verify("f.rs", &every)))
}

/// A part whose own `clone`, `fmt`, `eq` and so on can panic makes what is derived over it panic,
/// and one of the library does not.
#[test]
fn what_is_derived_is_checked_too() {
    let source = r#"
use std::cmp::Ordering;
use std::fmt;
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Fine { pub a: u8, pub b: Vec<Option<i32>>, pub c: (String, [u16; 3]) }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Kind { #[default] None, One(u8), Two { x: String, y: Vec<Fine> } }

pub struct Bad(u8);
impl Clone for Bad { fn clone(&self) -> Bad { assert!(self.0 != 1); Bad(self.0) } }
impl fmt::Debug for Bad {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { assert!(self.0 != 2); f.write_str("") }
}
impl PartialEq for Bad { fn eq(&self, o: &Bad) -> bool { assert!(self.0 != 3); self.0 == o.0 } }
impl PartialOrd for Bad {
    fn partial_cmp(&self, _: &Bad) -> Option<Ordering> { assert!(self.0 != 4); None }
}
impl std::hash::Hash for Bad {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) { assert!(self.0 != 5); }
}
#[derive(Clone, Debug, PartialEq, PartialOrd, Hash)]
pub struct Has { pub n: u8, pub bad: Bad }

macro_rules! made { ($n:ident, $e:expr) => { pub fn $n(x: u8) -> u8 { $e / (x | 1) } }; }
made!(by_a_macro, 100);
"#;
    let Some(all) = on_every_function(source) else { return };
    for ty in ["Fine", "Kind"] {
        for method in ["clone", "fmt", "eq", "partial_cmp", "cmp", "hash", "default"] {
            let one = format!("{ty}::{method}: verified");
            assert!(all.contains(&one), "`{one}` is not in {all:#?}");
        }
    }
    for ty in ["Bad", "Has"] {
        for method in ["clone", "fmt", "eq", "partial_cmp", "hash"] {
            let one = format!("{ty}::{method}: failed");
            assert!(all.contains(&one), "`{one}` is not in {all:#?}");
        }
    }
    assert!(all.iter().any(|n| n == "by_a_macro: verified"), "{all:#?}");
    // Neither a constructor nor a closure is a function that somebody asked about.
    assert!(!all.iter().any(|n| n.contains("closure") || n.starts_with("Bad: ")), "{all:#?}");
}

/// `hash_slice` runs the `hash` of each element, and that of a reference is of what it leads to.
#[test]
fn a_slice_is_hashed_by_its_elements() {
    let source = r#"
use std::hash::{Hash, Hasher};
pub struct Bad;
impl Hash for Bad { fn hash<H: Hasher>(&self, _: &mut H) { panic!() } }
pub fn numbers<H: Hasher>(x: &[usize; 2], h: &mut H) { usize::hash_slice(x, h) }
pub fn lent<H: Hasher>(x: &[&usize], h: &mut H) { <&usize as Hash>::hash_slice(x, h) }
pub fn bad<H: Hasher>(x: &[Bad; 1], h: &mut H) { Bad::hash_slice(x, h) }
pub fn bad_lent<H: Hasher>(x: &[&Bad; 1], h: &mut H) { <&Bad as Hash>::hash_slice(x, h) }
"#;
    let Some(all) = on_every_function(source) else { return };
    for name in ["numbers", "lent"] {
        assert!(all.contains(&format!("{name}: verified")), "`{name}` is not proved: {all:#?}");
    }
    for name in ["bad", "bad_lent"] {
        assert!(!all.contains(&format!("{name}: verified")), "`{name}` is proved: {all:#?}");
    }
}

/// The parts of a type of the library are looked at too, however it holds them.
#[test]
fn a_part_that_is_held_by_the_library_is_not_forgotten() {
    let held = [
        "Option<Bad>",
        "Vec<Bad>",
        "[Bad; 2]",
        "(u8, Bad)",
        "Box<Bad>",
        "&'static Bad",
        "&'static [Bad]",
        "std::rc::Rc<Bad>",
        "std::cell::RefCell<Bad>",
        "std::cmp::Reverse<Bad>",
        "std::collections::BTreeMap<u8, Bad>",
        "Result<u8, Bad>",
        "std::ops::Range<Bad>",
        "std::num::Wrapping<Bad>",
        "std::mem::ManuallyDrop<Bad>",
    ];
    let mut source = String::from(
        r#"
pub struct Bad(pub u8);
impl Clone for Bad { fn clone(&self) -> Bad { assert!(self.0 != 1); Bad(self.0) } }
impl std::fmt::Debug for Bad {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { assert!(self.0 != 2); Ok(()) }
}
impl PartialEq for Bad { fn eq(&self, o: &Bad) -> bool { assert!(self.0 != 3); self.0 == o.0 } }
"#,
    );
    for (k, ty) in held.iter().enumerate() {
        source
            .push_str(&format!("#[derive(Clone, Debug, PartialEq)]\npub struct T{k}(pub {ty});\n"));
    }
    let Some(all) = on_every_function(&source) else { return };
    for (k, ty) in held.iter().enumerate() {
        for method in ["clone", "fmt", "eq"] {
            let name = format!("T{k}::{method}: ");
            let verdict = all.iter().find_map(|v| v.strip_prefix(&name));
            // A clone of a reference is that of nothing else, and one of an `Rc` is one more of it.
            let is_shared = ty.starts_with('&') || ty.starts_with("std::rc::Rc<");
            let holds = method == "clone" && is_shared;
            assert_eq!(verdict == Some("verified"), holds, "{ty}: {name}{verdict:?}");
        }
    }
}

/// What compares two types is in an `impl` for one of them, wherever they are held.
#[test]
fn a_comparison_with_another_type_is_not_that_of_the_library() {
    none_is_proved(
        r#"
pub struct P(pub u8);
pub struct Q(pub u8);
impl PartialEq<Q> for P { fn eq(&self, o: &Q) -> bool { assert!(o.0 != 3); self.0 == o.0 } }
spec! { ensures: true }
pub fn itself(a: &P, b: &Q) -> bool { a == b }
spec! { ensures: true }
pub fn in_a_vec(a: &Vec<P>, b: &Vec<Q>) -> bool { a == b }
spec! { ensures: true }
pub fn in_a_slice(a: &[P], b: &[Q]) -> bool { a == b }
spec! { ensures: true }
pub fn in_an_array(a: &[P; 2], b: &[Q; 2]) -> bool { a == b }
spec! { ensures: true }
pub fn by_reference(a: &&P, b: &&Q) -> bool { a == b }
"#,
    );
}

/// Of what the library makes of its own parts nothing is known but that it does not panic, and
/// a type parameter among them brings code with it.
#[test]
fn a_comparison_of_many_parts_can_say_anything() {
    told_apart(
        r#"
spec! { ensures: ret || !ret }
pub fn some<T: PartialEq>(a: &Option<T>, b: &Option<T>) -> bool { a == b }
pub struct P(pub Option<u8>);
pub fn make(x: Option<u8>) -> Option<P> { Some(P(x)) }
spec! { ensures: ret.is_some() == a.is_some() }
pub fn a_constructor(a: Option<Option<u8>>) -> Option<P> { a.map(P) }
spec! { ensures: ret.is_none() }
pub fn a_constructor_cannot_prove_this(a: Option<Option<u8>>) -> Option<P> { a.map(P) }
spec! { ensures: ret.is_some() == a.is_some() }
pub fn of_a_generic_type<T>(a: Option<T>) -> Option<W<T>> { a.map(W::<T>) }
spec! { ensures: ret.is_none() }
pub fn of_a_generic_type_cannot_prove_this<T>(a: Option<T>) -> Option<W<T>> { a.map(W::<T>) }
pub struct W<T>(pub T);
"#,
    );
    none_is_proved(
        r#"
spec! { ensures: ret }
pub fn some<T: PartialEq>(a: &Option<T>, b: &Option<T>) -> bool { a == b }
spec! { ensures: !ret }
pub fn others<T: PartialEq>(a: &Option<T>, b: &Option<T>) -> bool { a == b }
"#,
    );
}

/// A `union` can only be cloned as it is copied where that is derived, and what somebody wrote is
/// run.
#[test]
fn a_union_is_cloned_as_its_impl_says() {
    told_apart(
        r#"
#[derive(Clone, Copy)] pub union Same { pub none: (), pub byte: u8 }
#[derive(Clone)] pub struct Holds { pub same: Same, pub n: u8 }
/// ensures: ret.n == h.n
pub fn held(h: &Holds) -> Holds { h.clone() }
/// ensures: ret.n != h.n
pub fn held_cannot_prove_this(h: &Holds) -> Holds { h.clone() }
"#,
    );
    none_is_proved(
        r#"
#[derive(Clone, Copy)] pub union Same { pub none: (), pub byte: u8 }
pub union Own { pub none: (), pub byte: u8 }
impl Copy for Own {}
impl Clone for Own { fn clone(&self) -> Self { Own { byte: 1 } } }
/// ensures: ret == 1
pub fn same() -> u8 { let a = Same { byte: 7 }; let b = a.clone(); unsafe { b.byte } }
/// ensures: ret == 7
pub fn own() -> u8 { let a = Own { byte: 7 }; let b = a.clone(); unsafe { b.byte } }
/// ensures: ret == 7
pub fn held() -> u8 { match Some(Own { byte: 7 }).clone() { Some(b) => unsafe { b.byte }, None => 0 } }
"#,
    );
}

/// A type of the library prints its arguments with what they have for that, so where these are of
/// the library too, or have a `#[derive]`, nothing can go wrong.
#[test]
fn a_type_of_the_library_prints_what_is_in_it() {
    let Some(outcomes) = verify_all_src(
        r#"
use std::{cell::RefCell, collections::HashMap, fmt, iter, rc::Rc, str::Chars};
pub struct Picky { n: u8 }
impl fmt::Debug for Picky {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { assert!(self.n < 9); f.write_str("x") }
}
#[derive(Debug)]
pub struct Plain { n: u8 }
#[derive(Debug)]
pub struct Filtered<'a> { of: iter::Filter<Chars<'a>, fn(&char) -> bool> }
#[derive(Debug)]
pub struct Shared { a: Rc<Plain>, b: RefCell<Vec<Plain>>, c: HashMap<u8, Plain> }
#[derive(Debug)]
pub struct Behind { a: Rc<Picky> }
#[derive(Debug)]
pub struct Mapped { a: HashMap<u8, Picky> }
#[derive(Debug)]
pub struct Any<T> { a: Rc<T> }
/// ensures: true
pub fn filtered(x: &Filtered<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Debug::fmt(x, f) }
/// ensures: true
pub fn shared(x: &Shared, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Debug::fmt(x, f) }
/// ensures: true
pub fn behind(x: &Behind, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Debug::fmt(x, f) }
/// ensures: true
pub fn mapped(x: &Mapped, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Debug::fmt(x, f) }
/// ensures: true
pub fn any<T: fmt::Debug>(x: &Any<T>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(x, f)
}
"#,
    ) else {
        return;
    };
    let hangs = |name: &str| match pick(&outcomes, name) {
        FnOutcome::Verified { as_long_as, .. } => !as_long_as.is_empty(),
        o => panic!("`{name}`: {o}"),
    };
    assert_eq!((hangs("filtered"), hangs("shared"), hangs("any")), (false, false, true));
    for name in ["behind", "mapped"] {
        let o = pick(&outcomes, name);
        assert!(!matches!(o, FnOutcome::Verified { .. }), "`{name}`: {o}");
    }
}

/// Two that hold others of their own type are compared as deep as there are any, and by what
/// somebody wrote for what is in them where that is so.
#[test]
fn what_is_in_two_is_compared_by_what_it_says() {
    told_apart(
        r#"
use std::cell::Cell;
use std::rc::Rc;
#[derive(PartialEq)]
pub struct Boxes { v: u8, next: Option<Box<Boxes>> }
#[derive(PartialEq)]
pub struct Shared { v: u8, next: Option<Rc<Shared>> }
pub struct Odd(u8);
impl PartialEq for Odd { fn eq(&self, o: &Odd) -> bool { self.0 % 2 == o.0 % 2 } }
pub struct Picky(u8);
impl PartialEq for Picky { fn eq(&self, o: &Picky) -> bool { assert!(self.0 != 0); self.0 == o.0 } }
pub struct Asked<'a>(&'a Cell<u8>);
impl PartialEq for Asked<'_> { fn eq(&self, _: &Self) -> bool { self.0.set(self.0.get() + 1); false } }
/// ensures: ret == (a.v == b.v)
/// requires: a.next.is_none() && b.next.is_none()
pub fn one_box(a: &Boxes, b: &Boxes) -> bool { a == b }
/// ensures: ret == (a.v == b.v)
pub fn one_box_cannot_prove_this(a: &Boxes, b: &Boxes) -> bool { a == b }
/// ensures: ret == (a.v == b.v)
/// requires: a.next.is_none() && b.next.is_none()
pub fn one_of_them(a: &Shared, b: &Shared) -> bool { a == b }
/// ensures: ret == (a.v == b.v)
pub fn one_of_them_cannot_prove_this(a: &Shared, b: &Shared) -> bool { a == b }
fn two(v: u8, w: u8) -> Rc<Shared> {
    Rc::new(Shared { v, next: Some(Rc::new(Shared { v: w, next: None })) })
}
/// ensures: ret == (x == y)
pub fn two_of_them(x: u8, y: u8) -> bool { two(1, x) == two(1, y) }
/// ensures: ret
pub fn two_of_them_cannot_prove_this(x: u8, y: u8) -> bool { two(1, x) == two(1, y) }
/// ensures: ret == (a.0 % 2 == b.0 % 2)
pub fn as_written(a: Odd, b: Odd) -> bool { Some(Box::new(a)) == Some(Box::new(b)) }
/// ensures: ret == (a.0 == b.0)
pub fn as_written_cannot_prove_this(a: Odd, b: Odd) -> bool { Some(Box::new(a)) == Some(Box::new(b)) }
/// ensures: ret == (a.0 % 2 != b.0 % 2)
pub fn not_as_written(a: Odd, b: Odd) -> bool { Some(a) != Some(b) }
/// ensures: !ret
pub fn no_other_is_not_asked(b: Picky) -> bool { None == Some(Box::new(b)) }
/// ensures: true
/// requires: a.0 > 0
pub fn is_asked(a: Picky, b: Picky) -> bool { Some(Box::new(a)) == Some(Box::new(b)) }
/// ensures: true
pub fn is_asked_cannot_prove_this(a: Picky, b: Picky) -> bool { Some(Box::new(a)) == Some(Box::new(b)) }
/// ensures: ret == 1
pub fn is_asked_once() -> u8 {
    let n = Cell::new(0);
    let _ = Some(Box::new(Asked(&n))) == Some(Box::new(Asked(&n)));
    n.get()
}
/// ensures: ret == 0
pub fn is_asked_once_cannot_prove_this() -> u8 {
    let n = Cell::new(0);
    let _ = Some(Box::new(Asked(&n))) == Some(Box::new(Asked(&n)));
    n.get()
}
"#,
    );
}

/// Whether `!=` of what they are in asks a `ne` that somebody wrote is for the library to choose.
#[test]
fn an_unlike_that_somebody_wrote() {
    none_is_proved(
        r#"
pub struct Never(u8);
impl PartialEq for Never {
    fn eq(&self, _: &Never) -> bool { false }
    #[allow(clippy::partialeq_ne_impl)]
    fn ne(&self, _: &Never) -> bool { false }
}
/// ensures: ret
pub fn in_an_option(a: Never, b: Never) -> bool { Some(a) != Some(b) }
/// ensures: !ret
pub fn in_an_option_either(a: Never, b: Never) -> bool { Some(a) != Some(b) }
/// ensures: ret
pub fn in_a_box(a: Never, b: Never) -> bool { Box::new(a) != Box::new(b) }
/// ensures: ret
pub fn in_both(a: Never, b: Never) -> bool { Some(Box::new(a)) != Some(Box::new(b)) }
"#,
    );
}

/// `#[derive(Clone)]` asks for a `Clone` of each parameter, so a type that only has one in a
/// `PhantomData` has `fn clone(&self) -> Self { *self }`. That does no more than the derived one.
#[test]
fn a_clone_that_copies_is_as_good_as_a_derived_one() {
    sorted(
        "
         use core::marker::PhantomData;
         pub struct Idx<T> { n: u32, of: PhantomData<fn() -> T> }
         impl<T> Clone for Idx<T> { fn clone(&self) -> Self { *self } }
         impl<T> Copy for Idx<T> {}
         spec! { ensures: ret.is_some() == a.is_some() }
         pub fn an_option(a: &Option<Idx<u8>>) -> Option<Idx<u8>> { a.clone() }
         spec! { requires: a.len() > 0, ensures: ret == a[0].n }
         pub fn a_vec(a: &Vec<Idx<u8>>) -> u32 { a.clone()[0].n }
         pub fn a_box(a: &Box<[Idx<String>]>) -> Box<[Idx<String>]> { a.clone() }
         spec! { ensures: ret.len() == n as usize }
         pub fn many(n: u8) -> Vec<Option<Idx<u8>>> { vec![None; n as usize] }
         #[derive(Clone)]
         pub struct Has { at: Idx<Has>, all: Vec<Idx<Has>>, k: (u8, Idx<u8>) }
         spec! { ensures: ret == a.at.n }
         pub fn a_struct(a: &Has) -> u32 { a.clone().at.n }
         spec! { requires: a.all.len() > 1, ensures: ret == a.all[0].n }
         pub fn a_struct_cannot_prove_this(a: &Has) -> u32 { a.clone().all[1].n }

         #[derive(Copy)]
         pub struct Half(u8);
         impl Clone for Half { fn clone(&self) -> Self { Half(self.0 / 2) } }
         spec! { ensures: ret == a[0].0 }
         pub fn half_is_not_known(a: &[Half; 1]) -> u8 { a.clone()[0].0 }
         #[derive(Copy)]
         pub struct From(u8);
         impl Clone for From {
             fn clone(&self) -> Self { *self }
             fn clone_from(&mut self, o: &Self) { self.0 = o.0 / 2; }
         }
         spec! { ensures: ret == a[0].0 }
         pub fn from_is_not_known(a: &[From; 1]) -> u8 {
             let mut b = [From(0)];
             b.clone_from(a);
             b[0].0
         }
         pub struct Two<T>(u8, PhantomData<fn() -> T>);
         impl Clone for Two<u8> { fn clone(&self) -> Self { *self } }
         impl Copy for Two<u8> {}
         impl Clone for Two<u16> { fn clone(&self) -> Self { Two(7, PhantomData) } }
         spec! { ensures: ret == a[0].0 }
         pub fn two_is_not_known(a: &[Two<u16>; 1]) -> u8 { a.clone()[0].0 }
         pub struct Same(u8);
         impl Clone for Same { fn clone(&self) -> Self { *ONE } }
         impl Copy for Same {}
         const ONE: &Same = &Same(1);
         spec! { ensures: ret == a[0].0 }
         pub fn same_is_not_known(a: &[Same; 1]) -> u8 { a.clone()[0].0 }
    ",
    );
}

/// What the library prints or hashes part by part runs the code that the crate has for the parts.
/// It is run for any value, as often as you like.
#[test]
fn what_is_in_an_option_or_a_vec_is_printed_and_hashed_by_its_own_code() {
    sorted(
        r##"
use std::cell::Cell;
use std::collections::HashMap;
use std::collections::hash_map::DefaultHasher;
use std::fmt::{self, Debug, Formatter};
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
pub struct Idx<T> { n: u32, of: PhantomData<fn() -> T> }
impl<T> Debug for Idx<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "#{}", self.n) }
}
impl<T> Hash for Idx<T> {
    fn hash<S: Hasher>(&self, state: &mut S) { self.n.hash(state) }
}
#[derive(Debug, Hash)]
pub enum Kind { A(Option<Idx<u8>>), B { all: Vec<Idx<Kind>>, t: (u8, Idx<u8>) }, C(Box<Idx<u8>>) }
pub fn shown(a: &Option<Idx<u8>>, f: &mut Formatter<'_>) -> fmt::Result { a.fmt(f) }
pub fn text(a: &[Idx<u8>]) -> String { format!("{:?} {:#?}", a, Some(a)) }
pub fn text_of_a_table(a: &HashMap<u8, Idx<u8>>) -> String { format!("{a:?}") }
pub fn hashed<S: Hasher>(a: &Option<Idx<u8>>, s: &mut S) { a.hash(s) }
pub fn hashed_by_the_library(a: &Vec<Idx<u8>>) -> u64 {
    let mut s = DefaultHasher::new();
    a.hash(&mut s);
    s.finish()
}
pub struct Fast(u64);
impl Hasher for Fast {
    fn finish(&self) -> u64 { self.0 }
    fn write(&mut self, b: &[u8]) { self.0 ^= b.len() as u64; }
    fn write_u32(&mut self, n: u32) { self.0 = self.0.rotate_left(5) ^ n as u64; }
}
pub fn hashed_by_ours(a: &Vec<Idx<u8>>) -> u64 {
    let mut s = Fast(0);
    a.hash(&mut s);
    s.finish()
}
spec! { ensures: ret == 0 }
pub fn what_ours_makes_is_not_known(a: &[Idx<u8>; 1]) -> u64 {
    let mut s = Fast(0);
    a.hash(&mut s);
    s.finish()
}

spec! { invariant: self.lo <= self.hi }
pub struct Span { lo: u8, hi: u8 }
impl Debug for Span {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "{}", self.hi - self.lo) }
}
impl Hash for Span {
    fn hash<S: Hasher>(&self, state: &mut S) { state.write_u8(self.hi - self.lo) }
}
impl Span {
    pub fn text(s: &[Span]) -> String { format!("{s:?}") }
    pub fn text_cannot_prove_this(&mut self) -> String {
        let hi = std::mem::replace(&mut self.hi, 0);
        let s = format!("{:?}", Some(&*self));
        self.hi = hi;
        s
    }
    pub fn hash_cannot_prove_this<S: Hasher>(s: &mut S) {
        let v = vec![Span { lo: 3, hi: 1 }];
        v.hash(s);
        std::mem::forget(v)
    }
}

pub struct Odd_cannot_prove_this(pub u8);
impl Debug for Odd_cannot_prove_this {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0 == 3 { panic!() }
        f.write_str("x")
    }
}
pub fn one_that_panics_is_not_known(a: &Option<Odd_cannot_prove_this>, f: &mut Formatter<'_>) -> fmt::Result { a.fmt(f) }
pub fn one_in_a_table_is_not_known(a: &HashMap<u8, Vec<Odd_cannot_prove_this>>) -> String { format!("{a:?}") }
pub struct Fails;
impl Debug for Fails {
    fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result { Err(fmt::Error) }
}
pub fn one_that_fails_is_not_known(a: &[Fails]) -> String { format!("{a:?}") }
pub struct Once_cannot_prove_this(Cell<bool>);
impl Debug for Once_cannot_prove_this {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0.replace(true) { panic!() }
        f.write_str("o")
    }
}
pub fn the_second_time_is_not_known() -> String {
    let o = [Once_cannot_prove_this(Cell::new(false))];
    format!("{o:?}{o:?}")
}
pub struct Writes<'a>(&'a Cell<u8>);
impl Debug for Writes<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { self.0.set(7); f.write_str("w") }
}
spec! { ensures: ret == 0 }
pub fn what_it_writes_is_not_known(c: &Cell<u8>) -> u8 {
    c.set(0);
    let w = [Writes(c)];
    let _ = format!("{w:?}");
    c.get()
}
"##,
    );
}

/// `default` of a `Box`, an array or a tuple is that of each of its parts, one after the other.
#[test]
fn the_default_of_a_part_is_the_one_that_the_crate_wrote() {
    sorted(
        r#"
pub struct Own { a: u8, v: Vec<u16> }
impl Default for Own { fn default() -> Self { Own { a: 7, v: Vec::new() } } }
#[derive(Default)]
pub struct Outer { o: Box<Own>, t: (Own, u8), r: [Own; 3], n: [u8; 4], z: Option<Box<Own>> }

/// ensures: ret.a == 7
pub fn boxed() -> Box<Own> { Box::default() }
/// ensures: ret.a == 0
pub fn boxed_cannot_prove_this() -> Box<Own> { Box::default() }
/// ensures: ret[2].a == 7 && ret.len() == 3
pub fn array() -> [Own; 3] { Default::default() }
/// ensures: ret[2][1].a == 7
pub fn arrays() -> [[Own; 2]; 3] { Default::default() }
/// ensures: ret.0.a == 7 && ret.1 == 0 && !ret.2
pub fn tuple() -> (Own, u8, bool) { Default::default() }
/// ensures: ret.o.a == 7 && ret.t.0.a == 7 && ret.r[1].a == 7 && ret.n[3] == 0
pub fn outer() -> Outer { Outer::default() }
pub fn given<T: Default>() -> Box<T> { Box::default() }

pub struct Bad_cannot_prove_this(u8);
type Bad = Bad_cannot_prove_this;
impl Default for Bad_cannot_prove_this { fn default() -> Self { panic!("there is none") } }
pub fn bad_cannot_prove_this() -> Box<Bad> { Box::default() }
pub fn bad_array_cannot_prove_this() -> [Bad; 2] { Default::default() }
pub fn bad_tuple_cannot_prove_this() -> (u8, Bad) { Default::default() }
pub fn no_array() -> [Bad; 0] { Default::default() }
"#,
    );
}
