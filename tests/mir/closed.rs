//! A generic function whose type is one of a few, for the trait that is asked of it cannot be
//! named outside of the crate.
//!
//! It is proved for each type that there is, so half of this is about when it is not certain
//! which there are. What is not certain is no proof, and no counterexample either.

use crate::support::{Files, SPEC, none_is_proved, probe_opts, rustc, told_apart, verdict};
use std::process::Command;
use verif::mir::verify::{FnOutcome, MirOptions};

#[test]
fn a_function_is_proved_for_each_type_that_a_private_trait_has() {
    told_apart(
        "mod sealed {
             pub trait Sealed: Copy { const MAX: usize; fn wide(self) -> usize; }
             macro_rules! lens { ($($t:ident)*) => { $(
                 impl Sealed for $t {
                     const MAX: usize = <$t>::MAX as usize;
                     fn wide(self) -> usize { self as usize }
                 }
             )* } }
             lens!(u8 u16 u32);
         }
         pub trait Len: sealed::Sealed {}
         impl Len for u8 {} impl Len for u16 {} impl Len for u32 {}
         spec! { ensures: ret <= L::MAX && ret == l.wide() && ret < 4294967296 }
         pub fn wide<L: Len>(l: L) -> usize { l.wide() }
         spec! { ensures: ret < 65536 }
         pub fn wide_cannot_prove_this<L: Len>(l: L) -> usize { l.wide() }
         spec! { ensures: ret == a.wide() + b.wide() }
         pub fn two<L, M>(a: L, b: M) -> usize where L: Len, M: sealed::Sealed { a.wide() + b.wide() }
         pub struct Few<L: Len> { len: L }
         impl<L: Len> Few<L> {
             spec! { requires: self.len.wide() < L::MAX, ensures: ret == self.len.wide() + 1 }
             pub fn next(&self) -> usize { self.len.wide() + 1 }
             spec! { ensures: ret < L::MAX }
             pub fn len_cannot_prove_this(&self) -> usize { self.len.wide() }
         }
         spec! { requires: xs.len() <= 100, ensures: ret <= xs.len() as u64 * L::MAX as u64 }
         pub fn sum<L: Len>(xs: &[L]) -> u64 {
             let (mut i, mut n) = (0, 0u64);
             spec! { invariant: i <= xs.len() && n <= i as u64 * L::MAX as u64, variant: xs.len() - i }
             while i < xs.len() { n += xs[i].wide() as u64; i += 1; }
             n
         }
         spec! { requires: xs.len() <= 100, ensures: ret <= 6553500 }
         pub fn sum_cannot_prove_this<L: Len>(xs: &[L]) -> u64 {
             let (mut i, mut n) = (0, 0u64);
             spec! { invariant: i <= xs.len() && n <= i as u64 * L::MAX as u64, variant: xs.len() - i }
             while i < xs.len() { n += xs[i].wide() as u64; i += 1; }
             n
         }",
    );
}

/// What a trait provides is for the types that have nothing of their own.
#[test]
fn what_a_trait_provides_is_proved_for_who_gets_it() {
    told_apart(
        "trait Tr: Copy {
             const MIN: u8 = 3;
             fn get(self) -> u8;
             fn name(self) -> u8 { 1 }
             spec! { ensures: ret == self.get() / 2 }
             fn half(self) -> u8 { self.get() / 2 }
             spec! { ensures: ret == 4 }
             fn own_cannot_prove_this(self) -> u8 { self.get() }
         }
         impl Tr for u8 { fn get(self) -> u8 { 4 } }
         impl Tr for i8 {
             const MIN: u8 = 4;
             fn get(self) -> u8 { 5 }
             fn name(self) -> u8 { 2 }
         }
         impl Tr for bool { fn get(self) -> u8 { 6 } fn own_cannot_prove_this(self) -> u8 { 7 } }
         spec! { ensures: ret == T::MIN && ret >= 3 && ret <= 4 }
         fn min<T: Tr>(_: T) -> u8 { T::MIN }
         spec! { ensures: ret == 3 }
         fn min_cannot_prove_this<T: Tr>(_: T) -> u8 { T::MIN }
         spec! { ensures: ret == 2 || ret == 4 }
         fn alike<T: Tr>(a: T, b: T) -> u8 { a.name() + b.name() }
         spec! { ensures: ret == 2 || ret == 4 }
         fn alike_cannot_prove_this<T: Tr, U: Tr>(a: T, b: U) -> u8 { a.name() + b.name() }",
    );
}

/// The `N` of `impl<const N: usize> Tr for Buf<N>` is any, and is not the `N` of the function.
#[test]
fn a_type_can_have_parameters_of_its_own() {
    told_apart(
        "pub struct Buf<T, const N: usize>([T; N]);
         pub struct One<T>(T);
         trait Store<T> { fn cap(&self) -> usize; fn at(&self, i: usize) -> Option<&T>; }
         impl<T, const N: usize> Store<T> for Buf<T, N> {
             fn cap(&self) -> usize { N }
             fn at(&self, i: usize) -> Option<&T> { self.0.get(i) }
         }
         impl<T> Store<T> for One<T> {
             fn cap(&self) -> usize { 1 }
             fn at(&self, i: usize) -> Option<&T> { if i == 0 { Some(&self.0) } else { None } }
         }
         spec! { ensures: ret == (i < s.cap()) }
         fn there<T, const N: usize, S: Store<T>>(s: &S, _n: &[u8; N], i: usize) -> bool { s.at(i).is_some() }
         spec! { ensures: ret == (i < N) }
         fn there_cannot_prove_this<T, const N: usize, S: Store<T>>(s: &S, _n: &[u8; N], i: usize) -> bool {
             s.at(i).is_some()
         }
         spec! { requires: i < s.cap(), ensures: ret <= 255 }
         fn get<S: Store<u8>>(s: &S, i: usize) -> u8 { *s.at(i).unwrap() }
         spec! { ensures: ret <= 255 }
         fn get_cannot_prove_this<S: Store<u8>>(s: &S, i: usize) -> u8 { *s.at(i).unwrap() }
         trait Row { const ONE: u8 = 1; fn all(&self) -> &[u8]; }
         impl<const N: usize> Row for [u8; N] { fn all(&self) -> &[u8] { self } }
         impl Row for [u8] { fn all(&self) -> &[u8] { self } }
         pub struct Inner<S: Row + ?Sized> { len: usize, s: S }
         impl<S: Row + ?Sized> Inner<S> {
             spec! { requires: i < self.len, ensures: ret <= 255 }
             fn at(&self, i: usize) -> u8 { if self.len <= self.s.all().len() { self.s.all()[i] } else { 0 } }
             spec! { requires: i < self.len, ensures: ret <= 255 }
             fn at_cannot_prove_this(&self, i: usize) -> u8 { self.s.all()[i] }
         }",
    );
}

/// A trait that has a public name has types that nobody here has seen.
#[test]
fn who_can_name_the_trait_can_add_a_type() {
    none_is_proved(
        "pub trait Open { fn n(&self) -> u8; }
         impl Open for u8 { fn n(&self) -> u8 { 1 } }
         spec! { ensures: ret == 1 }
         pub fn public_cannot_prove_this<T: Open>(t: &T) -> u8 { t.n() }
         mod a { pub trait Tr { fn n(&self) -> u8; } impl Tr for u8 { fn n(&self) -> u8 { 1 } } }
         pub use a::Tr as Other;
         spec! { ensures: ret == 1 }
         pub fn renamed_cannot_prove_this<T: Other>(t: &T) -> u8 { t.n() }
         mod b { pub trait All { fn n(&self) -> u8; } impl All for u8 { fn n(&self) -> u8 { 1 } } }
         pub mod out { pub use super::b::*; }
         spec! { ensures: ret == 1 }
         pub fn by_star_cannot_prove_this<T: out::All>(t: &T) -> u8 { t.n() }
         mod c { pub mod d { pub trait Deep { fn n(&self) -> u8; } impl Deep for u8 { fn n(&self) -> u8 { 1 } } } }
         pub use c::d;
         spec! { ensures: ret == 1 }
         pub fn in_a_module_cannot_prove_this<T: c::d::Deep>(t: &T) -> u8 { t.n() }
         trait Any { fn n(&self) -> u8; }
         impl<T: Open> Any for T { fn n(&self) -> u8 { Open::n(self) } }
         impl Any for str { fn n(&self) -> u8 { 1 } }
         spec! { ensures: ret == 1 }
         fn blanket_cannot_prove_this<T: Any>(t: &T) -> u8 { t.n() }",
    );
}

/// What a macro makes inside of a function is not read, and can be an `impl`. The dump has
/// what is in it, if there has to be something in it.
#[test]
fn a_type_that_nobody_saw_is_not_left_out() {
    none_is_proved(
        "trait Hidden { fn n(&self) -> u8; }
         impl Hidden for u8 { fn n(&self) -> u8 { 1 } }
         macro_rules! more { ($t:ty) => { impl Hidden for $t { fn n(&self) -> u8 { 2 } } } }
         pub fn body() -> u8 { more!(u16); Hidden::n(&3u16) }
         spec! { ensures: ret == 1 }
         fn needed_cannot_prove_this<T: Hidden>(t: &T) -> u8 { t.n() }
         trait Named { fn k(&self) -> u8 { 1 } }
         impl Named for u8 {}
         impl Named for u16 { fn k(&self) -> u8 { 2 } }
         trait Marked: Named {}
         impl Marked for u8 {}
         macro_rules! mark { ($t:ty) => { impl Marked for $t {} } }
         pub fn marks() { mark!(u16); }
         spec! { ensures: ret == 1 }
         fn marked_cannot_prove_this<T: Marked>(t: &T) -> u8 { t.k() }",
    );
    told_apart(
        "trait Named { fn k(&self) -> u8 { 1 } }
         impl Named for u8 {}
         pub fn holds() -> u8 { impl Named for u16 { fn k(&self) -> u8 { 2 } } 0 }
         spec! { ensures: ret == 1 || ret == 2 }
         fn seen<T: Named>(t: &T) -> u8 { t.k() }
         spec! { ensures: ret == 1 }
         fn seen_cannot_prove_this<T: Named>(t: &T) -> u8 { t.k() }",
    );
}

/// An `impl` that a procedural macro writes is nowhere in the source.
#[test]
fn a_procedural_macro_can_add_a_type() {
    let Some(rustc) = rustc() else { return };
    let source = |derive: &str| {
        format!(
            "{SPEC}
             trait Tr {{ fn n(&self) -> u8; }}
             trait Mark {{ fn k(&self) -> u8 {{ 3 }} }}
             pub struct A; pub struct B; pub struct D;
             #[derive({derive})] pub struct C;
             impl Tr for A {{ fn n(&self) -> u8 {{ 1 }} }}
             impl Tr for B {{ fn n(&self) -> u8 {{ 2 }} }}
             impl Mark for A {{}} impl Mark for B {{}}
             spec! {{ ensures: ret <= 2 }}
             fn needed<T: Tr>(x: T) -> u8 {{ x.n() }}
             spec! {{ ensures: ret == 3 }}
             fn marked<T: Mark>(x: T) -> u8 {{ x.k() }}"
        )
    };
    let files = Files::new(&[
        (
            "made.rs",
            "extern crate proc_macro;
             use proc_macro::TokenStream;
             #[proc_macro_derive(Tr)]
             pub fn tr(_: TokenStream) -> TokenStream {
                 let all = \"impl crate::Tr for C { fn n(&self) -> u8 { 9 } }
                             impl crate::Mark for C { fn k(&self) -> u8 { 9 } }\";
                 all.parse().unwrap()
             }",
        ),
        ("with.rs", &source("made::Tr")),
        ("without.rs", &source("Debug, Clone")),
    ]);
    let library = files.path("libmade.so");
    let mut cmd = Command::new(rustc);
    cmd.args(["--crate-type=proc-macro", "--edition=2021", "-o"]).arg(&library);
    let done = cmd.arg(files.path("made.rs")).status().expect("rustc runs");
    assert!(done.success(), "the macro compiles");
    let with = format!("made={}", library.display());
    let opts = MirOptions { rustc_args: vec!["--extern".into(), with], ..probe_opts() };
    for (file, expected) in [("with.rs", "incomplete"), ("without.rs", "verified")] {
        let report = files.verify(file, &opts);
        assert_eq!(report.outcomes.len(), 2, "{report}");
        for (name, o) in &report.outcomes {
            assert_eq!(verdict(o), expected, "{file}, {name}: {o}");
        }
    }
}

/// Two `&T` are of one type, unless that is `dyn Tr`: then each can be another one.
#[test]
fn behind_a_dyn_is_any_of_them() {
    let common = "trait Tr { fn n(&self) -> u8; }
         impl Tr for u8 { fn n(&self) -> u8 { 1 } }
         impl Tr for u16 { fn n(&self) -> u8 { 2 } }";
    none_is_proved(&format!(
        "{common}
         spec! {{ ensures: ret != 3 }}
         fn two_cannot_prove_this<T: Tr + ?Sized>(a: &T, b: &T) -> u8 {{ a.n() + b.n() }}
         pub fn it_is_three() -> u8 {{ two_cannot_prove_this::<dyn Tr>(&1u8, &1u16) }}"
    ));
    told_apart(&format!(
        "{common}
         spec! {{ ensures: ret != 3 }}
         fn sized<T: Tr>(a: &T, b: &T) -> u8 {{ a.n() + b.n() }}
         trait Own {{ const K: u8; fn n(&self) -> u8 {{ Self::K }} }}
         impl Own for u8 {{ const K: u8 = 1; }}
         impl Own for str {{ const K: u8 = 2; }}
         spec! {{ ensures: ret != 3 }}
         fn never_dyn<T: Own + ?Sized>(a: &T, b: &T) -> u8 {{ a.n() + b.n() }}
         spec! {{ ensures: ret == 2 }}
         fn never_dyn_cannot_prove_this<T: Own + ?Sized>(a: &T, b: &T) -> u8 {{ a.n() + b.n() }}"
    ));
}

/// What fails for a type that is not known to be asked for is no counterexample.
#[test]
fn a_type_that_may_not_be_asked_for_refutes_nothing() {
    if rustc().is_none() {
        return;
    }
    let source = "pub trait Tr { fn n(&self) -> u8; }
         impl Tr for u8 { fn n(&self) -> u8 { 1 } }
         impl Tr for u16 { fn n(&self) -> u8 { 2 } }
         trait Extra {} impl Extra for u8 {}
         spec! { ensures: ret == 1 }
         fn left_out<T: Tr + Extra>(t: &T) -> u8 { t.n() }
         spec! { ensures: ret == 1 }
         fn unclear<T: Tr + std::ops::Shl<T>>(t: &T) -> u8 where u8: From<T> { t.n() }";
    let files = Files::new(&[("main.rs", &format!("{SPEC} mod inner {{ {source} }}"))]);
    let report = files.verify("main.rs", &probe_opts());
    let found: Vec<&str> = report.outcomes.iter().map(|(_, o)| verdict(o)).collect();
    assert_eq!(found, ["verified", "incomplete"], "{report}");
}

/// A contract is read as Rust reads it where the type is not known. There `t.count_ones()` is
/// that of the trait, and what the type has itself is not looked at. Of what a closure is given it
/// is not certain, and then a method that is there twice is not taken.
#[test]
fn a_method_in_a_contract_is_that_of_the_trait() {
    if rustc().is_none() {
        return;
    }
    let source = "trait Tr: Copy { fn count_ones(self) -> u32; fn tens(self) -> u32; }
         impl Tr for u8 { fn count_ones(self) -> u32 { 40 } fn tens(self) -> u32 { 4 } }
         spec! { ensures: ret == t.tens() }
         fn tens<T: Tr>(t: T) -> u32 { t.tens() }
         spec! { ensures: ret == t.count_ones() }
         fn ones<T: Tr>(t: T) -> u32 { t.count_ones() }
         spec! { ensures: ret <= 8 }
         fn ones_cannot_prove_this<T: Tr>(t: T) -> u32 { t.count_ones() }
         spec! { ensures: ret == p.0.tens() }
         fn part<T: Tr>(p: (T, u8)) -> u32 { p.0.tens() }
         spec! { ensures: ret == p.0.count_ones() }
         fn other_part<T: Tr>(p: (T, u8)) -> u32 { p.0.count_ones() }
         spec! {
             requires: t.is_some(),
             ensures: ret == t.unwrap().count_ones() + ts[0].count_ones() + (*r).count_ones(),
         }
         fn behind<T: Tr>(t: Option<T>, ts: [T; 1], r: &T) -> u32 {
             t.unwrap().count_ones() + ts[0].count_ones() + r.count_ones()
         }
         spec! { ensures: ret == x.count_ones() && ret <= 8 }
         fn not_of_it<T: Tr>(x: u8, _: T) -> u32 { x.count_ones() }
         spec! { ensures: ret == t.count_ones() && [1u8].iter().all(|t| t.count_ones() > 0) }
         fn hidden<T: Tr>(t: T) -> u32 { t.count_ones() }";
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &probe_opts());
    let found: Vec<&str> = report.outcomes.iter().map(|(_, o)| verdict(o)).collect();
    let expected = [
        "verified", "verified", "failed", "verified", "verified", "verified", "verified", "skipped",
    ];
    assert_eq!(found, expected, "{report}");
}

/// Past some number of ways to choose the types, none is tried.
#[test]
fn too_many_ways_to_choose_are_not_tried() {
    if rustc().is_none() {
        return;
    }
    let source = "trait Tr { fn n(&self) -> u8; }
         macro_rules! all { ($($t:ident)*) => { $(impl Tr for $t { fn n(&self) -> u8 { 1 } })* } }
         all!(u8 u16 u32 u64 i8 i16 i32 i64 bool);
         spec! { ensures: ret == 1 }
         fn one<A: Tr>(a: A) -> u8 { a.n() }
         spec! { ensures: ret == 2 }
         fn two<A: Tr, B: Tr>(a: A, b: B) -> u8 { a.n() + b.n() }";
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &probe_opts());
    let [(_, one), (_, two)] = report.outcomes.as_slice() else { panic!("{report}") };
    assert!(one.is_verified(), "{one}");
    let FnOutcome::Incomplete { reasons } = two else { panic!("{two}") };
    assert!(reasons.iter().any(|r| r.why.contains("more than 64 ways")), "{two}");
}

/// A bound on the steps is one for every type, and can name what a type brings with it.
#[test]
fn a_linear_bound_is_found_for_each_type() {
    if rustc().is_none() {
        return;
    }
    let source = "trait Row { fn all(&self) -> &[u8]; fn runs(&self, n: usize) -> usize; }
         impl<const N: usize> Row for [u8; N] {
             fn all(&self) -> &[u8] { self }
             fn runs(&self, _: usize) -> usize { 1 }
         }
         impl Row for u8 {
             fn all(&self) -> &[u8] { &[] }
             fn runs(&self, n: usize) -> usize { n }
         }
         pub fn sum<R: Row>(r: &R) -> u8 {
             let mut n = 0u8;
             for x in r.all() { n = n.wrapping_add(*x); }
             n
         }
         pub fn square<R: Row>(r: &R, n: usize) -> u8 {
             let mut k = 0u8;
             for _ in 0..n { for _ in 0..r.runs(n) { k = k.wrapping_add(1); } }
             k
         }";
    let files = Files::new(&[("f.rs", source)]);
    let opts = MirOptions { linear: true, all_functions: true, ..probe_opts() };
    let report = files.verify("f.rs", &opts);
    let of = |name: &str| report.outcomes.iter().find(|(n, _)| n == name).map(|(_, o)| o);
    assert!(of("sum").is_some_and(FnOutcome::is_verified), "{report}");
    let bound = &report.bounds["sum"];
    assert!(bound.contains("N + 16") && bound.contains("with `R` = `u8`"), "{bound}");
    let Some(FnOutcome::Incomplete { reasons }) = of("square") else { panic!("{report}") };
    assert!(reasons.iter().any(|r| r.why.contains("with `R` = `u8`")), "{report}");
}
