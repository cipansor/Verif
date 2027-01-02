//! What a method, a constant or a field in a contract is, which no compiler sees.
//!
//! Rust passes over what is private elsewhere and the methods of a trait that is not in scope, asks
//! for one that takes the value before one that takes a reference, and goes on with what the type
//! derefs to. Each `…_cannot_prove_this` is false by what Rust takes for the word.

use crate::elsewhere::told_apart;
use crate::support::sorted;

/// The type's own is private, and a trait or what it derefs to has one too.
#[test]
fn what_is_private_elsewhere_is_passed_over() {
    let m = "pub struct S(pub u8);
         impl S {
             const K: u8 = 1; fn t(&self) -> u8 { 1 } fn make() -> u8 { 1 }
             pub fn v(&self) -> u8 { self.t() * S::K } pub fn made() -> u8 { S::make() }
         }
         pub struct In { pub x: u8 } impl In { pub fn y(&self) -> u8 { self.x } }
         pub struct Wr { x: u8, inn: In }
         impl Wr { pub fn first(&self) -> u8 { self.x }
             fn y(&self) -> u8 { self.x } pub fn yy(&self) -> u8 { self.y() } }
         impl std::ops::Deref for Wr { type Target = In; fn deref(&self) -> &In { &self.inn } }";
    let uses = "pub trait Own { const K: u8; fn t(&self) -> u8; fn make() -> u8; }
         impl Own for m::S { const K: u8 = 2; fn t(&self) -> u8 { 2 } fn make() -> u8 { 2 } }
         spec! { ensures: ret == s.t() } pub fn method_cannot_prove_this(s: &m::S) -> u8 { s.v() }
         spec! { ensures: ret == m::S::K }
         pub fn constant_cannot_prove_this(s: &m::S) -> u8 { s.v() }
         spec! { ensures: ret == m::S::make() }
         pub fn function_cannot_prove_this() -> u8 { m::S::made() }
         spec! { ensures: ret == w.x } pub fn field_cannot_prove_this(w: &m::Wr) -> u8 { w.first() }
         spec! { ensures: ret == w.y() }
         pub fn through_cannot_prove_this(w: &m::Wr) -> u8 { w.yy() }";
    told_apart(&[("m", m), ("d", uses)]);
    // In one crate it is the same.
    let here = format!("pub mod m {{ {m} }} {uses}");
    told_apart(&[("d", &here)]);
    let at_home = "pub mod home {
             pub struct P { x: u8 } impl P { fn g(&self) -> u8 { self.x } }
             pub trait Tr { fn g(&self) -> u8; } impl Tr for P { fn g(&self) -> u8 { 0 } }
             impl std::ops::Deref for P { type Target = u8; fn deref(&self) -> &u8 { &self.x } }
             spec! { ensures: ret == p.g() } pub fn at_home(p: &P) -> u8 { p.x }
             pub mod inner {
                 spec! { ensures: ret == p.g() && ret == p.x }
                 pub fn inside(p: &super::P) -> u8 { p.x }
             }
         }
         pub mod alone {
             pub struct Q { x: u8 } impl Q { fn g(&self) -> u8 { self.x }
                 pub fn h(&self) -> u8 { self.g() } }
         }
         spec! { ensures: ret == q.g() && ret == q.x }
         pub fn nothing_else_is_meant(q: &alone::Q) -> u8 { q.h() }";
    told_apart(&[("d", at_home)]);
}

/// A trait counts where it is in scope, and some of the library's are everywhere.
#[test]
fn a_method_is_of_a_trait_in_scope() {
    let m = "pub trait Ext { fn only(&self) -> u8 { 7 } }";
    let d = "#[derive(Clone, Copy)] pub struct V;
         impl V { pub fn m(&self) -> u8 { 1 } pub fn both(&self) -> u8 { 1 } }
         pub mod by {
             pub trait M { fn m(self) -> u8; fn both(&self) -> u8; }
             impl M for super::V { fn m(self) -> u8 { 2 } fn both(&self) -> u8 { 2 } }
         }
         pub mod value {
             use crate::{by::M, V};
             spec! { ensures: ret == v.m() }
             pub fn of_value_cannot_prove_this(v: V) -> u8 { V::m(&v) }
             spec! { ensures: ret == v.both() } pub fn both(v: V) -> u8 { V::both(&v) }
             pub fn uses(v: V) -> u8 { M::m(v) }
         }
         pub mod unseen {
             use crate::V;
             spec! { ensures: ret == v.m() } pub fn out_of_scope(v: V) -> u8 { v.m() }
         }
         #[derive(Clone, Copy)] pub struct W(pub u8);
         impl Iterator for W { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
         pub mod cnt {
             pub trait Cnt { fn count(&self) -> usize; fn mine(&self) -> u8; }
             impl Cnt for super::W { fn count(&self) -> usize { 9 } fn mine(&self) -> u8 { 3 } }
         }
         spec! { ensures: ret == w.count() }
         pub fn of_library_cannot_prove_this(w: W) -> usize { cnt::Cnt::count(&w) }
         spec! { ensures: ret == w.mine() } pub fn mine(w: W) -> u8 { cnt::Cnt::mine(&w) }
         pub mod one { pub trait A { fn m(&self) -> u8; }
             impl A for crate::W { fn m(&self) -> u8 { 1 } } }
         pub mod two { pub trait B { fn m(&self) -> u8; }
             impl B for crate::W { fn m(&self) -> u8 { 2 } } }
         pub mod uses_one {
             use crate::one::A as _;
             spec! { ensures: ret == v.m() }
             pub fn of_two_cannot_prove_this(v: &crate::W) -> u8 { crate::two::B::m(v) }
             spec! { ensures: ret == v.m() } pub fn of_one(v: &crate::W) -> u8 { v.m() }
         }
         pub mod names { pub use crate::two::B as Other; }
         pub mod by_glob {
             use crate::names::*;
             spec! { ensures: ret == v.m() }
             pub fn of_glob_cannot_prove_this(v: &crate::W) -> u8 { crate::one::A::m(v) }
             spec! { ensures: ret == v.m() } pub fn of_other(v: &crate::W) -> u8 { v.m() }
         }
         impl m::Ext for W {}
         pub mod on { pub trait On { fn only(&self) -> u8; }
             impl On for super::W { fn only(&self) -> u8 { 1 } } }
         pub mod ext {
             use m::Ext as _;
             spec! { ensures: ret == w.only() }
             pub fn provided_cannot_prove_this(w: &crate::W) -> u8 { crate::on::On::only(w) }
         }";
    told_apart(&[("m", m), ("d", d)]);
}

/// A type of the library or of another crate can have a method itself, which goes before that of
/// a trait.
#[test]
fn a_type_of_another_crate_can_have_a_method_itself() {
    let m = "#[derive(Clone, Copy)] pub struct S(pub u8); impl S { pub fn t(&self) -> u8 { 1 } }";
    let d = "pub trait Ext { fn t(&self) -> u8; fn capacity(&self) -> usize; }
         impl Ext for m::S { fn t(&self) -> u8 { 2 } fn capacity(&self) -> usize { 0 } }
         impl Ext for Vec<u8> { fn t(&self) -> u8 { 4 } fn capacity(&self) -> usize { 77 } }
         impl Ext for u8 { fn t(&self) -> u8 { 3 } fn capacity(&self) -> usize { 1 } }
         spec! { ensures: ret == s.t() } pub fn of_s_cannot_prove_this(s: m::S) -> u8 { Ext::t(&s) }
         spec! { ensures: ret == v.capacity() }
         pub fn of_vec_cannot_prove_this(v: &Vec<u8>) -> usize { Ext::capacity(v) }";
    told_apart(&[("m", m), ("d", d)]);
}

/// A type is the one that Rust finds from where the contract is, and not any of that name.
#[test]
fn a_type_is_looked_up_from_where_the_contract_is() {
    sorted(
        r#"
#[derive(Clone, Copy, PartialEq)] pub enum K { Q, A = 2 }
pub mod a {
    #[derive(Clone, Copy, PartialEq)] pub enum Color { Q, A = 1 }
    #[derive(Clone, Copy, PartialEq)] pub struct W(pub u8);
}
pub mod b { #[derive(Clone, Copy, PartialEq)] pub enum Other { Q, A = 2 } }
pub mod m {
    use super::a::Color as Other;
    #[derive(Clone, Copy, PartialEq)] pub enum K { Q, A, V(u8) }
    #[derive(Clone, Copy, PartialEq)] pub struct G<X> { pub g: X }
    pub type Short = K;
    spec! { ensures: ret == Other::A as u8 } pub fn import_cannot_prove_this() -> u8 { 2 }
    spec! { ensures: ret == Other::A as u8 } pub fn import() -> u8 { 1 }
    spec! { ensures: ret == crate::K::A as u8 } pub fn from_the_root() -> u8 { 2 }
    spec! { ensures: ret == super::K::A as u8 } pub fn from_above() -> u8 { 2 }
    spec! { ensures: ret == K::V(2) } pub fn of_this_module() -> K { K::V(2) }
    spec! { ensures: ret == self::K::V(2) } pub fn made_cannot_prove_this() -> K { K::V(1) }
    spec! { ensures: ret == Short::V(2) } pub fn by_an_alias() -> K { K::V(2) }
    spec! { ensures: ret == super::a::W(3) } pub fn a_struct() -> super::a::W { super::a::W(3) }
    spec! { ensures: ret == G { g: 3 } } pub fn with_arguments() -> G<u8> { G { g: 3 } }
    spec! { requires: matches!(k, K::V(3)) } pub fn a_pattern(k: K) { assert!(k == K::V(3)) }
    spec! { requires: matches!(k, K::V(_)) }
    pub fn a_pattern_cannot_prove_this(k: K) { assert!(k == K::V(3)) }
    impl K {
        spec! { ensures: ret == Self::V(2) } pub fn of_self() -> Self { K::V(2) }
        spec! { requires: matches!(self, Self::A) } pub fn is_a(self) { assert!(self == K::A) }
    }
    pub mod unit {
        #[derive(Clone, Copy, PartialEq)] pub enum K { Q, A = 1 }
        spec! { ensures: ret == K::A as u8 } pub fn module_cannot_prove_this() -> u8 { 2 }
        spec! { ensures: ret == K::A as u8 } pub fn module() -> u8 { 1 }
        pub fn block() -> u8 {
            #[derive(Clone, Copy, PartialEq)] enum K { Q, A = 3 }
            spec! { ensures: ret == K::A as u8 } fn in_a_block() -> u8 { 3 }
            in_a_block() + K::Q as u8
        }
        pub trait Tr { spec! { ensures: ret == K::A as u8 } fn code(&self) -> u8; }
    }
}
pub struct One;
impl m::unit::Tr for One { fn code(&self) -> u8 { 1 } }
pub struct Two_cannot_prove_this;
impl m::unit::Tr for Two_cannot_prove_this { fn code(&self) -> u8 { 2 } }
"#,
    );
}

/// A type parameter hides the type of its name, and what it stands for has no variants.
#[test]
fn a_type_parameter_is_no_type_of_its_name() {
    let source = r#"
#[derive(Clone, Copy, PartialEq)] pub enum E { A = 1, B = 2 }
pub mod m {
    use super::E as Of;
    pub trait Has { const B: u8; }
    impl Has for u8 { const B: u8 = 7; }
    pub struct G<Of>(pub Of);
    spec! { ensures: ret == Of::B as u8 } pub fn of_a_function_is_not_known<Of: Has>(_e: &Of) -> u8 { 2 }
    spec! { ensures: ret == Of::B } pub fn of_a_function<Of: Has>(_e: &Of) -> u8 { Of::B }
    impl<Of: Has> G<Of> {
        spec! { ensures: ret == Of::B as u8 } pub fn of_an_impl_is_not_known(&self) -> u8 { 2 }
        spec! { ensures: ret == Of::B } pub fn of_an_impl(&self) -> u8 { Of::B }
    }
    spec! { ensures: ret == Of::B as u8 } pub fn of_none() -> u8 { 2 }
    pub fn all(g: &G<u8>) { assert!(of_a_function(&1u8) == 7 && g.of_an_impl() == 7) }
}
"#;
    sorted(source);
}

/// An enum can have a constant with the name of a variant. Rust takes the variant.
#[test]
fn a_variant_goes_before_a_constant_of_its_name() {
    sorted(
        r#"
#[derive(Clone, Copy, PartialEq)] pub enum E { A, B, V(u8) }
impl E {
    pub const B: E = E::A;
    pub const LAST: E = E::V(9);
    #[allow(non_snake_case)] pub fn V(_x: u8) -> E { E::A }
    spec! { ensures: ret == Self::B } pub fn by_self_cannot_prove_this() -> E { E::A }
}
spec! { ensures: ret == E::B } pub fn a_constant_cannot_prove_this() -> E { E::A }
spec! { ensures: ret == E::B } pub fn a_variant() -> E { E::B }
spec! { ensures: ret == E::V(3) } pub fn a_function_cannot_prove_this() -> E { E::A }
spec! { ensures: ret == E::V(3) } pub fn a_variant_with_a_part() -> E { E::V(3) }
spec! { ensures: ret == E::LAST } pub fn another_constant() -> E { E::V(9) }
"#,
    );
}

/// `<W as Tr>::Out` is of the `W` and the `Tr` where it is written, and not of those of the root.
#[test]
fn the_names_in_an_associated_type_are_those_of_its_module() {
    let m = "#[repr(u8)] #[derive(Clone, Copy, PartialEq)] pub enum E1 { A = 1, B = 2 }
         #[repr(u8)] #[derive(Clone, Copy, PartialEq)] pub enum E2 { A = 2, B = 1 }
         pub trait Tr { type Out; } pub struct W; impl Tr for W { type Out = E1; }
         pub mod n {
             use super::{E1, E2};
             pub trait Tr { type Out; } pub struct W; impl Tr for W { type Out = E2; }
             pub struct H { pub h: <W as Tr>::Out }
             spec! { ensures: (ret == 1) == (h.h == E1::A) }
             pub fn other_cannot_prove_this(h: &H) -> u8 { h.h as u8 }
             spec! { ensures: (ret == 2) == (h.h == E2::A) } pub fn own(h: &H) -> u8 { h.h as u8 }
         }
         pub mod one { pub trait Ts { type Out; } pub struct Ws; impl Ts for Ws { type Out = u32; } }
         pub mod more {
             use super::one::{Ts as Im, Ws}; use super::{E1, E2};
             pub trait Ga<T> { type Out<U>; }
             impl Ga<E1> for Ws { type Out<U> = (U, u8); }
             impl Ga<E2> for Ws { type Out<U> = (u8, U); }
             pub trait No { type Out; } impl No for u32 { type Out = u16; }
             pub type Short = <Ws as Im>::Out;
             pub struct A<I: Iterator> {
                 pub im: <Ws as Im>::Out, pub ga: <Ws as Ga<E2>>::Out<u32>,
                 pub no: <<Ws as Im>::Out as No>::Out, pub short: [Short; 2],
                 pub item: Option<<I as Iterator>::Item>,
             }
             spec! { ensures: ret == a.im / 2 }
             pub fn imported<I: Iterator>(a: &A<I>) -> u32 { a.im / 2 }
             spec! { ensures: ret == a.ga.1 / 2 }
             pub fn with_arguments<I: Iterator>(a: &A<I>) -> u32 { a.ga.1 / 2 }
             spec! { ensures: ret == a.no / 2 }
             pub fn nested<I: Iterator>(a: &A<I>) -> u16 { a.no / 2 }
             spec! { ensures: ret == a.short[1] / 2 }
             pub fn by_an_alias<I: Iterator>(a: &A<I>) -> u32 { a.short[1] / 2 }
         }";
    told_apart(&[("d", m)]);
    let uses = "spec! { ensures: (ret == 1) == (h.h == m::E1::A) }
         pub fn other_cannot_prove_this(h: &m::n::H) -> u8 { h.h as u8 }";
    told_apart(&[("m", m), ("d", uses)]);
}
