//! What a method, a constant or a field in a contract is, which no compiler sees.
//!
//! Rust passes over what is private elsewhere and the methods of a trait that is not in scope, asks
//! for one that takes the value before one that takes a reference, and goes on with what the type
//! derefs to. Each `…_cannot_prove_this` is false by what Rust takes for the word.

use crate::elsewhere::told_apart;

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
