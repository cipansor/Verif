//! What another crate calls something.
//!
//! An item can have several paths, a `pub use` can give it another name, and two crates can have
//! items of one name. `rustc` prints one path and the source has any of them, so two that differ
//! can be of one item, and two that end alike can be of two.

use crate::several::{compiled, of, report_on, stem, with_contracts};
use crate::support::{probe_opts, rustc, verdict};
use verif::mir::verify::MirOptions;

/// Check the last of some crates, which is built with all of the others: once with what they left
/// beside their libraries, and once without. Nothing of a function that is called
/// `…_cannot_prove_this` is proved in either, and the others are `verified` in both.
#[track_caller]
pub fn told_apart(crates: &[(&str, &str)]) {
    if rustc().is_none() {
        return;
    }
    let opts = MirOptions { all_functions: true, ..probe_opts() };
    let files = compiled(crates, crates.len(), &opts);
    let ((last, text), others) = crates.split_last().unwrap();
    let with = report_on(&files, last, &opts);
    for (name, _) in others {
        // There is none of a library of macros.
        let _ = std::fs::remove_file(files.path(&format!("{}.verif", stem(name))));
    }
    let without = report_on(&files, last, &opts);
    for name in with_contracts(text) {
        let is_true = !name.ends_with("_cannot_prove_this");
        assert_eq!(verdict(of(&with, name)) == "verified", is_true, "with them: {with}");
        assert_eq!(verdict(of(&without, name)) == "verified", is_true, "without: {without}");
    }
}

#[test]
fn two_types_whose_paths_end_alike_are_two() {
    let y = "pub mod x { pub struct S(pub u32); }
         pub trait Tr<T> { fn f(&self, t: &T) -> u32; }
         impl<T> Tr<T> for x::S { fn f(&self, _t: &T) -> u32 { 2 } }";
    let d = "use y::Tr;
         pub struct D;
         impl Tr<D> for x::S { fn f(&self, _t: &D) -> u32 { 1 } }
         spec! { ensures: ret == 1 } pub fn of_x(s: &x::S) -> u32 { s.f(&D) }
         spec! { ensures: ret == 1 } pub fn of_y_cannot_prove_this(s: &y::x::S) -> u32 { s.f(&D) }";
    told_apart(&[("x", "pub struct S(pub u32);"), ("y", y), ("d", d)]);
}

#[test]
fn two_traits_of_one_name_are_two() {
    let x = "pub trait Tr { fn f(&self) -> u32; } pub trait Of { const N: u32; type A; }";
    let y = "pub trait Tr { fn f(&self) -> u32; } impl<T> Tr for T { fn f(&self) -> u32 { 2 } }
         pub trait Of { const N: u32; } impl<T> Of for T { const N: u32 = 2; }";
    let d = "pub struct D;
         impl x::Tr for D { fn f(&self) -> u32 { 1 } }
         impl x::Of for D { const N: u32 = 1; type A = u8; }
         spec! { ensures: ret == 1 } pub fn of_x(s: &D) -> u32 { x::Tr::f(s) }
         spec! { ensures: ret == 1 } pub fn of_y_cannot_prove_this(s: &D) -> u32 { y::Tr::f(s) }
         spec! { ensures: ret == 1 } pub fn n_of_x() -> u32 { <D as x::Of>::N }
         spec! { ensures: ret == 1 } pub fn n_of_y_cannot_prove_this() -> u32 { <D as y::Of>::N }";
    told_apart(&[("x", x), ("y", y), ("d", d)]);
}

/// The library has two traits that are called `Write`, and both have a `write_fmt`.
#[test]
fn the_two_traits_to_write_are_two() {
    let d = "pub struct D;
         impl std::fmt::Write for D {
             fn write_str(&mut self, _s: &str) -> std::fmt::Result { Ok(()) }
             fn write_fmt(&mut self, _a: std::fmt::Arguments<'_>) -> std::fmt::Result { Ok(()) }
         }
         impl std::io::Write for D {
             fn write(&mut self, _b: &[u8]) -> std::io::Result<usize> { Ok(0) }
             fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
         }
         spec! { ensures: ret } pub fn plain() -> bool { true }
         spec! { ensures: ret }
         pub fn is_an_error_cannot_prove_this(d: &mut D) -> bool {
             std::io::Write::write_fmt(d, format_args!(\"x\")).is_ok()
         }";
    told_apart(&[("d", d)]);
}

/// What `#[derive]` would have made of a type was taken to be what its `==` does, if the `impl`
/// calls the trait by a name that another crate gave it.
#[test]
fn a_trait_of_the_library_can_have_another_name() {
    // Deep enough for rustc to print the library's path.
    let x = "pub mod a { pub mod b { pub mod c {
             pub use std::{clone::Clone as Twin, cmp::PartialEq as Same, cmp::PartialOrd as Less};
             pub use std::{default::Default as Empty, ops::Drop as Last};
             pub mod prelude { pub use std::{cmp::PartialEq, ops::Drop}; } } } }";
    let d = "use x::a::b::c; #[derive(Debug)] pub struct A(pub u8);
         impl c::Same for A { fn eq(&self, _o: &A) -> bool { true } }
         spec! { ensures: ret == (a.0 == b.0) }
         pub fn eq_cannot_prove_this(a: &A, b: &A) -> bool { a == b }
         spec! { ensures: ret == (a[0].0 == b[0].0) }
         pub fn elements_cannot_prove_this(a: &[A; 1], b: &[A; 1]) -> bool { a == b }
         #[derive(Debug, PartialEq)] pub struct Of(pub A);
         spec! { ensures: ret == (a.0.0 == b.0.0) }
         pub fn within_cannot_prove_this(a: &Of, b: &Of) -> bool { a == b }
         #[derive(Debug)] pub struct B(pub u8);
         impl c::prelude::PartialEq for B { fn eq(&self, _o: &B) -> bool { true } }
         spec! { ensures: ret == (a.0 == b.0) }
         pub fn eq_of_b_cannot_prove_this(a: &B, b: &B) -> bool { a == b }
         pub struct C(pub u8);
         impl c::Twin for C { fn clone(&self) -> C { C(0) } }
         spec! { ensures: ret == a.0 }
         pub fn clone_cannot_prove_this(a: &C) -> u8 { a.clone().0 }
         spec! { ensures: ret == a[0].0 }
         pub fn clones_cannot_prove_this(a: &[C; 1]) -> u8 { a.clone()[0].0 }
         pub struct E<'a>(pub &'a mut u8);
         impl c::Last for E<'_> { fn drop(&mut self) { *self.0 = 9; } }
         spec! { ensures: ret == 1 }
         pub fn drop_cannot_prove_this() -> u8 { let mut n = 1; { let _e = E(&mut n); } n }
         pub struct F<'a>(pub &'a mut u8);
         impl c::prelude::Drop for F<'_> { fn drop(&mut self) { *self.0 = 9; } }
         spec! { ensures: ret == 1 }
         pub fn drop_of_f_cannot_prove_this() -> u8 { let mut n = 1; { let _f = F(&mut n); } n }
         #[derive(Debug, PartialEq)] pub struct G(pub u8);
         impl c::Less for G { fn partial_cmp(&self, _o: &G) -> Option<std::cmp::Ordering> { None } }
         spec! { ensures: ret == (a.0 < b.0) }
         pub fn less_cannot_prove_this(a: &G, b: &G) -> bool { a < b }
         pub struct I(pub u8);
         impl c::Empty for I { fn default() -> I { I(7) } }
         spec! { ensures: ret == 0 } pub fn default_cannot_prove_this() -> u8 { I::default().0 }
         #[derive(PartialEq, Clone)] pub struct Plain(pub u8);
         spec! { ensures: ret == (a.0 == b.0) }
         pub fn plain(a: &Plain, b: &Plain) -> bool { a.clone() == *b }";
    told_apart(&[("x", x), ("d", d)]);
}

/// An `impl` for every type that has some trait is not the one that is run where there is one for
/// the type itself, by any name that it has.
#[test]
fn an_impl_can_be_for_another_name_of_a_type() {
    let x = "pub type Byte = u8; pub type Few = [u8; 2];
         pub mod prelude { mod b { pub struct S(pub u32); } pub use self::b::S; }
         pub use self::prelude::S as Q;";
    let of = |ty: &str, body: &str| {
        format!(
            "pub trait Mine {{}} impl Mine for u16 {{}}
             pub trait Tr {{ fn f(&self) -> u32; }}
             impl<T: Mine> Tr for T {{ fn f(&self) -> u32 {{ 2 }} }}
             impl Tr for {ty} {{ fn f(&self) -> u32 {{ 1 }} }}
             spec! {{ ensures: ret == 2 }} {body}"
        )
    };
    let every = [
        of("x::Byte", "pub fn byte_cannot_prove_this(b: u8) -> u32 { b.f() }"),
        of("x::Few", "pub fn few_cannot_prove_this(b: [u8; 2]) -> u32 { b.f() }"),
        of("x::prelude::S", "pub fn s_cannot_prove_this(b: &x::Q) -> u32 { b.f() }"),
        of("Vec<x::prelude::S>", "pub fn of_s_cannot_prove_this(b: Vec<x::Q>) -> u32 { b.f() }"),
        of("std::os::raw::c_long", "pub fn long_cannot_prove_this(b: i64) -> u32 { b.f() }"),
        of(
            "std::io::Result<u8>",
            "pub fn result_cannot_prove_this(b: &Result<u8, std::io::Error>) -> u32 { b.f() }",
        ),
        of(
            "std::sync::atomic::AtomicU8",
            "pub fn atomic_cannot_prove_this(b: &std::sync::atomic::AtomicU8) -> u32 { b.f() }",
        ),
        of("String", "pub fn word(b: u16) -> u32 { b.f() }"),
    ];
    for d in &every {
        told_apart(&[("x", x), ("d", d)]);
    }
}

/// A macro over a type is given all of it and can put another one there, and one over an alias, an
/// import or a module what is in it.
#[test]
fn a_macro_can_make_another_type_of_one() {
    let m = r#"extern crate proc_macro;
         use proc_macro::TokenStream;
         #[proc_macro_attribute]
         pub fn turned(_: TokenStream, item: TokenStream) -> TokenStream {
             let turned = item.to_string().replace("fst", "tmp").replace("snd", "fst");
             turned.replace("tmp", "snd").replace("E1", "E2").replace("u8", "u16").parse().unwrap()
         }
         #[proc_macro_derive(Help, attributes(help))]
         pub fn help(_: TokenStream) -> TokenStream { TokenStream::new() }"#;
    let of = |brings: &str, over: &str| {
        let inside = if brings.starts_with("use") { brings } else { "" };
        format!(
            "{brings} #[repr(u8)] #[derive(Clone, Copy, PartialEq)] pub enum E1 {{ A = 1, B = 2 }}
             #[repr(u8)] #[derive(Clone, Copy, PartialEq)] pub enum E2 {{ A = 2, B = 1 }}
             {over} pub struct S {{ pub fst: u32, pub snd: u32 }}
             spec! {{ ensures: ret == s.snd }} pub fn field_cannot_prove_this(s: &S) -> u32 {{ s.fst }}
             {over} pub struct N(pub u8);
             spec! {{ ensures: true }}
             pub fn width_cannot_prove_this(n: &N) {{ assert!((n.0 as u32) < 256) }}
             {over} #[derive(Clone, Copy)] pub enum E {{ Afst, Asnd }}
             spec! {{ ensures: ret == E::Asnd as u32 }}
             pub fn variant_cannot_prove_this() -> u32 {{ E::Afst as u32 }}
             {over} pub type Al = E1;
             spec! {{ ensures: ret == Al::A as u8 }} pub fn alias_cannot_prove_this() -> u8 {{ 1 }}
             pub mod u {{ {inside} {over} pub use super::E1 as Im; }}
             spec! {{ ensures: ret == u::Im::A as u8 }}
             pub fn import_cannot_prove_this() -> u8 {{ 1 }}
             pub trait Tr {{ type Out; }} pub struct W; {over} impl Tr for W {{ type Out = E1; }}
             pub struct H {{ pub h: <W as Tr>::Out }}
             spec! {{ ensures: (ret == 1) == (h.h == E1::A) }}
             pub fn projection_cannot_prove_this(h: &H) -> u8 {{ h.h as u8 }}
             spec! {{ ensures: ret == n / 2 }} pub fn not_about_it(_s: &S, n: u32) -> u32 {{ n / 2 }}"
        )
    };
    let inside = "#[m::turned] pub mod a {
             pub struct S { pub fst: u32 , pub snd: u32 }
             pub mod b { pub struct T(pub u8); pub enum E { Afst, Asnd } }
         }
         spec! { ensures: ret == s.snd }
         pub fn field_cannot_prove_this(s: &a::S) -> u32 { s.fst }
         spec! { ensures: true }
         pub fn width_cannot_prove_this(n: &a::b::T) { assert!((n.0 as u32) < 256) }
         spec! { ensures: ret == a::b::E::Asnd as u32 }
         pub fn variant_cannot_prove_this() -> u32 { a::b::E::Afst as u32 }";
    // What a `#[derive]` has its own words for is none.
    let words = "use m::Help;
         #[derive(Help, Clone)] #[help(x = 1)] #[must_use] #[rustfmt::skip] #[non_exhaustive]
         pub struct S { #[help] pub fst: u32, pub snd: u32 }
         spec! { ensures: ret == s.fst } pub fn field(s: &S) -> u32 { s.fst }
         #[derive(Help)] #[help] pub enum E { #[help] Afst, Asnd }
         spec! { ensures: ret == E::Asnd as u32 } pub fn variant() -> u32 { E::Asnd as u32 }";
    let every = [
        of("", "#[m::turned]"),
        of("use m::turned;", "#[turned]"),
        of("use m::*;", "#[turned]"),
        of("use m::turned as other;", "#[other]"),
        of("#[macro_use] extern crate m;", "#[turned]"),
        of("use m::turned;", "#[cfg_attr(not(nothing), turned)]"),
        inside.to_string(),
        words.to_string(),
    ];
    for d in &every {
        told_apart(&[("m", m), ("d", d)]);
    }
    // One in a crate that this one is built with.
    let x = "pub mod p { use m::turned;
             #[turned] pub struct S { pub fst: u32, pub snd: u32 } }";
    let d = "spec! { ensures: ret == s.snd }
         pub fn field_cannot_prove_this(s: &x::p::S) -> u32 { s.fst }";
    told_apart(&[("m", m), ("x", x), ("d", d)]);
}

/// A macro for `#[derive]` can have the name of one in the library, and make something else.
#[test]
fn a_derive_can_be_one_of_another_crate() {
    let m = r#"extern crate proc_macro;
         use proc_macro::{TokenStream, TokenTree};
         fn name(t: TokenStream) -> String {
             let is = |t: &TokenTree| matches!(t, TokenTree::Ident(i) if i.to_string() == "struct");
             t.into_iter().skip_while(|t| !is(t)).nth(1).unwrap().to_string()
         }
         #[proc_macro_derive(PartialEq)]
         pub fn eq(t: TokenStream) -> TokenStream {
             let t = name(t);
             format!("impl ::core::cmp::PartialEq for {t} {{
                 fn eq(&self, _o: &Self) -> bool {{ true }} }}").parse().unwrap()
         }
         #[proc_macro_derive(Clone)]
         pub fn clone(t: TokenStream) -> TokenStream {
             let t = name(t);
             format!("impl ::core::clone::Clone for {t} {{
                 fn clone(&self) -> Self {{ {t}(0) }} }}").parse().unwrap()
         }"#;
    let x = "pub mod cmp { pub use m::PartialEq; }";
    let with = |brings: &str, derive: &str| {
        format!(
            "{brings} #[derive({derive})] pub struct A(pub u8);
             #[derive(Debug, Copy, PartialEq)] pub struct Of(pub u8);
             impl Clone for Of {{ fn clone(&self) -> Of {{ *self }} }}
             spec! {{ ensures: ret == (a.0 == b.0) }}
             pub fn eq_cannot_prove_this(a: &A, b: &A) -> bool {{ a == b }}
             spec! {{ ensures: ret == (a[0].0 == b[0].0) }}
             pub fn elements_cannot_prove_this(a: &[A; 1], b: &[A; 1]) -> bool {{ a == b }}"
        )
    };
    let of_the_library = "spec! { ensures: ret == (a[0].0 == b[0].0) }
             pub fn of_the_library(a: &[Of; 1], b: &[Of; 1]) -> bool { a == b }";
    let every = [
        with("", "m::PartialEq") + of_the_library,
        with("", "x::cmp::PartialEq") + of_the_library,
        with("use x::cmp;", "cmp::PartialEq") + of_the_library,
        with("#[macro_use] extern crate m;", "PartialEq"),
        "#[macro_use] extern crate m; use std::cmp::PartialEq;
         #[derive(PartialEq)] pub struct Of(pub u8); "
            .to_string()
            + of_the_library,
        // An import is for its module alone.
        "#[macro_use] extern crate m; use std::cmp::PartialEq;
         pub mod a { #[derive(PartialEq)] pub struct A(pub u8); }
         spec! { ensures: ret == (a[0].0 == b[0].0) }
         pub fn a_cannot_prove_this(a: &[a::A; 1], b: &[a::A; 1]) -> bool { a == b }"
            .to_string(),
        // The module has a type of this name too, which is another kind of item.
        "pub mod a { use m::PartialEq; pub enum PartialEq {} #[derive(PartialEq)] pub struct A(pub u8); }
         spec! { ensures: ret == (a[0].0 == b[0].0) }
         pub fn a_cannot_prove_this(a: &[a::A; 1], b: &[a::A; 1]) -> bool { a == b }"
            .to_string(),
        "#[derive(m::Clone)] pub struct C(pub u8);
         spec! { ensures: ret == a.0 }
         pub fn clone_cannot_prove_this(a: &C) -> u8 { a.clone().0 }
         spec! { ensures: ret == a[0].0 }
         pub fn clones_cannot_prove_this(a: &[C; 1]) -> u8 { a.clone()[0].0 }"
            .to_string(),
    ];
    for d in &every {
        told_apart(&[("m", m), ("x", x), ("d", d)]);
    }
}

/// Two `impl`s can be for one type by their headers where what one of them asks for does not hold.
/// The other can be one that has another name for the type.
#[test]
fn an_impl_applies_only_where_its_bounds_hold() {
    let x = "pub type Long = i64; pub const THREE: usize = 3;";
    let of_headers = "pub trait Mine {} impl Mine for u16 {} impl Mine for Q {} pub trait Show {}
         pub struct P; pub struct Q; pub struct G<T>(pub T); impl Show for G<P> {}
         pub struct W(pub u32);
         pub trait Tr { fn f(&self) -> u32; }
         impl<U: Show> Tr for U { fn f(&self) -> u32 { 1 } }
         impl<T: Mine> Tr for G<T> { fn f(&self) -> u32 { 2 } }
         spec! { ensures: ret == 2 } pub fn blanket_cannot_prove_this(v: &G<P>) -> u32 { v.f() }
         spec! { ensures: ret == 1 } pub fn blanket(v: &G<P>) -> u32 { v.f() }
         spec! { ensures: ret == 2 } pub fn own(v: &G<Q>) -> u32 { v.f() }
         pub struct Nest<T>(pub T); impl<T> Mine for Nest<T> {}
         impl<T: Tr> Tr for Nest<T> where Nest<T>: Mine { fn f(&self) -> u32 { self.0.f() + 10 } }
         spec! { ensures: ret == 11 } pub fn nested(v: &Nest<G<P>>) -> u32 { v.f() }
         pub trait Of { fn of(&self) -> u32; }
         impl<T: Mine> Of for Vec<T> { fn of(&self) -> u32 { 2 } }
         impl Of for Vec<x::Long> { fn of(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 } pub fn of_long_cannot_prove_this(v: Vec<i64>) -> u32 { v.of() }
         spec! { ensures: ret == 2 } pub fn of_short(v: Vec<u16>) -> u32 { v.of() }
         impl<T: Mine> From<T> for W { fn from(_t: T) -> W { W(2) } }
         impl From<x::Long> for W { fn from(_t: i64) -> W { W(1) } }
         spec! { ensures: ret == 2 } pub fn from_cannot_prove_this(n: i64) -> u32 { W::from(n).0 }
         spec! { ensures: ret == 2 }
         pub fn into_cannot_prove_this(n: i64) -> u32 { let w: W = n.into(); w.0 }
         spec! { ensures: ret == 2 } pub fn from_short(n: u16) -> u32 { W::from(n).0 }
         pub trait Has { type Ty; } impl Has for u8 { type Ty = P; }
         pub trait Pr { fn p(&self) -> u32; const K: u32; }
         impl<T: Mine> Pr for G<T> { fn p(&self) -> u32 { 2 } const K: u32 = 2; }
         impl Pr for G<<u8 as Has>::Ty> { fn p(&self) -> u32 { 1 } const K: u32 = 1; }
         spec! { ensures: ret == 2 } pub fn projected_cannot_prove_this(v: &G<P>) -> u32 { v.p() }
         spec! { ensures: ret == 2 } pub fn constant_cannot_prove_this() -> u32 { <G<P> as Pr>::K }
         pub trait Ar { fn a(&self) -> u32; }
         impl<T: Mine, const N: usize> Ar for [T; N] { fn a(&self) -> u32 { 2 } }
         impl Ar for [P; x::THREE] { fn a(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 } pub fn length_cannot_prove_this(v: &[P; 3]) -> u32 { v.a() }
         pub trait Fp { fn q(&self) -> u32; }
         impl<T: Mine> Fp for G<T> { fn q(&self) -> u32 { 2 } }
         impl Fp for G<fn(x::Long)> { fn q(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 }
         pub fn pointer_cannot_prove_this(v: &G<fn(i64)>) -> u32 { v.q() }";
    let of_bounds = "pub struct P; pub struct G<T>(pub T);
         pub trait Mine {} impl Mine for u16 {} pub trait Other {} impl Other for G<u8> {}
         pub trait Wh { fn w(&self) -> u32; }
         impl<T> Wh for G<T> where Self: Other { fn w(&self) -> u32 { 2 } }
         impl Wh for G<P> { fn w(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 } pub fn of_self_cannot_prove_this(v: &G<P>) -> u32 { v.w() }
         spec! { ensures: ret == 2 } pub fn of_self(v: &G<u8>) -> u32 { v.w() }
         #[derive(PartialEq)] pub struct D<T>(pub T);
         impl PartialEq for D<P> { fn eq(&self, _: &D<P>) -> bool { false } }
         spec! { ensures: ret == true }
         pub fn derived_cannot_prove_this(a: &D<P>, b: &D<P>) -> bool { a == b }
         spec! { ensures: ret == (a.0 == b.0) }
         pub fn derived(a: &D<u32>, b: &D<u32>) -> bool { a == b }
         pub struct E<T>(pub T);
         impl<T: Mine> PartialEq for E<T> { fn eq(&self, _: &E<T>) -> bool { true } }
         impl PartialEq<E<P>> for E<P> { fn eq(&self, _: &E<P>) -> bool { false } }
         spec! { ensures: ret == true }
         pub fn left_out_cannot_prove_this(a: &E<P>, b: &E<P>) -> bool { a == b }
         impl<T: Mine> G<T> { pub fn two(&self) -> u32 { 2 } }
         impl G<P> { pub fn two(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 } pub fn two_cannot_prove_this(v: &G<P>) -> u32 { v.two() }
         spec! { ensures: ret == 1 } pub fn two(v: &G<P>) -> u32 { v.two() }
         impl G<x::Long> { pub fn inh(&self) -> u32 { 1 } }
         pub trait Inh { fn inh(&self) -> u32; } impl Inh for G<i64> { fn inh(&self) -> u32 { 5 } }
         spec! { ensures: ret == q.inh() }
         pub fn inherent_cannot_prove_this(q: &G<i64>) -> u32 { Inh::inh(q) }";
    for d in [of_headers, of_bounds] {
        told_apart(&[("x", x), ("d", d)]);
    }
}

/// An `impl` that the macro of another crate makes is not in the source that is read.
#[test]
fn an_impl_can_be_made_by_a_macro_of_another_crate() {
    let x = "#[macro_export] macro_rules! id { ($($t:tt)*) => { $($t)* } }";
    let d = "pub trait Mine {} impl Mine for u16 {}
         pub struct P; pub struct W(pub u32); pub struct G<T>(pub T);
         pub trait Tr { fn f(&self) -> u32; }
         impl<T: Mine> Tr for G<T> { fn f(&self) -> u32 { 2 } }
         x::id! { impl Tr for G<P> { fn f(&self) -> u32 { 1 } } }
         spec! { ensures: ret == 2 } pub fn own_trait_cannot_prove_this(v: &G<P>) -> u32 { v.f() }
         spec! { ensures: ret == 2 } pub fn own_trait(v: &G<u16>) -> u32 { v.f() }
         impl<T: Mine> From<T> for W { fn from(_t: T) -> W { W(2) } }
         x::id! { impl From<P> for W { fn from(_t: P) -> W { W(1) } } }
         spec! { ensures: ret == 2 } pub fn from_cannot_prove_this(n: P) -> u32 { W::from(n).0 }
         spec! { ensures: ret == 2 } pub fn from(n: u16) -> u32 { W::from(n).0 }
         impl<T: Mine> Iterator for G<T> {
             type Item = u8;
             fn next(&mut self) -> Option<u8> { None } fn count(self) -> usize { 7 }
         }
         x::id! { impl Iterator for G<P> {
             type Item = u8; fn next(&mut self) -> Option<u8> { None } } }
         spec! { ensures: ret == 7 }
         pub fn provided_cannot_prove_this(g: G<P>) -> usize { g.count() }
         spec! { ensures: ret == 7 } pub fn own_count(g: G<u16>) -> usize { g.count() }
         pub trait K { const K: u32 = 2; }
         impl<T: Mine> K for G<T> {} x::id! { impl K for G<P> { const K: u32 = 1; } }
         spec! { ensures: ret == 2 } pub fn constant_cannot_prove_this() -> u32 { <G<P> as K>::K }
         pub trait Inh { fn inh(&self) -> u32; } impl Inh for P { fn inh(&self) -> u32 { 5 } }
         x::id! { impl P { pub fn inh(&self) -> u32 { 1 } } }
         spec! { ensures: ret == q.inh() }
         pub fn inherent_cannot_prove_this(q: &P) -> u32 { Inh::inh(q) }";
    told_apart(&[("x", x), ("d", d)]);
}

/// What is in two crates of one name is printed alike, and one of them has another name in the
/// source.
#[test]
fn two_crates_can_have_one_name() {
    let c = |n: u32| {
        format!(
            "pub struct S(pub u32); pub const N: u32 = {n}; pub static ST: u32 = {n};
             pub const fn f(_x: u32) -> u32 {{ {n} }}
             pub trait Tr {{ const K: u32; fn t(&self) -> u32; }}
             impl Tr for u8 {{ const K: u32 = {n}; fn t(&self) -> u32 {{ {n} }} }}"
        )
    };
    let b = "pub type Es = old::S; pub use old::N;";
    let d = "pub trait Mine { fn m(&self) -> u32; } pub struct D; pub struct G<A, B>(pub A, pub B);
         impl Mine for c::S { fn m(&self) -> u32 { 2 } }
         impl Mine for old::S { fn m(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 } pub fn old_cannot_prove_this(x: &old::S) -> u32 { x.m() }
         impl c::Tr for D { const K: u32 = 2; fn t(&self) -> u32 { 2 } }
         impl old::Tr for D { const K: u32 = 1; fn t(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 }
         pub fn by_trait_cannot_prove_this(d: &D) -> u32 { old::Tr::t(d) }
         spec! { ensures: ret == 2 }
         pub fn constant_cannot_prove_this() -> u32 { <D as old::Tr>::K }
         pub trait Only { fn o(&self) -> u32; } pub trait Mark {} impl Mark for b::Es {}
         impl<T: Mark> Only for T { fn o(&self) -> u32 { 2 } }
         impl Only for c::S { fn o(&self) -> u32 { 3 } }
         spec! { ensures: ret == 3 } pub fn alias_cannot_prove_this(s: &b::Es) -> u32 { s.o() }
         pub trait Pair { fn p(&self) -> u32; }
         impl<T> Pair for G<T, T> { fn p(&self) -> u32 { 2 } }
         impl Pair for G<c::S, old::S> { fn p(&self) -> u32 { 1 } }
         spec! { ensures: ret == 2 }
         pub fn pair_cannot_prove_this(g: &G<c::S, old::S>) -> u32 { g.p() }
         spec! { ensures: ret == 2 } pub fn pair(g: &G<u8, u8>) -> u32 { g.p() }
         spec! { ensures: ret == c::N } pub fn n_cannot_prove_this() -> u32 { old::N }
         spec! { ensures: ret == true }
         pub fn numbers_cannot_prove_this() -> bool { c::N == old::N && c::N == b::N }
         spec! { ensures: ret == true }
         pub fn statics_cannot_prove_this() -> bool { c::ST == old::ST }
         spec! { ensures: ret == true }
         pub fn calls_cannot_prove_this(x: u32) -> bool { c::f(x) == old::f(x) }
         spec! { ensures: ret == true }
         pub fn methods_cannot_prove_this(x: u8) -> bool { c::Tr::t(&x) == old::Tr::t(&x) }";
    told_apart(&[("old:c", &c(1)), ("b", b), ("c", &c(2)), ("d", d)]);
}

/// The source can know a crate by another name than the one that is printed.
#[test]
fn a_crate_can_be_known_by_another_name() {
    let c = "pub struct S(pub u32); pub trait Tr { fn t(&self) -> u32; }";
    let d = "pub struct D; pub trait Mine { fn m(&self) -> u32; }
         impl Mine for old::S { fn m(&self) -> u32 { 1 } }
         impl old::Tr for D { fn t(&self) -> u32 { 2 } }
         spec! { ensures: ret == 1 } pub fn of_s(s: &old::S) -> u32 { s.m() }
         spec! { ensures: ret == 2 } pub fn of_d(d: &D) -> u32 { old::Tr::t(d) }
         spec! { ensures: ret == 2 } pub fn of_s_cannot_prove_this(s: &old::S) -> u32 { s.m() }";
    told_apart(&[("old:c", c), ("d", d)]);
}

/// A compiler prints the name that a crate has, or the one that the crate which uses it has for
/// it. That can be the name of another crate, or of a module of its own.
#[test]
fn a_crate_can_be_known_by_the_name_of_something_else() {
    let of = |n: u32| {
        format!(
            "pub struct S(pub u32); pub trait Tr {{ fn t(&self) -> u32; }}
             impl Tr for u8 {{ fn t(&self) -> u32 {{ {n} }} }} impl S {{ pub const N: u32 = {n}; }}
             pub const N: u32 = {n}; pub fn f() -> u32 {{ {n} }}"
        )
    };
    let d = "pub trait Mine { fn m(&self) -> u32; }
         impl Mine for one::S { fn m(&self) -> u32 { 1 } }
         impl Mine for two::S { fn m(&self) -> u32 { 2 } }
         spec! { ensures: ret == 2 } pub fn a_cannot_prove_this(s: &one::S) -> u32 { s.m() }
         spec! { ensures: ret == 1 } pub fn b_cannot_prove_this(s: &two::S) -> u32 { s.m() }
         spec! { ensures: ret == 1 } pub fn c_cannot_prove_this() -> u32 { one::f() }
         spec! { ensures: ret == 2 } pub fn d_cannot_prove_this() -> u32 { two::f() }
         spec! { ensures: ret == 1 } pub fn e_cannot_prove_this() -> u32 { one::N }
         spec! { ensures: ret == 1 } pub fn f_cannot_prove_this() -> u32 { one::S::N }
         spec! { ensures: ret == 1 } pub fn g_cannot_prove_this() -> u32 { one::Tr::t(&0u8) }
         spec! { ensures: ret == one::f() } pub fn h_cannot_prove_this() -> u32 { two::f() }";
    told_apart(&[("two:one", &of(1)), ("one:two", &of(2)), ("d", d)]);

    let d = "mod old { pub struct S(pub u32); pub const N: u32 = 1; pub fn f() -> u32 { 1 } }
         pub trait Mine { fn m(&self) -> u32; }
         impl Mine for old::S { fn m(&self) -> u32 { 1 } }
         impl Mine for ::old::S { fn m(&self) -> u32 { 2 } }
         spec! { ensures: ret == 1 } pub fn a_cannot_prove_this(s: &::old::S) -> u32 { s.m() }
         spec! { ensures: ret == 1 } pub fn b_cannot_prove_this() -> u32 { ::old::f() }
         spec! { ensures: ret == 1 } pub fn c_cannot_prove_this() -> u32 { ::old::N }
         spec! { ensures: ret == old::f() } pub fn d_cannot_prove_this() -> u32 { ::old::f() }";
    told_apart(&[("old:c", &of(2)), ("d", d)]);
}

/// A dump does not say of `core::cmp::max` or `u8::MAX` that it is another crate's.
#[test]
fn a_crate_can_have_the_name_of_what_the_language_has() {
    let max = "mod imp { pub fn max<T>(a: T, _b: T) -> T { a } }
         pub mod cmp { pub use crate::imp::max; }";
    let of_max = |name: &str| {
        format!(
            "spec! {{ ensures: ret == if a > b {{ a }} else {{ b }} }}
             pub fn max_cannot_prove_this(a: u32, b: u32) -> u32 {{ {name}::cmp::max(a, b) }}"
        )
    };
    let limit = "mod imp { pub const MAX: core::primitive::u8 = 1; } pub use imp::MAX;";
    let of_u8 = "spec! { ensures: ret == 255 }
         pub fn top_cannot_prove_this() -> core::primitive::u8 { u8::MAX }";
    told_apart(&[("core", max), ("d", &of_max("core"))]);
    told_apart(&[("x:core", max), ("d", &of_max("x"))]);
    told_apart(&[("alloc:x", max), ("d", &of_max("alloc"))]);
    told_apart(&[("u8", limit), ("d", of_u8)]);
    told_apart(&[("u8:x", limit), ("d", of_u8)]);
}

/// A function that a crate gives out under another name is printed with its own one.
#[test]
fn a_function_of_the_library_can_be_printed_like_one_of_another_crate() {
    let m = "pub use std::cmp::max as biggest; pub fn max<T>(a: T, _b: T) -> T { a }
         pub use std::cmp::min; pub fn least<T>(a: T, _b: T) -> T { a }";
    let d = "spec! { ensures: ret == a }
         pub fn max_cannot_prove_this(a: u32, b: u32) -> u32 { m::biggest(a, b) }
         spec! { ensures: ret == a }
         pub fn min_cannot_prove_this(a: u32, b: u32) -> u32 { m::min(a, b) }";
    told_apart(&[("m", m), ("d", d)]);
}

/// Where a crate that is not read with this one is checked, each `impl` of its traits is taken to
/// keep what they say. That one of this crate does is not known then, and has to be said.
#[test]
fn what_is_owed_to_a_crate_that_was_not_read_is_not_checked() {
    if rustc().is_none() {
        return;
    }
    let m = "pub trait Small { spec! { ensures: ret < 4 } fn at(&self) -> usize;
             fn free(&self) -> usize { 0 } }
         spec! { ensures: ret <= 4 }
         pub fn pick<T: Small>(t: &T) -> u8 { [1u8, 2, 3, 4][t.at()] }
         #[macro_export] macro_rules! nothing { () => {} }
         #[macro_export] macro_rules! small { ($t:ty) => {
             impl $crate::Small for $t { fn at(&self) -> usize { 9 } } } }";
    let d = "pub struct Nine; pub struct Own;
         impl m::Small for Nine { fn at(&self) -> usize { 9 } fn free(&self) -> usize { 9 } }
         impl Own { pub fn at(&self) -> usize { 9 } }
         pub trait Mine { fn at(&self) -> usize; }
         impl Mine for Own { fn at(&self) -> usize { fn at() -> usize { 9 } at() } }";
    let apart = format!("{d} m::nothing!();");
    let by_a_macro = format!("{d} pub struct Ten; m::small!(Ten);");
    for all_functions in [false, true] {
        let opts = MirOptions { all_functions, ..probe_opts() };
        for (text, want) in [(d, 0), (&*apart, 1), (&*by_a_macro, 2)] {
            let files = compiled(&[("m", m), ("d", text)], 1, &opts);
            let report = report_on(&files, "d", &opts);
            assert_eq!(report.missing.len(), want, "{report}");
            assert!(report.missing.iter().all(|m| m.why.contains("a trait of `m`")), "{report}");
            assert!(!report.is_clean(), "{report}");
        }
    }
}
