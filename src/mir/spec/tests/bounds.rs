//! Which traits code outside of the crate can name, and what is asked of a type parameter.

use crate::mir::parse::Ty;
use crate::mir::spec::Specs;
use crate::mir::spec::bounds::Bound;
use crate::mir::spec::krate::TraitId;
use crate::mir::spec::tests::read;

/// The traits that somebody outside may name, by their paths.
fn outside(src: &str) -> String {
    let specs = read(src, &[]);
    let all = specs.krate.traits_named_outside().into_iter();
    let mut all: Vec<&str> = all.map(|t| specs.krate.traits[t].path.as_str()).collect();
    all.sort_unstable();
    all.join(" ")
}

/// A trait that is taken for a private one while somebody can write an `impl` of it is a false
/// proof. What is not certain is outside.
#[test]
fn a_trait_is_the_crates_own_if_nobody_else_can_name_it() {
    let cases = [
        ("trait T {}", ""),
        ("pub trait T {}", "T"),
        ("pub(crate) trait T {}", ""),
        ("mod m { pub trait T {} }", ""),
        ("mod m { pub(super) trait T {} pub trait U {} } pub use m::U;", "m::U"),
        ("pub mod m { pub trait T {} pub(in crate::m) trait U {} }", "m::T"),
        ("pub mod m { mod n { pub trait T {} } }", ""),
        // By another name, through a glob, and through a module that is there twice.
        ("mod m { pub trait T {} } pub use m::T as U;", "m::T"),
        ("mod m { pub trait T {} trait U {} } pub use m::*;", "m::T"),
        ("mod m { pub mod n { pub trait T {} } } pub use m::n as k;", "m::n::T"),
        ("mod m { pub mod n { pub trait T {} } } pub use m::*;", "m::n::T"),
        ("mod m { pub trait T {} } pub mod p { pub use crate::m::T; }", "m::T"),
        ("mod m { pub trait T {} } mod p { pub use crate::m::T; }", ""),
        ("mod m { pub trait T {} } pub(crate) use m::T;", ""),
        ("mod m { pub trait T {} } use m::T;", ""),
        // `impl` of a public type, and a bound of a public function, do not name it for others.
        ("mod m { pub trait T {} } pub fn f<X: m::T>(_: X) {} impl m::T for u8 {}", ""),
        // What is not understood can be anything.
        ("mod m { pub trait T {} } pub use m::Nothing;", "m::T"),
        ("mod m { pub trait T {} } pub use nowhere::m::*;", ""),
        ("mod m { pub trait T {} } export!(T);", "m::T"),
        ("mod m { pub trait T {} pub trait U {} } export!(m::T);", "m::T m::U"),
    ];
    for (src, expected) in cases {
        assert_eq!(outside(src), expected, "{src}");
    }
}

/// `T: Tr` asks for everything that `Tr` asks for, with the arguments put in.
#[test]
fn a_trait_brings_what_it_asks_for() {
    let all = |src: &str| {
        let specs: Specs = read(src, &[]);
        let krate = &specs.krate;
        let t = krate.traits.iter().position(|t| t.path == "T").unwrap_or_else(|| panic!("{src}"));
        let args = krate.traits[t].params.iter().map(|_| Ty::Bool).collect();
        let of = Bound { id: TraitId::Local(t), args };
        let one = |b: Bound| {
            let name = match b.id {
                TraitId::Local(t) => krate.traits[t].path.clone(),
                TraitId::External(p) => p,
                TraitId::Unknown => "?".into(),
            };
            let args: Vec<String> = b.args.iter().map(Ty::label).collect();
            format!("{name}<{}>", args.join(", ")).replace("<>", "")
        };
        let found = krate.with_supers(&of, &Ty::Other("X".into()));
        found.into_iter().map(one).collect::<Vec<_>>().join(" ")
    };
    let cases = [
        ("trait T {}", "T"),
        ("trait T: U {} trait U: V + Copy {} trait V {}", "T U V std::marker::Copy"),
        ("trait T where Self: U {} trait U {}", "T U"),
        ("trait T<A>: U<A, u8> {} trait U<B, C>: V<C, Self> {} trait V<D, E> {}", {
            "T<bool> U<bool, u8> V<u8, X>"
        }),
        // Around in a circle, which rustc refuses.
        ("trait T: U {} trait U: T {}", "T U"),
        // The default of a parameter is not written, and so not known.
        ("trait T: U {} trait U<B = u8>: V<B> {} trait V<D> {}", "T U V<?B>"),
        ("trait T: Nowhere {}", "T ?"),
    ];
    for (src, expected) in cases {
        assert_eq!(all(src), expected, "{src}");
    }
}

/// A parameter that is `?Sized` can stand for a `dyn Tr`, which has no `impl` that is written.
#[test]
fn a_trait_has_no_dyn_only_if_that_is_certain() {
    let cases = [
        ("trait T {}", true),
        ("trait T { fn f(&self); }", true),
        ("trait T: Sized {}", false),
        ("trait T: Copy {}", false),
        ("trait T { const N: u8; }", false),
        ("trait T { fn f() -> u8; }", false),
        ("trait T { fn f() -> u8 where Self: Sized; }", true),
        ("trait T { fn f<X>(&self, x: X); }", false),
        ("trait T { fn f<X>(&self, x: X) where Self: Sized; }", true),
        // Asked of the trait through another one, which is not looked through.
        ("trait T: U {} trait U: Sized {}", true),
    ];
    for (src, expected) in cases {
        let specs = read(src, &[]);
        let t = specs.krate.traits.iter().position(|t| t.path == "T").unwrap();
        assert_eq!(specs.krate.may_be_dyn(t), expected, "{src}");
    }
}

/// Code that came with a type, or behind a `dyn`, can keep a reference that it was told the life
/// of, and nothing else that is given one does it matter for.
#[test]
fn code_can_keep_a_reference_whose_life_has_a_name() {
    let cases = [
        ("fn f(k: impl Fn(&'static u8)) {}", true),
        ("fn f(k: &mut dyn FnMut(&'static u8)) {}", true),
        ("fn f<F: FnMut(&'static u8)>(k: F) {}", true),
        ("fn f<F>(k: F) where F: FnMut(&'static u8) {}", true),
        ("fn f<'a, F: FnMut(&'a u8)>(k: F, x: &'a u8) {}", true),
        ("fn f<'a>(k: impl FnMut(W<'a>), x: &'a u8) {}", true),
        ("fn f<'a, K>(k: K) where K: Keep<'a>, {}", true),
        ("fn f<'a>(k: fn(&'a u8), x: &'a u8) {}", true),
        ("impl<'a, F: FnMut(&'a u8)> S<F> { fn f(&self) {} }", true),
        ("trait K { fn k(&mut self, x: &'static u8); }", true),
        ("trait K { fn k(&mut self, x: W<'static>); }", true),
        ("struct S { k: fn(&'static u8) }", true),
        ("struct S<'a> { k: Box<dyn Fn(&'a u8) + 'a> }", true),
        ("type K = dyn Fn(&'static u8);", true),
        ("struct W(&'static u8);", true),
        ("fn f(k: impl Fn(&u8)) {}", false),
        ("fn f(k: impl Fn(&'_ u8)) {}", false),
        ("fn f(k: impl for<'a> Fn(&'a u8) -> &'a u8) {}", false),
        ("fn f<F>(k: F) where F: for<'a> Fn(&'a u8) {}", false),
        ("fn f<F: Fn(u8) + 'static>(k: F) {}", false),
        ("fn f<'a, F: Fn(u8) + 'a>(k: F, x: &'a u8) {}", false),
        ("fn f<'a>(x: &'a u8, y: &'a u8) -> &'a u8 { x }", false),
        ("fn f(x: &'static u8) -> &'static u8 { x }", false),
        ("trait K { fn k<'a>(&mut self, x: &'a u8) -> &'a u8; }", false),
        ("struct S<'a> { x: &'a u8 }", false),
        ("impl<'a> S<'a> { fn f(&self) {} }", false),
    ];
    for (src, want) in cases {
        assert_eq!(read(src, &[]).krate.lets_keep, want, "{src}");
    }
}
