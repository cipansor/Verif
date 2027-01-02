//! A crate that is checked together with those of its workspace that it is built with.
//!
//! What is in another crate is run as if it were a module of this one, and everything that says
//! which item a name is for had to learn that there are several. So most of what is here is
//! checked twice: once with a text as `mod m { … }`, and once with the same text as a crate `m`.

use crate::support::{Files, SPEC, probe_opts, rustc, verdict};
use std::env::consts::{DLL_PREFIX, DLL_SUFFIX};
use std::process::Command;
use verif::mir::verify::{Dump, FileReport, FnOutcome, MirOptions};

/// Compile some crates, each with this many of those before it, and leave a dump beside each
/// library as `cargo verif` does. One that is called `a:b` is a `b` that the others know as `a`.
pub fn compiled(crates: &[(&str, &str)], with: usize, opts: &MirOptions) -> Files {
    // An attribute of the crate is in front of everything.
    let text = |t: &str| {
        let asks = if t.starts_with("#![") { t.find('\n').unwrap() + 1 } else { 0 };
        format!("{}{SPEC}{}", &t[..asks], &t[asks..])
    };
    let known_as = |name: &str| name.split(':').next().unwrap_or(name).to_string();
    let named: Vec<(String, String)> =
        crates.iter().map(|(n, t)| (format!("{}.rs", known_as(n)), text(t))).collect();
    let files = Files::new(&named.iter().map(|(n, t)| (&**n, &**t)).collect::<Vec<_>>());
    let of_all = format!("-Ldependency={}", files.path("").display());
    let mut before: Vec<[String; 2]> = Vec::new();
    for &(whole, text) in crates {
        // Procedural macros are a library that the compiler loads, and no part of the program.
        let of_macros = text.contains("extern crate proc_macro;");
        let library = files.path(&match of_macros {
            true => format!("{DLL_PREFIX}{}{DLL_SUFFIX}", stem(whole)),
            false => format!("lib{}.rmeta", stem(whole)),
        });
        let own = whole.split(':').next_back().unwrap_or(whole);
        let name = known_as(whole);
        let own =
            vec![of_all.clone(), "--crate-name".into(), own.into(), format!("-Cmetadata={name}")];
        let others = before.iter().rev().take(with).flatten().cloned().collect();
        let own = [opts.rustc_args.clone(), own, others].concat();
        let edition = opts.edition.expect("it is said").as_str();
        let mut cmd = Command::new(rustc().expect("there is a compiler"));
        cmd.args([
            if of_macros { "--crate-type=proc-macro" } else { "--crate-type=lib" },
            if of_macros { "--emit=link" } else { "--emit=metadata" },
            "--cap-lints=allow",
            "--edition",
            edition,
        ]);
        let source = files.path(&format!("{name}.rs"));
        let done = cmd.args(&own).arg("-o").arg(&library).arg(&source).status().unwrap();
        assert!(done.success(), "`{name}` compiles");
        if !of_macros {
            let opts = MirOptions { rustc_args: own, ..opts.clone() };
            let dump = Dump::of_file(&source, &opts).unwrap();
            dump.save(&library.with_file_name(format!("{}.verif", stem(whole)))).unwrap();
        }
        before.push(["--extern".into(), format!("{name}={}", library.display())]);
    }
    files
}

/// What the files of a crate are called.
pub fn stem(name: &str) -> String {
    name.split_once(':').map_or(format!("{name}-1"), |(known_as, own)| format!("{own}-{known_as}"))
}

/// Check one of them, as far as the dumps of the others are there.
pub fn report_on(files: &Files, name: &str, opts: &MirOptions) -> FileReport {
    let dump =
        Dump::beside(&files.path(&format!("lib{}.rmeta", stem(name)))).expect("it was left there");
    dump.verify(&dump.specs().unwrap(), &[], opts).unwrap()
}

/// Check the last one.
fn last_of(crates: &[(&str, &str)]) -> FileReport {
    let opts = MirOptions { all_functions: true, ..probe_opts() };
    report_on(&compiled(crates, 1, &opts), crates.last().unwrap().0, &opts)
}

/// The functions of a text that have a contract.
pub fn with_contracts(text: &str) -> Vec<&str> {
    let after = text.split("spec!").skip(1).filter_map(|s| s.split("fn ").nth(1));
    after.map(|s| s.split(['(', '<']).next().unwrap()).collect()
}

/// Check that what is said of each function of `main` is the same whether `m` is a module or a
/// crate. Those that are called `…_cannot_prove_this` fail in both, and the others hold in both.
#[track_caller]
fn alike(m: &str, main: &str) {
    if rustc().is_none() {
        return;
    }
    let single = last_of(&[("single", &format!("pub mod m {{ {m} }}\n{main}"))]);
    let several = last_of(&[("m", m), ("single", main)]);
    assert!(several.apart.is_empty(), "{several}");
    let names = with_contracts(main);
    assert!(names.len() > 1);
    for name in names {
        let want = if name.ends_with("_cannot_prove_this") { "failed" } else { "verified" };
        assert_eq!(verdict(of(&several, name)), want, "`m` is a crate: {several}");
        assert_eq!(verdict(of(&single, name)), want, "`m` is a module: {single}");
    }
}

/// What is said of a function.
#[track_caller]
pub fn of<'r>(report: &'r FileReport, name: &str) -> &'r FnOutcome {
    let found = report.outcomes.iter().find(|(n, _)| n.rsplit("::").next() == Some(name));
    &found.unwrap_or_else(|| panic!("no `{name}`: {report}")).1
}

/// Check the functions with a contract of the last crate.
#[track_caller]
fn told_apart(crates: &[(&str, &str)]) {
    if rustc().is_none() {
        return;
    }
    let report = last_of(crates);
    for name in with_contracts(crates.last().unwrap().1) {
        let want = match name.rsplit_once("_cannot_prove_this") {
            Some(_) => "failed",
            None if name.ends_with("_is_not_known") => "incomplete",
            None => "verified",
        };
        assert_eq!(verdict(of(&report, name)), want, "{report}");
    }
}

#[test]
fn a_function_of_another_crate_is_run() {
    alike(
        "pub struct Id(u32);
         impl Id { pub fn new(n: u32) -> Id { Id(n) } pub fn index(&self) -> usize { self.0 as usize } }
         impl Clone for Id { fn clone(&self) -> Id { Id(self.0) } }
         pub const LIMIT: u32 = 7;
         pub static TABLE: [u8; 3] = [1, 2, 3];
         pub enum Kind { A(u8), B { n: u16 }, C }
         impl Kind { pub fn size(&self) -> u16 { match self { Kind::A(x) => *x as u16, Kind::B { n } => *n, Kind::C => 9 } } }
         pub fn twice<T: Clone>(t: &T) -> (T, T) { (t.clone(), t.clone()) }
         pub trait Named { const N: u8; fn n(&self) -> u8 { Self::N } }
         impl Named for u32 { const N: u8 = 4; }
         pub fn apply(f: impl Fn(u8) -> u8) -> u8 { f(3) }
         pub fn adder(by: u8) -> impl Fn(u8) -> u8 { move |x| x.wrapping_add(by) }
         pub fn of_two(a: &impl Named, b: impl Into<u16>) -> u16 { a.n() as u16 + b.into() }
         pub mod n { pub trait Named { fn n(&self) -> u8 { 100 } } impl Named for u32 {}
             pub fn of(a: &impl Named) -> u8 { a.n() } }",
        "use m::{Id, Kind, Named};
         struct Own; impl Named for Own { const N: u8 = 8; }
         spec! { ensures: ret == n as usize }
         pub fn index(n: u32) -> usize { Id::new(n).clone().index() }
         spec! { ensures: ret == n as usize + 1 }
         pub fn index_cannot_prove_this(n: u32) -> usize { Id::new(n).clone().index() }
         spec! { ensures: ret == 9 }
         pub fn table() -> u32 { m::TABLE[1] as u32 + m::LIMIT }
         spec! { ensures: ret == 10 }
         pub fn table_cannot_prove_this() -> u32 { m::TABLE[1] as u32 + m::LIMIT }
         spec! { ensures: ret == n }
         pub fn size(n: u16) -> u16 { Kind::B { n }.size() }
         spec! { ensures: ret < 256 }
         pub fn size_of_any_cannot_prove_this(k: &Kind) -> u16 { k.size() }
         spec! { ensures: ret == x }
         pub fn second(x: u8) -> u8 { m::twice(&x).1 }
         spec! { ensures: ret == 12 }
         pub fn named() -> u8 { Own.n() + 1u32.n() }
         spec! { ensures: ret == 11 }
         pub fn named_cannot_prove_this() -> u8 { Own.n() + 1u32.n() }
         spec! { requires: y <= 100, ensures: ret == 3 + y }
         pub fn applied(y: u8) -> u8 { m::apply(|x| x + y) }
         spec! { ensures: ret == 14 }
         pub fn nameless() -> u16 { m::of_two(&Own, 6u8) }
         spec! { ensures: ret == 104 }
         pub fn two_traits() -> u16 { m::of_two(&1u32, 0u16) + m::n::of(&1u32) as u16 }
         spec! { ensures: ret == 8 }
         pub fn two_traits_cannot_prove_this() -> u16 { m::of_two(&1u32, 0u16) + m::n::of(&1u32) as u16 }
         spec! { ensures: ret == 5 }
         pub fn added() -> u8 { m::adder(2)(3) }",
    );
}

/// Everything here is there twice.
#[test]
fn what_has_one_name_in_two_crates_is_two_things() {
    let m = "pub struct S { pub x: u8 }
         impl S { pub fn get(&self) -> u8 { self.x } }
         impl Default for S { fn default() -> S { S { x: 1 } } }
         pub const K: u8 = 1;
         pub static T: u8 = 1;
         pub fn f() -> u8 { K }
         pub trait Tr { fn t(&self) -> u8; }
         impl Tr for u8 { fn t(&self) -> u8 { 1 } }
         pub enum E { A, B }
         pub fn code(e: E) -> u8 { e as u8 }
         pub mod n { pub fn f() -> u8 { 1 } pub struct S(pub u8); }
         pub fn all() -> u8 { S::default().get() + K + T + f() + 1u8.t() + n::f() + n::S(1).0 }
         pub fn made() -> u8 { let g = |x: u8| x + 1; g(0) }";
    alike(
        m,
        "pub struct S { pub x: u16 }
         impl S { pub fn get(&self) -> u8 { 2 } }
         impl Default for S { fn default() -> S { S { x: 500 } } }
         pub const K: u8 = 2;
         pub static T: u8 = 2;
         pub fn f() -> u8 { K }
         pub trait Tr { fn t(&self) -> u8; }
         impl Tr for u8 { fn t(&self) -> u8 { 2 } }
         pub enum E { B, A }
         pub fn code(e: E) -> u8 { e as u8 }
         pub mod n { pub fn f() -> u8 { 2 } pub struct S(pub u8); }
         spec! { ensures: ret == 7 }
         pub fn theirs() -> u8 { m::all() }
         spec! { ensures: ret == 14 }
         pub fn theirs_cannot_prove_this() -> u8 { m::all() }
         spec! { ensures: ret == 14 }
         pub fn ours() -> u8 { S::default().get() + K + T + f() + Tr::t(&1u8) + n::f() + n::S(2).0 }
         spec! { ensures: ret == 7 }
         pub fn ours_cannot_prove_this() -> u8 { S::default().get() + K + T + f() + Tr::t(&1u8) + n::f() + n::S(2).0 }
         spec! { ensures: ret == 500 }
         pub fn wide() -> u16 { S::default().x }
         spec! { ensures: ret == 1 }
         pub fn narrow() -> u8 { m::S::default().x }
         spec! { ensures: ret == 1 }
         pub fn of_their_trait() -> u8 { m::Tr::t(&1u8) }
         spec! { ensures: ret == 2 }
         pub fn of_their_trait_cannot_prove_this() -> u8 { m::Tr::t(&1u8) }
         spec! { ensures: ret == 1 }
         pub fn codes() -> u8 { code(E::A) * 10 + m::code(m::E::A) * 7 + code(E::B) - 9 }
         spec! { ensures: ret == 1 }
         pub fn closures() -> u8 { let g = |x: u8| x + 2; g(0) - m::made() }",
    );
}

/// The path that is printed is one by which everybody can get at an item.
#[test]
fn an_item_is_found_behind_what_imports_it() {
    alike(
        "mod inner {
             pub struct Glob(pub u16);
             impl Glob { pub fn half(&self) -> u16 { self.0 / 2 } }
             pub fn five() -> u16 { 5 }
             pub mod deep { pub struct D { pub v: u8 } impl super::super::Show for D { fn show(&self) -> u8 { self.v } } }
         }
         pub trait Show { fn show(&self) -> u8; }
         pub use inner::*;
         pub use inner::deep::D as Renamed;
         pub use inner::Glob as Twice;
         mod hidden { pub struct P(pub u8); impl P { pub fn p(&self) -> u8 { self.0 } } }
         pub fn leak() -> hidden::P { hidden::P(3) }
         pub mod far { impl super::Twice { pub fn far(&self) -> u16 { self.0 } } }
         pub fn Renamed() -> u8 { 77 }",
        "use m::Show;
         spec! { ensures: ret == x }
         pub fn globbed(x: u16) -> u16 { m::Glob(x).far() }
         spec! { ensures: ret == x / 2 + 5 }
         pub fn halved(g: &m::Twice, x: u16) -> u16 { if g.0 == x { g.half() + m::five() } else { x / 2 + 5 } }
         spec! { ensures: ret == 4 }
         pub fn renamed() -> u8 { let d = m::Renamed { v: 4 }; d.show() }
         spec! { ensures: ret == 77 }
         pub fn renamed_cannot_prove_this() -> u8 { let d = m::Renamed { v: 4 }; d.show() }
         spec! { ensures: ret == 3 }
         pub fn leaked() -> u8 { m::leak().p() }
         spec! { ensures: ret == 77 }
         pub fn a_function_of_that_name() -> u8 { m::Renamed() }",
    );
}

/// A glob import has nothing of another crate that is for that crate alone.
#[test]
fn what_is_for_its_crate_alone_is_not_brought_in() {
    let m = "pub(crate) struct P { pub a: u8 } pub(crate) const N: usize = 1;
         pub fn of(p: u8) -> u8 { P { a: p }.a + N as u8 - 1 }";
    let main = "mod own { pub struct P { pub a: u8, pub b: u32 } pub const N: usize = 2; }
         use m::*; use own::*;
         pub struct W { pub p: P, pub l: [u8; N] }
         spec! { ensures: ret == w.p.b }
         pub fn b(w: &W) -> u32 { w.p.b }
         spec! { ensures: ret == 2 }
         pub fn len(w: &W) -> usize { w.l.len() }
         spec! { ensures: ret == 1 }
         pub fn len_cannot_prove_this(w: &W) -> usize { w.l.len() + of(0) as usize }";
    told_apart(&[("m", m), ("main", main)]);
}

/// What one crate brings along is there for the next, by whatever name.
#[test]
fn a_crate_can_be_behind_another() {
    let c = "pub struct Deep(pub u32); impl Deep { pub fn get(&self) -> u32 { self.0 } }
             pub static COUNT: u32 = 9; pub const K: u32 = 5; pub fn one() -> u32 { 1 }";
    let b = "pub use c as again; pub use c::Deep as Shallow;
             pub fn one() -> u32 { c::one() + 1 }
             pub mod k { pub use c::one as unit; pub use c::K as KK; }";
    let a = "spec! { ensures: ret == 11 }
             pub fn all() -> u32 { let d = b::Shallow(2); d.get() + b::again::COUNT }
             spec! { ensures: ret == 12 }
             pub fn all_cannot_prove_this() -> u32 { let d = b::again::Deep(2); d.get() + b::again::COUNT }
             spec! { ensures: ret == 26 }
             pub fn ones() -> u32 { b::one() * 10 + b::k::unit() + b::k::KK }
             spec! { ensures: ret == 12 }
             pub fn ones_cannot_prove_this() -> u32 { b::one() * 10 + b::k::unit() }";
    told_apart(&[("c", c), ("b", b), ("a", a)]);
}

/// With `pub use c::one as unit` in `b::k`, what `rustc` prints of it is `b::k::one`, whatever
/// else is called so there.
#[test]
fn a_function_is_printed_by_its_own_name() {
    let c = "pub fn one() -> u32 { 1 } pub const K: u32 = 1; pub static T: u32 = 1;
             pub struct S(pub u32); impl S { pub fn get(&self) -> u32 { self.0 } }";
    let b = "pub mod k { pub use c::one as unit; pub fn one() -> u32 { 2 }
                 pub use c::K as KK; pub const K: u32 = 2;
                 pub use c::T as TT; pub static T: u32 = 2; }
             pub mod g { mod h { pub use c::one as unit; } pub use self::h::*; pub fn one() -> u32 { 2 } }
             pub mod n { fn one() -> u32 { 2 } pub use c::one as unit; pub fn two() -> u32 { one() } }
             pub mod t { pub struct S { pub x: u32 } impl S { pub fn get(&self) -> u32 { self.x + 1 } }
                 pub use c::S as Other; }
             pub mod w { pub mod c { pub fn one() -> u32 { 2 } } pub use ::c as again; }
             pub mod only { pub use c::one as unit; }";
    let a = "spec! { ensures: ret == 2 } pub fn a_is_not_known() -> u32 { b::k::unit() }
             spec! { ensures: ret == 1 } pub fn b_is_not_known() -> u32 { b::k::one() }
             spec! { ensures: ret == 2 } pub fn c_is_not_known() -> u32 { b::g::unit() }
             spec! { ensures: ret == 2 } pub fn d_is_not_known() -> u32 { b::n::unit() }
             spec! { ensures: ret == 2 } pub fn e_is_not_known() -> u32 { b::k::TT }
             spec! { ensures: ret == 2 } pub fn f_is_not_known() -> u32 { b::w::again::one() }
             spec! { ensures: ret == 1 } pub fn g_is_not_known() -> u32 { b::w::c::one() }
             spec! { ensures: ret == 2 } pub fn k_is_not_known() -> u32 { b::k::KK }
             spec! { ensures: ret == 1 } pub fn own_k_is_not_known() -> u32 { b::k::K }
             spec! { ensures: ret == 7 } pub fn of_a_type() -> u32 { b::t::Other(7).get() }
             spec! { ensures: ret == 8 } pub fn of_its_own() -> u32 { b::t::S { x: 7 }.get() }
             spec! { ensures: ret == 8 } pub fn of_a_type_cannot_prove_this() -> u32 { b::t::Other(7).get() }
             spec! { ensures: ret == 2 } pub fn inside() -> u32 { b::n::two() }";
    told_apart(&[("c", c), ("b", b), ("a", a)]);
}

/// `m::f` in a dump is the `f` of the crate `m`, or that of a module which is called so. It was
/// taken for the one in the module.
#[test]
fn a_module_can_be_called_like_a_crate() {
    let m = "pub fn f() -> u8 { 1 } pub static T: u8 = 1; pub struct S; impl S { pub fn f(&self) -> u8 { 1 } }
         pub mod k { pub fn f() -> u8 { 1 } } pub const K: u8 = 1;";
    let own = "pub fn f() -> u8 { 2 } pub static T: u8 = 2; pub struct S; impl S { pub fn f(&self) -> u8 { 2 } }
         pub mod k { pub fn f() -> u8 { 2 } } pub const K: u8 = 2;";
    let main = format!(
        "mod m {{ {own} }}
         spec! {{ ensures: ret == 2 }} pub fn a_is_not_known() -> u8 {{ ::m::f() }}
         spec! {{ ensures: ret == 1 }} pub fn b_is_not_known() -> u8 {{ m::f() }}
         spec! {{ ensures: ret == 2 }} pub fn c_is_not_known() -> u8 {{ ::m::T }}
         spec! {{ ensures: ret == 2 }} pub fn d_is_not_known() -> u8 {{ ::m::S.f() }}
         spec! {{ ensures: ret == 2 }} pub fn e_is_not_known() -> u8 {{ ::m::k::f() }}
         mod n {{ spec! {{ ensures: ret == 2 }} pub fn i_is_not_known() -> u8 {{ m::f() }} }}
         spec! {{ ensures: ret == 3 }} pub fn plain() -> u8 {{ 3 }}"
    );
    told_apart(&[("m", m), ("main", &main)]);
    // One that is in no such module is no danger, and neither is one of a body.
    let main = "pub mod k { pub mod m { pub fn f() -> u8 { 2 } } }
         spec! { ensures: ret == 1 } pub fn theirs() -> u8 { m::f() }
         spec! { ensures: ret == 2 } pub fn ours() -> u8 { k::m::f() }
         spec! { ensures: ret == 2 } pub fn ours_cannot_prove_this() -> u8 { k::m::f() - m::f() }";
    told_apart(&[("m", m), ("main", main)]);
}

/// The same with the crates that every other has.
#[test]
fn a_module_can_be_called_like_the_standard_library() {
    told_apart(&[(
        "main",
        "#![no_std]
         pub mod core { pub mod mem { pub fn swap<T>(_a: &mut T, _b: &mut T) { } } }
         spec! { ensures: ret == a } pub fn theirs_is_not_known(mut a: u8, mut b: u8) -> u8 { let c = a; ::core::mem::swap(&mut a, &mut b); let _ = c; a }
         spec! { ensures: ret == 3 } pub fn plain() -> u8 { 3 }",
    )]);
    // A function of that name has nothing in it.
    told_apart(&[(
        "main",
        "pub fn core(n: u8) -> u8 { n } pub fn alloc<T>(n: T) -> T { n } pub fn std() -> u8 { let f = |x: u8| x; f(1) }
         spec! { ensures: ret == 9 } pub fn all() -> u8 { core(4).max(3) + alloc::<u8>(4) + std() }
         spec! { ensures: ret == 8 } pub fn all_cannot_prove_this() -> u8 { core(4).max(3) + alloc::<u8>(4) + std() }",
    )]);
}

/// After `extern crate b as c;` what is printed of the crate `b` is `c::one`.
#[test]
fn a_crate_can_get_the_name_of_another() {
    let c = "pub fn one() -> u32 { 1 } pub fn max(a: u32, _b: u32) -> u32 { a }
         pub mod mem { pub fn swap<T>(_a: &mut T, _b: &mut T) { } }";
    let b = "pub fn one() -> u32 { c::one() + 1 }";
    let a = "extern crate b as c;
         spec! { ensures: ret == 1 } pub fn theirs_is_not_known() -> u32 { c::one() }
         mod k { extern crate b as q; spec! { ensures: ret == 1 } pub fn inner_is_not_known() -> u32 { q::one() } }
         spec! { ensures: ret == 3 } pub fn plain() -> u32 { 3 }";
    told_apart(&[("c", c), ("b", b), ("a", a)]);
    let d = "#![no_std]
         extern crate c as core;
         spec! { ensures: ret == 7 } pub fn theirs_is_not_known() -> u32 { let (mut a, mut b) = (1, 7); core::mem::swap(&mut a, &mut b); a }
         spec! { ensures: ret == 3 } pub fn plain() -> u32 { 3 }";
    told_apart(&[("c", c), ("d", d)]);
    // It is printed below the function that says so.
    let e = "pub fn f() -> u32 { extern crate c as q; fn g() -> u32 { q::one() } g() }
         pub mod m { extern crate c as q; pub fn q() -> u32 { fn one() -> u32 { 2 } one() }
             spec! { ensures: ret == 2 } pub fn theirs_is_not_known() -> u32 { q::one() } }
         spec! { ensures: ret == 3 } pub fn plain() -> u32 { 3 }";
    told_apart(&[("c", c), ("e", e)]);
    // With one name there is one crate, and the library has two that are one.
    let f = "extern crate c; extern crate alloc as std;
         spec! { ensures: ret == 2 } pub fn both() -> u32 { c::one() + 1 }
         spec! { ensures: ret == 2 } pub fn length() -> usize { let v: std::vec::Vec<u8> = std::vec![1, 2]; v.len() }";
    told_apart(&[("c", c), ("f", f)]);
}

/// Another crate can have an `impl` of a trait that everybody can name, and call what is `pub`.
#[test]
fn a_library_is_open_to_others() {
    let m = "pub trait Open { fn n(&self) -> u8; }
         impl Open for u8 { fn n(&self) -> u8 { 1 } }
         mod seal { pub trait Seal {} impl Seal for u8 {} }
         pub trait Shut: seal::Seal { fn k(&self) -> u8; }
         impl Shut for u8 { fn k(&self) -> u8 { 1 } }
         use std::sync::atomic::{AtomicU8, Ordering::SeqCst};
         static LEVEL: AtomicU8 = AtomicU8::new(1);
         pub fn level() -> u8 { LEVEL.load(SeqCst) }
         pub fn raise() { LEVEL.store(2, SeqCst) }
         static FIXED: AtomicU8 = AtomicU8::new(1);
         pub fn fixed() -> u8 { FIXED.load(SeqCst) }";
    alike(
        m,
        "spec! { ensures: ret == 1 }
         pub fn open(x: &u8) -> u8 { m::Open::n(x) }
         spec! { ensures: ret <= 2 }
         pub fn level() -> u8 { m::level() }
         spec! { ensures: ret == 1 }
         pub fn fixed() -> u8 { m::fixed() }",
    );
    let main =
        "spec! { ensures: ret == 1 } pub fn open_is_not_known(x: &dyn m::Open) -> u8 { x.n() }
         spec! { ensures: ret == 1 } pub fn any_is_not_known<T: m::Open>(x: &T) -> u8 { x.n() }
         spec! { ensures: ret == 1 } pub fn level_is_not_known() -> u8 { m::level() }";
    told_apart(&[("m", m), ("main", main)]);
}

/// Of two things that a dump prints alike none is taken for the other: the crate is left out, and
/// the report says so.
#[test]
fn a_crate_that_cannot_be_told_apart_is_left_out() {
    if rustc().is_none() {
        return;
    }
    let f = "spec! { ensures: ret == 1 } pub fn f() -> u8 { ::m::f() }";
    for (m, main, why) in [
        ("pub fn f() -> u8 { 1 }", "mod m { }", "may have a module `m`"),
        (
            "pub fn f() -> u8 { 1 }",
            "macro_rules! own { ($($t:tt)*) => { $($t)* } } own! { mod m { } #[cfg_attr(all(), path = \"\")] struct A; }",
            "",
        ),
        // `T` is a parameter here and a type there.
        (
            "pub fn f() -> u8 { 1 } pub fn id<T>(t: T) -> T { t }",
            "pub struct T(pub u8);",
            "has `T`, which is also a parameter",
        ),
        (
            "pub struct T(pub u8); pub fn f() -> u8 { T(1).0 }",
            "pub fn id<T>(t: T) -> T { t }",
            "has `T`, which is also a parameter",
        ),
        (
            "pub mod u8 { pub const MAX: i32 = 1; } pub fn f() -> core::primitive::u8 { 1 }",
            "",
            "has something called `u8`",
        ),
    ] {
        let report = last_of(&[("m", m), ("main", &format!("{main} {f}"))]);
        let said = report.apart.iter().any(|a| a.contains(why)) && report.apart.len() == 1;
        assert!(said || why.is_empty(), "{why}: {report}");
        assert_eq!(verdict(of(&report, "f")), "incomplete", "{why}: {report}");
    }
}

/// A build with other checks is another program.
#[test]
fn only_one_build_is_checked() {
    if rustc().is_none() {
        return;
    }
    let crates =
        [("m", "pub fn f(x: u8) -> u8 { x + 1 }"), ("main", "pub fn f(x: u8) -> u8 { m::f(x) }")];
    let opts = MirOptions { all_functions: true, ..probe_opts() };
    let files = compiled(&crates, 1, &opts);
    let source = files.path("m.rs");
    let rustc_args = ["--crate-name", "m", "-Coverflow-checks=off"].map(String::from).to_vec();
    assert_eq!(report_on(&files, "main", &opts).failed(), 1);
    let dump = Dump::of_file(&source, &MirOptions { rustc_args, ..opts.clone() }).unwrap();
    dump.save(&files.path("m-1.verif")).unwrap();
    let report = report_on(&files, "main", &opts);
    assert_eq!(report.incomplete(), 1, "{report}");
}

/// What is in a crate without a dump is not known.
#[test]
fn a_library_can_be_without_a_dump() {
    if rustc().is_none() {
        return;
    }
    let crates = [("m", "pub fn f() -> u8 { 1 }"), ("main", "pub fn g() -> u8 { m::f() }")];
    let opts = MirOptions { all_functions: true, ..probe_opts() };
    let files = compiled(&crates, 1, &opts);
    assert_eq!(report_on(&files, "main", &opts).verified(), 1);
    std::fs::remove_file(files.path("m-1.verif")).unwrap();
    assert_eq!(report_on(&files, "main", &opts).incomplete(), 1);
}

/// The report says why a crate is left out.
#[test]
fn a_crate_that_is_left_out_has_a_reason() {
    if rustc().is_none() {
        return;
    }
    let crates = [("m", "pub fn f() -> u8 { 1 }"), ("main", "pub fn g() -> u8 { m::f() }")];
    let opts = MirOptions { all_functions: true, ..probe_opts() };
    let files = compiled(&crates, 1, &opts);
    let beside = files.path("m-1.verif");
    // Somebody compiled it with `-C overflow-checks=off`.
    let dump = Dump::load(&beside).unwrap();
    Dump { overflow_checks: !dump.overflow_checks, ..dump.clone() }.save(&beside).unwrap();
    let report = report_on(&files, "main", &opts);
    assert!(report.incomplete() == 1 && report.apart.len() == 1, "{report}");
    assert!(
        report.to_string().contains("not read with this crate: `m`: it is compiled"),
        "{report}"
    );
    // All that was known is in the file again, and nothing else.
    dump.save(&beside).unwrap();
    assert_eq!(Dump::load(&beside), Some(dump.clone()));
    assert!(dump.libraries.is_empty() && report_on(&files, "main", &opts).apart.is_empty());
    let of_main = Dump::load(&files.path("main-1.verif")).unwrap();
    let library = files.path("libm-1.rmeta");
    assert_eq!(of_main.externs, [("m".to_string(), library.clone())]);
    assert_eq!(of_main.libraries, std::slice::from_ref(&library));
    // Two that are called `m`, as with two versions of one crate.
    std::fs::create_dir(files.path("two")).unwrap();
    let other = files.path("two/libm-2.rmeta");
    std::fs::copy(&library, &other).unwrap();
    let both = Dump { libraries: vec![library, other], ..of_main };
    both.save(&files.path("main-1.verif")).unwrap();
    let report = report_on(&files, "main", &opts);
    assert!(report.incomplete() == 1 && report.apart.len() == 1, "{report}");
    assert!(report.apart[0].contains("two libraries"), "{report}");
}

/// What another crate says of its own is checked there, and the report says that it was taken for
/// true here.
#[test]
fn an_invariant_of_another_crate_is_taken_at_its_word() {
    if rustc().is_none() {
        return;
    }
    let m = "spec! { invariant: self.at <= 10 }
         pub struct Cursor { at: usize }
         impl Cursor {
             pub fn new() -> Cursor { Cursor { at: 0 } }
             pub fn at(&self) -> usize { self.at }
             pub fn next(&mut self) { if self.at < 10 { self.at += 1 } }
         }
         spec! { ensures: ret == 0 } pub fn not_checked_here() -> u8 { 1 }";
    let main = "spec! { ensures: ret <= 11 } pub fn after(c: &m::Cursor) -> usize { c.at() + 1 }
         spec! { ensures: ret <= 10 } pub fn after_cannot_prove_this(c: &m::Cursor) -> usize { c.at() + 1 }";
    let report = last_of(&[("m", m), ("main", main)]);
    let of = |name: &str| verdict(of(&report, name));
    assert_eq!((of("after"), of("after_cannot_prove_this")), ("verified", "failed"), "{report}");
    assert_eq!((report.outcomes.len(), &report.relies_on[..]), (2, &["m".to_string()][..]));
    assert!(report.missing.is_empty(), "{report}");
    let own = last_of(&[("m", m)]);
    assert!(own.failed() == 1 && own.relies_on.is_empty() && own.apart.is_empty(), "{own}");
}
