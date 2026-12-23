//! What a name in the source stands for.

use crate::mir::spec::krate::TraitId;
use crate::mir::spec::tests::{read, structure};
use crate::mir::spec::{Build, Specs, extract};

/// The type of the field `x` of the struct `At`, wherever it is.
fn seen(src: &str) -> String {
    let specs = read(src, &["feature=\"std\""]);
    let all = &specs.krate.structs;
    let at = all.iter().find(|s| s.path.rsplit("::").next() == Some("At"));
    structure(at.unwrap_or_else(|| panic!("{src}"))).replacen("x: ", "", 1)
}

/// A type's name means the declaration Rust would find for it. Reading it as another one
/// gives a value the wrong width or the wrong fields.
#[test]
fn a_types_name_means_what_rust_takes_it_for() {
    let cases = [
        // The module it is written in, then what the module imports.
        ("struct T; mod m { struct T; struct At { x: T } }", "m::T"),
        ("struct T; mod m { struct At { x: super::T } }", "T"),
        ("struct T; mod m { use super::T; struct At { x: T } }", "T"),
        ("struct T; mod m { use crate::T as U; struct At { x: U } }", "T"),
        (
            "mod a { pub struct T; } mod m { use crate::a::{self, T as U}; struct At { x: (U, a::T) } }",
            "(a::T, a::T)",
        ),
        ("mod a { pub struct T; } mod m { use crate::a::*; struct At { x: T } }", "a::T"),
        ("mod a { struct T; } mod m { use crate::a::*; struct At { x: T } }", "?T"),
        ("mod a { pub struct T; } mod m { use crate::a::*; struct T; struct At { x: T } }", "m::T"),
        ("mod a { pub use crate::b::T; } mod b { pub struct T; } struct At { x: a::T }", "b::T"),
        ("mod a { pub use self::b::*; mod b { pub struct T; } } struct At { x: a::T }", "a::b::T"),
        // Through globs of globs, around a circle of them, and through a module that a glob
        // brings in.
        (
            "mod a { pub use crate::b::*; } mod b { pub use crate::c::*; } mod c { pub struct T; } mod m { use crate::a::*; struct At { x: T } }",
            "c::T",
        ),
        (
            "mod a { pub use crate::b::*; pub struct T; } mod b { pub use crate::a::*; } mod m { use crate::b::*; struct At { x: T } }",
            "a::T",
        ),
        (
            "mod a { pub mod inner { pub struct T; } } mod b { pub use crate::a::*; } mod m { use crate::b::inner::*; struct At { x: T } }",
            "a::inner::T",
        ),
        (
            "mod d { use crate::*; pub struct T; pub fn d() {} } pub use crate::d::d; mod m { use crate::*; struct At { x: d::T } }",
            "d::T",
        ),
        ("mod m { use somewhere::*; struct At { x: T } }", "?T"),
        // An import a build does not have is not one.
        (
            "struct A; mod m { use crate::A as T; #[cfg(feature = \"x\")] use crate::B as T; struct At { x: T } }",
            "A",
        ),
        (
            "mod m { #[cfg(all(\n any(),\n))]\n use crate::B as Vec; struct At { x: Vec<u8> } }",
            "std::vec::Vec<u8>",
        ),
        // What every module has, unless it declares its own.
        ("struct At { x: Vec<u8> }", "std::vec::Vec<u8>"),
        ("struct Vec; struct At { x: Vec }", "Vec"),
        ("mod m { use std::cell::Cell; struct At { x: Cell<u8> } }", "std::cell::Cell<u8>"),
        ("mod m { use core::ops::Range as R; struct At { x: R<u8> } }", "core::ops::Range<u8>"),
        // An alias is what it stands for.
        ("type N = u16; struct At { x: N }", "u16"),
        ("type P<T> = (T, u8); struct At { x: P<i8> }", "(i8, u8)"),
        ("mod a { pub type N = super::T; } struct T; struct At { x: a::N }", "T"),
        ("type A = B; type B = A; struct At { x: A }", "?B"),
        // A parameter hides a type.
        ("struct T; struct At<T> { x: T }", "T"),
        ("struct T; struct At<T> { x: (T, crate::T) }", "(T, crate::T)"),
        ("struct T; struct At<const T: usize> { x: T }", "crate::T"),
        ("struct T; struct At { x: Option<T> }", "std::option::Option<T>"),
        // The type itself, and one from a crate that was not read.
        ("struct At { x: Option<&'static Self> }", "std::option::Option<&At>"),
        ("struct At { x: other::T }", "other::T"),
        ("struct At { x: Missing }", "?Missing"),
        // In a function's body.
        ("struct T; fn f() { struct T; struct At { x: T } }", "f::T"),
    ];
    for (src, want) in cases {
        assert_eq!(seen(src), want, "{src}");
    }
}

/// Which trait an `impl` is of. A method named like the standard library's is not the
/// standard library's when the trait is the crate's own.
#[test]
fn an_impl_is_of_the_trait_its_header_names() {
    let of = |src: &str| {
        let krate = extract(src).krate;
        let i = krate.impls.last().unwrap_or_else(|| panic!("{src}")).clone();
        let id = match i.of.as_ref().map(|t| (&t.id, &t.args)) {
            None => "none".to_string(),
            Some((TraitId::Local(t), args)) => {
                format!("crate {} {}", krate.traits[*t].path, args.len())
            }
            Some((TraitId::External(p), args)) => format!("{p} {}", args.len()),
            Some((TraitId::Unknown, _)) => "?".into(),
        };
        format!("{} of {id}", i.ty.label())
    };
    let cases = [
        ("impl u16 {}", "u16 of none"),
        ("struct S<T>(T); impl<T> S<T> {}", "S<T> of none"),
        ("impl From<u8> for S {} struct S;", "S of std::convert::From 1"),
        ("impl std::convert::From<u8> for S {} struct S;", "S of std::convert::From 1"),
        ("impl core::cmp::Ord for S {} struct S;", "S of core::cmp::Ord 0"),
        ("trait From<T> {} struct S; impl From<u8> for S {}", "S of crate From 1"),
        (
            "mod m { pub trait From<T> {} struct S; impl From<u8> for S {} }",
            "m::S of crate m::From 1",
        ),
        ("mod m { trait Tr {} } struct S; impl m::Tr for S {}", "S of crate m::Tr 0"),
        ("trait Tr {} mod m { struct S; impl super::Tr for S {} }", "m::S of crate Tr 0"),
        ("trait Tr {} mod m { struct S; impl crate::Tr for S {} }", "m::S of crate Tr 0"),
        (
            "use std::convert::From as Conv; struct S; impl Conv<Option<u8>> for S {}",
            "S of std::convert::From 1",
        ),
        ("struct S; unsafe impl Send for S {}", "S of std::marker::Send 0"),
        ("struct S; impl other::Tr for S {}", "S of other::Tr 0"),
        ("#[derive(Clone)] struct S;", "S of std::clone::Clone 0"),
        ("trait Clone {} #[derive(Clone)] struct S;", "S of std::clone::Clone 0"),
        ("#[derive(Debug, PartialEq)] enum S { A }", "S of std::cmp::PartialEq 0"),
    ];
    for (src, want) in cases {
        assert_eq!(of(src), want, "{src}");
    }
}

/// `use` and paths start at the crate's root before the 2018 edition.
#[test]
fn an_old_edition_has_its_own_paths() {
    let src = "struct T; mod m { use T; struct At { x: T, y: ::T } }";
    let old = Specs::read(None, src, &Build { edition_2015: true, ..Build::default() });
    let at = old.krate.structs.iter().find(|s| s.path == "m::At").expect("At");
    assert_eq!(structure(at), "x: T, y: T");
}

/// Where rustc says an `impl` is, which is how the dump names what is in it.
#[test]
fn an_impl_is_where_rustc_says_it_is() {
    let src = "mod m {\n    #[allow(x)]\n    unsafe impl T for S {}\n}\n\
               #[derive(Clone, std::fmt::Debug)]\nstruct S;\n/* é */ impl S {}\n\timpl S {}\n";
    let at: Vec<(usize, usize)> =
        extract(src).krate.impls.iter().map(|i| (i.at.pos.line, i.at.pos.col)).collect();
    assert_eq!(at, [(3, 5), (5, 10), (5, 17), (7, 9), (8, 2)]);
}

/// A crate's own type called `u8` prints like the primitive one.
#[test]
fn a_type_named_like_a_primitive_one_makes_a_crate_unreadable() {
    assert!(extract("mod m { pub struct u8 { x: bool } }").unreadable().is_some());
    assert!(extract("mod u8 { pub struct S; }").unreadable().is_none());
}

/// Modules that each bring in all of the others, as a crate's prelude module often does. A
/// name is looked for in each of them once, not once for every way to get there.
#[test]
fn many_globs_into_each_other_are_followed_once() {
    let mut src = std::string::String::new();
    for i in 0..16 {
        src +=
            &format!("pub use m{i}::*; pub mod m{i} {{ pub use crate::*; pub fn f{i}() {{}} }}\n");
    }
    for (field, ty) in [("Nope", "?Nope"), ("m3::Nope", "?m3::Nope"), ("u8", "u8")] {
        assert_eq!(seen(&format!("{src} struct At {{ x: {field} }}")), ty);
    }
}
