//! Which body goes with which source, on names as rustc prints them.

use crate::mir::link::nested::{by_declaration, shown};
use crate::mir::link::{Bindings, Linked};
use crate::mir::parse::{MirProgram, Ty, parse_program};
use crate::mir::spec::{Specs, extract};

/// A dump with an empty function of each signature.
fn dump(signatures: &[&str]) -> MirProgram {
    let one = |s: &&str| {
        format!("fn {s} {{\n    let mut _0: ();\n\n    bb0: {{\n        return;\n    }}\n}}\n")
    };
    parse_program(&signatures.iter().map(one).collect::<String>())
}

/// The path of the source function each function of the dump is, or `-`.
fn pairs(specs: &Specs, signatures: &[&str]) -> Vec<String> {
    let prog = dump(signatures);
    let linked = Linked::new(&prog, specs);
    let path = |i: usize| linked.source(i).map_or("-".to_string(), |f| f.path.clone());
    (0..prog.fns.len()).map(path).collect()
}

/// rustc prints the end of a path that no other item shares, and the place of an `impl`
/// for a method. Each name is given with the function it is.
#[test]
fn a_printed_name_is_the_one_function_it_can_be() {
    let cases: [(&str, &[(&str, &str)]); 16] = [
        ("fn f() {}", &[("f() -> ()", "f")]),
        ("mod m { fn f() {} }", &[("f() -> ()", "m::f")]),
        (
            "mod m { fn f() {} } mod n { fn f() {} }",
            &[("m::f() -> ()", "m::f"), ("n::f() -> ()", "n::f")],
        ),
        // The bare name is the root's when the root has one.
        ("fn f() {} mod m { fn f() {} }", &[("f() -> ()", "f"), ("m::f() -> ()", "m::f")]),
        ("fn f() {} mod m { fn f() {} }", &[("f() -> ()", "f")]),
        // One in the dump and two it could be.
        ("mod m { fn f() {} } mod n { fn f() {} }", &[("f() -> ()", "-")]),
        // The dump has two of one name, as for two functions in two blocks.
        ("fn o() { { fn f() {} } { fn f() {} } }", &[("o::f() -> ()", "-"), ("o::f() -> ()", "-")]),
        (
            "struct S; impl S { fn f() {} }",
            &[("<impl at s.rs:1:11: 1:17>::f() -> ()", "impl#0::f")],
        ),
        (
            "struct S; impl S { fn f() {} } fn f() {}",
            &[("f() -> ()", "f"), ("<impl at s.rs:1:11: 1:17>::f() -> ()", "impl#0::f")],
        ),
        // What is in an `impl` or a trait is never printed without that.
        ("mod m { fn f() {} struct S; impl S { fn f() {} } }", &[("f() -> ()", "m::f")]),
        ("struct S; impl S { fn f() {} } trait T { fn f() {} }", &[("f() -> ()", "-")]),
        // A place with no `impl` of the source: one a macro made.
        ("struct S; impl S { fn f() {} }", &[("<impl at s.rs:9:9: 9:15>::f() -> ()", "-")]),
        // The signature is another function's.
        ("fn f(a: u8) {}", &[("f(_1: u16) -> ()", "-")]),
        ("fn f(a: &mut [u8]) {}", &[("f(_1: &mut [u8]) -> ()", "f")]),
        ("fn f(a: u8, b: u8) {}", &[("f(_1: u8) -> ()", "-")]),
        // A function without a body is not the one a macro gave a body.
        ("extern \"C\" { fn f(); }", &[("f() -> ()", "-")]),
    ];
    for (src, names) in cases {
        let (printed, want): (Vec<&str>, Vec<&str>) = names.iter().copied().unzip();
        assert_eq!(pairs(&extract(src), &printed), want, "{src}");
    }
}

/// A body is checked against its own contract or the one of the method it implements.
#[test]
fn a_body_answers_to_one_contract() {
    let place = |src: &str| format!("<impl at s.rs:1:{}: 1:9>::f", src.find("impl ").unwrap() + 1);
    let claim = |src: &str, name: &str| {
        let (specs, prog) = (extract(src), dump(&[&format!("{name}() -> ()")]));
        let linked = Linked::new(&prog, &specs);
        linked.claim(0).map(|c| c.map(|c| (c.contract.ensures.join(""), c.inherited)))
    };
    let own = "struct S; trait T { fn f(); } impl T for S { /// ensures: a\nfn f() {} }";
    assert_eq!(claim(own, &place(own)), Ok(Some(("a".into(), false))));
    let given = "struct S; trait T { /// ensures: b\nfn f(); }\nimpl T for S { fn f() {} }";
    assert_eq!(claim(given, "<impl at s.rs:3:1: 3:9>::f"), Ok(Some(("b".into(), true))));
    let both =
        "struct S; trait T { /// ensures: b\nfn f(); }\nimpl T for S { /// ensures: a\nfn f() {} }";
    assert!(claim(both, "<impl at s.rs:3:1: 3:9>::f").is_err());
    assert_eq!(claim("fn f() {}", "f"), Ok(None));
    // A body that may be the contracted one and is not certainly it.
    let two = "mod m { /// ensures: a\nfn f() {} }\nmod n { fn f() {} }";
    assert!(claim(two, "f").is_err());
    assert_eq!(claim(two, "g"), Ok(None));
}

/// A generic body in one call has the call's types where its parameters stand.
#[test]
fn an_instance_has_its_parameters_filled_in() {
    let text = "fn f(_1: T, _2: [T; N]) -> usize {\n    let mut _0: usize;\n    let _3: {closure@s.rs:1:2: 1:3};\n\n    bb0: {\n        \
                _0 = const N;\n        _4 = <T as Tr>::g(copy _1) -> [return: bb1, unwind continue];\n    }\n\n    \
                bb1: {\n        return;\n    }\n}\n";
    let prog = parse_program(text);
    let specs = extract("fn f<T: Tr, const N: usize>(a: T, b: [T; N]) -> usize { a.g(); N }");
    let linked = Linked::new(&prog, &specs);
    let bound = |n: &str| {
        Bindings::from([("T".to_string(), Ty::U8), ("N".to_string(), Ty::Other(n.to_string()))])
    };
    let four = linked.instance(0, bound("4"));
    assert_eq!(four.locals[&1], Ty::U8);
    assert_eq!(four.locals[&2], Ty::Array(Box::new(Ty::U8), 4));
    let shown = format!("{:?}", four.blocks);
    assert!(shown.contains("<u8 as Tr>::g") && shown.contains("UInt(4, Some(Usize))"), "{shown}");
    // Each instance is made once, and a closure in one knows which it is in.
    assert!(std::ptr::eq(four, linked.instance(0, bound("4"))));
    assert!(!std::ptr::eq(four, linked.instance(0, bound("5"))));
    let closure = four.locals[&3].label();
    assert_ne!(closure, linked.instance(0, bound("5")).locals[&3].label());
    assert_eq!(linked.closure(&closure), ("{closure@s.rs:1:2: 1:3}", bound("4")));
    // Without bindings it is the body itself.
    assert!(std::ptr::eq(linked.instance(0, Bindings::new()), linked.instance(0, Bindings::new())));
}

/// `const N` is the parameter `N` or a constant called `N`; which one does not show, so
/// where both exist it is neither.
#[test]
fn a_parameter_named_like_a_constant_has_no_value() {
    let text = "fn f() -> usize {\n    let mut _0: usize;\n\n    bb0: {\n        _0 = const N;\n        return;\n    }\n}\n";
    let prog = parse_program(text);
    let bound = || Bindings::from([("N".to_string(), Ty::Other("4".into()))]);
    let shown = |src: &str| {
        let specs = extract(src);
        let linked = Linked::new(&prog, &specs);
        format!("{:?}", linked.instance(0, bound()).blocks)
    };
    assert!(shown("fn f<const N: usize>() -> usize { N }").contains("UInt(4"));
    let both = shown("const N: usize = 9; fn f<const N: usize>() -> usize { N }");
    assert!(both.contains("?N"), "{both}");
}

/// What is in front of an item in a method is put as the source has it, and nothing else is.
#[test]
fn an_item_in_a_method_is_printed_with_the_path_of_its_declaration() {
    let specs = extract(
        "mod m { pub struct V<T>(T); } use m::V; trait Tr<A> { fn t(); }\n\
         impl<T> V<T> { fn f() { fn g() {} struct S<A>(A); static K: u8 = 0; } }\n\
         impl<T> Tr<u8> for V<T> { fn t() { fn g() {} } }\n\
         impl<T> Tr<u16> for V<T> { fn t() { fn g() {} } }\n\
         impl<T> Tr<u8> for [T] { fn t() { enum E { A } } }",
    );
    for (dump, want) in [
        ("_1 = m::V::<T>::f::g() -> bb1;", "_1 = impl#0::f::g() -> bb1;"),
        ("let _1: &V<T>::f::S<V<T>::f::S<u8>>;", "let _1: &impl#0::f::S<impl#0::f::S<u8>>;"),
        ("V::<T>::f::S::<u8> { 0: _1 }", "impl#0::f::S::<u8> { 0: _1 }"),
        ("V::<T>::f::{closure#0}::g()", "impl#0::f::g()"),
        ("m::<impl m::V<T>>::f::g()", "nobody#::f::g()"),
        ("<impl m::V<T>>::f::g()", "impl#0::f::g()"),
        // Which `impl` it is shows in the arguments of the trait, or not at all.
        ("<V<T> as Tr<u16>>::t::g()", "impl#2::t::g()"),
        ("<V<T> as Tr<u32>>::t::g()", "nobody#::t::g()"),
        ("<[T] as Tr<u8>>::t::E::A", "impl#3::t::E::A"),
        ("<[T; 2] as Tr<u8>>::t::E::A", "nobody#::t::E::A"),
        // Nothing of the source, and nothing of the type either.
        ("V::<T>::f::h()", "nobody#::f::h()"),
        ("const V::<T>::h::K", "const nobody#::h::K"),
        // These are of the type itself, or made by the compiler.
        ("V::<T>::f()", "V::<T>::f()"),
        ("std::option::Option::<V<T>>::Some(_1)", "std::option::Option::<V<T>>::Some(_1)"),
        ("const V::<T>::f::promoted[0]", "const V::<T>::f::promoted[0]"),
        ("core::num::<impl u8>::pow(_1)", "core::num::<impl u8>::pow(_1)"),
        // No code, or none that a path is in.
        ("const \"V::<T>::f::g\"", "const \"V::<T>::f::g\""),
        ("const b\"\\\"V::<T>::f::g\"", "const b\"\\\"V::<T>::f::g\""),
        ("_1 = f(const '\"', V::<T>::f::g)", "_1 = f(const '\"', impl#0::f::g)"),
        ("    0x00 │ 56 3a 3a │ V::<T>::f::g", "    0x00 │ 56 3a 3a │ V::<T>::f::g"),
        ("_1 = f(const \"│\", V::<T>::f::g)", "_1 = f(const \"│\", impl#0::f::g)"),
        ("return; // V::<T>::f::g", "return; // V::<T>::f::g"),
        ("&'a V<T>::f::S<&'a u8>", "&'a impl#0::f::S<&'a u8>"),
        // The body itself says where it is, but for a `static`, of which that is all there is.
        ("fn <impl at s.rs:2:1: 2:13>::f::g() {", "fn <impl at s.rs:2:1: 2:13>::f::g() {"),
        ("static <impl at s.rs:2:1: 2:13>::f::K: u8 = {", "static impl#0::f::K: u8 = {"),
        ("alloc1 (static: V::<T>::f::K, size: 1)", "alloc1 (static: impl#0::f::K, size: 1)"),
    ] {
        assert_eq!(by_declaration(dump, &specs), want);
    }
    let shown = |text: &str| shown(text, &specs.krate);
    assert_eq!(shown("drop of `impl#0::f::S<u8>`"), "drop of `V::f::S<u8>`");
    assert_eq!(shown("`m::impl#1::t::g`, `nobody#::f::h`"), "`m::<V as Tr>::t::g`, `f::h`");
}

/// What a trait of another crate is given, and what a macro makes, is not in the source.
#[test]
fn code_of_which_nothing_is_read_can_keep_what_it_is_given() {
    let of = |callee: &str| {
        let text = format!(
            "fn f(_1: &mut K, _2: &u32) -> () {{\n    let mut _0: ();\n\n    bb0: {{\n        \
             _0 = {callee}(copy _1, copy _2) -> [return: bb1, unwind continue];\n    }}\n\n    \
             bb1: {{\n        return;\n    }}\n}}\n"
        );
        parse_program(&text)
    };
    let own = "trait Keep { fn keep(&mut self, x: &u32); } fn f<K: Keep>(k: &mut K, x: &u32) {}";
    let cases = [
        (own, "<K as Keep>::keep", false),
        (own, "<K as Extend<&u32>>::extend_one", false),
        (own, "<K as std::io::Write>::write", false),
        (own, "<Result<&u32, K> as Try>::branch", false),
        (own, "<K as ToOwned>::to_owned", false),
        ("#![no_std] fn f(k: &mut K, x: &u32) {}", "<K as ToOwned>::to_owned", true),
        ("#![no_std] fn f(k: &mut K, x: &u32) {}", "<K as Extend<&u32>>::extend_one", false),
        (own, "<K as Log>::log", true),
        (own, "<K as other::Keep>::keep", true),
        ("fn f(k: &mut K, x: &u32) {} other::make!(g);", "g", true),
        ("fn f(k: &mut K, x: &u32) {}", "g", false),
    ];
    for (src, callee, want) in cases {
        let (prog, specs) = (of(callee), extract(src));
        assert_eq!(Linked::new(&prog, &specs).lets_keep(), want, "{callee} in {src}");
    }
}
