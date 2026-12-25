//! Which body goes with which source, on names as rustc prints them.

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
            &[("<impl at s.rs:1:11: 1:17>::f() -> ()", "<impl#0>::f")],
        ),
        (
            "struct S; impl S { fn f() {} } fn f() {}",
            &[("f() -> ()", "f"), ("<impl at s.rs:1:11: 1:17>::f() -> ()", "<impl#0>::f")],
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
