//! Which function a contract belongs to.

use crate::mir::parse::Ty;
use crate::mir::spec::extract;
use crate::mir::spec::tests::{contracts, read};

/// A contract is that of the function after it, whatever stands between and around them.
/// One that is lost leaves the function checked against nothing.
#[test]
fn a_contract_reaches_its_function() {
    let cases = [
        // Every spelling.
        ("/// requires: x > 0\n/// ensures: ret == x\nfn f(x: u8) -> u8 { x }", "x > 0; ret == x"),
        (
            "spec! { requires: x > 0, ensures: ret == x }\nfn f(x: u8) -> u8 { x }",
            "x > 0; ret == x",
        ),
        ("spec! {\n  requires: x > 0,\n  ensures: ret\n    == x,\n}\nfn f() {}", "x > 0; ret == x"),
        ("spec!(ensures: ret == x);\nfn f() {}", "; ret == x"),
        ("spec![ensures: ret == x];\nfn f() {}", "; ret == x"),
        ("verif::spec! { ensures: ret == x }\nfn f() {}", "; ret == x"),
        ("::verif::spec! { ensures: ret == x }\nfn f() {}", "; ret == x"),
        ("/** ensures: ret == x */ fn f() {}", "; ret == x"),
        ("/** Text.\n * ensures: ret == x\n */\nfn f() {}", "; ret == x"),
        ("#[doc = \"ensures: ret == x\"]\nfn f() {}", "; ret == x"),
        ("#[cfg_attr(all(), doc = \"ensures: ret == x\")]\nfn f() {}", "; ret == x"),
        // On one line with what it is about.
        ("/// ensures: ret == x\n#[inline] pub fn f() {}", "; ret == x"),
        ("/// ensures: ret == x\n#[inline(always)]\n#[must_use]\npub fn f() {}", "; ret == x"),
        ("spec! { ensures: ret == x } fn f() {}", "; ret == x"),
        // Every kind of function.
        ("/// ensures: ret == x\npub(in crate::a) fn f() {}", "; ret == x"),
        ("/// ensures: ret == x\npub(crate) const fn f() {}", "; ret == x"),
        ("/// ensures: ret == x\npub unsafe extern \"C\" fn f() {}", "; ret == x"),
        ("/// ensures: ret == x\npub extern fn f() {}", "; ret == x"),
        ("/// ensures: ret == x\nasync fn f() {}", "; ret == x"),
        ("/// ensures: ret == x\nfn\nf\n<T>\n(x: T) {}", "; ret == x"),
        // Other things a file has in it.
        ("//! ensures: ret == 9\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("/* ensures: ret == 9 */\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("/*\nA quote: \"\n*/\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("/* a /* b */ { */\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        (
            "const T: &str = \"\n{\n/// ensures: ret == 9\n\";\n/// ensures: ret == x\nfn f() {}",
            "; ret == x",
        ),
        ("const T: &str = r#\"fn f() { \" /*\"#;\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("const Q: char = '\"'; // }\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("fn g<'a>(x: &'a u8) -> char { '{' }\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("struct S { a: u8 }\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("enum E { A, B = 1 << 4 }\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("m! { fn g() }\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        // Another item's documentation is not the function's.
        ("/// requires: x == 0\nstruct S;\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        ("/// requires: x == 0\nenum E { A }\n/// ensures: ret == x\nfn f() {}", "; ret == x"),
        // Blank lines and comments in between are.
        ("/// ensures: ret == x\n\n// A remark.\nfn f() {}", "; ret == x"),
        // Names are not only ASCII.
        ("/// ensures: ret == µ\nfn f(µ: u8) {}", "; ret == µ"),
    ];
    for (src, want) in cases {
        assert_eq!(contracts(&extract(src)), [format!("f: {want}")], "{src}");
    }
}

/// A function is known by where it is written.
#[test]
fn a_path_says_where_a_function_is() {
    let cases: [(&str, &[&str]); 12] = [
        ("mod m { /// ensures: true\n fn f() {} }", &["m::f"]),
        (
            "mod m { mod n { /// ensures: true\n fn f() {} } }\n/// ensures: true\nfn g() {}",
            &["m::n::f", "g"],
        ),
        ("mod r#match { /// ensures: true\n fn r#fn() {} }", &["match::fn"]),
        ("fn outer() { /// ensures: true\n fn f() {} }", &["outer::f"]),
        ("fn outer() { { if a { /// ensures: true\n fn f() {} } } }", &["outer::f"]),
        ("struct S; impl S { /// ensures: true\n fn f(&self) {} }", &["<impl#0>::f"]),
        (
            "mod m { impl S { fn g() {} } impl T for S { /// ensures: true\n fn f() {} } }",
            &["m::<impl#1>::f"],
        ),
        ("trait T { /// ensures: true\n fn f(&self); }", &["T::f"]),
        ("mod m { trait T { /// ensures: true\n fn f(&self) {} } }", &["m::T::f"]),
        ("extern \"C\" { /// ensures: true\n fn f(); }", &["f"]),
        ("const C: u8 = { /// ensures: true\n fn f() {} 1 };", &["C::f"]),
        ("/// ensures: true\nfn f() {}\nmod m { /// ensures: true\n fn f() {} }", &["f", "m::f"]),
    ];
    for (src, want) in cases {
        let paths: Vec<String> = extract(src).contracts().map(|(p, _)| p.to_string()).collect();
        assert_eq!(paths, want, "{src}");
    }
}

/// What looks like a contract and cannot be used is said to be one, never passed over.
#[test]
fn a_contract_that_cannot_be_read_is_reported() {
    // On the function, which is then refused.
    let refused = [
        ("verif! { requires: n == 0 }\nfn f() {}", "verif!"),
        ("my_macros::spec! { requires: n == 0 }\nfn f() {}", "not this crate's"),
        ("a::verif::spec! { requires: n == 0 }\nfn f() {}", "not this crate's"),
        ("spec! { requires: n == 0, postcondition: ret == 1 }\nfn f() {}", "postcondition"),
        ("/// ensuers: ret == 1\nfn f() {}", "ensures"),
        ("/// ensures ret == 1\nfn f() {}", "ensures"),
        ("/// unwind: many\nfn f() {}", "unwind"),
        ("/// unwind: 0\nfn f() {}", "unwind"),
    ];
    for (src, word) in refused {
        let specs = extract(src);
        let c = specs.get("f").unwrap_or_else(|| panic!("{src}"));
        assert!(c.unknown.iter().any(|(_, why)| why.contains(word)), "{src}: {c:?}");
    }
    // In a place with no function to refuse.
    let stray = [
        "/// ensures: ret == 1\nstruct S;",
        "/// ensures: ret == 1\nconst C: u8 = 1;",
        "/// ensures: ret == 1\n",
        "spec! { ensures: ret == 1 }",
        "macro_rules! m { () => { /// ensures: ret == 1\n fn f() {} } }",
        "m! { /// ensures: ret == 1\n fn f() {} }",
        "spec! { ensures: ret == 1\nfn f() {}",
        "/// ensures: ret == 1\nfn f() {",
    ];
    for src in stray {
        let specs = extract(src);
        assert!(!specs.krate.strays.is_empty(), "{src}: {:?}", contracts(&specs));
        assert!(contracts(&specs).is_empty(), "{src}: {:?}", contracts(&specs));
    }
    // Prose is neither.
    let prose = [
        "/// Adds one.\nfn f() {}",
        "/// Note: `ensures` is a word.\nfn f() {}",
        "/// direction: up\nstruct S;",
    ];
    for src in prose {
        let specs = extract(src);
        assert!(contracts(&specs).is_empty() && specs.krate.strays.is_empty(), "{src}");
    }
}

/// The function a build has is the one its options pick, and a contract on the other is
/// said to be left out.
#[test]
fn a_build_has_the_functions_its_options_pick() {
    let two = "#[cfg(feature = \"a\")]\n/// ensures: ret == 1\nfn f() {}\n\
               #[cfg(not(feature = \"a\"))]\n/// ensures: ret == 2\nfn f() {}\n";
    assert_eq!(contracts(&read(two, &["feature=\"a\""])), ["f: ; ret == 1"]);
    assert_eq!(contracts(&read(two, &["feature=\"b\""])), ["f: ; ret == 2"]);
    assert_eq!(read(two, &["feature=\"b\""]).krate.left_out.len(), 1);
    let methods = "struct S; impl S { #[cfg(feature = \"a\")]\n/// ensures: ret == 1\nfn f() {} }";
    assert_eq!(contracts(&read(methods, &["feature=\"b\""])), Vec::<String>::new());
    let module = "#[cfg(feature = \"a\")]\nmod m { /// ensures: ret == 1\nfn f() {} }";
    assert_eq!(contracts(&read(module, &["feature=\"b\""])), Vec::<String>::new());
    assert_eq!(contracts(&read(module, &["feature=\"a\""])), ["m::f: ; ret == 1"]);
}

/// The parameters, in order, with the types and the names a clause can use.
#[test]
fn a_signature_is_read_whole() {
    let params = |src: &str| {
        let specs = extract(src);
        let f = specs.krate.fns.first().unwrap_or_else(|| panic!("{src}")).clone();
        let one = |p: &crate::mir::spec::krate::Param| {
            format!("{}: {}", p.name.as_deref().unwrap_or("-"), p.ty.label())
        };
        let list = f.params.map(|l| l.iter().map(one).collect::<Vec<_>>().join(", "));
        (list.unwrap_or("?".into()), f.ret)
    };
    let cases = [
        ("fn f() {}", "", Ty::Unit),
        ("fn f(n: u32, mut m: i8) -> u16 { 0 }", "n: u32, m: i8", Ty::U16),
        ("fn f(\n    n: u32,\n) ->\n    i8\n{ 0 }", "n: u32", Ty::I8),
        ("fn f(_: u32, (a, b): (u8, u8)) {}", "-: u32, -: (u8, u8)", Ty::Unit),
        ("fn f(a: (u8, u8), b: [u8; 2]) {}", "a: (u8, u8), b: [u8; 2]", Ty::Unit),
        ("fn f<'a>(s: &'a mut [u8]) -> &'a u8 { s }", "s: &mut [u8]", Ty::parse("&u8")),
        ("fn f(/* a: u8, */ b: u8) {}", "b: u8", Ty::Unit),
        ("fn f(S { a: x }: S, b: u8) {}", "-: ?S, b: u8", Ty::Unit),
        ("fn f<F>(g: F) -> bool where F: Fn(u8) -> u8 { true }", "g: F", Ty::Bool),
        // How many arguments a call has is not in these lists.
        ("fn f(#[cfg(any())] a: u8, b: u8) {}", "?", Ty::Unit),
        ("extern \"C\" { fn f(a: i32, ...) -> i32; }", "?", Ty::I32),
    ];
    for (src, want, ret) in cases {
        assert_eq!(params(src), (want.to_string(), ret), "{src}");
    }
}
