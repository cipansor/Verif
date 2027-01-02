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
        ("struct S; impl S { /// ensures: true\n fn f(&self) {} }", &["impl#0::f"]),
        (
            "mod m { impl S { fn g() {} } impl T for S { /// ensures: true\n fn f() {} } }",
            &["m::impl#1::f"],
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

/// `cfg_if!` and `cfg_select!` have the items of the first arm that holds, and no other. What an
/// arm asks has to be answered up to there, and the macro has to be the one that everybody means.
#[test]
fn the_arm_that_holds_has_the_items() {
    let f = |n: u32| format!("/// ensures: ret == {n}\nfn f() {{}}\n");
    let (one, two, three) = (f(1), f(2), f(3));
    let arms = format!(
        "if #[cfg(feature = \"a\")] {{ mod m {{ {one} }} }}
         else if #[cfg(all(feature = \"b\", not(feature = \"c\")))] {{ {two} }} else {{ {three} }}"
    );
    let select = format!(
        "feature = \"a\" => {{ mod m {{ {one} }} }}
         all(feature = \"b\", not(feature = \"c\")) => {{ {two} }}, _ => {{ {three} }}"
    );
    let by_path = format!("cfg_if::cfg_if! {{ {arms} }}");
    let imported = format!("use cfg_if::cfg_if; cfg_if! {{ {arms} }}");
    let old = format!("#[macro_use] extern crate cfg_if; mod n {{ cfg_if!({arms}); }}");
    let select_path = format!("core::cfg_select! {{ {select} }}");
    let select = format!("cfg_select! {{ {select} }}");
    let inside = format!("fn g() {{ let x = 1; {by_path} }}");
    let made =
        format!("macro_rules! twice {{ ($($t:tt)*) => {{ $($t)* }} }} twice! {{ {by_path} }}");
    for (all, a) in [
        (&by_path, ""),
        (&imported, ""),
        (&old, "n::"),
        (&select, ""),
        (&select_path, ""),
        (&inside, "g::"),
        (&made, ""),
    ] {
        for (cfgs, want) in [
            (&["feature=\"a\"", "feature=\"b\""][..], format!("{a}m::f: ; ret == 1")),
            (&["feature=\"b\""], format!("{a}f: ; ret == 2")),
            (&["feature=\"b\"", "feature=\"c\""], format!("{a}f: ; ret == 3")),
            (&[], format!("{a}f: ; ret == 3")),
        ] {
            let specs = read(all, cfgs);
            assert_eq!(contracts(&specs), [want], "{all}");
            assert!(specs.krate.strays.is_empty(), "{all}: {:?}", specs.krate.strays);
            assert!(specs.krate.not_seen.calls.is_empty(), "{all}");
            // `mod m` is left out as one.
            assert_eq!(specs.krate.left_out.len(), 2, "{all}: {:?}", specs.krate.left_out);
        }
    }
    let none = format!("cfg_if::cfg_if! {{ if #[cfg(feature = \"a\")] {{ {one} }} }}");
    assert!(contracts(&read(&none, &[])).is_empty());
    assert_eq!(read(&none, &[]).krate.left_out.len(), 1);

    let unknown = format!("cfg_if::cfg_if! {{ if #[cfg(unix)] {{ {one} }} else {{ {two} }} }}");
    let odd = format!("cfg_if::cfg_if! {{ if #[cfg_attr(test)] {{ {one} }} else {{ {two} }} }}");
    let more =
        format!("cfg_if::cfg_if! {{ if #[cfg(test)] {{ {one} }} else {{ {two} }} {three} }}");
    let maybe = format!("#[cfg(unix)] {by_path}");
    for other in [
        &unknown,
        &odd,
        &more,
        &maybe,
        // Another macro can have the name.
        &format!("cfg_if! {{ {arms} }}"),
        &format!("use other::cfg_if; cfg_if! {{ {arms} }}"),
        &format!("use cfg_if::cfg_if; mod n {{ use other::cfg_if; cfg_if! {{ {arms} }} }}"),
        &format!("macro_rules! cfg_if {{ ($($t:tt)*) => {{}} }} cfg_if::cfg_if! {{ {arms} }}"),
        &format!("mod cfg_if {{ pub use other::cfg_if; }} cfg_if::cfg_if! {{ {arms} }}"),
        &format!("extern crate other as cfg_if; cfg_if::cfg_if! {{ {arms} }}"),
        &format!("use other::*; cfg_if::cfg_if! {{ {arms} }}"),
        &format!("use other::*; {select}"),
        &format!("#[macro_use] extern crate other; {select}"),
        &format!("other::cfg_if! {{ {arms} }}"),
        &format!("other::cfg_if::cfg_if! {{ {arms} }}"),
        &select.replace("_ => {", "_ => else {"),
    ] {
        let specs = read(other, &["feature=\"a\""]);
        assert!(contracts(&specs).is_empty(), "{other}: {:?}", contracts(&specs));
        assert!(!specs.krate.not_seen.calls.is_empty(), "{other}");
        assert!(!specs.krate.strays.is_empty(), "{other}");
    }
    // One of the crate's own is that one.
    let own = "macro_rules! cfg_if { (if #[$c:meta] $a:tt $($t:tt)*) => { mod own $a } }";
    let specs = read(&format!("{own} cfg_if! {{ {arms} }}"), &["feature=\"b\""]);
    assert_eq!(contracts(&specs), ["own::m::f: ; ret == 1"]);
    // What cannot matter does not.
    for with in ["use self::m::*;", "use std::fmt::*;", "use other::Name;", "extern crate other;"] {
        let specs = read(&format!("{with} {by_path}"), &["feature=\"a\""]);
        assert_eq!(contracts(&specs), ["m::f: ; ret == 1"], "{with}");
    }
    let own = format!("use other::*; use cfg_if::cfg_if; cfg_if! {{ {arms} }}");
    assert_eq!(contracts(&read(&own, &["feature=\"b\""])), ["f: ; ret == 2"]);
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

/// `struct: what is always true of it [the fields that anybody can set]`, and what is reported.
#[test]
fn an_invariant_is_of_the_struct_after_it() {
    let cases = [
        ("/// invariant: self.a > 0\npub struct S { a: u8 }", "S: self.a > 0 []"),
        (
            "/// Text.\n/// invariant: self.a > 0\n/// invariant: self.a < 9\n#[derive(Clone)]\nstruct S { a: u8 }",
            "S: self.a > 0 && self.a < 9 []",
        ),
        (
            "spec! { invariant: self.0 > 0 }\n#[repr(C)] pub(crate) struct S(u8);",
            "S: self.0 > 0 []",
        ),
        (
            "mod m { /// invariant: self.a > 0\n struct S<const N: usize> where [u8; N]: Copy { a: u8 } }",
            "m::S: self.a > 0 []",
        ),
        // Which fields can be set from outside, as far as they are in this build.
        (
            "struct S { pub a: u8, pub(crate) b: u8, #[doc = \"pub\"] pub c: u8, pub(in crate::m) d: u8, e: u8 }",
            "S:  [a c]",
        ),
        ("struct S(pub u8, u8, #[allow(x)] pub u8, pub(super) u8);", "S:  [0 2]"),
        ("struct S(#[cfg(feature = \"x\")] pub u8, u8, pub u8);", "S:  [1]"),
        ("struct S;", "S:  []"),
        // What else is written over one says nothing.
        (
            "/// ensures: self.a > 0\nstruct S { a: u8 }",
            "S:  [] !a contract over `struct S`, of which only an `invariant:` can be said",
        ),
        (
            "/// invariant: self.a > 0\n/// requires: true\nstruct S { a: u8 }",
            "S:  [] !a contract over `struct S`, of which only an `invariant:` can be said",
        ),
        (
            "/// invariant: self.a > 0\n/// breaks: S\nstruct S { a: u8 }",
            "S:  [] !a contract over `struct S`, of which only an `invariant:` can be said",
        ),
        (
            "/// invarant: self.a > 0\nstruct S { a: u8 }",
            "S:  [] !a contract over `struct S`: invarant: self.a > 0 — did you mean `invariant:`?",
        ),
        (
            "/// invariant: self.a > 0\nunion S { a: u8 }",
            "!a contract over `union S`, which is not a function",
        ),
        // It is not that of what comes after.
        (
            "/// invariant: self.a > 0\nstruct S { a: u8 }\nstruct T { a: u8 }",
            "S: self.a > 0 [], T:  []",
        ),
        (
            "/// invariant: self.a > 0\n#[cfg(feature = \"x\")]\nstruct S { a: u8 }\nstruct T { a: u8 }",
            "T:  []",
        ),
    ];
    for (src, want) in cases {
        let specs = read(src, &[]);
        let one = |s: &crate::mir::spec::krate::StructDef| {
            let says =
                s.invariant.as_ref().map_or(String::new(), |(c, _)| c.invariants.join(" && "));
            format!("{}: {says} [{}]", s.path, s.open.join(" "))
        };
        let mut all = specs.krate.structs.iter().map(one).collect::<Vec<_>>().join(", ");
        for s in &specs.krate.strays {
            all += &format!("{}!{}", if all.is_empty() { "" } else { " " }, s.what);
        }
        assert_eq!(all, want, "{src}");
    }
}

/// Who can call a function that `breaks:` an invariant, and what it says that it breaks.
#[test]
fn a_function_that_breaks_an_invariant_says_which_and_is_known_to_be_private() {
    let cases = [
        ("/// breaks: S\nfn f() {}", "S"),
        ("/// breaks: S, a::T\npub(crate) fn f() {}", "S a::T"),
        ("spec! { breaks: S }\nunsafe fn f() {}", "S"),
        ("/// breaks: S\npub fn f() {}", "S exported"),
        ("/// breaks: S\n#[inline] pub const unsafe fn f() {}", "S exported"),
        ("/// breaks: S\nextern \"C\" fn f() {}", "S exported"),
        ("/// breaks: S\n#[unsafe(no_mangle)] fn f() {}", "S exported"),
        ("/// breaks: S\n#[export_name = \"g\"] fn f() {}", "S exported"),
    ];
    for (src, want) in cases {
        let specs = read(src, &[]);
        let f = &specs.krate.fns[0];
        let breaks = f.contract.as_ref().map_or(String::new(), |c| c.breaks.join(" "));
        let exported = if f.exported { " exported" } else { "" };
        assert_eq!(format!("{breaks}{exported}"), want, "{src}");
    }
}

/// A repetition is matched turn after turn in one frame, not one call each: a macro that is
/// given ten thousand things is read on a stack that a call a turn would not fit in. The
/// table of intrinsics of a large crate is such a macro.
#[test]
fn a_repetition_of_many_turns_is_matched_without_recursing() {
    let turns = ";".repeat(10_000);
    let src = format!(
        "macro_rules! many {{ ($($t:tt)*) => {{ $($t)* }} }}\n\
         many! {{ /// ensures: ret == 1\nfn f() {{}} {turns} }}"
    );
    let specs = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || read(&src, &[]))
        .expect("a thread")
        .join()
        .expect("no overflow");
    assert_eq!(contracts(&specs), ["f: ; ret == 1"]);
    assert!(specs.krate.strays.is_empty(), "{:?}", specs.krate.strays);
}

/// `a != b` in a macro calls nothing, and `a!` does, with whatever it is given.
#[test]
fn what_is_not_equal_is_no_macro() {
    for (text, calls) in [
        ("fn f(a: u8, b: u8) { assert!(a != b); }", &["assert"][..]),
        ("fn f(a: u8, b: bool) { assert!(matches!(a, 1 if !b)); }", &["assert", "matches"]),
        ("fn f(a: u8, b: u8) { assert!(a != b && a!(b)); }", &["a", "assert"]),
        (
            "macro_rules! m { ($a:ident) => { $a != 1 } } fn f(a: u8) { assert!(m!(a)); }",
            &["assert", "m"],
        ),
        (
            "macro_rules! m { ($a:ident) => { $a!(1) } } fn f() { assert!(m!(other)); }",
            &["assert", "m"],
        ),
        (
            "macro_rules! m { ($($t:tt)*) => { other! $($t)* } } fn f() { assert!(m!((1))); }",
            &["assert", "m", "other"],
        ),
    ] {
        let specs = read(text, &[]);
        assert_eq!(specs.krate.not_seen.calls.iter().collect::<Vec<_>>(), calls, "{text}");
        assert_eq!(
            specs.krate.not_seen.others.is_some(),
            calls.contains(&"a") || calls.contains(&"other")
        );
    }
}
