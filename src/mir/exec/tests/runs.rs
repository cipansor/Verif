//! Whole runs over MIR written out here, so none of them needs a compiler.

use crate::mir::parse::parse_program;
use crate::mir::spec::extract;
use crate::mir::verify::{FnOutcome, verify_function};
use crate::smt;

/// Verify a function of a dump against clauses written as doc lines.
///
/// On a thread with a large stack: the engine recurses through the diagrams, and the
/// harness gives a test less than a program's main thread has.
fn verify(mir: &str, name: &str, clauses: &[&str]) -> FnOutcome {
    let doc: String = clauses.iter().map(|c| format!("/// {c}\n")).collect();
    let prog = parse_program(mir);
    let f = prog.get(name).expect("the dump holds the function");
    let params = f.arg_locals.iter().map(|l| format!("{}: {}", f.name_of(*l), f.locals[l].label()));
    let params: Vec<String> = params.collect();
    let head = format!("fn {name}({}) -> {}", params.join(", "), f.ret_ty.label());
    verify_in(&format!("{doc}{head} {{}}\n"), mir, name)
}

/// Verify a function of a dump, with the contracts of a source.
fn verify_in(src: &str, mir: &str, name: &str) -> FnOutcome {
    let (specs, prog) = (extract(src), parse_program(mir));
    let name = name.to_string();
    let run = move || {
        let f = prog.get(&name).expect("the dump holds the function");
        smt::with_fresh(|| verify_function(&prog, f, &specs))
    };
    let thread = std::thread::Builder::new().stack_size(64 << 20).spawn(run);
    thread.expect("a thread").join().expect("verification returns")
}

fn verified(mir: &str, name: &str, clauses: &[&str]) {
    let out = verify(mir, name, clauses);
    assert!(matches!(out, FnOutcome::Verified { .. }), "`{name}` with {clauses:?}: {out}");
}

/// The function fails, on an obligation whose name holds `kind`.
fn fails(mir: &str, name: &str, clauses: &[&str], kind: &str) {
    match verify(mir, name, clauses) {
        FnOutcome::Failed { kind: k, .. } if k.contains(kind) => {}
        out => panic!("`{name}` with {clauses:?} must fail on `{kind}`: {out}"),
    }
}

/// `while i < n { if i % 2 == 0 { c += 1; } i += 1; }`. Each pass doubles the paths, so no
/// loop bound alone makes the run finish. It once ran for minutes and said nothing.
const COUNT_EVENS_MIR: &str = r#"
fn count_evens(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: u8;
    let mut _3: bool;
    let mut _4: u8;
    let mut _5: u8;
    let mut _6: u8;

    bb0: {
        _0 = const 0_u8;
        _2 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _4 = copy _2;
        _3 = Lt(move _4, copy _1);
        switchInt(move _3) -> [0: bb6, otherwise: bb2];
    }

    bb2: {
        _6 = copy _2;
        _5 = Rem(move _6, const 2_u8);
        switchInt(copy _5) -> [0: bb3, otherwise: bb4];
    }

    bb3: {
        _0 = Add(copy _0, const 1_u8);
        goto -> bb5;
    }

    bb4: {
        goto -> bb5;
    }

    bb5: {
        _2 = Add(copy _2, const 1_u8);
        goto -> bb1;
    }

    bb6: {
        return;
    }
}
"#;

#[test]
fn a_branching_loop_stops_and_says_where() {
    // That it ends without a panic follows from what can be guessed about it, and how many even
    // numbers there are does not.
    verified(COUNT_EVENS_MIR, "count_evens", &["ensures: true"]);
    match verify(COUNT_EVENS_MIR, "count_evens", &["ensures: n != 200 || ret == 100"]) {
        FnOutcome::Incomplete { reasons, .. } => assert!(
            reasons.iter().any(|r| {
                r.why.contains("path budget exhausted") || r.why.contains("unwound past")
            }),
            "{reasons:?}"
        ),
        out => panic!("expected a cutoff: {out}"),
    }
}

/// `let mut i = 0; while i < n { i += 1; } i`
const COUNT_UP_MIR: &str = r#"
fn count_up(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: bool;
    let mut _3: u8;
    scope 1 {
        debug i => _0;
    }

    bb0: {
        _0 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _3 = copy _0;
        _2 = Lt(move _3, copy _1);
        switchInt(move _2) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _0 = Add(copy _0, const 1_u8);
        goto -> bb1;
    }

    bb3: {
        return;
    }
}
"#;

#[test]
fn an_invariant_decides_a_loop() {
    let with = |inv: &'static str, post: &'static str| ["requires: n <= 100", inv, post];
    verified(COUNT_UP_MIR, "count_up", &with("invariant: i <= n", "ensures: ret == n"));
    // True at every pass, and says nothing of the result. Leaving the loop from its first
    // pass alone would see `i == 0` there.
    fails(
        COUNT_UP_MIR,
        "count_up",
        &with("invariant: i <= n", "ensures: ret == 0"),
        "postcondition",
    );
    fails(COUNT_UP_MIR, "count_up", &with("invariant: i == n + 1", "ensures: ret == n"), "entry");
    fails(COUNT_UP_MIR, "count_up", &with("invariant: i == 0", "ensures: ret == n"), "preserved");
}

/// The same loop, advanced by a call: rustc writes `i` as the call's destination, not as an
/// assignment.
const COUNT_VIA_CALL_MIR: &str = r#"
fn count_via_call(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: u8;
    let mut _3: bool;
    let mut _4: u8;
    scope 1 {
        debug i => _2;
    }

    bb0: {
        _2 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _4 = copy _2;
        _3 = Lt(move _4, copy _1);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _2 = core::num::<impl u8>::wrapping_add(move _2, const 1_u8) -> [return: bb4, unwind continue];
    }

    bb4: {
        goto -> bb1;
    }

    bb3: {
        _0 = copy _2;
        return;
    }
}
"#;

/// And by a function of the crate, whose body runs between two visits of the loop head.
const HELPER_CALL_MIR: &str = r#"
fn wrapping_add(_1: u8, _2: u8) -> u8 {
    debug a => _1;
    debug b => _2;
    let mut _0: u8;
    bb0: {
        _0 = Add(copy _1, copy _2);
        return;
    }
}

fn count_via_helper(_1: u8) -> u8 {
    debug n => _1;
    let mut _0: u8;
    let mut _2: u8;
    let mut _3: bool;
    let mut _4: u8;
    scope 1 {
        debug i => _2;
    }

    bb0: {
        _2 = const 0_u8;
        goto -> bb1;
    }

    bb1: {
        _4 = copy _2;
        _3 = Lt(move _4, copy _1);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _2 = wrapping_add(move _2, const 1_u8) -> [return: bb4, unwind continue];
    }

    bb4: {
        goto -> bb1;
    }

    bb3: {
        _0 = copy _2;
        return;
    }
}
"#;

#[test]
fn a_loop_advanced_by_a_call_is_decided_the_same_way() {
    for (mir, name) in
        [(COUNT_VIA_CALL_MIR, "count_via_call"), (HELPER_CALL_MIR, "count_via_helper")]
    {
        let with = |post: &'static str| ["requires: n <= 10", "invariant: i <= n", post];
        verified(mir, name, &with("ensures: ret == n"));
        fails(mir, name, &with("ensures: ret == 0"), "postcondition");
    }
}

/// A function of the crate named like one of `core`'s. Its body returns 0.
const SHADOWED_INTRINSIC_MIR: &str = r#"
fn wrapping_add(_1: u8, _2: u8) -> u8 {
    let mut _0: u8;
    bb0: {
        _0 = const 0_u8;
        return;
    }
}

fn caller(_1: u8, _2: u8) -> u8 {
    debug a => _1;
    debug b => _2;
    let mut _0: u8;
    bb0: {
        _0 = wrapping_add(copy _1, copy _2) -> [return: bb1, unwind continue];
    }
    bb1: {
        return;
    }
}
"#;

#[test]
fn a_function_named_like_core_s_runs_its_own_body() {
    let at = "requires: a == 1 && b == 2";
    verified(SHADOWED_INTRINSIC_MIR, "caller", &[at, "ensures: ret == 0"]);
    fails(SHADOWED_INTRINSIC_MIR, "caller", &[at, "ensures: ret == 3"], "postcondition");
}

/// A dump with one item `C` of type `u8` and a function that returns it.
fn with_const(item: &str) -> String {
    format!(
        "{item}\n\nfn reads() -> u8 {{\n    let mut _0: u8;\n\n    bb0: {{\n        _0 = const C;\n        \
         return;\n    }}\n}}\n"
    )
}

fn body(blocks: &str) -> String {
    let locals = "    let mut _0: u8;\n    let mut _1: (u8, bool);\n    let mut _2: bool;\n    \
                  let mut _3: [u8; 2];\n";
    format!("const C: u8 = {{\n{locals}\n{blocks}}}")
}

/// An item's value is what its body computes, whichever way the compiler prints it.
#[test]
fn a_const_is_what_its_body_computes() {
    let add = "    bb0: {\n        _1 = AddWithOverflow(const 3_u8, const 4_u8);\n        \
               assert(!move (_1.1: bool), \"x\") -> [success: bb1, unwind continue];\n    }\n\n    \
               bb1: {\n        _0 = move (_1.0: u8);\n        return;\n    }\n";
    // The arm not taken prints first.
    let branch = "    bb0: {\n        _2 = const false;\n        \
                  switchInt(move _2) -> [0: bb2, otherwise: bb1];\n    }\n\n    \
                  bb1: {\n        _0 = const 9_u8;\n        goto -> bb3;\n    }\n\n    \
                  bb2: {\n        _0 = const 7_u8;\n        goto -> bb3;\n    }\n\n    \
                  bb3: {\n        return;\n    }\n";
    let array = "    bb0: {\n        _3 = [const 9_u8, const 7_u8];\n        _0 = copy _3[1 of 2];\n        \
                 return;\n    }\n";
    let literal = "    bb0: {\n        _0 = const 7_u8;\n        return;\n    }\n";
    let items = [
        "const C: u8 = const 7_u8;".to_string(),
        body(literal),
        body(add),
        body(branch),
        body(array),
    ];
    for item in items {
        verified(&with_const(&item), "reads", &["ensures: ret == 7"]);
        fails(&with_const(&item), "reads", &["ensures: ret == 9"], "postcondition");
        // The contract names the same value the body reads.
        let src = "const C: u8 = 7;\n/// ensures: ret == C\nfn reads() -> u8 { C }\n";
        assert!(verify_in(src, &with_const(&item), "reads").is_verified());
    }
}

/// An item whose body cannot be run has no value, and nothing is claimed about it.
#[test]
fn a_const_that_cannot_be_computed_has_no_value() {
    let call = "    bb0: {\n        _0 = elsewhere(const 1_u8) -> [return: bb1, unwind continue];\n    }\n\n    \
                bb1: {\n        return;\n    }\n";
    let path = "    bb0: {\n        _0 = Add(const OTHER, const 1_u8);\n        return;\n    }\n";
    let failed = "    bb0: {\n        _0 = const 3_u8;\n        \
                  assert(const false, \"x\") -> [success: bb1, unwind continue];\n    }\n\n    \
                  bb1: {\n        return;\n    }\n";
    for blocks in [call, path, failed] {
        for clause in ["ensures: ret == 1", "ensures: ret == 3", "ensures: ret == C"] {
            let out = verify(&with_const(&body(blocks)), "reads", &[clause]);
            assert!(!matches!(out, FnOutcome::Verified { .. }), "{clause} of {blocks}: {out}");
        }
    }
}

/// The oldest compiler keeps a panic's text in a constant of its own, and spells the use
/// inside a trait's default body differently from the definition. Two traits, or two
/// methods, each have a `promoted[0]`.
#[test]
fn a_panic_s_text_is_the_one_its_own_method_promoted() {
    let promoted = |name: &str, text: &str| {
        format!(
            "const {name}::promoted[0]: &[&str; 1] = {{\n    let mut _0: &[&str; 1];\n    let mut _1: [&str; \
             1];\n\n    bb0: {{\n        _1 = [const \"{text}\"];\n        _0 = &_1;\n        return;\n    \
             }}\n}}\n\n"
        )
    };
    let user = |used: &str| {
        format!(
            "fn f() -> u8 {{\n    let mut _0: u8;\n    let mut _1: !;\n    let mut _2: \
             std::fmt::Arguments<'_>;\n    let mut _3: &[&str; 1];\n\n    bb0: {{\n        _3 = const \
             {used}::promoted[0];\n        _2 = Arguments::<'_>::new_const::<1>(copy _3) -> [return: bb1, unwind \
             continue];\n    }}\n\n    bb1: {{\n        _1 = std::rt::panic_fmt(move _2) -> unwind \
             continue;\n    }}\n}}\n"
        )
    };
    let methods =
        [("a::T::m", "from a"), ("b::T::m", "from b"), ("a::T::n", "from n"), ("g", "from g")];
    let items: String = methods
        .iter()
        .map(|(n, t)| {
            let body = "    let mut _0: ();\n\n    bb0: {\n        return;\n    }\n}\n\n";
            format!("fn {n}() -> () {{\n{body}{}", promoted(n, t))
        })
        .collect();
    let src = "mod x {\n    mod a { trait T { fn m() {} fn n() {} } }\n    mod b { trait T { fn m() \
               {} } }\n}\nfn g() {}\n/// ensures: true\nfn f() -> u8 { 0 }\n";
    for (used, text) in [
        ("g", "from g"),
        ("<Self as x::a::T>::m", "from a"),
        ("<Self as x::b::T>::m", "from b"),
        ("<Self as x::a::T>::n", "from n"),
    ] {
        match verify_in(src, &format!("{items}{}", user(used)), "f") {
            FnOutcome::Failed { kind, .. } if kind.contains(text) => {}
            out => panic!("`{used}` must name `{text}`: {out}"),
        }
    }
}

/// A call that never returns ends the path, and is named for what it does.
#[test]
fn a_call_that_does_not_return_is_named_for_what_it_does() {
    for (callee, label) in [
        ("core::panicking::panic(const \"boom\")", "panic: boom"),
        ("std::process::exit(const 0_i32)", "exit"),
        ("std::process::abort()", "abort"),
        ("forever()", "diverges"),
    ] {
        let mir = format!(
            "fn f() -> u8 {{\n    let mut _0: u8;\n    let mut _1: !;\n\n    bb0: {{\n        _1 = {callee} -> \
             unwind continue;\n    }}\n}}\n"
        );
        fails(&mir, "f", &["ensures: true"], label);
    }
}

/// Where the source and rustc give a field two types, nothing is said of the function that reads it
/// and of one that calls it.
#[test]
fn a_field_has_the_type_that_rustc_gives_it() {
    let mir = |ty: &str| {
        format!(
            "fn get(_1: &S) -> u32 {{\n    debug s => _1;\n    let mut _0: u32;\n    let mut _2: {ty};\n\n    \
             bb0: {{\n        _2 = copy ((*_1).0: {ty});\n        \
             _0 = move _2 as u32 (IntToInt);\n        return;\n    }}\n}}\n\n\
             fn calls(_1: &S) -> u32 {{\n    debug s => _1;\n    let mut _0: u32;\n\n    \
             bb0: {{\n        _0 = get(copy _1) -> [return: bb1, unwind continue];\n    }}\n\n    \
             bb1: {{\n        return;\n    }}\n}}\n"
        )
    };
    let source = |ty: &str| {
        format!(
            "struct S {{ n: {ty} }}\n/// ensures: ret <= 255\nfn get(s: &S) -> u32 {{ s.n as u32 }}\n\
             /// ensures: ret <= 255\nfn calls(s: &S) -> u32 {{ get(s) }}\n"
        )
    };
    for name in ["get", "calls"] {
        let out = verify_in(&source("u8"), &mir("u8"), name);
        assert!(out.is_verified(), "`{name}`: {out}");
        for same in ["core::primitive::u8", "std::ffi::c_uchar"] {
            let out = verify_in(&source(same), &mir("u8"), name);
            assert!(!out.to_string().contains("rustc gives it"), "`{name}` of a `{same}`: {out}");
        }
        let out = verify_in(&source("u8"), &mir("u16"), name);
        assert!(!out.is_verified(), "`{name}`: {out}");
        assert!(out.to_string().contains("rustc gives it `u16`"), "`{name}`: {out}");
    }
}
