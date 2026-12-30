//! Closures whose types print alike, told apart by the order of the dump, and those of which
//! not all is printed.

use crate::mir::parse::captures::{LEFT_OUT, complete};
use crate::mir::parse::closures::tell_apart;
use crate::mir::parse::program::parse_program;
use std::borrow::Cow;

const AT: &str = "{closure@f.rs:3:9: 3:12}";

fn owner(name: &str) -> String {
    format!("fn {name}() -> () {{\n    let _1: {AT};\n}}\n\n")
}

fn closure(of: &str, k: usize) -> String {
    format!("fn {of}::{{closure#{k}}}(_1: &{AT}, _2: u8) -> u8 {{\n}}\n\n")
}

/// The type in each function, by its name.
fn types(dump: &str) -> Vec<(String, String)> {
    let first = |f: crate::mir::parse::MirFn| {
        let ty = f.locals.values().map(|t| t.referent().label()).find(|t| t.starts_with('{'));
        (f.name, ty.unwrap_or_default())
    };
    parse_program(dump).fns.into_iter().map(first).collect()
}

fn numbered(n: usize) -> String {
    AT.replace('}', &format!(" #{n}}}"))
}

#[test]
fn a_closure_has_the_number_of_what_makes_it() {
    let f = "<impl at f.rs:2:1: 2:9>::f";
    let dump = [owner(f), closure(f, 0), owner("g"), owner(f), closure(f, 0)].concat();
    let types: Vec<String> = types(&dump).into_iter().map(|(_, ty)| ty).collect();
    assert_eq!(types, [numbered(0), numbered(0), AT.into(), numbered(1), numbered(1)]);
}

/// One that is also run at compile time is printed twice, and its constants are between.
#[test]
fn a_second_copy_of_a_function_is_no_other_function() {
    let promoted = format!("const f::promoted[0]: &{AT} = {{\n    let mut _0: &{AT};\n}}\n\n");
    let twice =
        format!("{}{promoted}// MIR FOR CTFE\n{}{}", owner("f"), owner("f"), closure("f", 0));
    let apart = tell_apart(&twice.repeat(2)).into_owned();
    assert_eq!(apart.matches(" #0}").count(), 4, "{apart}");
    assert_eq!(apart.matches(" #1}").count(), 4, "{apart}");
}

#[test]
fn what_is_alone_or_in_doubt_is_left_as_it_is() {
    let alone = [owner("f"), closure("f", 0)].concat();
    assert!(matches!(tell_apart(&alone), Cow::Borrowed(_)));
    for doubt in [
        // Two of one function.
        [owner("f"), closure("f", 0), closure("f", 1)].concat(),
        // After both functions instead of each after its own.
        [owner("f"), owner("f"), closure("f", 0), closure("f", 0)].concat(),
        // The one before does not make any.
        [owner("f"), "fn f() -> () {\n}\n".into(), closure("f", 0), owner("f"), closure("f", 0)]
            .concat(),
        // Before what it is in.
        [closure("f", 0), owner("f"), owner("f"), closure("f", 0)].concat(),
    ] {
        assert_eq!(tell_apart(&doubt), doubt);
    }
}

/// A function that makes a closure of these statements, and the body of the closure, which has
/// a field of each of these types.
fn made(statements: &[&str], printed: &str, fields: &[&str]) -> String {
    let mut out = "fn f(_1: &mut S, _2: u8) -> () {\n    debug s => _1;\n".to_string();
    for (n, ty) in [(3, "&mut u8"), (4, "&mut u8"), (5, "&mut u16"), (6, AT)] {
        out += &format!("    let mut _{n}: {ty};\n");
    }
    out += "\n    bb0: {\n";
    statements.iter().for_each(|s| out += &format!("        {s}\n"));
    out += &format!(
        "        _6 = {AT}{printed};\n        StorageDead(_5);\n        StorageDead(_4);\n"
    );
    out += "        StorageDead(_3);\n        return;\n    }\n}\n\n";
    out += &format!("fn f::{{closure#0}}(_1: &mut {AT}) -> () {{\n");
    for (n, ty) in fields.iter().enumerate() {
        out += &format!("    debug s__{n} => (*((*_1).{n}: {ty}));\n");
    }
    out + "}\n"
}

/// The line that makes it, after all that is missing was found.
fn completed(dump: &str) -> String {
    let all = complete(dump);
    all.lines().find_map(|l| l.trim().strip_prefix("_6 = ")).unwrap().to_string()
}

const EACH: [&str; 6] = [
    "StorageLive(_3);",
    "_3 = &mut ((*_1).0: u8);",
    "StorageLive(_4);",
    "_4 = &mut ((*_1).1: u8);",
    "StorageLive(_5);",
    "_5 = &mut ((*_1).2: u16);",
];

#[test]
fn a_closure_gets_what_is_not_printed() {
    let all = ["&mut u8", "&mut u8", "&mut u16"];
    let dump = made(&EACH, " { s: move _3 }", &all);
    assert_eq!(completed(&dump), format!("{AT} {{ s: move _3, _: move _4, _: move _5 }};"));
    let dump = made(&EACH, " { s: move _3, t: move _4 }", &all);
    assert_eq!(completed(&dump), format!("{AT} {{ s: move _3, t: move _4, _: move _5 }};"));
    // Nothing is missing.
    let dump = made(&EACH, " { s: move _3 }", &all[..1]);
    assert_eq!(completed(&dump), format!("{AT} {{ s: move _3 }};"));
    assert!(matches!(complete(&dump), Cow::Borrowed(_)));
}

#[test]
fn a_closure_of_which_something_is_not_known_is_not_read() {
    let all = ["&mut u8", "&mut u8", "&mut u16"];
    let unknown = |statements: &[&str], printed: &str, fields: &[&str]| {
        let line = completed(&made(statements, printed, fields));
        assert!(line.ends_with(&format!("{LEFT_OUT} }};")), "{line}");
    };
    // One of them is not in a variable of its own, and one is of another type.
    unknown(&EACH[..4], " { s: move _3 }", &all);
    unknown(&EACH, " { s: move _3 }", &["&mut u8", "&mut u16", "&mut u8"]);
    // What is there may be of something else.
    unknown(&EACH, " { s: move _3 }", &all[..2]);
    unknown(&EACH, " { s: move (_2.0: &mut u8) }", &all);
    let read = [&EACH[..], &["(*_4) = const 1_u8;"]].concat();
    unknown(&read, " { s: move _3 }", &all);
    let twice = [&EACH[..], &["_5 = &mut ((*_1).3: u16);"]].concat();
    unknown(&twice, " { s: move _3 }", &all);
    // No body says what there is.
    let dump = made(&EACH, " { s: move _3 }", &all).replace("fn f::{closure#0}(_1: ", "fn g(_1: *");
    assert!(completed(&dump).ends_with(&format!("{LEFT_OUT} }};")));
    // A closure that is not read is no closure.
    let f = parse_program(&dump).fns.swap_remove(0);
    assert!(f.blocks[0].stmts.iter().any(|s| format!("{s:?}").contains("Unknown")));
}
