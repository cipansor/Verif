//! Closures whose types print alike, told apart by the order of the dump.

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
