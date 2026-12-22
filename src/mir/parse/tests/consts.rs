//! Which names a dump's `const` definitions are recorded under.
//!
//! What a definition's body computes is the executor's to say, and is tested there.

use crate::mir::parse::ir::{Const, ConstItem, Ty};
use crate::mir::parse::program::{ConstScope, parse_program, parse_program_scoped};
use std::collections::BTreeMap;

/// A function whose body is one assignment per operand.
fn reads(name: &str, operands: &[&str]) -> String {
    let body: String = operands.iter().map(|o| format!("        _0 = {o};\n")).collect();
    format!(
        "fn {name}() -> u8 {{\n    let mut _0: u8;\n\n    bb0: {{\n{body}        return;\n    \
         }}\n}}\n\n"
    )
}

/// The table of a dump, with the names the source declares at the crate root.
fn table(dump: &str, crate_level: &[&str]) -> BTreeMap<String, ConstItem> {
    let scope = ConstScope {
        crate_level: crate_level.iter().map(|n| n.to_string()).collect(),
        ..ConstScope::default()
    };
    parse_program_scoped(dump, &scope).consts
}

fn value(v: u128, ty: Ty) -> Option<ConstItem> {
    Some(ConstItem::Value(Const::UInt(v, Some(ty))))
}

#[test]
fn a_literal_item_keeps_its_value_and_type() {
    let dump = format!(
        "const K: u8 = const 5_u8;\nconst NEG: i8 = const -1_i8;\nconst B: bool = const true;\n\
         const a::K: u8 = const 6_u8;\n{}",
        reads("f", &["const K", "const NEG", "const B", "const a::K"])
    );
    let t = table(&dump, &[]);
    assert_eq!(t.get("K").cloned(), value(5, Ty::U8));
    assert_eq!(t.get("NEG").cloned(), value(0xff, Ty::I8));
    assert_eq!(t.get("B").cloned(), Some(ConstItem::Value(Const::Bool(true))));
    // Two items of one name are two entries.
    assert_eq!(t.get("a::K").cloned(), value(6, Ty::U8));
}

/// An item whose value is computed prints a body, and so do a promoted constant and, on
/// the oldest compiler, an item that is a plain literal.
#[test]
fn an_item_with_a_body_keeps_the_body() {
    let body = |v: &str| {
        format!(
            "{{\n    let mut _0: u8;\n\n    bb0: {{\n        _0 = {v};\n        return;\n    }}\n}}\n\n"
        )
    };
    let promoted = "range_shim::<impl at /tmp/x.rs:4:5: 4:30>::m::promoted[0]";
    let dump = format!(
        "const K: u8 = {}const {promoted}: &u8 = {}{}",
        body("const 7_u8"),
        body("const 5_u8"),
        reads("f", &["const K"])
    );
    let t = table(&dump, &[]);
    for name in ["K", promoted] {
        match t.get(name) {
            // The `: ` inside the `<impl at ...>` marker is not the one before the type.
            Some(ConstItem::Body(f)) => assert_eq!(f.blocks.len(), 1, "`{name}`"),
            other => panic!("`{name}` is {other:?}"),
        }
    }
    assert_eq!(parse_program(&dump).fns.len(), 1, "an item's body is not a function");
}

/// `const L: u8 = const 3_u8;` prints alike for a crate's item and a function's own. The
/// use site tells them apart: the function's is spelled `f::L`. Were its definition
/// recorded as `L`, any other function's contract could name it, and be proved from a
/// value its source cannot see.
#[test]
fn a_function_s_own_const_is_recorded_under_the_function() {
    let own = |path: &str| format!("const L: u8 = const 3_u8;\n{}", reads("f", &[path]));
    for path in ["const f::L", "const Foo::f::L", "const outer::f::L"] {
        // The source says there is an `L` at the root too, which a `#[cfg]` took out.
        for declared in [&[][..], &["L"][..]] {
            let t = table(&own(path), declared);
            assert_eq!(t.get("L"), None, "`{path}` is not the crate's `L`");
            assert_eq!(t.get(&path["const ".len()..]).cloned(), value(3, Ty::U8), "`{path}`");
        }
    }
}

/// Two functions with an `L` each print two definitions with nothing to tell them apart.
#[test]
fn two_functions_own_consts_of_one_name_are_refused() {
    let dump = format!(
        "const L: u8 = const 3_u8;\nconst L: u8 = const 4_u8;\n{}{}",
        reads("f", &["const f::L"]),
        reads("g", &["const g::L"])
    );
    let t = table(&dump, &[]);
    for name in ["L", "f::L", "g::L"] {
        assert_eq!(t.get(name), None, "`{name}` could be either");
    }
}

/// An associated constant is used as `Foo::K` and defined as `<impl at ...>::K`, so its
/// use claims no bare definition: `Foo` is not a function.
#[test]
fn an_associated_const_does_not_claim_the_crate_s() {
    let dump = format!(
        "const K: u8 = const 7_u8;\nconst <impl at f.rs:3:1: 3:9>::K: u8 = const 3_u8;\n{}",
        reads("f", &["const Foo::K"])
    );
    assert_eq!(table(&dump, &["K"]).get("K").cloned(), value(7, Ty::U8));
}

/// Nothing in the dump places an item no body uses, so the source has to.
#[test]
fn an_unused_item_is_known_only_from_the_source() {
    let dump = format!("const ONLY: u8 = const 7_u8;\n{}", reads("f", &["const 3_u8"]));
    assert_eq!(table(&dump, &[]).get("ONLY"), None);
    assert_eq!(table(&dump, &["ONLY"]).get("ONLY").cloned(), value(7, Ty::U8));
}

/// The letters `const L` in a string, or in the bytes behind one, use nothing.
#[test]
fn a_string_is_not_a_use() {
    let dump = format!(
        "const L: u8 = const 3_u8;\n{}alloc12 (size: 7, align: 1) {{\n    63 6f 6e 73 74 20 4c 4b   \
         │ const L\n}}\n",
        reads("f", &["const \"const L\""])
    );
    assert_eq!(table(&dump, &[]).get("L"), None);
}

/// A `const` generic parameter's uses print bare as well, and are no item's.
#[test]
fn a_generic_parameter_is_not_a_use() {
    let dump = format!("const N: u8 = const 3_u8;\n{}", reads("f", &["const N"]));
    assert_eq!(table(&dump, &[]).get("N").cloned(), value(3, Ty::U8));
    let scope = ConstScope { generics: ["N".to_string()].into(), ..ConstScope::default() };
    assert_eq!(parse_program_scoped(&dump, &scope).consts.get("N"), None);
}
