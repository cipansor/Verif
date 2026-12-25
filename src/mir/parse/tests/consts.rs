//! A dump's `const` definitions, under the names it gives them.
//!
//! Which item of the crate a name is, and what a body computes, are tested where they are
//! worked out.

use crate::mir::parse::ir::{Const, ConstItem};
use crate::mir::parse::program::parse_program;
use crate::mir::parse::ty::Ty;
use std::collections::BTreeMap;

/// A function whose body is one assignment per operand.
fn reads(name: &str, operands: &[&str]) -> String {
    let body: String = operands.iter().map(|o| format!("        _0 = {o};\n")).collect();
    format!(
        "fn {name}() -> u8 {{\n    let mut _0: u8;\n\n    bb0: {{\n{body}        return;\n    \
         }}\n}}\n\n"
    )
}

fn table(dump: &str) -> BTreeMap<String, ConstItem> {
    parse_program(dump).consts.into_iter().map(|c| (c.name, c.item)).collect()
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
    let t = table(&dump);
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
    let t = table(&dump);
    for name in ["K", promoted] {
        match t.get(name) {
            // The `: ` inside the `<impl at ...>` marker is not the one before the type.
            Some(ConstItem::Body(f)) => assert_eq!(f.blocks.len(), 1, "`{name}`"),
            other => panic!("`{name}` is {other:?}"),
        }
    }
    assert_eq!(parse_program(&dump).fns.len(), 1, "an item's body is not a function");
}

/// A `const { … }` prints under the function that it is in and with no `const` before it, as
/// the length of an array and the discriminant of a variant do.
#[test]
fn a_block_that_is_a_constant_has_the_name_that_a_use_of_it_has() {
    let body = "{\n    let mut _0: ();\n\n    bb0: {\n        _0 = const ();\n        return;\n    }\n}\n\n";
    let names = ["f::{constant#0}", "<impl at /tmp/x.rs:4:5: 4:30>::m::{constant#12}"];
    let dump: String = names.iter().map(|n| format!("{n}: () = {body}")).collect();
    let t = table(&dump);
    for name in names {
        assert!(matches!(t.get(name), Some(ConstItem::Body(_))), "`{name}` in {t:?}");
    }
    assert!(parse_program(&dump).unread.is_empty());
    // A statement that reads one is no header.
    assert!(table("        _2 = const f::<N>::{constant#0};\n").is_empty());
}
