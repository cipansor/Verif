//! One test per printed shape: assertions, tuples, switches, calls, drops, downcasts.

use crate::mir::parse::ir::{
    BinOp, Callee, Const, EnumLayout, Operand, Place, Proj, Rvalue, Stmt, Term, Ty,
};
use crate::mir::parse::place::variant_index;
use crate::mir::parse::program::parse_program;
use crate::mir::parse::statement::parse_rvalue;
use std::collections::BTreeMap;

pub(crate) const DUMP: &str = r#"
fn add(_1: u32, _2: u32) -> u32 {
    debug a => _1;
    debug b => _2;
    let mut _0: u32;
    let mut _3: (u32, bool);

    bb0: {
        _3 = AddWithOverflow(copy _1, copy _2);
        assert(!move (_3.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _1, copy _2) -> [success: bb1, unwind continue];
    }

    bb1: {
        _0 = move (_3.0: u32);
        return;
    }
}
"#;

#[test]
fn parses_a_function() {
    let prog = parse_program(DUMP);
    assert_eq!(prog.fns.len(), 1);
    let f = &prog.fns[0];
    assert_eq!(f.name, "add");
    assert_eq!(f.arg_locals, vec![1, 2]);
    assert_eq!(f.ret_ty, Ty::U32);
    assert_eq!(f.name_of(1), "a");
    assert_eq!(f.blocks.len(), 2);
}

/// A `// MIR FOR CTFE` body is a copy, and must not be parsed as a second
/// function.
///
/// rustc prints one for an item it const-evaluates -- a tuple-variant
/// constructor called in a `let`, for one. The typed MIR has one body per
/// item, so counting the copy makes the text side disagree with the oracle
/// over a function that is really there once.
#[test]
fn a_ctfe_copy_is_not_a_second_function() {
    let dump = format!(
        "{DUMP}
// MIR FOR CTFE
{DUMP}"
    );
    let prog = parse_program(&dump);
    assert_eq!(prog.fns.len(), 1, "the CTFE copy is the same function, not a second one");
}

#[test]
fn keeps_the_negation_on_an_assert() {
    // rustc prints overflow checks as `assert(!bit)`. Losing the `!` would
    // invert every overflow check in the tool.
    let prog = parse_program(DUMP);
    let t = &prog.fns[0].blocks[0].term;
    match t {
        Term::Assert { negated, msg, .. } => {
            assert!(*negated, "the `!` must survive parsing");
            assert!(msg.contains("overflow"), "message was `{msg}`");
        }
        other => panic!("expected an assert, got {other:?}"),
    }
}

#[test]
fn parses_a_checked_binary_into_its_tuple() {
    let prog = parse_program(DUMP);
    let stmts = &prog.fns[0].blocks[0].stmts;
    match stmts.first() {
        Some(Stmt::Assign(place, Rvalue::CheckedBinary(BinOp::Add, _, _))) => {
            assert_eq!(place.local, 3);
        }
        other => panic!("expected a checked add, got {other:?}"),
    }
}

#[test]
fn parses_an_associated_constant() {
    let dump = "fn f(_1: u16) -> u16 {\n    debug a => _1;\n    let mut _0: u16;\n\n    bb0: {\n        _0 = const core::num::<impl u16>::MAX;\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    let stmts = &prog.fns[0].blocks[0].stmts;
    match stmts.first() {
        Some(Stmt::Assign(_, Rvalue::Use(Operand::Const(Const::UInt(v, Some(Ty::U16)))))) => {
            assert_eq!(*v, 65535);
        }
        other => panic!("expected u16::MAX as a typed constant, got {other:?}"),
    }
}

/// `char::MAX` is the Unicode scalar maximum, not the width's all-ones.
///
/// `char` is modelled at 32 bits so a `char` comparison is exact, but the
/// *value* a bound names is a property of the type. Reading it from the width
/// made `char::MAX` `0xffff_ffff`, so `c == char::MAX` compared against the
/// wrong number: a false proof for a body that reads the real maximum. The
/// bound must be `0x10FFFF` (`char::MIN` is `'\0'`).
#[test]
fn a_char_bound_is_its_scalar_value_not_the_width_maximum() {
    let max = "fn f(_1: char) -> bool {\n    debug c => _1;\n    let mut _0: bool;\n\n    bb0: {\n        _0 = Eq(copy _1, const std::char::methods::<impl char>::MAX);\n        return;\n    }\n}\n";
    let prog = parse_program(max);
    match prog.fns[0].blocks[0].stmts.first() {
        Some(Stmt::Assign(
            _,
            Rvalue::Binary(_, _, Operand::Const(Const::UInt(v, Some(Ty::Char)))),
        )) => {
            assert_eq!(*v, 0x10FFFF, "`char::MAX` is `0x10FFFF`, not `2^32 - 1`");
        }
        other => panic!("expected `char::MAX` as a typed constant, got {other:?}"),
    }
    let min = "fn f(_1: char) -> bool {\n    debug c => _1;\n    let mut _0: bool;\n\n    bb0: {\n        _0 = Eq(copy _1, const std::char::methods::<impl char>::MIN);\n        return;\n    }\n}\n";
    let prog = parse_program(min);
    match prog.fns[0].blocks[0].stmts.first() {
        Some(Stmt::Assign(
            _,
            Rvalue::Binary(_, _, Operand::Const(Const::UInt(v, Some(Ty::Char)))),
        )) => {
            assert_eq!(*v, 0, "`char::MIN` is `'\\0'`");
        }
        other => panic!("expected `char::MIN` as a typed constant, got {other:?}"),
    }
}

#[test]
fn parses_a_switch_and_its_otherwise_arm() {
    let dump = "fn f(_1: u32) -> u32 {\n    debug x => _1;\n    let mut _0: u32;\n\n    bb0: {\n        switchInt(copy _1) -> [0: bb2, 1: bb1, otherwise: bb3];\n    }\n\n    bb1: {\n        _0 = const 1_u32;\n        return;\n    }\n\n    bb2: {\n        _0 = const 0_u32;\n        return;\n    }\n\n    bb3: {\n        _0 = copy _1;\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    match &prog.fns[0].blocks[0].term {
        Term::SwitchInt { cases, otherwise, .. } => {
            assert_eq!(cases.len(), 2);
            assert_eq!(*otherwise, 3);
        }
        other => panic!("expected a switchInt, got {other:?}"),
    }
}

#[test]
fn parses_a_call_with_its_target() {
    let dump = "fn f(_1: u32) -> u32 {\n    debug a => _1;\n    let mut _0: u32;\n\n    bb0: {\n        _0 = double(copy _1) -> [return: bb1, unwind continue];\n    }\n\n    bb1: {\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    match &prog.fns[0].blocks[0].term {
        Term::Call { callee, args, dest, diverges, target } => {
            assert_eq!(*callee, Callee::Name("double".to_string()));
            assert_eq!(args.len(), 1);
            assert_eq!(dest.local, 0);
            assert!(!diverges, "a call with a `[return: bbN]` arm does not diverge");
            assert_eq!(*target, 1);
        }
        other => panic!("expected a call, got {other:?}"),
    }
}

/// A call with no `[return: bbN]` arm is a diverging one, not an unknown line.
///
/// This is how `panic!`, `assert!` and `unwrap` lower, and the parser used to
/// leave the terminator as `Unknown("missing")` because it looked only for the
/// `[return:` shape. The path was then dropped as unmodelled and the assert was
/// never checked. Both halves are pinned: the terminator is a `Call`, and it is
/// marked as diverging.
#[test]
fn parses_a_diverging_call_without_a_return_arm() {
    let dump = "fn f(_1: u8) -> u8 {\n    debug x => _1;\n    let mut _0: u8;\n    let mut _2: bool;\n    let mut _3: !;\n\n    bb0: {\n        _2 = Le(copy _1, const 200_u8);\n        switchInt(move _2) -> [0: bb2, otherwise: bb1];\n    }\n\n    bb1: {\n        _0 = const 1_u8;\n        return;\n    }\n\n    bb2: {\n        _3 = core::panicking::panic(const \"assertion failed: x <= 200\") -> unwind continue;\n    }\n}\n";
    let prog = parse_program(dump);
    match &prog.fns[0].blocks[2].term {
        Term::Call { callee, diverges, .. } => {
            assert_eq!(*callee, Callee::Name("core::panicking::panic".to_string()));
            assert!(*diverges, "a call with no return arm diverges");
        }
        other => panic!("expected a diverging call, got {other:?}"),
    }
}

/// The *cleanup* form of a diverging call is recognised too.
///
/// With a live `Drop` local, rustc prints the call's single successor as its
/// cleanup edge (`-> bb4`) and marks the target `bb4 (cleanup)`, rather than
/// the `-> unwind continue` arm above. The call still never returns, so it must
/// still be a diverging call -- the destination's `!` type and the target's
/// `(cleanup)` marker are the two facts the parser combines once the body is
/// read. Without this, an `assert!` in any function with a live RAII local was
/// still a dropped path.
#[test]
fn parses_the_cleanup_form_of_a_diverging_call() {
    let dump = "fn f(_1: u8) -> u8 {\n    debug x => _1;\n    let mut _0: u8;\n    let _2: Guard;\n    let mut _3: bool;\n    let mut _4: !;\n\n    bb0: {\n        _2 = Guard(const 0_u8);\n        _3 = Lt(copy _1, const 200_u8);\n        switchInt(move _3) -> [0: bb2, otherwise: bb1];\n    }\n\n    bb1: {\n        _0 = const 1_u8;\n        return;\n    }\n\n    bb2: {\n        _4 = core::panicking::panic(const \"assertion failed: x < 200\") -> bb4;\n    }\n\n    bb3 (cleanup): {\n        resume;\n    }\n\n    bb4 (cleanup): {\n        drop(_2) -> [return: bb3, unwind terminate(cleanup)];\n    }\n}\n";
    let prog = parse_program(dump);
    let bb2 = prog.fns[0].blocks.iter().find(|b| b.id == 2).expect("bb2");
    match &bb2.term {
        Term::Call { callee, diverges, .. } => {
            assert_eq!(*callee, Callee::Name("core::panicking::panic".to_string()));
            assert!(*diverges, "a `!`-typed call into a cleanup block diverges");
        }
        other => panic!("expected a diverging call, got {other:?}"),
    }
    // The cleanup blocks themselves are marked, and a returning call is left
    // alone -- the marker is not applied to every `-> bbN`.
    assert!(prog.fns[0].blocks.iter().find(|b| b.id == 4).unwrap().cleanup);
    assert!(!prog.fns[0].blocks.iter().find(|b| b.id == 0).unwrap().cleanup);
}

/// A `drop(place)` terminator parses as a `Drop`, not as a call.
///
/// It prints with the same `-> [return: bbN, …]` shape an ordinary call does,
/// so without its own arm the call arm below claims it and turns the whole line
/// into `Unknown` (reported as "unmodelled terminator"), dropping the path --
/// a refusal, not a false proof, but a lost proof all the same. Every RAII local
/// lowers to this, so the shape has to parse.
#[test]
fn parses_a_drop_terminator() {
    let dump = "fn f(_1: u8) -> u8 {\n    debug x => _1;\n    let mut _0: u8;\n    let _2: [u8; 2];\n\n    bb0: {\n        _2 = [const 1_u8, const 2_u8];\n        _0 = copy _1;\n        drop(_2) -> [return: bb1, unwind continue];\n    }\n\n    bb1: {\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    match &prog.fns[0].blocks[0].term {
        Term::Drop { place, target } => {
            assert_eq!(place.local, 2);
            assert!(place.proj.is_empty());
            assert_eq!(*target, 1);
        }
        other => panic!("expected a `drop`, got {other:?}"),
    }
}

/// An ordinary returning call keeps its target, even into a block that happens
/// to be a cleanup block -- the destination is not `!`, so it is not diverging.
#[test]
fn a_returning_call_into_a_cleanup_block_is_not_diverging() {
    let dump = "fn f(_1: u8) -> u8 {\n    debug x => _1;\n    let mut _0: u8;\n    let mut _2: u8;\n\n    bb0: {\n        _2 = g(copy _1) -> bb1;\n    }\n\n    bb1 (cleanup): {\n        _0 = copy _2;\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    match &prog.fns[0].blocks[0].term {
        Term::Call { diverges, target, .. } => {
            assert!(!*diverges, "a `u8` destination is not a diverging call");
            assert_eq!(*target, 1);
        }
        other => panic!("expected a call, got {other:?}"),
    }
}

#[test]
fn an_unrecognized_line_becomes_unknown_not_a_guess() {
    // The parser must fail closed. A line it does not understand is
    // `Unknown`, which the executor turns into "path not modelled", never
    // into a proof.
    let dump = "fn f(_1: u32) -> u32 {\n    debug a => _1;\n    let mut _0: u32;\n\n    bb0: {\n        _0 = SomeFutureRvalue(copy _1);\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    match &prog.fns[0].blocks[0].stmts.first() {
        Some(Stmt::Assign(_, Rvalue::Unknown(_))) => {}
        other => panic!("expected an unknown rvalue, got {other:?}"),
    }
}

/// A scoped `debug` alias of an unwritten argument is resolvable by name.
///
/// This is the whole `let k = i; a[k]` case, and it is a parser-level rule:
/// the alias has to be collected even though `local_names` refuses to keep it
/// (keeping it would rename `i`), and it must be withheld the moment the body
/// writes the argument it aliases.
#[test]
fn a_scoped_debug_name_aliases_an_unwritten_argument() {
    let dump = "fn f(_1: [u8; 4], _2: usize) -> u8 {\n    debug a => _1;\n    debug i => _2;\n    let mut _0: u8;\n    let mut _3: bool;\n    scope 1 {\n        debug k => _2;\n    }\n\n    bb0: {\n        _3 = Lt(copy _2, const 4_usize);\n        assert(move _3, \"index out of bounds\", const 4_usize, copy _2) -> [success: bb1, unwind continue];\n    }\n\n    bb1: {\n        _0 = copy _1[_2];\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    let f = &prog.fns[0];
    // `i` is still the argument's name; the alias did not take it over.
    assert_eq!(f.name_of(2), "i");
    let aliases = f.alias_locals();
    assert_eq!(aliases.get("k"), Some(&2), "`k` must alias the argument `_2`");
    assert_eq!(aliases.get("i"), None, "an argument's own name is not an alias");
    assert!(!f.written.contains(&2), "`_2` is never assigned in this body");
}

/// The alias is withheld when the argument it names is written.
///
/// `debug k => _2;` with a later `_2 = …` means `k` and `_2` diverge, so the
/// name must not resolve. This is the soundness gate, asserted directly so a
/// refactor cannot drop the `written` check unnoticed.
#[test]
fn an_alias_of_a_written_argument_is_withheld() {
    let dump = "fn f(_1: [u8; 4], _2: usize) -> u8 {\n    debug a => _1;\n    debug i => _2;\n    let mut _0: u8;\n    let _3: usize;\n    let mut _4: bool;\n    scope 1 {\n        debug k => _3;\n    }\n\n    bb0: {\n        _3 = copy _2;\n        _2 = const 2_usize;\n        _4 = Lt(copy _3, const 4_usize);\n        assert(move _4, \"index out of bounds\", const 4_usize, copy _3) -> [success: bb1, unwind continue];\n    }\n\n    bb1: {\n        _0 = copy _1[_3];\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    let f = &prog.fns[0];
    // `_3` is not an argument, so `k` is not an argument alias at all.
    assert_eq!(f.alias_locals().get("k"), None);
    assert!(f.written.contains(&2), "`_2` is assigned, and that is what matters");
}

/// A scoped `debug` name that points straight at a *written* argument is
/// withheld too.
///
/// rustc does not print this shape — it materialises a local for the copy —
/// but the rule has to hold on the dump alone, not on the assumption that
/// rustc will keep printing what it prints today. `debug k => _2;` beside a
/// `_2 = …` is exactly the case where resolving `k` to the argument would
/// follow a reassignment, so the name must not resolve.
#[test]
fn an_alias_of_a_written_argument_is_withheld_even_when_it_names_the_argument() {
    let dump = "fn f(_1: [u8; 4], _2: usize) -> u8 {\n    debug a => _1;\n    debug i => _2;\n    let mut _0: u8;\n    let mut _3: bool;\n    scope 1 {\n        debug k => _2;\n    }\n\n    bb0: {\n        _2 = const 2_usize;\n        _3 = Lt(copy _2, const 4_usize);\n        assert(move _3, \"index out of bounds\", const 4_usize, copy _2) -> [success: bb1, unwind continue];\n    }\n\n    bb1: {\n        _0 = copy _1[_2];\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    let f = &prog.fns[0];
    assert!(f.written.contains(&2));
    assert_eq!(
        f.alias_locals().get("k"),
        None,
        "`k` aliases `_2`, which the body writes, so it must not resolve"
    );
}

fn layout(variants: &[(&str, u64)]) -> BTreeMap<String, EnumLayout> {
    let mut m = BTreeMap::new();
    m.insert(
        "E".to_string(),
        EnumLayout { variants: variants.iter().map(|(n, d)| (n.to_string(), *d)).collect() },
    );
    m
}

/// An explicit discriminant is the variant's tag, not its position.
#[test]
fn a_variant_after_an_explicit_discriminant_keeps_its_value() {
    let enums = layout(&[("A", 0), ("B", 3), ("C", 4)]);
    assert_eq!(variant_index("E::C", &enums), Some(4));
    assert_eq!(variant_index("E::B", &enums), Some(3));
    assert_eq!(variant_index("E::A", &enums), Some(0));
}

/// A declared layout wins over the built-in `Option`/`Result` numbering.
///
/// A user enum with a variant named `None` or `Some` is not `Option`; taking
/// the built-in tag for a qualified name would select the wrong arm.
#[test]
fn a_declared_variant_shadows_the_option_default() {
    let enums = layout(&[("None", 0), ("Some", 5)]);
    assert_eq!(variant_index("E::Some", &enums), Some(5));
    // An *unqualified* `Some` still resolves to the built-in numbering, since
    // it names no enum.
    assert_eq!(variant_index("Some", &enums), Some(1));
}

/// A qualified name whose enum is unknown is refused, not answered by another
/// layout that happens to share the variant name.
#[test]
fn an_unknown_qualifier_is_refused() {
    let enums = layout(&[("A", 0), ("B", 3), ("C", 4)]);
    assert_eq!(variant_index("Other::C", &enums), None);
}

/// The `&raw const (fake) (*_1)` reborrow a `&mut [T]` bounds check lowers to
/// is a `Ref` on the place it names, not an unknown.
///
/// The immutable `&[T]` form reads `PtrMetadata(copy _1)` directly, so the
/// raw form only ever appears for a `&mut` slice argument. The `(fake)` marker
/// is not a projection -- it names the same place as its operand -- so the
/// parsed place must be the deref of `_1` and nothing else. Before this arm
/// the whole rvalue was `Unknown`, which made the slice's length unknown and
/// left the bounds check unmodelled.
#[test]
fn a_raw_fake_reborrow_parses_as_a_reference() {
    let enums = BTreeMap::new();
    let rv = parse_rvalue("&raw const (fake) (*_1)", &enums);
    let Rvalue::Ref(place) = rv else { panic!("expected a Ref, got {rv:?}") };
    assert_eq!(place, Place { local: 1, proj: vec![Proj::Deref] });
    // The `&raw mut` spelling is the same shape.
    let rv = parse_rvalue("&raw mut (fake) (*_2)", &enums);
    let Rvalue::Ref(place) = rv else { panic!("expected a Ref, got {rv:?}") };
    assert_eq!(place, Place { local: 2, proj: vec![Proj::Deref] });
}

/// A nested place whose group holds a downcast *and* a tail parses whole.
///
/// An `Option<(usize, &u8)>`'s payload is destructured directly --
/// `(((_2 as Some).0: (usize, &u8)).0: usize)` -- so the outer group is a plain
/// grouping and the inner `(_2 as Some).0` is the downcast. The first version
/// split the outer group on its last ` as ` unconditionally, giving base `(_2`
/// and variant `Some).0`; `(_2` has no matching paren, the place parsed to
/// `None`, and the read became `Unknown` -- which is how `enumerate`'s tuple
/// payload came back unreadable. `find_top_level_as` ignores the nested ` as `,
/// so the recursion reaches the real downcast.
#[test]
fn a_nested_downcast_with_a_tail_parses_whole() {
    let enums = BTreeMap::new();
    let rv = parse_rvalue("copy (((_2 as Some).0: (usize, &u8)).0: usize)", &enums);
    let Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) = rv else {
        panic!("expected a Use of a place, got {rv:?}")
    };
    assert_eq!(
        place,
        Place { local: 2, proj: vec![Proj::Downcast(1), Proj::Field(0), Proj::Field(0)] }
    );
    // The sibling component (`.1`) parses to the same downcast, field 1.
    let rv = parse_rvalue("copy (((_2 as Some).0: (usize, &u8)).1: &u8)", &enums);
    let Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) = rv else {
        panic!("expected a Use of a place, got {rv:?}")
    };
    assert_eq!(
        place,
        Place { local: 2, proj: vec![Proj::Downcast(1), Proj::Field(0), Proj::Field(1)] }
    );
}

/// A borrow of an enum payload parses as a `Ref`, not as a cast.
///
/// `_4 = &((_1 as Run).0: u8)` -- how a `match` arm guard's payload read
/// lowers -- contains the word ` as ` inside its parentheses. The cast arm's
/// `find(" as ")` matched that, split the string into a cast of `&((_1`, which
/// parses as neither a place nor an operand, and the borrow got no address, so
/// the guard read `Unknown` and the `switchInt` on it was "unmodelled switch
/// discriminant". The reference arm is tried first, so the downcast place
/// parses whole and the `Ref` is produced.
#[test]
fn a_borrow_of_an_enum_payload_is_a_ref_not_a_cast() {
    let mut enums = BTreeMap::new();
    enums.insert(
        "Msg".to_string(),
        EnumLayout {
            variants: vec![
                ("Ping".to_string(), 0),
                ("Data".to_string(), 1),
                ("Stop".to_string(), 2),
            ],
        },
    );
    let rv = parse_rvalue("&((_1 as Data).0: u8)", &enums);
    let Rvalue::Ref(place) = rv else { panic!("expected a Ref, got {rv:?}") };
    assert_eq!(place, Place { local: 1, proj: vec![Proj::Downcast(1), Proj::Field(0)] });
    // A real cast still parses as a cast: `_1 as u32` is not a place.
    let rv = parse_rvalue("move _1 as u32 (IntToInt)", &enums);
    assert!(matches!(rv, Rvalue::Cast(..)), "a cast must stay a cast, got {rv:?}");
    // A promoted constant's use-site spelling carries an ` as ` of its own,
    // inside the `<T as Trait>` projection. It must stay a `Use` of the
    // constant, not become a cast of the string `const <Self` -- the MSRV
    // prints a trait default body's `panic!` this way, and misreading it made
    // the `Arguments::new_const` call unmodelled.
    let rv = parse_rvalue("const <Self as range_shim::a::Custom>::into_iter::promoted[0]", &enums);
    let Rvalue::Use(Operand::Const(Const::Other(n))) = rv else {
        panic!("a promoted constant must stay a Use, got {rv:?}")
    };
    assert_eq!(n, "<Self as range_shim::a::Custom>::into_iter::promoted[0]");
}

/// A *qualified* spelling of `Option`/`Result` resolves to the same numbering
/// as the unqualified one.
///
/// rustc prints a standard construction with its generic arguments:
/// `Option::<u8>::Some(9)` is `_1 = Option::<u8>::Some(const 9_u8)`, and the
/// match's `switchInt` compares the tag against `Option`'s numbering. No
/// source file declares a layout for `Option`, so before this the qualifier
/// branch found no layout and refused the construction -- losing the tag and
/// the payload of a shape the unqualified form handles. The `::<u8>` is part
/// of the spelling, not the variant, so it is dropped before splitting.
#[test]
fn a_qualified_standard_variant_resolves() {
    let enums = layout(&[("A", 0), ("B", 3), ("C", 4)]);
    assert_eq!(variant_index("Option::<u8>::Some", &enums), Some(1));
    assert_eq!(variant_index("Option::<u8>::None", &enums), Some(0));
    assert_eq!(variant_index("Result::<u8, u8>::Ok", &enums), Some(0));
    assert_eq!(variant_index("Result::<u8, u8>::Err", &enums), Some(1));
    // The unqualified spellings still resolve to the same values.
    assert_eq!(variant_index("Some", &enums), Some(1));
    assert_eq!(variant_index("Ok", &enums), Some(0));
}

/// A *declared* enum still wins over the standard numbering when the spelling
/// carries generics, so the qualifier branch cannot mistake a user enum for
/// `Option`.
#[test]
fn a_declared_enum_still_wins_over_the_standard_numbering() {
    let enums = layout(&[("Some", 0), ("None", 5)]);
    assert_eq!(variant_index("E::Some", &enums), Some(0));
}

/// A 128-bit type is, or contains, one the engine cannot model, and the guard
/// must see it through an aggregate: `[u128; 4]` is bound field by field, so
/// the 128-bit *leaf* is what would reach a width assertion, not the array.
#[test]
fn an_unrepresentable_leaf_is_seen_through_an_aggregate() {
    let wide = |t: &Ty| t.has_unrepresentable_leaf();
    assert!(wide(&Ty::U128));
    assert!(wide(&Ty::I128));
    assert!(wide(&Ty::Array(Box::new(Ty::U128), 4)));
    assert!(wide(&Ty::Tuple(vec![Ty::U8, Ty::I128])));
    assert!(wide(&Ty::Ref(Box::new(Ty::U128))));
    assert!(wide(&Ty::Slice(Box::new(Ty::U128))));
    // The ordinary widths are modelled and must *not* trip the guard, or
    // every function would be refused.
    for t in [Ty::Bool, Ty::U8, Ty::U16, Ty::U32, Ty::U64, Ty::Usize, Ty::I64, Ty::Isize] {
        assert!(!wide(&t), "{t:?} is modelled");
    }
    assert!(!wide(&Ty::Array(Box::new(Ty::U64), 8)));
    assert!(!wide(&Ty::Tuple(vec![Ty::U8, Ty::I32])));
    assert!(!wide(&Ty::Other("MyStruct".into())));
}
