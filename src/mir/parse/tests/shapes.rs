//! One test per printed shape: assertions, tuples, switches, calls, drops, downcasts.

use crate::mir::parse::constant::parse_const;
use crate::mir::parse::ir::{BinOp, Callee, Const, Operand, Place, Proj, Rvalue, Stmt, Term};
use crate::mir::parse::program::parse_program;
use crate::mir::parse::statement::parse_rvalue;
use crate::mir::parse::ty::{Len, Ty};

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
    let dump = "fn f(_1: u32) -> u32 {\n    debug a => _1;\n    let mut _0: u32;\n\n    bb0: {\n        _0 = SomeFutureRvalue of copy _1;\n        return;\n    }\n}\n";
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

/// A function that is not optimized gives `k` a local of its own. It names what it is a copy
/// of, as long as neither is anything else before or after.
#[test]
fn a_scoped_debug_name_aliases_what_its_local_is_a_copy_of() {
    let alias = |lets: &str, body: &str| {
        let dump = format!(
            "fn f(_1: usize) -> usize {{\n    debug i => _1;\n    let mut _0: usize;\n{lets}    \
             scope 1 {{\n        debug k => _2;\n    }}\n\n    bb0: {{\n{body}        \
             return;\n    }}\n}}\n"
        );
        parse_program(&dump).fns[0].alias_locals().get("k").copied()
    };
    let (once, chain) = ("    let _2: usize;\n", "    let _2: usize;\n    let _3: usize;\n");
    assert_eq!(alias(once, "        _2 = copy _1;\n"), Some(1));
    assert_eq!(alias(chain, "        _3 = copy _1;\n        _2 = copy _3;\n"), Some(1));
    let lent = "    let _2: usize;\n    let mut _3: &mut usize;\n";
    for (lets, body) in [
        ("    let mut _2: usize;\n", "        _2 = copy _1;\n"),
        (once, "        _2 = copy _1;\n        _2 = const 3_usize;\n"),
        (once, "        _2 = copy _1;\n        _1 = const 3_usize;\n"),
        (once, "        _2 = const 3_usize;\n"),
        (once, "        _2 = Add(copy _1, const 1_usize);\n"),
        (once, ""),
        (chain, "        _3 = copy _2;\n        _2 = copy _3;\n"),
        (lent, "        _3 = &mut _1;\n        (*_3) = const 3_usize;\n        _2 = copy _1;\n"),
    ] {
        assert_eq!(alias(lets, body), None, "{body}");
    }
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
    let rv = parse_rvalue("&raw const (fake) (*_1)");
    let Rvalue::Ref(place) = rv else { panic!("expected a Ref, got {rv:?}") };
    assert_eq!(place, Place { local: 1, proj: vec![Proj::Deref] });
    // The `&raw mut` spelling is the same shape.
    let rv = parse_rvalue("&raw mut (fake) (*_2)");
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
    let rv = parse_rvalue("copy (((_2 as Some).0: (usize, &u8)).0: usize)");
    let Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) = rv else {
        panic!("expected a Use of a place, got {rv:?}")
    };
    assert_eq!(
        place,
        Place {
            local: 2,
            proj: vec![Proj::Downcast("Some".into()), Proj::Field(0), Proj::Field(0)]
        }
    );
    // The sibling component (`.1`) parses to the same downcast, field 1.
    let rv = parse_rvalue("copy (((_2 as Some).0: (usize, &u8)).1: &u8)");
    let Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) = rv else {
        panic!("expected a Use of a place, got {rv:?}")
    };
    assert_eq!(
        place,
        Place {
            local: 2,
            proj: vec![Proj::Downcast("Some".into()), Proj::Field(0), Proj::Field(1)]
        }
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
    let rv = parse_rvalue("&((_1 as Data).0: u8)");
    let Rvalue::Ref(place) = rv else { panic!("expected a Ref, got {rv:?}") };
    assert_eq!(
        place,
        Place { local: 1, proj: vec![Proj::Downcast("Data".into()), Proj::Field(0)] }
    );
    // A real cast still parses as a cast: `_1 as u32` is not a place.
    let rv = parse_rvalue("move _1 as u32 (IntToInt)");
    assert!(matches!(rv, Rvalue::Cast(..)), "a cast must stay a cast, got {rv:?}");
    // A promoted constant's use-site spelling carries an ` as ` of its own,
    // inside the `<T as Trait>` projection. It must stay a `Use` of the
    // constant, not become a cast of the string `const <Self` -- the MSRV
    // prints a trait default body's `panic!` this way, and misreading it made
    // the `Arguments::new_const` call unmodelled.
    let rv = parse_rvalue("const <Self as range_shim::a::Custom>::into_iter::promoted[0]");
    let Rvalue::Use(Operand::Const(Const::Other(n))) = rv else {
        panic!("a promoted constant must stay a Use, got {rv:?}")
    };
    assert_eq!(n, "<Self as range_shim::a::Custom>::into_iter::promoted[0]");
}

/// The shapes of an aggregate, each under its own variant.
///
/// They write different things: an array's elements, a tuple's components, a struct's
/// fields in declaration order, and a variant's payload.
#[test]
fn every_aggregate_spelling_is_told_apart() {
    let copy = |l| Operand::Copy(Place::new(l));
    assert_eq!(parse_rvalue("[copy _1, copy _2]"), Rvalue::Array(vec![copy(1), copy(2)]));
    assert_eq!(parse_rvalue("[copy _1; 4]"), Rvalue::Repeat(copy(1), Len::Is(4)));
    assert_eq!(parse_rvalue("[copy _1; N]"), Rvalue::Repeat(copy(1), Len::Param("N".into())));
    assert_eq!(parse_rvalue("(copy _1, copy _2)"), Rvalue::Tuple(vec![copy(1), copy(2)]));
    for (text, name) in [
        ("Config { lo: copy _1, hi: copy _2 }", "Config"),
        ("Pair(copy _1, copy _2)", "Pair"),
        ("Msg::Move { x: copy _1, y: copy _2 }", "Msg::Move"),
    ] {
        match parse_rvalue(text) {
            Rvalue::Adt(n, args) => assert_eq!((n.as_str(), args.len()), (name, 2), "{text}"),
            other => panic!("`{text}` parsed as {other:?}"),
        }
    }
}

/// The projections only a pattern prints: an element counted from either end, and the
/// rest of a slice.
#[test]
fn slice_patterns_have_projections_of_their_own() {
    let place = |s: &str| match parse_rvalue(s) {
        Rvalue::Use(Operand::Copy(p)) | Rvalue::Ref(p) => p.proj,
        other => panic!("`{s}` parsed as {other:?}"),
    };
    let first = place("copy (*_5)[0 of 3]");
    assert!(matches!(first[..], [Proj::Deref, Proj::ConstIndex { .. }]), "{first:?}");
    let last = place("copy (*_5)[-1 of 2]");
    assert!(matches!(last[..], [Proj::Deref, Proj::ConstIndex { .. }]), "{last:?}");
    assert_ne!(first, last);
    for rest in ["&(*_1)[1:]", "&(*_1)[1:-1]", "&(*_1)[1..3]"] {
        let p = place(rest);
        assert!(matches!(p[..], [Proj::Deref, Proj::Subslice { .. }]), "`{rest}` is {p:?}");
    }
}

/// rustc prints the first and the last number of a type by its name. What else has a name like
/// that is a constant of a module that is called like the type.
#[test]
fn a_number_that_is_printed_by_a_name() {
    let number = |s: &str| match parse_const(s) {
        Const::UInt(v, ty) => Some((v, ty)),
        _ => None,
    };
    assert_eq!(number("u8::MAX"), Some((255, Some(Ty::U8))));
    assert_eq!(number("i8::MIN"), Some((128, Some(Ty::I8))));
    assert_eq!(number("i8::MAX"), Some((127, Some(Ty::I8))));
    for path in ["u8::MIN", "u8::BITS", "char::MAX", "bool::MAX", "m::u8::MAX", "u8::MAX::MAX"] {
        assert_eq!(number(path), None, "{path}");
    }
}
