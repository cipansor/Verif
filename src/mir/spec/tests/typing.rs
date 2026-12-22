//! Literals, signs, widths, folds and precedence.

use crate::mir::spec::eval::{RET_IS_UNKNOWN, eval_ensures, eval_invariant};
use crate::mir::spec::field_env::FieldEnv;
use crate::mir::spec::parser::Parser;
use crate::smt;
use std::collections::{BTreeMap, BTreeSet};

/// Grouping and negation of the enum discriminant methods parse and read the
/// same predicate.
///
/// `(ret.is_ok())` and `!r.is_err()` carry no comparator, so the grouping and
/// negation lookaheads -- which recognised only comparators and boolean
/// literals -- routed them into arithmetic and the contract was skipped. The
/// lookaheads now know the `base.method()` shape. Evaluated at both
/// discriminants, so a wrong tree is a wrong boolean rather than a parse error.
#[test]
fn a_grouped_or_negated_enum_method_is_a_predicate() {
    let tag = smt::var_named(1, 64);
    let mut fields = FieldEnv::default();
    fields.bind_ret_enum(tag, 0, 1);
    let args = BTreeMap::new();
    let signed = BTreeSet::new();
    let old = BTreeMap::new();
    let at = |k: u64| move |i: u32| if i == 1 { Some(k) } else { None };
    let read = |text: &str| {
        eval_ensures(text, &args, Some(tag), RET_IS_UNKNOWN, &signed, false, &fields, &old)
            .unwrap_or_else(|e| panic!("`{text}` must parse: {e}"))
    };
    for (text, on_ok, on_err) in [
        ("(ret.is_ok())", true, false),
        ("!(ret.is_ok())", false, true),
        ("!ret.is_ok()", false, true),
        ("((ret.is_err()))", false, true),
        ("!(ret.is_ok() && ret.is_err())", true, true),
    ] {
        let p = read(text);
        assert_eq!(smt::evaluate_pred(p, at(0)), Some(on_ok), "`{text}` at the Ok tag (0)");
        assert_eq!(smt::evaluate_pred(p, at(1)), Some(on_err), "`{text}` at the Err tag (1)");
    }
}

/// A parenthesized comparison used as an *operand* is a `bool` value, not
/// arithmetic: `ret == (x == 1)` is the natural spelling of a
/// `bool`-returning function's postcondition, and reading the group with the
/// arithmetic parser refused it with "missing `)`". The group's predicate is
/// turned into a one-bit value, so the surrounding `==` compares two `bool`s
/// exactly as Rust does. A parenthesized *arithmetic* group still parses as
/// arithmetic, and a bare one-bit name at the predicate position (`ret`) reads
/// as `ret != 0` -- the value a `bool` means. A wider bare name is still
/// refused, because a `u32` is not a predicate.
#[test]
fn a_parenthesized_comparison_is_a_bool_operand() {
    // `ret` is a one-bit word (as a `bool` return is bound), and `x` is an
    // 8-bit variable. `ret` is index 0, `x` index 1.
    let ret = smt::var_named(0, 1);
    let x = smt::var_named(1, 8);
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), x);
    let unsigned = BTreeSet::new();
    let old = BTreeMap::new();
    let fields = FieldEnv::default();
    let read = |text: &str| {
        eval_ensures(text, &args, Some(ret), RET_IS_UNKNOWN, &unsigned, false, &fields, &old)
            .unwrap_or_else(|e| panic!("`{text}` must parse: {e}"))
    };
    // Evaluate with `ret = r` and `x = xv`.
    let eval = |p, r: u64, xv: u64| {
        smt::evaluate_pred(p, move |i| match i {
            0 => Some(r),
            _ => Some(xv),
        })
    };

    // Every true spelling of "`ret` is `x == 1`" reads and holds exactly when
    // `ret` equals the comparison's truth value -- so the group is read as a
    // `bool` value, not dropped and not a constant.
    for text in [
        "ret == (x == 1)",
        "ret == ((x) == 1)",
        "ret == (x + 1 == 2)",
        "ret == ((x + 1) == 2)",
        "!ret == !(x == 1)",
    ] {
        let p = read(text);
        for xv in [0u64, 1, 2, 255] {
            let truth = xv == 1;
            assert_eq!(eval(p, 1, xv), Some(truth), "`{text}` ret=1 x={xv}");
            assert_eq!(eval(p, 0, xv), Some(!truth), "`{text}` ret=0 x={xv}");
        }
    }

    // A parenthesized *arithmetic* group still parses as arithmetic, and a
    // bare one-bit name at the predicate position reads as `v != 0`.
    let mut p = Parser::new("(x + 1) == 2", &args, None, &unsigned, false);
    let pred = p.parse_cmp().expect("`(x + 1) == 2` parses");
    assert_eq!(smt::evaluate_pred(pred, |i| Some(if i == 1 { 1 } else { 0 })), Some(true));
    assert_eq!(eval(read("ret"), 1, 0), Some(true), "a bare `ret` reads as `ret != 0`");
    assert_eq!(eval(read("!ret"), 1, 0), Some(false), "`!ret` negates the bit");

    // A bare *wider* name has no predicate reading and is refused.
    let err = eval_ensures("x", &args, Some(ret), RET_IS_UNKNOWN, &unsigned, false, &fields, &old);
    assert!(err.is_err(), "a bare `u32` is not a predicate");
}

/// A name that *holds* a constant is not a written constant expression.
///
/// An invariant is evaluated in the loop-head state, where a counter like `i`
/// is bound to the value it holds on entry (`0`). `i - 1` is then two constant
/// operands, and the fold treated it as the written expression `0 - 1` and
/// refused it as an unsigned underflow -- even though `i` is a variable, and
/// Rust never range-checks a variable's arithmetic as a constant expression.
/// Pinned here, not only in the nightly-gated MIR tests.
#[test]
fn a_name_holding_a_constant_is_not_a_written_constant_expression() {
    let mut names = BTreeMap::new();
    names.insert("i".to_string(), smt::word(0, 32));
    let signed = BTreeSet::new();
    let consts = BTreeMap::new();
    assert!(
        eval_invariant("i - 1 <= 5", &names, &signed, &consts).is_ok(),
        "a name holding `0` must not be read as the written constant `0`"
    );
    // The *written* form is still refused: rustc rejects `0u32 - 1u32`.
    assert!(
        eval_invariant("0 - 1 <= 5", &names, &signed, &consts).is_err(),
        "the written `0 - 1` is still a rustc const-eval error"
    );
}

/// A contract cast sets the target's width *and* sign, and a chain applies
/// left to right. Pinned here, not only in the nightly-gated MIR tests, so
/// the parse rule has a guard that runs without a toolchain.
#[test]
fn a_contract_cast_sets_the_target_width_and_sign() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::word(0, 8));
    let unsigned = BTreeSet::new();
    let signed: BTreeSet<String> = ["x".to_string()].into_iter().collect();

    // `x as u32` from an unsigned source: 32 bits, unsigned.
    let mut p = Parser::new("x as u32", &args, None, &unsigned, false);
    let (v, s) = p.parse_expr().expect("`x as u32` parses");
    assert_eq!(smt::bits(v), 32);
    assert!(!s.eval());

    // `x as i32` from a *signed* source: 32 bits, signed.
    let mut p = Parser::new("x as i32", &args, None, &signed, false);
    let (v, s) = p.parse_expr().expect("`x as i32` parses");
    assert_eq!(smt::bits(v), 32);
    assert!(s.eval());

    // A chain applies left to right: the last cast decides width and sign.
    let mut p = Parser::new("x as u16 as i32", &args, None, &unsigned, false);
    let (v, s) = p.parse_expr().expect("the chain parses");
    assert_eq!(smt::bits(v), 32);
    assert!(s.eval());
}

/// The operator precedence must match Rust's, because a contract is Rust
/// syntax. The earlier reader put `|`/`^` with `+`/`-` and `&` with `*`, so
/// `x & 1 + 1` was read as `(x & 1) + 1` where Rust means `x & (1 + 1)` -- a
/// different *value*, not a different proof. The values below are evaluated
/// on the engine, so a wrong tree shows up as a wrong number.
#[test]
fn a_contract_expression_uses_rust_precedence() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::word(1, 8));
    let unsigned = BTreeSet::new();
    let eval = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, _) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate(v, |_| None).expect("a constant")
    };
    // `1 & (1 + 1)` is `1 & 2` is `0`; `(1 & 1) + 1` would be `2`.
    assert_eq!(eval("x & 1 + 1"), 0, "`&` must bind looser than `+`");
    // `(1 + 1) << 1` is `4`; `1 + (1 << 1)` would be `3`, so `+` binds
    // tighter than `<<`.
    assert_eq!(eval("x + 1 << 1"), 4, "`+` must bind tighter than `<<`");
    // `1 | 1 ^ 1` is `1 | (1 ^ 1)` is `1`; `(1 | 1) ^ 1` would be `0`.
    assert_eq!(eval("x | 1 ^ 1"), 1, "`^` must bind tighter than `|`");
    // `8 / 4 / 2` is left-associative: `(8 / 4) / 2` is `1`.
    assert_eq!(eval("8 / 4 / 2"), 1, "`/` is left-associative");
}

/// A negated literal is *signed*, and the flag has to say so or `%`, `/` and
/// `>>` pick the unsigned engine and return a different number.
///
/// This is the shape the precedence test cannot reach: signedness is read from
/// the *names* in an expression, and `-7 % 3` has no name. The operand of the
/// negation is the literal `7`, which is unsigned, so passing the operand's own
/// flag through made the whole expression unsigned. Only `%`, `/` and `>>`
/// consult the flag, so the mistake produced a *wrong value* rather than a
/// refusal: `4294967289 % 3` is `0`, where Rust says `-1`. The flag is asserted
/// directly here, because the values are what the corpus entries cover.
#[test]
fn a_negated_literal_is_signed() {
    // An 8-bit name in scope, so a bare literal is built 8 bits wide and the
    // value below is the readable `0xF9` rather than a 64-bit pattern.
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::word(1, 8));
    let unsigned = BTreeSet::new();
    let parse = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, sgn) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        (v, sgn)
    };
    // A negation is only defined on a signed type, so `-7` is signed even
    // though the `7` it negates is not.
    let (_, sgn) = parse("-7");
    assert!(sgn.eval(), "a negated literal is signed");
    let (_, sgn) = parse("-7 % 3");
    assert!(sgn.eval(), "a remainder of a negated literal is signed");
    // A bare literal stays unsigned, or `x % 3` for an unsigned `x` would
    // take the signed engine -- the mirror of the same mistake.
    let (_, sgn) = parse("7 % 3");
    assert!(!sgn.eval(), "a bare literal is unsigned");
    // The value is still a *value* negation: `-7` is the two's-complement
    // `7` subtracted from `0`, so it evaluates to `-1` at 8 bits.
    let (v, _) = parse("-7");
    assert_eq!(smt::evaluate(v, |_| None).expect("a constant"), 0xF9);
}

/// A bare literal widened to meet a *signed* operand zero-fills, not
/// sign-extends.
///
/// The fill is a property of the *constant's* own signedness, not the operand
/// it meets. A bare literal is non-negative, so `(x as i16) == 255` for a `u8`
/// `x` is true in Rust; filling from the operand's signed `i16` sign-extended
/// the `255` to `65535` and *refuted* a postcondition Rust accepts — a false
/// refutation, the mirror of a false proof. A signed constant keeps
/// sign-extending, which the last assertion pins.
#[test]
fn a_literal_widened_to_a_signed_operand_zero_fills() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let unsigned = BTreeSet::new();
    let eval_const = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, _) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate(v, |_| None).expect("a constant")
    };
    // The comparison as a whole, so the widened literal is what is decided.
    let pred = |text: &str, x: u64| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let pr = p.parse_or().expect("parses as a predicate");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate_pred(pr, |_| Some(x)).expect("decides")
    };
    // `(x as i16)` at `x == 255` is `255`, so the equality is *true*. Sign-
    // extending the literal to `65535` would make it false.
    assert!(pred("(x as i16) == 255", 255), "`255` widened to i16 is `255`");
    // The widened literal itself, at 32 bits, is still `255`.
    assert_eq!(eval_const("255 as i32"), 255, "a bare literal zero-fills");
    // A *signed* constant must still sign-extend: `-1 as i32` is all ones.
    assert_eq!(eval_const("-1 as i32"), u32::MAX as u64, "a signed constant sign-extends");
}

/// An *opaque* constant is refused where a widening would have to guess its
/// value, and a *fold* is not, so the refusal is not over-broad.
///
/// A complement's value is the complement of a literal at the *operand's*
/// width, but the reader holds it at the *scope's* width. `!0` against a `u16`
/// is `65535`; the reader held `255` and zero-extended it, and *verified*
/// `ensures: (x as u16 + !0) == 255` -- a false proof. The signed case fails
/// the same way when the literal's top bit is clear: `!128` against an `i16` is
/// `-129`, but `0x7F` sign-extends to `127`, *verifying* `== 127`. Both are
/// refused. A *fold* (`200 + 100`) is a value, not a bit pattern, and is emitted
/// at full width so it *truncates* to the operand exactly -- it must still read.
#[test]
fn an_opaque_constant_widening_is_refused_but_a_fold_is_not() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let unsigned = BTreeSet::new();
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        p.parse_or().is_ok()
    };
    // A widening that would have to guess a complement's operand-width value.
    assert!(!parses("(x as u16 + !0) == 255"), "`!0` against a `u16` is `65535`");
    assert!(!parses("(x as u16 + !0) == 65535"), "the reader cannot model it either way");
    assert!(!parses("(x as i16 + !128) == 127"), "`!128` against an `i16` is `-129`");
    // A fold is a value and still reads, even into a wider operand.
    assert!(parses("x as u16 <= 200 + 100"), "`300` is a value, not a bit pattern");
    assert!(parses("x <= 100 + 44"), "a fold that fits its operand still reads");
    // The complement at its *own* width is fine, and the literal zero-extends.
    assert!(parses("(x as i16) == 255"), "a bare literal zero-extends");
    // A *suffixed* literal keeps its own width, so the pair is not narrowed to
    // the literal's placeholder width. `128i16 as i32` is a 32-bit `128`, and
    // the bare `128` beside it must widen to meet it, not the other way round.
    assert!(parses("128i16 as i32 == 128"), "the bare literal widens to the cast width");
}

/// A *suffixed* literal is built at its own width, and a bare literal beside it
/// takes that width rather than forcing the suffixed one down to the scope's.
///
/// `128i16` is a sixteen-bit `128`; the reader sized it from the scope's names
/// (eight bits here) instead, so `0x80` was read as `-128` and a widening cast
/// sign-extended it -- *verifying* `ensures: 128i16 as i32 == -128`, which Rust
/// calls false. The true `== 128` must read, which is what fails if the pair is
/// narrowed to the literal's placeholder width.
#[test]
fn a_suffixed_literal_is_sized_from_its_suffix_not_the_scope() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let unsigned = BTreeSet::new();
    let pred = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let pr = p.parse_or().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate_pred(pr, |_| Some(0)).expect("decides")
    };
    assert!(pred("128i16 as i32 == 128"), "`128i16 as i32` is `128`");
    assert!(pred("128i16 == 128"), "the suffixed literal is its own value");
    // The false reading must not verify. It is refused rather than refuted --
    // the reader cannot model the untyped `-128` beside a 32-bit cast -- which
    // is the sound direction, so assert the *predicate* is not proved, not that
    // it parses.
    let mut p = Parser::new("128i16 as i32 == -128", &args, None, &unsigned, false);
    if let Ok(pr) = p.parse_or() {
        assert!(!smt::prove(pr).is_proved(), "`128i16 as i32` is `128`, never `-128`");
    }
}

/// A `u128`/`i128` suffix is *refused* before the range check, which would
/// otherwise shift `1u128` by 128 and panic in a debug build.
///
/// The suffix records the type's true width (128), so the range check's
/// `1u128 << w` overflows; in release the shift wraps and hands a 128-bit
/// value to `smt::word`, itself an assertion. Both literals here are small, so
/// the refusal must come from the *type*, not the value.
#[test]
fn a_u128_suffix_is_refused_before_the_range_shift() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let unsigned = BTreeSet::new();
    for text in ["0u128 == 0u128", "0i128 == 0i128", "1u128 == 1"] {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let err = p.parse_or().expect_err("a 128-bit suffix must be refused");
        let msg = format!("{err}");
        assert!(msg.contains("128") && msg.contains("64-bit"), "`{text}`: got {msg}");
    }
    // A 64-bit suffix beside a 128-bit one is still fine on its own.
    let mut p = Parser::new("1u64 == 1", &args, None, &unsigned, false);
    assert!(p.parse_or().is_ok(), "a `u64` suffix is modelled");
}

/// A *typed* constant mask keeps its type, so a pairing of the other
/// signedness is refused rather than decided -- in **both** directions.
///
/// `-1i8 & 1` is an `i8` and `1u8 & 1` is a `u8`, even though both compute the
/// small positive `1`: the mask takes the typed operand's type, and `==` never
/// coerces, so `(...) == y` against a partner of the other signedness is
/// `E0308`. Marking the constant result `Literal` hid the type and read the
/// comparison as `1 == y`. The first fix excluded only a *signed* typed operand,
/// which left the unsigned half open; both must be refused now, while the same
/// mask against a partner of its *own* signedness still reads.
#[test]
fn a_typed_constant_mask_keeps_its_type() {
    let mut args = BTreeMap::new();
    args.insert("y".to_string(), smt::var(8));
    // `y` is unsigned: a signed typed mask cannot be compared with it.
    let unsigned = BTreeSet::new();
    for text in ["(-1i8 & 1) == y", "(1i8 & 1) == y", "(-1i8 & 1) < y"] {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let err = p.parse_or().expect_err("a signed mask vs an unsigned name must be refused");
        let msg = format!("{err}");
        assert!(msg.contains("signed constant"), "`{text}`: got {msg}");
    }
    // `y` is signed: an unsigned typed mask cannot be compared with it either.
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    for text in ["(1u8 & 1) == y", "(1u8 & 1) < y"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("an unsigned mask vs a signed name must be refused");
        let msg = format!("{err}");
        assert!(msg.contains("signed constant"), "`{text}`: got {msg}");
    }
    // A mask with no *typed* operand stays untyped and may widen.
    let mut p = Parser::new("(!0 & 1) == y", &args, None, &unsigned, false);
    assert!(p.parse_or().is_ok(), "an untyped constant mask still reads");
}

/// A constant whose *type is fixed* may not meet a partner of another width,
/// while a bare literal (and a bare negation) infers its width and may.
///
/// `1i8`, `i8::MIN` and a cast carry a width of their own, so a comparison with
/// a differently-sized operand is `E0308` in Rust, and `refuse_mixed_signedness`
/// does not catch it because both operands are signed. `align_widths` used to
/// *resize* the constant instead, which erased the only evidence and let
/// `-1i8 < (x as i16)` and `1i8 == 1i16` verify. A bare literal (and `-1`, a
/// negation of one) has no width of its own -- Rust infers it -- so those must
/// still align to the other operand.
#[test]
fn a_fixed_width_constant_may_not_meet_a_partner_of_another_width() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("x".to_string());
    // A fixed-width constant (suffix or bound) against a name of another width
    // is refused, whatever the comparison.
    for text in ["(x as i16) == 1i8", "-1i8 < (x as i16)", "(x as i16) < i8::MIN", "1i8 == 1i16"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("a fixed-width mismatch must be refused");
        let msg = format!("{err}");
        assert!(msg.contains("different widths"), "`{text}`: got {msg}");
    }
    // A bare literal, and a bare negation, have no width of their own and take
    // the other operand's -- these are well-typed and must read. So does a
    // width-independent untyped constant (`!0 & 1`, which is `1` at any width).
    for text in ["(x as i16) == 1", "-1 < (x as i16)", "-1 < x", "(!0 & 1) == x"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        assert!(p.parse_or().is_ok(), "`{text}` infers its width and reads");
    }
}

/// An untyped fold whose exact result *overflows* the operand width is refused,
/// while a fold that fits still reads.
///
/// `!0 + 1` is `256` at the scope's width. Against an unsigned partner rustc
/// rejects it (`!0` is `255`, so `255 + 1` overflows), but the reader carried
/// the scope-width value and let a later resize truncate it, reading
/// `(!0 + 1) < 1u8` as `0 < 1` -- a *verified* contract for a program rustc
/// rejects. The fold's value depends on the width it is read at, so it is
/// refused. `200 + 100` is `300` at any width holding it, so it is
/// width-independent and still reads -- the control the refusal must not catch.
#[test]
fn an_untyped_fold_that_overflows_the_operand_width_is_refused() {
    let mut args = BTreeMap::new();
    args.insert("y".to_string(), smt::var(8));
    args.insert("a".to_string(), smt::var(16));
    let unsigned = BTreeSet::new();
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    for text in ["(!0 + 1) < 1u8", "(!0 + 2) == 1u8", "(!0 + 1) <= y"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("an overflowing untyped fold must be refused");
        assert!(format!("{err}").contains("width-dependent"), "`{text}`: got {err}");
    }
    // A fold that *fits* the partner's width is a value, not a width-dependent
    // bit pattern, and must still read.
    for text in ["(200 + 100) <= a", "(200 + 100) == 300"] {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        assert!(p.parse_or().is_ok(), "`{text}` fits and reads");
    }
}

/// The complement of an untyped literal is range-checked against the type it
/// meets, not merely held at the scope's width.
///
/// `!128` for an `i8` is a rustc `literal out of range for i8` error -- `128`
/// does not fit a signed eight-bit type -- even though the *complement's*
/// value `127` does. The reader built `!128` as the constant `127` and marked
/// it `Opaque`, then let the resize truncate it with no check, so `y <= !128`
/// read as `y <= 127` (`i8::MAX`) and *verified* for a program rustc rejects.
/// The operand is now checked against the type the complement meets, so this
/// is refused while `!127` (which does fit) still reads. A complement against
/// a wide enough partner (`!128` for an `i16`) is untouched.
#[test]
fn the_complement_of_an_out_of_range_literal_is_refused() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    args.insert("y".to_string(), smt::var(8));
    args.insert("b".to_string(), smt::var(16));
    // The parser is told which names are *signed*; a name it does not know is
    // unsigned. So `x` is a `u8`, `y` an `i8`, `b` an `i16`.
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    signed.insert("b".to_string());
    // `128`, `255` and a nested complement's `128` do not fit an `i8`; rustc
    // rejects each, so the reader must refuse rather than decide.
    for text in ["y <= (!128)", "y <= (!255)", "y <= (!!128)", "y <= (!(64 + 64))"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("an out-of-range complement must be refused");
        let msg = format!("{err}");
        // Either the complement's own operand check or the per-literal range
        // check may be the one that fires (the fold `64 + 64` is refused for
        // its own `128`); both are the refusal this test is about.
        assert!(msg.contains("complement") || msg.contains("does not fit"), "`{text}`: got {msg}");
    }
    // A complement whose operand *fits* the type it meets still reads, so the
    // refusal is drawn at the range, not at `!`.
    for text in ["y <= (!127)", "x <= (!255)", "x <= (!0)", "b <= (!128)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` fits the operand type and reads: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
}

/// Every literal and every constant `+ - *` intermediate is range-checked
/// against the type the expression meets, not only the fold's value.
///
/// The reader folds a constant expression to a single value, and used to
/// range-check only that value. So `2 & 128` for an `i8` -- a rustc `literal
/// out of range` error, since the `128` does not fit -- was read as `0` and
/// *decided*, and `128 - 63` -- also rejected for its `128`, although its value
/// `65` fits -- likewise. The envelope of the literals underneath the fold is
/// what closes this, so both are refused.
#[test]
fn a_literal_inside_a_constant_fold_is_range_checked_too() {
    let mut args = BTreeMap::new();
    args.insert("y".to_string(), smt::var(8));
    args.insert("x".to_string(), smt::var(8));
    args.insert("a".to_string(), smt::var(16));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    // Each is a rustc `literal out of range` error for the type it meets, so
    // the reader refuses rather than decides on a program rustc rejects.
    for text in [
        "y == (200 & 200)",
        "y == (2 & 128)",
        "y == (100 + 100)",
        "y == ((100 + 100) & 0)",
        "y == (128 - 63)",
        "y == (200 | 0)",
        "y <= (2 & 128)",
    ] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("an out-of-range literal must be refused");
        assert!(format!("{err}").contains("does not fit"), "`{text}`: got {err}");
    }
    // The same value is fine where the literal *does* fit: `200 & 200` is a
    // `u8` expression, and `-128` is the one bare literal a unary `-` may
    // rescue for an `i8` (the negated value is checked, not the magnitude).
    for text in ["x == (200 & 200)", "x == (255 & 255)", "y == -128", "y == (-128)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        assert!(p.parse_or().is_ok(), "`{text}` fits the type it meets and reads");
    }
    // A literal inside a fold is *not* rescued by a surrounding `-`:
    // `-(128 - 63)` is rejected for its inner `128`, unlike `-(128)`.
    for text in ["y == -(128 - 63)", "y == -(-128)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        assert!(p.parse_or().is_err(), "`{text}` has an out-of-range literal and must be refused");
    }
}

/// A constant fold that mixes an *untyped* complement with a plain operand is
/// refused when its value depends on the signedness Rust infers for it.
///
/// A complement has no signedness of its own -- it takes the one the type it
/// meets gives it -- and the reader guesses it from the other operand. When no
/// operand fixes a sign, the guess can disagree with the reading the fold
/// finally gets, and the value, and whether it overflows at all, change with
/// it. `!127 - 63` is `128 - 63 = 65` unsigned but `i8::MIN - 63`, a rustc
/// overflow, signed: the reader decided `65` for a program rustc rejects.
/// `!127 * 2` is the same shape, and `!100 * -0` is `E0277` for a `u16` (the
/// negation is legal only at a signed type). Each is refused.
#[test]
fn a_sign_ambiguous_untyped_fold_is_refused() {
    // The scope holds only eight-bit names, so a complement is held at eight
    // bits too and the fold `!127 - 63` is the signed-overflow shape.
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    for text in ["y == ((!127) - 63)", "x == ((!127) - 63)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("a sign-ambiguous fold must be refused");
        assert!(format!("{err}").contains("sign-ambiguous"), "`{text}`: got {err}");
    }
    // At eight bits the two readings of `(!0) - 1` (`254` unsigned, `-2` signed)
    // both fit, so it is *not* ambiguous and still reads against a `u8`.
    {
        let text = "x == ((!0) - 1)";
        let mut p = Parser::new(text, &args, None, &signed, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` agrees under both readings and reads: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
    // A negated bare literal beside an untyped complement is `E0277` when the
    // fold meets an unsigned type, so it is refused. The scope has a sixteen-bit
    // name to give the fold that width.
    let mut args = BTreeMap::new();
    args.insert("a".to_string(), smt::var(16));
    let unsigned = BTreeSet::new();
    let mut p = Parser::new("a == ((!100) * (-0))", &args, None, &unsigned, false);
    let err = p.parse_or().expect_err("a negated literal beside a complement is refused");
    assert!(format!("{err}").contains("sign-ambiguous"), "`a == ((!100) * (-0))`: got {err}");
    // The controls at sixteen bits: the same fold where neither reading
    // overflows still reads.
    for text in ["a == ((!127) - 63)", "a == ((!0) * 0)"] {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` agrees under both readings and reads: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
}

/// The written magnitude of a suffixed literal is what Rust range-checks, not
/// the two's-complement value it denotes.
///
/// `128i8` alone is a `literal out of range for i8` error, and only `-128i8`
/// is legal, because the negation is what meets the type. Recording the signed
/// value (`-128`) made the negation add `+128` to the envelope and refuse the
/// valid `-128i8`; it also made the positive `128i8`, which rustc rejects, read
/// as the in-range `-128`. Both are pinned here, with the same shape at sixteen
/// bits.
#[test]
fn a_suffixed_minimum_literal_is_checked_as_written() {
    let mut args = BTreeMap::new();
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    // `-128i8` is legal (`i8::MIN`) and must read.
    for text in ["y == -128i8", "y == -(128i8)", "y == i8::MIN"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` is legal and must read: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
    // A positive use of the magnitude, and a double negation, are errors.
    for text in ["y == 128i8", "y == -(-128i8)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("an out-of-range magnitude is refused");
        let msg = format!("{err}");
        assert!(
            msg.contains("does not fit") || msg.contains("out of range"),
            "`{text}`: got {msg}"
        );
    }
    // The same at sixteen bits, where the minimum is `-32768i16`.
    let mut args = BTreeMap::new();
    args.insert("b".to_string(), smt::var(16));
    let mut signed = BTreeSet::new();
    signed.insert("b".to_string());
    for text in ["b == -32768i16", "b == -(32768i16)", "b == i16::MIN"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` is legal and must read: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
    let mut p = Parser::new("b == 32768i16", &args, None, &signed, false);
    assert!(p.parse_or().is_err(), "`32768i16` alone is out of range for an `i16`");
}

/// A complement's operand literals are range-checked where the complement is
/// read, but they must not leak onto an unrelated literal that shares the
/// complement's *value* term.
///
/// At eight bits `!128` is the constant `127`, so it is hash-consed with a
/// separately written bare `127`. Recording the operand's envelope (`128`) in
/// the global term-keyed map attached it to that innocent `127`, and
/// `x == !128 && y == 127` for a `u8` and an `i8` -- both valid Rust -- was
/// skipped. The envelope now travels in the `Opaque` payload, so the bare
/// literal is untouched while `!128` against an `i8` is still refused.
#[test]
fn a_complement_operand_does_not_pollute_a_bare_literal() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    // Both conjuncts are valid Rust; the reader must read the whole contract.
    for text in ["x == !128 && y == 127", "y == 127 && x == !128", "x == !0 && y == 127"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` is valid Rust and must read: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
    // The complement against an `i8` is still a `literal out of range` error.
    for text in ["y == !128", "y <= (!128)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let err = p.parse_or().expect_err("`!128` for an `i8` is out of range");
        let msg = format!("{err}");
        assert!(msg.contains("complement") || msg.contains("does not fit"), "`{text}`: got {msg}");
    }
    // The refusal survives a unary `-` around the complement: the envelope must
    // travel through the negation, which is a *value* and cannot carry it in the
    // sign. `-!128` for an `i8` is a rustc error for the same operand `128`.
    let mut p = Parser::new("y <= (-(!128))", &args, None, &signed, false);
    let err = p.parse_or().expect_err("`-!128` for an `i8` is out of range");
    let msg = format!("{err}");
    assert!(
        msg.contains("complement") || msg.contains("does not fit"),
        "`y <= (-(!128))`: got {msg}"
    );
}

/// A nested complement whose operand is a *fold* keeps every literal underneath
/// it, and a named bound does not inherit a literal's envelope.
///
/// Two follow-ups to the envelope work. First, `!(!1 - 200)` for an `i8` is a
/// rustc error for the `200`: the inner complement `!1` carries `(1, 1)` in its
/// sign and the fold `!1 - 200` records `200` on its own term, so the outer
/// complement must *union* the two -- taking the inherited envelope alone
/// dropped the `200` and the reader decided a contract rustc rejects. Second,
/// `i8::MIN` and a bare or suffixed `128` are the same eight-bit constant and
/// hash-cons to one term, so a term-keyed envelope recorded for the literal
/// (`128i8` records the out-of-range `128`) was read back as the *bound's* and
/// skipped a valid `y == -128i8 && y == i8::MIN`; the bound is now its own term.
#[test]
fn a_nested_complement_keeps_the_fold_and_a_bound_keeps_its_own_fit() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    // The fold's `200` survives the outer complement, so the shape is refused
    // (the exact wording varies: an out-of-range complement operand, or an
    // unsigned fold that underflows -- both are rustc rejections).
    for text in ["y == !(!1 - 200)", "y == !(200 - !1)", "y == !(128 - 63)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        assert!(p.parse_or().is_err(), "`{text}` is a rustc range error and must be refused");
    }
    // The named bound is valid in either conjunct order, and beside a bare
    // `128` on an unsigned name it does not inherit the literal's envelope.
    for text in [
        "y == -128i8 && y == i8::MIN",
        "y == i8::MIN && y == -128i8",
        "x == 128 && y == i8::MIN",
        "y == i8::MIN && x == 128",
        "y == i8::MIN && y == 127",
    ] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` is valid Rust and must read: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
}

/// A shift of an *untyped* constant is refused when it is only valid at the
/// scope's width, not at every width the result could be read at.
///
/// `255 >> 8` looks fine at the scope's width (32, from the `u32` name in
/// scope), but the operand has no type of its own: Rust infers its width from
/// where the shift is read, and against a `u8` partner `255` is a `u8` and a
/// shift by its own width is a compile error. The reader verified
/// `255 >> 8 <= x` for a `u8` `x` on a program rustc rejects. `(255 >> 1) >= y`
/// for an `i8` `y` failed the same way, with `255` a rustc `literal out of
/// range`. The amount must be below the *narrowest* width, and a literal
/// operand must fit an 8-bit signed value, or the shift is refused. A shift of
/// a *typed* name (`x >> 1`) is unaffected: its width is known.
#[test]
fn a_shift_of_an_untyped_constant_is_refused_when_it_needs_a_wider_operand() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    args.insert("y".to_string(), smt::var(8));
    args.insert("a".to_string(), smt::var(16));
    args.insert("c".to_string(), smt::var(32));
    let mut unsigned = BTreeSet::new();
    unsigned.insert("x".to_string());
    unsigned.insert("a".to_string());
    unsigned.insert("c".to_string());
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    // The scope's width is 32, so the amount passes the old scope-width check
    // and the operand passes the old (absent) range check; both are refused.
    for text in [
        "(255 >> 8) <= x",
        "(255 >> 16) <= a",
        "(!0 << 8) <= x",
        "(1 >> 16) <= a",
        "(255 >> 1) >= y",
    ] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        assert!(
            p.parse_or().is_err(),
            "`{text}` is only valid at the scope's width and must be refused"
        );
    }
    // A shift of a *typed* name has a known width and still reads; so does a
    // constant shift whose amount is below the narrowest width and whose
    // operand fits an 8-bit signed value (`1 << 4` is `16` at any width).
    for text in
        ["(x >> 1) == 0", "(a << 2) <= a", "(1 << 4) <= x", "(1 >> 1) <= x", "(2 << 2) <= a"]
    {
        let mut p = Parser::new(text, &args, None, &signed, false);
        assert!(p.parse_or().is_ok(), "`{text}` has a known width and reads");
    }
}

/// A shift *amount* is a value of its own type, so its bare literals are
/// evaluated at Rust's `i32` (32 bits), not at the shifted operand's width.
///
/// `x >> (2 << 7)` for a `u8` `x` is a rustc error: the amount `2 << 7` is an
/// `i32` and is `256`, and a shift by 256 overflows. Sizing the amount's
/// literals to the eight-bit scope instead made `2 << 7` wrap to `0`, so the
/// shift read as `x >> 0` and the reader *decided* `x >> (2 << 7) == 0` --
/// false at `x == 0` -- on a program rustc rejects. The floor makes the fold
/// agree with rustc, so the wrapped amount never appears and the shift is
/// refused for the amount it really is.
#[test]
fn a_shift_amount_is_evaluated_at_its_own_width_not_the_operands() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let mut unsigned = BTreeSet::new();
    unsigned.insert("x".to_string());
    // Each amount is `256` (or wraps through one) at `i32`; every one is a
    // rustc overflow and must be refused rather than folded to a small count.
    for text in ["x >> (2 << 7) == 0", "x >> (2 << 6) == 0"] {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        assert!(
            p.parse_or().is_err(),
            "`{text}` overflows at the amount's own `i32` width and must be refused"
        );
    }
    // Amounts that fit `i32` and are below the operand width still read.
    for text in
        ["(x >> (1 + 1)) == 0", "(x >> (2 * 2)) == 0", "(x >> (8 - 1)) == 0", "(x >> 7) == 0"]
    {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        assert!(p.parse_or().is_ok(), "`{text}` has an in-range amount and reads");
    }
}

/// A typed operand *inside* the amount fixes the amount's type, so the
/// amount's bare literals must be built at that width, not at a blind `i32`.
///
/// `x >> (1u8 + (2 << 7))` for a `u8` `x` is valid Rust: the suffixed `1u8`
/// makes the amount a `u8`, so `2 << 7` is `0u8` and the amount is `1u8`. The
/// earlier reader floored the amount's literals at a flat 32 bits, built
/// `2 << 7` as `256`, and *refused* the shift -- a false refusal on a program
/// rustc accepts. The floor now comes from the amount's own inferred width.
///
/// The negative cases pin the other direction, because the fix must not accept
/// a program rustc rejects: an amount with *no* typed operand is still `i32`
/// (`2 << 7` is `256`, an overflow), a nested shift's amount suffix does not fix
/// the outer amount's type (`2 << 7u8` is still the `i32` `256`), a typed
/// operand outside the amount cannot narrow it (`x >> 300`), and two typed
/// operands of different widths are a type error.
#[test]
fn a_typed_amount_operand_fixes_the_amounts_width() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let mut unsigned = BTreeSet::new();
    unsigned.insert("x".to_string());

    let mut p = Parser::new("(x >> (1u8 + (2 << 7))) == 0", &args, None, &unsigned, false);
    let pred = p.parse_or().expect("`x >> (1u8 + (2 << 7))` is valid Rust and must read");
    assert!(smt::evaluate_pred(pred, |_| Some(0)).unwrap(), "0 >> 1 == 0");
    assert!(!smt::evaluate_pred(pred, |_| Some(2)).unwrap(), "2 >> 1 == 1 != 0");

    for text in [
        // No typed operand: the amount is `i32` `2 << 7` = `256`, an overflow.
        "x >> (2 << 7) == 0",
        // `1u16 + (2 << 7)` is `257` at `u16`, an overflow.
        "x >> (1u16 + (2 << 7)) == 0",
        // `1 + (2 << 7)` is `257` at `i32`, an overflow.
        "x >> (1 + (2 << 7)) == 0",
        // The `u8` suffix is in the *nested* shift's amount, so the outer amount
        // stays the `i32` `2 << 7u8` = `256`, an overflow.
        "x >> (2 << 7u8) == 0",
        // A typed operand outside the amount cannot narrow it: `300` stays `300`.
        "(x >> 300) == 2u8",
        "(x >> 300) == 2",
        // Two typed operands of different widths are a type error.
        "(x >> (1u8 + 1u16)) == 0",
        "(x >> (1u8 + 1i8)) == 0",
        // A cast fixes the amount's type and overrides what it casts:
        // `(1u8) as u16 + (2 << 7)` is `1u16 + 128u16` = `257u16`, an overflow.
        "x >> ((1u8) as u16 + (2 << 7)) == 0",
        "x >> (1u8 as u16 + (2 << 7)) == 0",
        // The width-dependent untyped folds were already refused and must stay so.
        "(!0 + 1) < 1u8",
        "(!0 + 2) == 1u8",
    ] {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        assert!(p.parse_or().is_err(), "`{text}` is a rustc error and must be refused");
    }
}

/// The provisional unsigned value of a fold that touched a complement must not
/// be range-checked as if it were a written literal.
///
/// `y == !(!1 + 1)` for an `i8` `y` is valid Rust: `!1 + 1` is `-1` at `i8`, and
/// `!(-1)` is `0`, so the contract is `y == 0`. The reader evaluates the fold
/// unsigned (`255`) because its type is not known until it meets the `i8`, and
/// range-checking that *guess* refused the contract though no `255` is written.
/// An `Opaque` fold now records only its operands' envelopes, so the guess is
/// not checked -- while a genuine literal under the fold still is.
#[test]
fn an_opaque_folds_provisional_value_is_not_range_checked() {
    let mut args = BTreeMap::new();
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());

    let mut p = Parser::new("y == !(!1 + 1)", &args, None, &signed, true);
    let pred = p.parse_or().expect("`y == !(!1 + 1)` is valid Rust and must read");
    assert!(smt::evaluate_pred(pred, |_| Some(0)).unwrap(), "y == 0 reads true at 0");
    assert!(!smt::evaluate_pred(pred, |_| Some(1)).unwrap(), "y == 0 reads false at 1");

    // A literal *under* the fold is still range-checked against the type the
    // complement meets: `!128` is an `i8` range error even though `!128` is
    // `127`, so `y == !128` must be refused.
    let mut p = Parser::new("y == !128", &args, None, &signed, true);
    assert!(p.parse_or().is_err(), "`!128` meets an `i8` and must be refused");
}

/// A deeply nested amount must not exhaust the stack, because the parser
/// recurses once per level and calls `smt::evaluate` (via `const_value`) at
/// every level.
///
/// `evaluate` owns a 12 KiB [`EvalMemo`] as a stack local. When the optimiser
/// inlined it into the recursive parser, every level cost 12 KiB of stack and a
/// two-level amount already aborted on the 2 MiB a test thread gets. The fix is
/// `#[inline(never)]` on `evaluate`; this test is the gate on it, because it runs
/// on the *default* stack and reverting the attribute re-inflates the frames.
///
/// The nesting is far deeper than the corpus needs (40 levels against the
/// corpus's 2), so the test fails on a regression by a wide margin rather than
/// by a hair -- a frame that is merely large should be caught here, not at the
/// exact depth some other test happens to use. The amounts stay small enough to
/// fit the operand so the *only* thing under test is the stack cost.
#[test]
fn a_deeply_nested_amount_does_not_exhaust_the_stack() {
    let mut args = BTreeMap::new();
    // A 64-bit operand, so the nested amount (which sums to 40) is below the
    // operand width and the *only* thing the test exercises is the stack cost.
    args.insert("x".to_string(), smt::var(64));
    let mut unsigned = BTreeSet::new();
    unsigned.insert("x".to_string());
    // `(1 + (1 + (1 + ... )))`, 40 deep, as a shift amount.
    let mut amount = String::from("1");
    for _ in 0..40 {
        amount = format!("(1 + {amount})");
    }
    let text = format!("(x >> {amount}) == 0");
    let mut p = Parser::new(&text, &args, None, &unsigned, false);
    assert!(
        p.parse_or().is_ok(),
        "a 40-level nested amount fits the operand and must read without exhausting the stack"
    );
}

/// Negating a signed constant at its own type is checked against the *value*,
/// not the written magnitude, so `-(i8::MIN)` and `-(3 << 7)` are refused.
///
/// `i8::MIN` is the bit pattern `128` and the value `-128`. The reader's
/// magnitude check reads the bit pattern, which is the same `128` that the
/// legal literal `128i8` has, so it passed and the negation was recorded as
/// the in-range `-128` -- and the reader *decided* `y == -(i8::MIN)` on a
/// program rustc rejects with `attempt to negate i8::MIN, which would
/// overflow`. `3 << 7` at eight bits wraps to the same bit pattern, so
/// `-(3 << 7)` was decided too. Only a pristine literal is exempt, because
/// there the negation is what makes the magnitude legal (`-128i8` reads).
#[test]
fn negating_a_signed_constant_is_checked_as_its_value() {
    let mut args = BTreeMap::new();
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    for text in [
        "y == -(i8::MIN)",
        "y == -(3 << 7)",
        "y == -(1 << 7)",
        "y <= (-(i8::MIN))",
        "y == -(-128i8)",
    ] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        assert!(
            p.parse_or().is_err(),
            "`{text}` negates a constant out of range at its own type and must be refused"
        );
    }
    // A pristine literal, the bound's maximum, and a plain negation read.
    for text in ["y == -128i8", "y == -(128i8)", "y == i8::MIN", "y == -(i8::MAX)", "y == -(127)"] {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let r = p.parse_or();
        assert!(
            r.is_ok(),
            "`{text}` is legal and must read: {:?}",
            r.err().map(|e| format!("{e}"))
        );
    }
}

/// A typed constant mask against a partner of its *own* signedness reads.
#[test]

fn a_typed_constant_mask_with_a_same_signedness_partner_reads() {
    let mut args = BTreeMap::new();
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    let mut p = Parser::new("(-1i8 & 1) == y", &args, None, &signed, false);
    let pr = p.parse_or().expect("a signed mask vs a signed name reads");
    p.expect_end().expect("no trailing tokens");
    // `-1i8 & 1` is `1`, so the predicate holds only at `y == 1`.
    assert!(smt::evaluate_pred(pr, |_| Some(1)).expect("decides"), "`1 == 1`");
    assert!(!smt::evaluate_pred(pr, |_| Some(0)).expect("decides"), "`1 == 0` is false");
    // The unsigned direction reads against an unsigned name.
    let unsigned = BTreeSet::new();
    let mut p = Parser::new("(1u8 & 1) == y", &args, None, &unsigned, false);
    let pr = p.parse_or().expect("an unsigned mask vs an unsigned name reads");
    p.expect_end().expect("no trailing tokens");
    assert!(smt::evaluate_pred(pr, |_| Some(1)).expect("decides"), "`1 == 1`");
    assert!(!smt::evaluate_pred(pr, |_| Some(0)).expect("decides"), "`1 == 0` is false");
}

/// Unary `-` binds *tighter* than `as`, so `-x as u8` is `(-x) as u8` and its
/// type is `u8` — unsigned — not the signed `-(x as u8)`.
///
/// The values agree (negation and truncation commute), so the flag is what
/// separates the readings, and the flag is what the operators and comparisons
/// read. Getting it backwards made `-x as u8 > 127` unsatisfiable — an `i8` is
/// never `> 127` — which reported a verifiable function as *vacuous*. Rust
/// rejects `-x as u8` for an unsigned `x` with "cannot apply unary operator
/// `-`", which is the language telling you the negation happens on `x` before
/// the cast, not on the cast's result. So the operand here is a *signed* `x`
/// (the only spelling rustc accepts for a negation), and the unsigned `x` case
/// is asserted as a refusal below.
#[test]
fn a_negation_binds_tighter_than_a_cast() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::word(0, 8));
    let mut signed = BTreeSet::new();
    signed.insert("x".to_string());
    let parse = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let (v, sgn) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        (v, sgn)
    };
    // `(-x) as u8` is unsigned; `-(x as u8)` would be signed.
    let (_, sgn) = parse("-x as u8");
    assert!(!sgn.eval(), "`-x as u8` is `(-x) as u8`, an unsigned type");
    // The cast target decides the width, whichever way the negation is read,
    // so the value of the negation is not where the two readings differ.
    let (v, _) = parse("-x as u8");
    assert_eq!(smt::bits(v), 8, "the cast target is the width");
    // A cast *after* a parenthesized negation is the same thing, and is what
    // the explicit spelling looks like.
    let (_, sgn) = parse("(-x) as u8");
    assert!(!sgn.eval(), "`(-x) as u8` is unsigned too");
    // A negation with no cast is still signed, or the fix above would have
    // undone the previous one.
    let (_, sgn) = parse("-x");
    assert!(sgn.eval(), "a negation with no cast is signed");
    // A negation of an *unsigned* name is a rustc error (`E0600`), so it is
    // refused rather than decided.
    let unsigned = BTreeSet::new();
    let mut p = Parser::new("-x", &args, None, &unsigned, false);
    assert!(p.parse_expr().is_err(), "`-x` for a `u8` does not compile");
}

/// Unary `!` on a value is *bitwise* NOT and binds *tighter* than `==`, so
/// `!x == 5` is `(!x) == 5`, not `!(x == 5)`.
///
/// The parser handled `!` only at the *predicate* level, so `!x == 5` was read
/// as the predicate `!(x == 5)` — `x != 5` — where Rust means `x == 250` for a
/// `u8`. That is a different predicate, so it is a *wrong verdict*, not a
/// refusal, and a bare `!x` was not readable at all. The fix splits the two:
/// `bang_is_predicate` decides which reading applies, a predicate `!` stays at
/// `parse_cmp`, and a value `!` is a prefix at `parse_neg` (bitwise NOT, the
/// same term `mir/exec.rs` builds for `UnOp::Not`).
#[test]
fn a_bang_on_a_value_is_bitwise_not_and_binds_tight() {
    let mut args = BTreeMap::new();
    // A real variable, so the assignment below is what `x` reads.
    args.insert("x".to_string(), smt::var(8));
    let unsigned = BTreeSet::new();
    let eval_const = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, _) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate(v, |_| None).expect("a constant")
    };
    // The value of an expression under an assignment to `x`.
    let eval_at = |text: &str, x: u64| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, _) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate(v, |_| Some(x)).expect("decides")
    };
    // The expression as a *predicate*, so a comparison is decided as a whole.
    let pred = |text: &str, x: u64| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let pr = p.parse_or().expect("parses as a predicate");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate_pred(pr, |_| Some(x)).expect("decides")
    };
    // `!0` is `255` at 8 bits: bitwise NOT, not a boolean.
    assert_eq!(eval_const("!0"), 0xFF, "`!` on a value is bitwise NOT");
    // `!!0` is `0`: the complement of the complement.
    assert_eq!(eval_const("!!0"), 0, "a double `!` is the identity");
    // `!1 + 1` is `(!1) + 1` = `254 + 1` = `255`. Read at the predicate level
    // it would not even parse as arithmetic.
    assert_eq!(eval_const("!1 + 1"), 0xFF, "`!` binds tighter than `+`");
    // `0 & !1` is `0 & 254` = `0`; the prefix applies to the literal `1`.
    assert_eq!(eval_const("0 & !1"), 0, "`!` applies to the operand, not the `&`");
    assert_eq!(eval_at("!x", 0), 0xFF, "a bare `!x` reads, and is bitwise");
    assert_eq!(eval_at("!x", 250), 5, "`!250` is `5` at 8 bits");
    // `!x & 1` is `(!x) & 1`; at `x == 0` that is `255 & 1 == 1`. If `&` bound
    // first the value would be `!(0 & 1) == 254`, so this separates the two.
    assert_eq!(eval_at("!x & 1", 0), 1, "`!` binds tighter than `&`");

    // `!x == 5` is decided at the *predicate* level, so assert the predicate
    // itself: `(!x) == 5` holds at `x == 250` and not at `x == 5`, which is the
    // opposite of what `!(x == 5)` would say.
    assert!(pred("!x == 5", 250), "`!x == 5` is `(!x) == 5`: true at 250");
    assert!(!pred("!x == 5", 5), "`!x == 5` is `(!x) == 5`: false at 5");
    // `!(x == 5)` is the predicate reading, and must still negate: false at 5
    // (the comparison holds, so its negation does not), true at 250.
    assert!(!pred("!(x == 5)", 5), "`!(x == 5)` is `x != 5`: false at 5");
    assert!(pred("!(x == 5)", 250), "`!(x == 5)` is `x != 5`: true at 250");
    // `!(x + 1)` holds *arithmetic*, so `!` is the value form here even though a
    // `(` follows: `!` is bitwise NOT, and `!(x + 1) == 5` is `(!(x + 1)) == 5`,
    // which holds at `x == 249` and not at `x == 5`. This is the case that
    // separates `bang_is_predicate`'s lookahead from "a `(` follows".
    assert!(pred("!(x + 1) == 5", 249), "`!(x + 1)` is `(!(x + 1))`, a value");
    assert!(!pred("!(x + 1) == 5", 5), "`!(x + 1)` is not a predicate negation");
}

/// A shift amount or a divisor may be a *constant expression*, and the reader
/// must fold it before asking whether it is constant or zero.
///
/// `const_of` answers "is this node a literal", which is the wrong question for
/// both: `x >> 1 + 1` folds to `x >> 2` (constant, so the shift is fine), and
/// `x % (1 - 1)` folds to `x % 0` (zero, so it must be refused). Asking the
/// literal question misclassified the first as symbolic -- a barrel shifter in
/// the body, an undecided query -- and let the second past the zero guard, so
/// the reader built `srem(x, 0)` and returned a *definite verdict* from an
/// undefined operation. `const_value` folds instead, which is what both want.
#[test]
fn a_constant_expression_is_folded_before_it_is_classified() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    args.insert("y".to_string(), smt::var(8));
    let unsigned = BTreeSet::new();
    let parse = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, _) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        v
    };
    // A folded shift amount is a constant shift: `x >> 1 + 1` is `x >> 2`.
    let folded = parse("x >> 1 + 1");
    let literal = parse("x >> 2");
    assert_eq!(smt::evaluate(folded, |_| Some(8)), Some(2));
    assert_eq!(
        smt::evaluate(folded, |_| Some(8)),
        smt::evaluate(literal, |_| Some(8)),
        "`x >> 1 + 1` must read as `x >> 2`"
    );
    // A *symbolic* amount is still refused, not modelled as a barrel shifter.
    let mut p = Parser::new("x >> y", &args, None, &unsigned, false);
    assert!(p.parse_expr().is_err(), "a symbolic shift amount is refused");
    // A divisor of constant zero is refused however it is spelled.
    let mut p = Parser::new("x % (1 - 1)", &args, None, &unsigned, false);
    assert!(p.parse_expr().is_err(), "a folded zero divisor is refused");
    // A constant, non-zero divisor folds and reads: `4 / (1 + 1)` is `2`.
    assert_eq!(smt::evaluate(parse("x / (1 + 1)"), |_| Some(4)), Some(2));
}

/// A character literal is read as its Unicode scalar value, and one that is not
/// an exact scalar value is refused.
///
/// `'0'` is the everyday way a contract names a byte, and it must read as `0x30`
/// at width 32. The escapes (`'\n'`, `'\u{...}'`, `'\\'`, `'\''`, `'\xNN'`) are
/// read; a multi-character literal, an unknown escape and an unterminated
/// literal are refused, because a guessed value in a contract is a false proof.
#[test]
fn a_char_literal_is_read_as_its_scalar_value_or_refused() {
    let mut args = BTreeMap::new();
    args.insert("c".to_string(), smt::var(32));
    let unsigned = BTreeSet::new();
    let val = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, _) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate(v, |_| None).expect("a constant")
    };
    let refuses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        p.parse_expr().is_err() || p.expect_end().is_err()
    };
    assert_eq!(val("'0'"), 0x30, "`'0'` is 48");
    assert_eq!(val("'A'"), 65);
    assert_eq!(val("'\\n'"), 0x0a, "a newline escape");
    assert_eq!(val("'\\t'"), 0x09);
    assert_eq!(val("'\\\\'"), 0x5c, "a backslash escape");
    assert_eq!(val("'\\''"), 0x27, "an escaped quote");
    assert_eq!(val("'\\x41'"), 0x41, "a byte escape");
    assert_eq!(val("'\\u{1F600}'"), 0x1F600, "a Unicode escape");
    assert_eq!(val("'\u{130}'"), 0x130, "a literal non-ASCII char");
    // Refusals, never a guessed value.
    assert!(refuses("'ab'"), "a multi-character literal is refused");
    assert!(refuses("'\\q'"), "an unknown escape is refused");
    assert!(refuses("'a"), "an unterminated literal is refused");
    assert!(refuses("''"), "an empty literal is refused");
    assert!(refuses("'\\u{110000}'"), "past the Unicode range is refused");
}

/// A `char` literal is *typed*: it does not resize to meet a narrower operand,
/// so `'0' == 0u8` is refused exactly as rustc's `E0308` rejects it.
///
/// The literal is built at width 32, and `Sign::Unsigned` does not adapt, so
/// `align_widths` sees a width mismatch and refuses. A `char` compared against a
/// `char` (both 32 bits) still reads, so the refusal is about the *mismatch*, not
/// about `char` itself.
#[test]
fn a_char_literal_does_not_resize_to_a_narrower_operand() {
    let mut args = BTreeMap::new();
    args.insert("b".to_string(), smt::var(8));
    args.insert("c".to_string(), smt::var(32));
    let unsigned = BTreeSet::new();
    // A comparison is a *predicate*, so the entry point is `parse_cmp`.
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        p.parse_cmp().is_ok() && p.expect_end().is_ok()
    };
    assert!(parses("c == '0'"), "two `char`s compare");
    assert!(!parses("b == '0'"), "`'0' == 0u8` is `E0308`, so it is refused");
}

/// A radix literal is read at its *radix*, and one that is not an exact
/// integer is refused rather than truncated.
///
/// Every literal used to be read as decimal: the digit run stopped at the `x`
/// of `0xFF` and the rest was skipped as a type suffix, so the value was `0`.
/// That is a wrong *value*, and a wrong value in a precondition is a false
/// proof -- `requires: x == 0xFF` became `x == 0`, and `ensures: ret == 0` was
/// "proved" for a function returning `255`. Reading at the radix fixes the
/// value; refusing the malformed shapes (`0b12`, `0o9`, `0xg`, `0xFFg`, past
/// `u64`) keeps the fix from trading one silent number for another.
#[test]
fn a_radix_literal_is_read_at_its_radix_or_refused() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(16));
    let unsigned = BTreeSet::new();
    let val = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        let (v, _) = p.parse_expr().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate(v, |_| None).expect("a constant")
    };
    let refuses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &unsigned, false);
        p.parse_expr().is_err() || p.expect_end().is_err()
    };
    // Each radix reads at its own radix, not decimal.
    assert_eq!(val("0xFF"), 255, "`0xFF` is 255, not 0");
    assert_eq!(val("0x10"), 16, "`0x10` is 16, not 0");
    assert_eq!(val("0b1010"), 10, "`0b1010` is 10, not 0");
    assert_eq!(val("0o17"), 15, "`0o17` is 15, not 0");
    assert_eq!(val("0xFFFF"), 65535);
    // Underscores are separators in any radix, and a type suffix is dropped.
    assert_eq!(val("0xFF_FF"), 65535);
    assert_eq!(val("1_000"), 1000);
    assert_eq!(val("0xFFu8"), 255);
    assert_eq!(val("100_"), 100, "a trailing `_` is a separator");
    // A malformed literal is refused, never partially read.
    assert!(refuses("0b12"), "`0b12` has a non-binary digit");
    assert!(refuses("0o9"), "`0o9` has a non-octal digit");
    assert!(refuses("0xg"), "`0xg` has no hex digits");
    assert!(refuses("0xFFg"), "`0xFFg` has an unknown suffix");
    assert!(refuses("18446744073709551616"), "past `u64` is refused");
}

/// A literal that does not fit the operand's *signed* width is refused, even
/// though its bit pattern does.
///
/// `128` for an `i8` is `0x80`, which is exactly the bit pattern of `-128`, so
/// a reader that only asks "does this fit in eight *unsigned* bits?" accepts it
/// and reads `x <= 128` as `x <= -128`. rustc rejects `x <= 128` for an `i8`
/// ("literal out of range for `i8`"), and the wrong reading is a false proof:
/// `requires: x <= 128` with `ensures: x != 127` *held*. The `i8::MIN` bound
/// shares the bit pattern and must still be accepted, which is why the fix
/// distinguishes a non-negative literal from a signed constant rather than
/// refusing every `0x80`.
#[test]
fn an_out_of_range_literal_is_refused_at_the_operand_width() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("x".to_string());
    // A whole *predicate*, so the comparison and its width alignment run.
    let reads = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        let pr = p.parse_or().expect("parses");
        p.expect_end().expect("no trailing tokens");
        smt::evaluate_pred(pr, |_| Some(0))
    };
    // `x <= 128` and `x >= -129` are both Rust errors for an `i8`, so they are
    // refused, not read as `x <= -128` / `x >= 127`.
    let mut p = Parser::new("x <= 128", &args, None, &signed, false);
    assert!(p.parse_or().is_err(), "`x <= 128` must be refused for an `i8`");
    let mut p = Parser::new("x >= -129", &args, None, &signed, false);
    assert!(p.parse_or().is_err(), "`x >= -129` must be refused for an `i8`");
    // The boundaries that *do* fit still read, and mean what they say.
    assert_eq!(reads("x <= 127"), Some(true), "127 is i8::MAX");
    assert_eq!(reads("x >= -128"), Some(true), "-128 is i8::MIN");
    let mut p = Parser::new("x == 128", &args, None, &signed, false);
    assert!(p.parse_or().is_err(), "`x == 128` is refused too");
    // Two *constants* have no typed name to take a width from, but the fit
    // check still runs: `128 <= i8::MAX` is a `literal out of range` error, and
    // reading `128` as `0x80` made it `-128 <= 127` -- always true. The in-range
    // counterpart and the named bound both still read.
    let mut p = Parser::new("128 <= i8::MAX", &args, None, &signed, false);
    assert!(
        p.parse_or().is_err(),
        "`128 <= i8::MAX` must be refused (literal out of range for `i8`)"
    );
    let mut p = Parser::new("127 <= i8::MAX", &args, None, &signed, false);
    assert!(p.parse_or().is_ok(), "`127 <= i8::MAX` is well-typed and must read");
    let mut p = Parser::new("i8::MIN <= i8::MAX", &args, None, &signed, false);
    assert!(p.parse_or().is_ok(), "`i8::MIN <= i8::MAX` must read");
}

/// A constant *arithmetic* expression is folded exactly, so one that overflows
/// its operand width is refused rather than wrapping to a wrong value.
///
/// `200u8 + 100u8` is a rustc const-eval error. Folding it mod 256 gave `44`,
/// so `x <= 200 + 100` read as `x <= 44` -- a *stronger* precondition than the
/// author wrote (`x <= 300`, which admits every `u8`) -- and `ensures: ret <= 44`
/// was proved for a body that fails at `x == 100`. The check has to see the
/// exact value, so the fold widens past the operand width instead of wrapping;
/// the ordinary range check then refuses the shape when the operand it meets is
/// too narrow, while a result that fits a wider operand still reads.
#[test]
fn an_overflowing_constant_expression_is_refused_not_wrapped() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let signed: BTreeSet<String> = BTreeSet::new();
    // A whole predicate, so the comparison's width alignment runs too.
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        p.parse_or().is_ok()
    };
    // Overflowing sums, differences and products are all rustc errors, so
    // they are refused rather than folded to `44`, `255` and `1`.
    assert!(!parses("x <= 200 + 100"), "`200 + 100` overflows a `u8`");
    assert!(!parses("x >= 0 - 1"), "`0 - 1` underflows a `u8`");
    assert!(!parses("x == 255 + 1"), "`255 + 1` overflows a `u8`");
    assert!(!parses("x <= 200 * 2"), "`200 * 2` overflows a `u8`");
    // A sum that *does* fit reads as written, and a sum whose overflow is
    // legal because a wider operand types it still reads.
    assert!(parses("x <= 100 + 44"), "`100 + 44` fits a `u8` and must read");
    assert!(parses("x as u16 <= 200 + 100"), "`300` fits a `u16` and must read");
    assert!(parses("x <= 2 * 3 % 4"), "a fold that fits must still read");
    // The signed case is the trap: `i8::MAX + 1` is `128`, which fits an
    // unsigned byte but not a signed one. Widening at the *expression's*
    // signedness is what refuses it; an unsigned widening left it at eight bits
    // where it read as `-128` -- a new false proof in place of the old one.
    let mut sargs = BTreeMap::new();
    sargs.insert("y".to_string(), smt::var(8));
    let mut sset = BTreeSet::new();
    sset.insert("y".to_string());
    let sparses = |text: &str| {
        let mut p = Parser::new(text, &sargs, None, &sset, false);
        p.parse_or().is_ok()
    };
    assert!(!sparses("y <= i8::MAX + 1"), "`i8::MAX + 1` overflows an `i8`");
    assert!(!sparses("y <= 127 + 1"), "`127 + 1` overflows an `i8`");
    assert!(sparses("y <= i8::MAX"), "`i8::MAX` must read");
    assert!(sparses("y >= i8::MIN"), "`i8::MIN` must read");
}

/// A constant `/` or `%` that overflows the signed operand is refused.
///
/// `i8::MIN / -1` is `128`, which does not fit an `i8`; rustc rejects it at
/// compile time (and panics at runtime). The engine's divider wraps it to
/// `MIN`, a wrong value, so the fold refuses the shape instead of handing the
/// comparison a number the author never wrote.
#[test]
fn an_overflowing_constant_division_is_refused() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("x".to_string());
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        p.parse_or().is_ok()
    };
    assert!(!parses("x == i8::MIN / -1"), "`i8::MIN / -1` overflows an `i8`");
    assert!(!parses("x == i8::MIN % -1"), "`i8::MIN % -1` overflows an `i8`");
    // In-range constant division still reads.
    assert!(parses("x == 100 / 2"), "`100 / 2` is `50` and must read");
    assert!(parses("x == -100 / 2"), "`-100 / 2` is `-50` and must read");
}

/// A signed constant compared with an unsigned operand is refused.
///
/// Rust infers a literal's type from the operand it meets, so `x == -1` for a
/// `u8` does not compile. The reader carries the negation as a bit pattern at
/// the operand's width, which made `x == -1` read as `x == 255` -- a wrong
/// value, and `ensures: ret == 255` was *proved* for a body returning `x`. The
/// shape is refused rather than read, because the wrong reading is a proof and
/// a proof cannot be a warning.
///
/// The refusal is narrow on purpose: a bare literal is unsigned (`x <= 0xFF`
/// for a `u8` is `255`, not a signed constant), and a signed *name* against an
/// unsigned constant is not this shape.
#[test]
fn a_signed_constant_against_an_unsigned_operand_is_refused() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    args.insert("y".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("y".to_string());
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        p.parse_or().is_ok()
    };
    // `x` is unsigned, the right-hand constant is signed: refused.
    assert!(!parses("x == -1"), "`-1` against a `u8` does not compile");
    assert!(!parses("x >= -1"), "`-1` against a `u8` does not compile");
    assert!(!parses("x <= -1"), "`-1` against a `u8` does not compile");
    // The same shape at the *arithmetic* levels, where it is equally a rustc
    // error and equally a false proof if read: `x + -1 >= 0` is trivially true
    // when `-1` is read as `255`.
    assert!(!parses("x + -1 >= 0"), "`x + -1` for a `u8` does not compile");
    assert!(!parses("x - -1 <= 0"), "`x - -1` for a `u8` does not compile");
    assert!(!parses("x % -1 == 0"), "`x % -1` for a `u8` does not compile");
    assert!(!parses("x * -1 == 255"), "`x * -1` for a `u8` does not compile");
    // And at the bitwise levels, where the same negation is the same rustc error.
    assert!(!parses("x & -1 == 255"), "`x & -1` for a `u8` does not compile");
    assert!(!parses("x | -1 == 0"), "`x | -1` for a `u8` does not compile");
    assert!(!parses("x ^ -1 == 0"), "`x ^ -1` for a `u8` does not compile");
    // The legal cases must still read.
    assert!(parses("x <= 0xFF"), "a bare literal is unsigned and must read");
    assert!(parses("x <= 255"), "a bare literal is unsigned and must read");
    assert!(parses("x + 255 >= 0"), "an unsigned constant still adds and reads");
    assert!(parses("x - 1 <= 255"), "an unsigned difference still reads");
    assert!(parses("x & 255 == x"), "an unsigned mask still reads");
    assert!(parses("x ^ 255 == 0"), "an unsigned xor still reads");
    assert!(parses("y <= -1"), "a signed name against a signed literal reads");
    assert!(parses("y >= i8::MIN"), "a signed bound against a signed name reads");
    assert!(parses("y + -1 <= 0"), "a signed name with a signed constant reads");
    assert!(parses("y ^ -1 == 0"), "a signed name with a signed mask reads");
    // Enumerate *every* operator, because the hole this test closes was found
    // one level at a time: a fix written at the comparison level left the
    // additive level reading `x + -1` as `x + 255`, and a fix written there
    // left the bitwise level reading `x ^ -1` as `x ^ 255`. The reader meets
    // two operands at all of these, so each is asserted rather than reasoned
    // safe. rustc rejects `x <op> -1` for a `u8` for all sixteen.
    //
    // A comparison *is* a predicate, so it stands alone; a value operator is
    // wrapped in `== 0` to make one. The wrap respects the crate's precedence
    // for every wrapped operator, so the inner term is parsed (and refused)
    // before the outer comparison runs.
    for op in ["==", "!=", "<", "<=", ">", ">="] {
        assert!(
            !parses(&format!("x {op} -1")),
            "`x {op} -1` for a `u8` does not compile and must be refused"
        );
        assert!(parses(&format!("x {op} 1")), "`x {op} 1` for a `u8` is legal and must still read");
    }
    for op in ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"] {
        assert!(
            !parses(&format!("(x {op} -1) == 0")),
            "`x {op} -1` for a `u8` does not compile and must be refused"
        );
        assert!(
            parses(&format!("(x {op} 1) == 0")),
            "`x {op} 1` for a `u8` is legal and must still read"
        );
    }
}

/// A *suffixed* literal carries its type's signedness, so a mismatched
/// constant pair is refused instead of silently read as signed.
///
/// `0u8` is unsigned, so `-1 <= 0u8` is `E0277` (a `u8` cannot be negated).
/// The tokenizer used to *drop* the suffix, leaving the reader no way to tell
/// `0u8` from a bare `0`; the pair then had no unsigned side to see, the
/// both-constant branch of `refuse_mixed_signedness` was not reached (it
/// required exactly *one* constant), and the comparison was read as *signed*
/// and silently decided -- `ensures: -1 <= 0u8` "verified" as `-1 <= 0`. The
/// suffix is now kept, so the unsigned side is visible and the shape is refused.
#[test]
fn a_suffixed_literal_carries_its_type_signedness() {
    let args = BTreeMap::new();
    let signed = BTreeSet::new();
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        p.parse_or().is_ok()
    };
    // Two constants of different signedness: each is an error, not a decision.
    assert!(!parses("-1 == 0u8"), "`-1 == 0u8` is `E0277` and must be refused");
    assert!(!parses("-1 <= 0u8"), "`-1 <= 0u8` is `E0277` and must be refused");
    assert!(!parses("-1 < 0u8"), "`-1 < 0u8` is `E0277` and must be refused");
    assert!(!parses("0u8 > -1"), "`0u8 > -1` is `E0277` and must be refused");
    assert!(!parses("-1i8 == 0u8"), "`-1i8 == 0u8` is `E0308` and must be refused");
    assert!(!parses("-1i16 == 65535u16"), "`-1i16 == 65535u16` must be refused");
    // The valid pairs still read: two constants of the *same* signedness, a
    // bare literal (untyped) against either, and a signed pair.
    assert!(parses("-1 <= 0"), "`-1 <= 0` is legal and must read");
    assert!(parses("-1i8 <= 0i8"), "`-1i8 <= 0i8` is legal and must read");
    assert!(parses("0u8 <= 255u8"), "`0u8 <= 255u8` is legal and must read");
    assert!(parses("-1 <= 255"), "a bare literal adopts the signed side and reads");
    assert!(parses("255u8 == 255"), "a bare literal adopts the unsigned side");
}

/// A `!`-complement of a literal is refused where its sign would change the
/// meaning.
///
/// `!0 >> 1` is `127` read unsigned and `-1` read signed, and the reader's old
/// default (a literal is unsigned) *discharged* `ensures: ret <= (!0 >> 1)`
/// for an `i8` though Rust reads it `ret <= -1`. With no typed operand to fix
/// the signedness the shape is refused, not guessed; a typed operand reads it
/// exactly, and the operators where the two signs agree still read.
#[test]
fn a_bang_literal_is_refused_where_its_sign_would_change_the_meaning() {
    let mut args = BTreeMap::new();
    args.insert("x".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("x".to_string());
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        p.parse_or().is_ok()
    };
    // A `!`-complement of a literal has no type of its own: refused at a
    // shift, a `/`/`%`, and an ordering comparison.
    assert!(!parses("(!0 >> 1) == 0"), "`!0 >> 1` has no typed operand");
    assert!(!parses("(!4 >> 2) == 0"), "`!4 >> 2` has no typed operand");
    assert!(!parses("(!4 / 2) == 0"), "`!4 / 2` has no typed operand");
    assert!(!parses("(!4 % 3) == 0"), "`!4 % 3` has no typed operand");
    assert!(!parses("(!0) < 0"), "`!0 < 0` has no typed operand");
    assert!(!parses("(!7) >= 0"), "`!7 >= 0` has no typed operand");
    // Equality too. `==`/`!=` were left readable at first ("they compare bit
    // patterns"), but the two readings of an untyped constant are different
    // *values*, not a different ordering of one: Rust types an untyped constant
    // as `i32`, so `!0` is `-1` and `!0 == 255` is `false`, while the reader
    // built `255u8 == 255` and *verified* `ensures: !0 == 255` -- a false
    // proof. So the ambiguous operand is refused at `==`/`!=` as well.
    assert!(!parses("(!0) == 255"), "`!0 == 255` is `false` in Rust, not provable");
    assert!(!parses("(!0) != 255"), "`!0 != 255` has no typed operand");
    assert!(!parses("(!4) == 251"), "`!4 == 251` is `false` in Rust, not provable");
    assert!(!parses("(!0) == (!0)"), "both operands untyped and ambiguous");
    // Two *bare* literals are unambiguous, so equality still reads.
    assert!(parses("2 == 2"), "two bare literals compare exactly");
    assert!(parses("x == 0"), "a typed operand fixes the reading");
    assert!(parses("x == !x"), "`!x` carries `x`'s type, so the pair is typed");
    // The refusal is narrow. A typed operand fixes the signedness, and a bare
    // literal is non-negative, so both still read.
    assert!(parses("x >> 1 < 0"), "a shift of a name is exact");
    assert!(parses("(!x >> 1) < 0"), "a shift of `!x` is exact");
    assert!(parses("x <= 5"), "a small literal is unambiguous");
    // (`x & !1` and `x == !4` are refused too, but for the unrelated reason
    // that `!1`/`!4` are large non-negative values that do not fit a signed
    // 8-bit operand -- a completeness gap, not a sign guess.)
}

#[test]
fn two_names_of_different_signedness_are_refused() {
    let mut args = BTreeMap::new();
    args.insert("s".to_string(), smt::var(8));
    args.insert("u".to_string(), smt::var(8));
    let mut signed = BTreeSet::new();
    signed.insert("s".to_string());
    let parses = |text: &str| {
        let mut p = Parser::new(text, &args, None, &signed, false);
        p.parse_or().is_ok()
    };
    // Every operator where two operands meet, both orders. A comparison is a
    // predicate and stands alone; a value operator is wrapped to make one.
    for op in ["==", "!=", "<=", ">=", "<", ">"] {
        assert!(
            !parses(&format!("s {op} u")),
            "`s {op} u` for an `i8` and a `u8` does not compile and must be refused"
        );
        assert!(
            !parses(&format!("u {op} s")),
            "`u {op} s` is the same mismatched comparison and must be refused"
        );
    }
    for op in ["+", "-", "*", "/", "%", "&", "|", "^"] {
        assert!(
            !parses(&format!("(s {op} u) == 0")),
            "`s {op} u` for an `i8` and a `u8` does not compile and must be refused"
        );
        assert!(
            !parses(&format!("(u {op} s) == 0")),
            "`u {op} s` is the same mismatched operation and must be refused"
        );
    }
    // The legal cases must still read: two names of the *same* signedness, and
    // a name with a literal of either value.
    assert!(parses("s <= s"), "two signed names read");
    assert!(parses("u <= u"), "two unsigned names read");
    assert!(parses("s < 0"), "a signed name against a bare literal reads");
    assert!(parses("u < 255"), "an unsigned name against a bare literal reads");
    assert!(parses("s < 0 && u > 0"), "both halves legal, the conjunction reads");
    // A shift is exempt: Rust lets the amount have its own type, so `s << u`
    // is legal (the amount must be constant in a contract, but its
    // *signedness* is free).
    assert!(parses("(s >> 1) == 0"), "a signed shift by a constant reads");
}
