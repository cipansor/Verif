//! Reading a contract: literals, widths, signs, precedence, casts.

use crate::support::{assert_refuted, outcome, verify_realistic, verify_src};
use verif::mir::spec;
use verif::mir::verify::FnOutcome;

#[test]
fn scanner_reads_contracts_and_ignores_inner_docs() {
    let src = r#"
//! requires: this is documentation, not a contract
//! ensures: and neither is this

/// requires: b != 0
/// ensures: ret <= a
pub fn div(a: u32, b: u32) -> u32 {
    a / b
}
"#;
    let specs = spec::extract(src);
    let c = specs.get("div").expect("div should have a contract");
    assert_eq!(c.requires, vec!["b != 0".to_string()]);
    assert_eq!(c.ensures, vec!["ret <= a".to_string()]);
}

#[test]
fn scanner_does_not_leak_a_contract_onto_a_later_function() {
    let src = r#"
/// requires: a > 0
const LIMIT: u32 = 10;

pub fn unrelated(a: u32) -> u32 { a }
"#;
    let specs = spec::extract(src);
    assert!(
        specs.get("unrelated").is_none(),
        "a contract before a non-fn item must not attach to the next fn"
    );
}

#[test]
fn scanner_finds_a_pub_crate_fn() {
    let src = "/// requires: a > 0\npub(crate) fn f(a: u32) -> u32 { a }\n";
    let specs = spec::extract(src);
    assert!(specs.get("f").is_some(), "`pub(crate) fn` must be recognized");
}

#[test]
fn contract_expressions_evaluate() {
    use verif::smt;
    smt::with_fresh(|| {
        let mut args = std::collections::BTreeMap::new();
        args.insert("b".to_string(), smt::var_named(2, 32));
        let p = spec::eval_requires(
            "b != 0",
            &args,
            &std::collections::BTreeSet::new(),
            &spec::FieldEnv::default(),
        )
        .expect("should parse");
        // `b != 0` is satisfiable but not valid: some b violates it.
        assert!(!smt::prove(p).is_proved());
    });
}

#[test]
fn a_contradictory_contract_is_refused_or_vacuous() {
    use verif::smt;
    smt::with_fresh(|| {
        let mut args = std::collections::BTreeMap::new();
        args.insert("b".to_string(), smt::var_named(2, 32));
        // `b < 3 && b > 10` describes no input. The parser should read it, and
        // the engine should say the precondition is unsatisfiable.
        let p = spec::eval_requires(
            "b < 3 && b > 10",
            &args,
            &std::collections::BTreeSet::new(),
            &spec::FieldEnv::default(),
        )
        .expect("should parse");
        assert_eq!(smt::find_model(p), smt::Verdict::Unsat);
    });
}

#[test]
fn refuses_a_contract_it_cannot_read() {
    use verif::smt;
    smt::with_fresh(|| {
        let args = std::collections::BTreeMap::new();
        // A function call is not in the grammar, so it must be refused rather
        // than approximated.
        assert!(
            spec::eval_requires(
                "foo(b) < 3",
                &args,
                &std::collections::BTreeSet::new(),
                &spec::FieldEnv::default()
            )
            .is_err()
        );
        // A cast is not in the grammar either.
        assert!(
            spec::eval_requires(
                "b as u64 < 3",
                &args,
                &std::collections::BTreeSet::new(),
                &spec::FieldEnv::default()
            )
            .is_err()
        );
        // An unknown name is not an argument.
        assert!(
            spec::eval_requires(
                "zzz < 3",
                &args,
                &std::collections::BTreeSet::new(),
                &spec::FieldEnv::default()
            )
            .is_err()
        );
    });
}

/// A literal takes its width from the operand it meets, not from the widest
/// name in scope.
///
/// This is the bug that array support exposed. A slice or array length is a
/// `usize`, so once such an argument is in scope it becomes the widest name, and
/// a contract literal was sized from that maximum. `ret <= 255` for a `u8` return
/// then became an 8-bit value compared against a 64-bit constant, which the
/// engine reports as ill-formed -- and an ill-formed term makes *every*
/// obligation in the run `Unknown`, so the whole function was `incomplete` for a
/// reason that had nothing to do with its body.
///
/// The check is on the evaluator, so it does not depend on a corpus function
/// happening to be skipped for another reason. `n` stands in for the wide
/// length, `ret` for the narrow return: the literal must end up 8 bits wide.
#[test]
fn a_literal_is_sized_from_the_operand_it_meets() {
    use verif::smt;
    smt::with_fresh(|| {
        let mut args = std::collections::BTreeMap::new();
        // A 64-bit "length", in scope but not mentioned by the contract.
        args.insert("xs__len".to_string(), smt::var(64));
        let ret = smt::var(8);
        let p = spec::eval_ensures(
            "ret <= 255",
            &args,
            Some(ret),
            spec::RET_IS_UNKNOWN,
            &std::collections::BTreeSet::new(),
            false,
            &spec::FieldEnv::default(),
            &std::collections::BTreeMap::new(),
        )
        .expect("a narrow literal against a wide name must still parse");
        assert!(
            !smt::is_ill_formed(),
            "the literal must be resized to `ret`'s 8 bits, not left at 64"
        );
        assert!(smt::prove(p).is_proved(), "`ret <= 255` must hold for every u8");
    });
}

/// A literal too large for the operand's width is refused, not truncated.
///
/// `a <= 300` for a `u8` cannot hold, so the honest answers are "refused" or
/// "unsatisfiable". What it must *not* be is silently narrowed to `a <= 44`,
/// which is what a truncating resize would do -- and that is a weaker claim that
/// could pass. The refusal is the error, and it names the width so the message is
/// actionable.
#[test]
fn a_literal_that_does_not_fit_is_refused_not_truncated() {
    use verif::smt;
    smt::with_fresh(|| {
        let mut args = std::collections::BTreeMap::new();
        args.insert("a".to_string(), smt::var(8));
        let err = spec::eval_requires(
            "a <= 300",
            &args,
            &std::collections::BTreeSet::new(),
            &spec::FieldEnv::default(),
        )
        .expect_err("300 does not fit a u8, so the contract must be refused");
        assert!(
            err.to_string().contains("300") && err.to_string().contains("8-bit"),
            "the refusal must name the value and the width, got: {err}"
        );
    });
}

/// An aggregate return refuses a bare `ret` with the aggregate message.
///
/// `ret <= 5` on a `(u8, u8)` return is refused because there is no single word.
/// The message must say *that*, so the reader knows to name a component.
#[test]
fn a_bare_ret_on_an_aggregate_names_the_aggregate_reason() {
    use verif::smt;
    smt::with_fresh(|| {
        let args = std::collections::BTreeMap::new();
        let err = spec::eval_ensures(
            "ret <= 5",
            &args,
            None,
            spec::RET_IS_AGGREGATE,
            &std::collections::BTreeSet::new(),
            false,
            &spec::FieldEnv::default(),
            &std::collections::BTreeMap::new(),
        )
        .expect_err("a bare `ret` on an aggregate must be refused");
        assert!(
            err.to_string().contains(spec::RET_IS_AGGREGATE),
            "the message must name the aggregate cause and the fix, got: {err}"
        );
    });
}

/// A scalar return whose value is unknown is refused with *that* reason.
///
/// The value can be unbound on a path where a read was unmodelled, even though
/// the return type is a plain `u8`. Reporting "the return type is an aggregate"
/// here would be false, and would send the reader looking for a tuple that does
/// not exist. The two causes have to be two messages.
#[test]
fn a_bare_ret_with_an_unknown_value_names_the_unknown_reason() {
    use verif::smt;
    smt::with_fresh(|| {
        let args = std::collections::BTreeMap::new();
        let err = spec::eval_ensures(
            "ret <= 5",
            &args,
            None,
            spec::RET_IS_UNKNOWN,
            &std::collections::BTreeSet::new(),
            false,
            &spec::FieldEnv::default(),
            &std::collections::BTreeMap::new(),
        )
        .expect_err("a bare `ret` with no value must be refused");
        assert!(
            err.to_string().contains(spec::RET_IS_UNKNOWN),
            "a scalar return must not be reported as an aggregate, got: {err}"
        );
    });
}

/// A literal in *arithmetic* is sized to the operand it meets, like one in a
/// comparison.
///
/// `add_literal_wide_scope` has a slice length in scope, so a literal built at
/// the scope's 64-bit width would make `a + 5` an 8-bit/64-bit `Add` -- ill-formed,
/// and so `Unknown` for the whole run. The fix is the same `align_widths` the
/// comparison path uses, reached through the additive and multiplicative operators.
#[test]
fn a_literal_in_arithmetic_is_sized_to_its_operand() {
    let Some(report) = verify_realistic(&["add_literal_wide_scope"]) else { return };
    let o = outcome(&report, "add_literal_wide_scope");
    assert!(o.is_verified(), "`add_literal_wide_scope` must verify, got: {o}");
}

/// A named type bound carries the width of the type it names.
///
/// `i8::MIN` is the bit pattern `0x80`, exactly 8 bits. Building it at the
/// widest name in scope and narrowing it back would compare a 64-bit `128`
/// against the signed 8-bit range and refuse it -- a refusal of a bound that is
/// in range by construction. The width has to come from `i8`, not from the
/// contract's other operands.
#[test]
fn a_named_type_bound_keeps_its_own_width() {
    use verif::smt;
    smt::with_fresh(|| {
        let mut args = std::collections::BTreeMap::new();
        args.insert("a".to_string(), smt::var(8));
        // A 64-bit name in scope, which is what used to widen the bound.
        args.insert("xs__len".to_string(), smt::var(64));
        let mut signed = std::collections::BTreeSet::new();
        signed.insert("a".to_string());
        let p = spec::eval_requires("a >= i8::MIN", &args, &signed, &spec::FieldEnv::default())
            .expect("`a >= i8::MIN` must parse even with a wide name in scope");
        assert!(!smt::is_ill_formed(), "the bound must be built at 8 bits");
        // Every `i8` is `>= i8::MIN`, so the precondition holds on all inputs.
        assert!(smt::prove(p).is_proved(), "`a >= i8::MIN` must hold for every i8");
    });
}

/// A negative literal keeps its value when it is widened to a signed operand.
///
/// `a >= -10` for an `i8` is the shape that makes sign extension matter: the
/// literal is parsed as `0 - 10` at some width and then has to reach `a`'s width
/// with the *value* preserved. Zero-extending it would turn `-10` into a large
/// positive number and the comparison would mean something else entirely.
#[test]
fn a_negative_literal_is_sign_extended_to_the_operand() {
    use verif::smt;
    smt::with_fresh(|| {
        let mut args = std::collections::BTreeMap::new();
        args.insert("a".to_string(), smt::var(8));
        let mut signed = std::collections::BTreeSet::new();
        signed.insert("a".to_string());
        let p = spec::eval_requires("a >= -10", &args, &signed, &spec::FieldEnv::default())
            .expect("`a >= -10` must parse");
        assert!(!smt::is_ill_formed(), "the literal must be resized to 8 bits");
        // `a >= -10` is the negation of `a < -10`, and for an `i8` the only such
        // `a` are -128..=-11. So the contract must *fail* on those inputs.
        // `-10` as an `i8` is the bit pattern `0xF6`; building it from a `u64`
        // would itself be ill-formed, since `2^64 - 10` does not fit 8 bits.
        let minus_ten = smt::word(0xF6, 8);
        let bad = smt::and(p, smt::slt(args["a"], minus_ten));
        assert_eq!(
            smt::find_model(bad),
            smt::Verdict::Unsat,
            "`a >= -10` must exclude exactly `a < -10`"
        );
    });
    smt::with_fresh(|| {
        // The same contract with a 64-bit name also in scope. `-10` is built at
        // 64 bits as `2^64 - 10`, and narrowing that to 8 bits must take the low
        // byte (`0xF6`) rather than rebuild a word from the 64-bit value, which
        // would not fit and would set the ill-formed flag.
        let mut args = std::collections::BTreeMap::new();
        args.insert("a".to_string(), smt::var(8));
        args.insert("xs__len".to_string(), smt::var(64));
        let mut signed = std::collections::BTreeSet::new();
        signed.insert("a".to_string());
        let p = spec::eval_requires("a >= -10", &args, &signed, &spec::FieldEnv::default())
            .expect("`a >= -10` must parse with a wide name in scope");
        assert!(
            !smt::is_ill_formed(),
            "narrowing a negative literal must take the low bits, not rebuild a wide word"
        );
        // And it must still mean what it says: satisfiable (an `i8` of `-10`
        // satisfies it), but not valid (every `i8` below `-10` violates it).
        assert!(
            !matches!(smt::find_model(p), smt::Verdict::Unsat),
            "`a >= -10` must be satisfiable"
        );
        assert!(!smt::prove(p).is_proved(), "`a >= -10` must not hold for every i8");
    });
}

/// A contract naming a field the struct does not have is refused, not dropped.
///
/// This is the failure mode that matters: if the projection were ignored, the
/// conjunct would vanish and the function would verify against a weaker contract
/// than the source states. The refusal is asserted on the *evaluator* rather than
/// on a corpus function, so it cannot pass by the function being skipped for some
/// unrelated reason.
#[test]
fn a_contract_naming_an_unknown_field_is_refused() {
    let mut args = std::collections::BTreeMap::new();
    args.insert("c".to_string(), verif::smt::var(8));
    // `c` is a known aggregate with no bindings, so the refusal names the field.
    let mut env = spec::FieldEnv::default();
    env.declare_arg("c");
    let err = spec::eval_requires("c.lo <= 3", &args, &std::collections::BTreeSet::new(), &env)
        .expect_err("an unbound field must be refused");
    assert!(
        err.to_string().contains("unknown field `lo`"),
        "the refusal must name the field, got: {err}"
    );
}

/// The field rewrite is token-aware: it must not fire inside a longer name.
///
/// `myc.lo` is a different path from `c.lo`. A naive `str::replace` would rewrite
/// the tail of `myc.lo` into `myc__f0` (or rewrite `c.lo` inside it), binding the
/// contract to a variable the caller never declared — a wrong proof. The rewrite
/// only fires on a whole `ident.ident` run that matches a *bound* path.
#[test]
fn the_field_rewrite_does_not_fire_inside_a_longer_name() {
    let mut fields = spec::FieldEnv::default();
    let c = verif::smt::var(8);
    fields.bind_bits(1, "c", "lo", 0, 8, false).unwrap();
    let mut args = std::collections::BTreeMap::new();
    args.insert("myc".to_string(), c);
    // `myc` is *not* a declared aggregate, so its `.lo` is left alone and the
    // parser refuses the unknown name `myc`. The point is that it was not
    // rewritten into the binding that belongs to `c`.
    let err =
        spec::eval_requires("myc.lo <= 3", &args, &std::collections::BTreeSet::new(), &fields)
            .expect_err("`myc.lo` must not be rewritten to the binding for `c.lo`");
    let msg = err.to_string();
    assert!(
        msg.contains("unknown name") || msg.contains("expected a comparison"),
        "`myc.lo` must be refused, got: {msg}"
    );
    assert!(
        !msg.contains("unknown field"),
        "`myc` is not a known aggregate, so the message must not claim a bad field: {msg}"
    );
    // And the bound path itself *is* rewritten and resolves.
    let ok = spec::eval_requires("c.lo <= 3", &args, &std::collections::BTreeSet::new(), &fields);
    assert!(ok.is_ok(), "the bound path must resolve, got: {ok:?}");
}

/// `char` is a 32-bit unsigned value, its literals and the `is_ascii_*` predicates.
///
/// The predicates are exact at width 32 because every range they test lies inside
/// `0..=0x7f`, so a value at or above `0x100` is outside all of them -- which is
/// what `char::is_ascii_digit` means too. `char_high_digit_tripwire` is the
/// evidence: `'\u{130}'`'s low byte is `'0'`, so a model that masked to eight bits
/// would *prove* it, while the real predicate is `false`.
#[test]
fn char_literals_and_ascii_predicates_are_modelled() {
    let names = [
        "char_as_byte",
        "char_ord_of_a",
        "char_digit_is_true",
        "char_digit_tripwire",
        "char_high_digit_tripwire",
        "char_high_is_not_digit",
        "char_newline_is_whitespace",
        "char_emoji_not_alphabetic",
        "char_max_is_the_scalar_maximum",
        "char_max_is_the_scalar_maximum_cannot_prove_this",
        "char_min_is_nul",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "char_as_byte",
        "char_ord_of_a",
        "char_digit_is_true",
        "char_high_is_not_digit",
        "char_newline_is_whitespace",
        "char_emoji_not_alphabetic",
        "char_max_is_the_scalar_maximum",
        "char_min_is_nul",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    // Real refutations, with the scalar value in the witness -- so the literals
    // were read (120 is `'x'`, 304 is `0x130`) and not skipped.
    assert_refuted(&report, "char_digit_tripwire");
    assert_refuted(&report, "char_high_digit_tripwire");
    // `char::MAX` is `0x10FFFF`, not `2^32 - 1`: the false twin is refuted at the
    // *real* maximum (`c = 1114111`), which a width-derived bound would prove.
    assert_refuted(&report, "char_max_is_the_scalar_maximum_cannot_prove_this");
}

/// A cast in a *contract* (`x as u32`) is readable, and it extends the way Rust
/// does: `-1i8 as i16` is `-1`, and `-1i8 as u16` is `65535` (sign-extended even
/// into an unsigned target), not the zero-extended `255`.
///
/// The body has modelled `as` for a while; the contract language had none, so a
/// contract relating a narrow argument to a wide return was unreadable. The
/// direction is the whole point: a contract cast that zero-filled a signed source
/// would refute the true `ret == 65535` and prove the false `ret == 255`, so the
/// true entries verifying *and* the tripwires being refuted is what pins it.
#[test]
fn a_cast_in_a_contract_extends_like_rust() {
    let Some(report) = verify_realistic(&[
        "contract_cast_widens_unsigned",
        "contract_cast_widens_unsigned_tripwire",
        "contract_cast_widens_signed",
        "contract_cast_signed_to_unsigned",
        "contract_cast_signed_to_unsigned_tripwire",
        "contract_cast_narrows",
        "contract_cast_narrows_tripwire",
        "contract_cast_chain",
        "contract_cast_chain_tripwire",
    ]) else {
        return;
    };
    for name in [
        "contract_cast_widens_unsigned",
        "contract_cast_widens_signed",
        "contract_cast_signed_to_unsigned",
        "contract_cast_narrows",
        "contract_cast_chain",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "contract_cast_widens_unsigned_tripwire",
        "contract_cast_signed_to_unsigned_tripwire",
        "contract_cast_narrows_tripwire",
        "contract_cast_chain_tripwire",
    ] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL: a `Skipped` means the cast is not modelled, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
    // The sign-extension witness must be `-1`, the one input where the two
    // extension rules differ; naming any other input would mean the model
    // disagrees with `core` elsewhere.
    let o = outcome(&report, "contract_cast_signed_to_unsigned_tripwire");
    let FnOutcome::Failed { detail, .. } = o else { panic!("got: {o}") };
    assert!(
        detail.contains("= 255"),
        "the sign-extension witness should be x == -1 (bits 255), got: {detail}"
    );
}

/// The cast shape in an isolated file, so the parse is pinned even if the corpus
/// entry is edited: `ret == x as u32` must be *readable* (a cast the parser cannot
/// read is a `Skipped`, i.e. a dropped obligation) and must hold.
#[test]
fn a_contract_cast_is_read_and_proved() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

        spec! {
            requires: true,
            ensures: ret == x as u32,
        }
        pub fn widen(x: u8) -> u32 {
            x as u32
        }
        spec! {
            requires: true,
            ensures: ret == x as u8,
        }
        pub fn narrow(x: u16) -> u8 {
            x as u8
        }
    "#;
    let Some(o) = verify_src("widen", src) else { return };
    assert!(o.is_verified(), "`widen` must verify, got: {o}");
    let Some(o) = verify_src("narrow", src) else { return };
    assert!(o.is_verified(), "`narrow` must verify, got: {o}");
}

/// A cast in a contract is a *value*, so a relational postcondition about it is
/// decided rather than refused.
///
/// The equality entries pin that a cast *extends* like Rust (`-1i8 as i16` is
/// `-1`, not `255`), but they only ever meet the cast with `==`. A cast the order
/// operator cannot read would be a silently dropped obligation -- the failure mode
/// the tripwire rule exists to catch -- so this pairs three true relational
/// contracts with two that must be refuted. The pair also separates
/// sign-extension from zero-filling *through the order*: `(y as i16) >= 0` for an
/// `i8` `y` is false exactly when the source's sign is kept, and
/// `(y as i16) <= 127` is true exactly when it is.
///
/// The evidence behind the entries is a differential sweep over every cast of a
/// small type into every wider target, compared against an exhaustive Python
/// model: 2160 cases decided, 0 unsound, 0 discrepancies.
#[test]
fn a_cast_in_a_contract_can_be_ordered() {
    let names = [
        "contract_cast_relational_nonneg",
        "contract_cast_relational_lt_width",
        "contract_cast_relational_signed_bound",
        "contract_cast_relational_signed_nonneg_tripwire",
        "contract_cast_relational_positive_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "contract_cast_relational_nonneg",
        "contract_cast_relational_lt_width",
        "contract_cast_relational_signed_bound",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "contract_cast_relational_signed_nonneg_tripwire",
        "contract_cast_relational_positive_tripwire",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` is false for every negative (resp. zero) input; got: {o}"
        );
    }
}

/// The `.wrapping_*` methods are the method-call spelling of the wrapping
/// operators the contract language already models, and reading them is what lets a
/// contract say what a body that uses them *means*.
///
/// Before this, every `x.wrapping_add(y)` in a contract was "cannot read contract",
/// which leaves the function silently outside the check set -- the outcome the
/// frontend exists to avoid. A two-variable relational sweep (208 pairs of
/// `requires`/`ensures` over `u8` `x`, `y`, exhaustive ground truth over all 2^16
/// pairs) went from **120 decided / 88 skipped** to **208 decided / 0 skipped**,
/// with 0 unsound and 0 discrepancies, so the desugaring agrees with Rust on every
/// pair it now reads.
///
/// The two refusals are the teeth: `x.wrapping_add(300)` is a rustc error for its
/// `300` (the wrapping semantics excuse the overflow of the *result*, not an
/// out-of-range literal), and `1.wrapping_add(2)` is `E0689` (an ambiguous
/// `{integer}` receiver). Both must be refused, never given a verdict.
#[test]
fn a_wrapping_method_in_a_contract_is_read_as_the_operator_it_denotes() {
    let names = [
        "contract_wrapping_add_reads",
        "contract_wrapping_add_is_a_value_tripwire",
        "contract_wrapping_sub_mul_chain_reads",
        "contract_wrapping_agrees_with_the_plain_operators",
        "contract_wrapping_neg_on_unsigned_reads",
        "contract_wrapping_neg_on_signed_reads",
        "contract_wrapping_add_of_constants_wraps",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "contract_wrapping_add_reads",
        "contract_wrapping_sub_mul_chain_reads",
        "contract_wrapping_agrees_with_the_plain_operators",
        "contract_wrapping_neg_on_unsigned_reads",
        "contract_wrapping_neg_on_signed_reads",
        "contract_wrapping_add_of_constants_wraps",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let o = outcome(&report, "contract_wrapping_add_is_a_value_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the wrapping add is a value, so `+ 1` on it is false for every input; got: {o}"
    );

    for name in [
        "contract_wrapping_add_of_an_out_of_range_literal_is_refused",
        "contract_wrapping_add_on_an_untyped_receiver_is_refused",
    ] {
        let Some(report) = verify_realistic(&[name]) else { return };
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "`{name}` is a rustc error and must be refused, never given a verdict, got: {o}"
        );
    }
}

/// The contract operators that were missing (`/ % << >>`), and the precedence
/// they need. A missing operator is a dropped obligation -- the contract is
/// unreadable and the function silently leaves the check set -- so each entry
/// pairs a true contract with a tripwire, and the precedence entries pin the
/// *order*, not merely that the operator parses.
///
/// The signed entries are the ones with teeth: `>>` on a signed value must be
/// arithmetic (`-8 >> 1 == -4`, not a large positive) and `/` must be the signed
/// quotient (`-7 / 2 == -3`, not a huge positive). The unsigned engine would give
/// a wrong value, so those entries separate the two engines.
#[test]
fn contract_operators_and_their_precedence() {
    let Some(report) = verify_realistic(&[
        "contract_shr_unsigned",
        "contract_shr_unsigned_tripwire",
        "contract_shl",
        "contract_shr_signed_is_arithmetic",
        "contract_shr_signed_is_arithmetic_tripwire",
        "contract_udiv",
        "contract_urem",
        "contract_udiv_tripwire",
        "contract_sdiv",
        "contract_srem",
        "contract_sdiv_tripwire",
        "contract_precedence_and_over_add",
        "contract_precedence_and_over_add_tripwire",
        "contract_precedence_add_over_shl",
        "contract_precedence_add_over_shl_tripwire",
        "contract_precedence_and_over_or",
        "contract_precedence_and_over_or_tripwire",
        "contract_precedence_shift_over_eq",
        "contract_precedence_shift_over_eq_tripwire",
        "contract_precedence_cast_over_add",
        "contract_precedence_neg_over_cast",
        "contract_precedence_neg_over_rem",
        "contract_precedence_mul_rem_left_assoc",
    ]) else {
        return;
    };
    for name in [
        "contract_shr_unsigned",
        "contract_shl",
        "contract_shr_signed_is_arithmetic",
        "contract_udiv",
        "contract_urem",
        "contract_sdiv",
        "contract_srem",
        "contract_precedence_and_over_add",
        "contract_precedence_add_over_shl",
        "contract_precedence_and_over_or",
        "contract_precedence_shift_over_eq",
        "contract_precedence_cast_over_add",
        "contract_precedence_neg_over_cast",
        "contract_precedence_neg_over_rem",
        "contract_precedence_mul_rem_left_assoc",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "contract_shr_unsigned_tripwire",
        "contract_shr_signed_is_arithmetic_tripwire",
        "contract_udiv_tripwire",
        "contract_sdiv_tripwire",
        "contract_precedence_and_over_add_tripwire",
        "contract_precedence_add_over_shl_tripwire",
        "contract_precedence_and_over_or_tripwire",
        "contract_precedence_shift_over_eq_tripwire",
    ] {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` must FAIL: a `Skipped` means the operator is not modelled, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
    // `-8 >> 1` is `-4`, so a *logical* reading (a large positive) is what the
    // tripwire refutes; the witness `248` is the `-8` bit pattern, which pins
    // that the parser read the sign, not merely the value.
    let o = outcome(&report, "contract_shr_signed_is_arithmetic_tripwire");
    let FnOutcome::Failed { detail, .. } = o else { panic!("got: {o}") };
    assert!(detail.contains("= 248"), "the witness should be the `-8` pattern, got: {detail}");
    // The `&`/`+` precedence tripwire must be refuted at `x == 1`, the input
    // where `x & (1 + 1)` and `(x & 1) + 1` differ.
    let o = outcome(&report, "contract_precedence_and_over_add_tripwire");
    let FnOutcome::Failed { detail, .. } = o else { panic!("got: {o}") };
    assert!(detail.contains("= 1"), "the witness should be `x == 1`, got: {detail}");
}

/// A `u128`/`i128` function must be *refused*, not panicked. The engine's words
/// are 1..=64 bits and every width-taking constructor asserts that, so a 128-bit
/// argument, return, local or cast target has no width to model. Before the
/// guard, whichever of the argument seeding, the loop havoc or the contract
/// bindings ran first hit that assertion and took the whole run down — a panic
/// reports nothing, where a refusal reports the function. This pins the refusal
/// on each path, and that a 64-bit neighbour still verifies.
#[test]
fn a_128_bit_function_is_refused_not_panicked() {
    let Some(report) = verify_realistic(&[
        "wide_arg",
        "wide_return",
        "wide_local_in_loop",
        "wide_cast_in_contract",
        "narrow_64_still_works",
    ]) else {
        return;
    };
    for name in ["wide_arg", "wide_return", "wide_local_in_loop", "wide_cast_in_contract"] {
        let o = outcome(&report, name);
        let FnOutcome::Skipped { reason } = o else {
            panic!("`{name}` must be refused, got: {o}");
        };
        assert!(
            reason.contains("64-bit") || reason.contains("wider"),
            "`{name}` should say why, got: {reason}"
        );
    }
    // The guard must be about the function's own width, not a blanket refusal of
    // anything mentioning 128 bits: a `u64` neighbour still verifies.
    let o = outcome(&report, "narrow_64_still_works");
    assert!(o.is_verified(), "a 64-bit function must still verify, got: {o}");
}

/// The contract parser must refuse a cast *to* a 128-bit type on its own, since a
/// function whose own types are all 64-bit would otherwise reach `truncate` and
/// panic there. Pinned in isolation so the refusal does not depend on the corpus.
#[test]
fn a_contract_cast_to_128_bits_is_refused() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == x as u128,\n}\npub fn f(x: u8) -> u64 { x as u64 }";
    let Some(o) = verify_src("f", src) else { return };
    let FnOutcome::Skipped { reason } = o else {
        panic!("a cast to `u128` must be refused, got: {o}");
    };
    assert!(reason.contains("u128"), "the refusal should name the type, got: {reason}");
}

/// The operator shapes in an isolated file, so the *parse* is pinned even if the
/// corpus entry is edited. Each is one line, so a regression says exactly which
/// operator stopped being read.
#[test]
fn contract_operators_parse_in_isolation() {
    let cases: &[(&str, &str)] = &[
        (
            "shr",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == x >> 1,\n}\npub fn shr(x: u8) -> u8 { x >> 1 }",
        ),
        (
            "shl",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == x << 2,\n}\npub fn shl(x: u8) -> u8 { x << 2 }",
        ),
        (
            "udiv",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == x / 3,\n}\npub fn udiv(x: u32) -> u32 { x / 3 }",
        ),
        (
            "urem",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == x % 10,\n}\npub fn urem(x: u32) -> u32 { x % 10 }",
        ),
        (
            "prec",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == x & 1 + 1,\n}\npub fn prec(x: u8) -> u8 { x & 2 }",
        ),
    ];
    for (name, src) in cases {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
}

/// A constant signed expression, with no symbolic operand, must use the *signed*
/// engine for `%`, `/` and `>>`. Signedness is inferred from the names in an
/// expression, and there are none here, so the negated literal is the only
/// evidence — and it used to report itself unsigned. The mistake was a *wrong
/// value*, not a refusal: the unsigned `%` gives `4294967289 % 3 == 0` where Rust
/// says `-1`, and the tripwires below would then have *verified*, which is the
/// direction that manufactures a false proof. Each pair is asserted both ways, so
/// a fix that merely flipped the flag the other way fails here too.
#[test]
fn a_constant_signed_expression_uses_the_signed_engine() {
    let srcs = [
        (
            "srem",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == -7 % 3,\n}\npub fn srem() -> i32 { -7i32 % 3i32 }",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == 2,\n}\npub fn srem() -> i32 { -7i32 % 3i32 }",
        ),
        (
            "sdiv",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == -7 / 2,\n}\npub fn sdiv() -> i32 { -7i32 / 2i32 }",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == 3,\n}\npub fn sdiv() -> i32 { -7i32 / 2i32 }",
        ),
        (
            "ashr",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == -8 >> 1,\n}\npub fn ashr() -> i32 { -8i32 >> 1 }",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == -1,\n}\npub fn ashr() -> i32 { -8i32 >> 1 }",
        ),
    ];
    for (name, true_src, false_src) in srcs {
        let Some(o) = verify_src(name, true_src) else { return };
        assert!(o.is_verified(), "`{name}` (true) must verify, got: {o}");
        let Some(o) = verify_src(name, false_src) else { return };
        assert!(!o.is_verified(), "`{name}` (tripwire) must be refuted, got: {o}");
    }
}

/// Unary `-` binds *tighter* than `as`, so `-x as u8` has type `u8` — unsigned.
/// Reading it the other way (`-(x as u8)`, signed) made `-x as u8 > 127`
/// unsatisfiable, so a function that is verifiable was reported *vacuous*. Both
/// directions are asserted: the satisfiable one must verify, and the tripwire —
/// which the signed reading would wrongly *verify* — must be refuted.
#[test]
fn a_negation_binds_tighter_than_a_cast() {
    let cases = [
        (
            "neg_cast_gt",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: -x as u8 > 127,\n    ensures: ret == 1,\n}\npub fn neg_cast_gt(x: i8) -> u8 { 1 }",
            true,
        ),
        (
            "neg_cast_lt_tripwire",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x == 1,\n    ensures: (-x as u8) < 127,\n}\npub fn neg_cast_lt_tripwire(x: i8) -> u8 { 1 }",
            false,
        ),
        (
            "neg_cast_value",
            "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x == -5,\n    ensures: ret == -x as u8,\n}\npub fn neg_cast_value(x: i8) -> u8 { -x as u8 }",
            true,
        ),
    ];
    for (name, src, want_verified) in cases {
        let Some(o) = verify_src(name, src) else { return };
        assert_eq!(
            o.is_verified(),
            want_verified,
            "`{name}`: expected verified={want_verified}, got: {o}"
        );
    }
}

/// A differential oracle for the contract expression language, against rustc.
///
/// The five existing oracles (z3, Kani, Lean, Coq, Verus) all build their terms with
/// `smt::` calls, so they start *below* the contract reader — the layer where three
/// bugs in a row lived. This closes that gap using the one decision procedure that
/// defines Rust: the compiler.
///
/// Two constructions, because the two bugs this found needed different ones:
///
/// * **Value** (`guard: None`). The body *is* the expression, so `ret` is rustc's
///   value of `E` at `x == v`; the postcondition `ret == E` asserts the reader's value
///   of `E` at the same point. This catches a wrong *value* — the signedness bug, where
///   `-7 % 3` was read as `0`.
///
/// * **Guard** (`guard: Some(t)`). The precondition is `x == v && E > t`, so the
///   comparison is decided at exactly `v`, and the body returns `1` with `ensures: ret
///   == 1`. The function verifies iff rustc says `E > t` at `v`. This is what catches a
///   wrong *type*: `-x as u8` and `-(x as u8)` have the same value (negation and
///   truncation commute), so no value check sees the difference — but only one of them
///   is `u8`, and the comparison is what reads the type. Pinning `x == v` makes the
///   expected verdict exact, so a *vacuous* result is a failure and not a grey area.
///
/// The grid is the point. A single point per expression would have missed the
/// signedness bug, so each case runs every value where a signed/unsigned confusion is
/// visible: the extremes of the type, `-1`, `0`, `1`. Each case lists its own grid,
/// because some expressions overflow at the extreme (`-x` for `x == i8::MIN` panics,
/// and `(x + 1) << 1` overflows `u8` at `x == 127`) — a panic is a *true* verdict, but
/// not the agreement this test is for.
#[test]
fn the_contract_reader_agrees_with_rustc_on_a_grid() {
    // (expression, argument type, return type, grid, guard threshold)
    type Case = (&'static str, &'static str, &'static str, &'static [i64], Option<u8>);
    let cases: &[Case] = &[
        // Signed remainder, division and arithmetic shift, over the grid. The negative
        // points are what separate the signed engine from the unsigned one.
        ("x % 3", "i8", "i8", &[-128, -7, -1, 0, 1, 7, 127], None),
        ("x / 2", "i8", "i8", &[-128, -7, -1, 0, 1, 7, 127], None),
        ("x >> 1", "i8", "i8", &[-128, -7, -1, 0, 1, 7, 127], None),
        // A negated literal, the shape the first bug was about.
        ("-7 % 3", "i8", "i8", &[0], None),
        ("-7 / 2", "i8", "i8", &[0], None),
        ("-8 >> 1", "i8", "i8", &[0], None),
        // Unary `-` before the cast, as a *value*: both readings agree, so this half
        // only guards against a fix that broke the value.
        ("-x as u8", "i8", "u8", &[-7, -1, 0, 1, 127], None),
        // The same expression as a *guard*, which is where the type is observable:
        // `(-x) as u8 > 127` is true at `x == 1` (255), false under a signed reading.
        ("-x as u8", "i8", "u8", &[-7, -1, 0, 1, 127], Some(127)),
        // Casts: widening sign-extends, narrowing keeps the low bits, a chain is
        // left to right.
        ("x as i16", "i8", "i16", &[-128, -1, 0, 1, 127], None),
        ("x as i8", "i16", "i8", &[-32768, -129, -1, 0, 1, 127, 128, 32767], None),
        ("x as i8 as i32", "i16", "i32", &[-32768, -129, -1, 0, 1, 127, 128, 32767], None),
        ("x as u16", "u8", "u16", &[0, 1, 128, 255], None),
        // Precedence and associativity, on the grid.
        ("x & 1 + 1", "u8", "u8", &[0, 1, 2, 3, 255], None),
        ("x + 1 << 1", "u8", "u8", &[0, 1, 63, 126], None),
        ("x | 1 ^ 1", "u8", "u8", &[0, 1, 255], None),
        ("x & 3 | 4", "u8", "u8", &[0, 1, 3, 255], None),
        ("x ^ 1 & 3", "u8", "u8", &[0, 1, 3, 255], None),
        ("x | 1 ^ 2", "u8", "u8", &[0, 1, 2, 255], None),
        // Unary `!` stacked, and `!` feeding a shift: both are bitwise, so `!!x` is
        // `x` and `!x >> 1` shifts the complement.
        ("!!x", "u8", "u8", &[0, 1, 5, 250, 255], None),
        ("!x >> 1", "u8", "u8", &[0, 1, 250, 255], None),
        // A shift and a bitwise `|` in one expression: `x << 1 | 1` is
        // `(x << 1) | 1`, because `<<` binds tighter than `|`.
        ("x << 1 | 1", "u8", "u8", &[0, 1, 2, 63], None),
        // Unary `-` feeding a shift, and unary `-` feeding `+`.
        ("-x >> 1", "i8", "i8", &[-127, -1, 0, 1, 127], None),
        ("-x + 1", "i8", "i8", &[-126, -1, 0, 1, 126], None),
        // A cast feeding a bitwise `&`, and a double cast.
        ("x as u16 & 1", "i8", "u16", &[-128, -1, 0, 1, 127], None),
        ("x as u8 as u16", "i8", "u16", &[-128, -1, 0, 1, 127], None),
        // `*` binds tighter than `+`, and a repeated shift is left-associative.
        ("1 + x * 2", "u8", "u8", &[0, 1, 5, 63], None),
        ("x >> 1 >> 1", "u8", "u8", &[0, 1, 255], None),
        // A cast binds tighter than `+`, and unary `-` binds tighter than a cast. The
        // guard mode reads the *type* of the result, which is where `(x as i16) + 1`
        // and `x as (i16 + 1)` would differ. (`*` is left out: an `i16 * i16` body has
        // an overflow assert the engine declines to model at that width, so the probe
        // itself is undecided and the guard mode cannot read the comparison.)
        ("x as i16 + 1", "i8", "i16", &[-1, 0, 5, 126], Some(6)),
        ("-x as i16", "i8", "i16", &[-1, 0, 1, 127], None),
        ("x << 2", "u8", "u8", &[0, 1, 63, 255], None),
        ("8 - 4 - 2", "i32", "i32", &[0], None),
        ("8 / 4 / 2", "u32", "u32", &[0], None),
        // A negation of a name, and a double negation, which is the value again.
        ("-x", "i8", "i8", &[-127, -1, 0, 1, 127], None),
        ("- -x", "i8", "i8", &[-127, -1, 0, 1, 127], None),
        // `0 - x` is a subtraction, not a negation, so it *overflows* at `x ==
        // i8::MIN` (the body panics, a true verdict but not an agreement point).
        ("0 - x", "i8", "i8", &[-127, -1, 0, 1, 127], None),
        // The signedness of a comparison on a variable, over the whole grid.
        ("x", "i8", "i8", &[-128, -7, -1, 0, 1, 7, 127], Some(0)),
        ("x % 3", "i8", "i8", &[-128, -7, -1, 0, 1, 7, 127], Some(0)),
        // Unary `!` on a value is *bitwise* NOT, and binds tighter than `==`:
        // `!x == 5` is `(!x) == 5` (`x == 250`), not `!(x == 5)` (`x != 5`). The
        // predicate reading is a different predicate, so it is a wrong verdict.
        ("!x", "u8", "u8", &[0, 1, 128, 255], None),
        ("!!x", "u8", "u8", &[0, 1, 128, 255], None),
        ("!x + 1", "u8", "u8", &[1, 128, 255], None),
        ("x & !1", "u8", "u8", &[0, 1, 3, 255], None),
        // The guard form is the discriminator: `(!x) == 5` holds only at `x == 250`,
        // where `!(x == 5)` would hold everywhere else. Pinning `x == v` makes the
        // two readings differ at every point but one.
        ("!x", "u8", "u8", &[0, 1, 5, 250, 255], Some(5)),
        ("!x", "u8", "u8", &[0, 1, 5, 250, 255], Some(4)),
        // Parentheses do not make it a predicate: `!(x + 1)` holds *arithmetic*, so
        // `!` is still the value form and `!(x + 1) == 5` is `(!(x + 1)) == 5`, not a
        // negation of `(x + 1) == 5` (which is not even well-typed). This is the case
        // that separates `bang_is_predicate`'s lookahead from "a `(` follows".
        ("!(x + 1)", "u8", "u8", &[0, 1, 5, 249, 254], None),
        // A shift amount is a constant *expression*: the reader and the body must
        // both fold `1 + 1` to `2`, not treat it as a symbolic barrel-shifter
        // amount. The value mode builds `x >> 1 + 1` as the body *and* the
        // postcondition, so an unreadable contract (a non-folded reader) shows up
        // as a non-verified outcome here.
        ("x >> 1 + 1", "u8", "u8", &[0, 1, 2, 4, 8, 16, 128, 255], None),
        // A radix literal is the expression in *both* the body and the
        // postcondition: rustc compiles the body `0xFF` to `255`, and the reader
        // must read the contract `0xFF` as `255` for `ret == 0xFF` to hold. A
        // decimal-only reader read it as `0`, so the postcondition became
        // `ret == 0` and the tool *proved* it for a body returning `255` -- a false
        // proof, which this row turns into a disagreement. The `x == 0` guard makes
        // the function total so the only thing under test is the literal.
        ("0xFF", "u8", "u8", &[0], None),
        ("0b1010", "u8", "u8", &[0], None),
        ("0o17", "u8", "u8", &[0], None),
        ("0xFFu8", "u8", "u8", &[0], None),
        ("0xFF_FF", "u16", "u16", &[0], None),
        ("0x10", "u8", "u8", &[0], None),
    ];

    let mut checked = 0u32;
    for (expr, arg_ty, ret_ty, grid, guard) in cases {
        for &v in *grid {
            // A stable, identifier-safe name: the index, not the expression (which
            // contains characters Rust will not take in a name).
            let name = format!("oracle_{checked}");
            let (src, want) = match guard {
                // Value: body is the expression, postcondition asserts the reader's
                // value equals rustc's.
                None => (
                    format!(
                        "/// requires: x == {v}\n/// ensures: ret == {expr}\n\
                         pub fn {name}(x: {arg_ty}) -> {ret_ty} {{ {expr} }}\n"
                    ),
                    true,
                ),
                // Guard: the body returns `1` and the precondition is the comparison
                // pinned at `v`, so it verifies iff rustc's comparison is true.
                Some(t) => {
                    // Ask rustc for the comparison at this point, so the expectation is
                    // the compiler's, not mine.
                    let probe = format!(
                        "/// requires: x == {v}\n/// ensures: ret == 1\n\
                         pub fn {name}(x: {arg_ty}) -> u8 {{ if {expr} > {t} {{ 1 }} else {{ 0 }} }}\n"
                    );
                    // The probe's body is rustc's comparison; the value it returns is
                    // what `expect_verified` must match. `1` means satisfiable.
                    let o = verify_src(&name, &probe);
                    let Some(o) = o else { return };
                    // The probe verifies iff the body always returns `1`, which is true
                    // only when the comparison holds at `v`.
                    let truth = o.is_verified();
                    let src = format!(
                        "/// requires: x == {v} && {expr} > {t}\n/// ensures: ret == 1\n\
                         pub fn {name}(x: {arg_ty}) -> u8 {{ 1 }}\n"
                    );
                    (src, truth)
                }
            };
            let Some(o) = verify_src(&name, &src) else { return };
            assert_eq!(
                o.is_verified(),
                want,
                "the reader disagrees with rustc: `{expr}` at x == {v} ({arg_ty}), guard {guard:?} — expected verified={want}, got: {o}"
            );
            checked += 1;
        }
    }
    // A run that checked nothing is not evidence.
    assert!(checked >= 60, "the oracle checked only {checked} points");
}

/// A shift amount or a divisor may be a *constant expression*, not only a bare
/// literal, and the reader must fold it before deciding what it is.
///
/// `x >> 1 + 1` is `x >> 2` and `x % (1 - 1)` is `x % 0`; Rust evaluates both
/// amounts at compile time. The reader tested the raw operand with `const_of`,
/// which only recognises a literal node, so a folded amount was misclassified in
/// two opposite directions: a constant shift amount looked symbolic (the body built
/// a barrel shifter and the engine could not decide), and a constant *zero* divisor
/// slipped past the divide-by-zero guard and produced a definite verdict from an
/// undefined `srem(x, 0)` -- a wrong verdict, the one outcome a verifier must not
/// produce. The fix folds with `const_value`/`evaluate` on both sides.
#[test]
fn a_folded_constant_is_read_as_a_constant() {
    // A folded shift amount verifies: the body shifts by the same constant.
    let Some(o) = verify_src(
        "folded_shift_amount",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x == 8,\n    ensures: ret == x >> 1 + 1,\n}\npub fn folded_shift_amount(x: u8) -> u8 { x >> 2 }\n",
    ) else {
        return;
    };
    assert!(o.is_verified(), "a folded shift amount must be read, got: {o}");

    // A folded *zero* divisor is refused, exactly as the literal `0` is. The
    // requirement is that it is not *decided*: a verdict built on `srem(x, 0)`
    // would be a verdict about nothing.
    let Some(o) = verify_src(
        "folded_zero_divisor",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x == 3,\n    ensures: ret == x % (1 - 1),\n}\npub fn folded_zero_divisor(x: u8) -> u8 { x % 3 }\n",
    ) else {
        return;
    };
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "a folded zero divisor must be refused, not decided, got: {o}"
    );

    // A folded *non-zero* divisor still reads and models exactly: `4 / (1 + 1)`
    // is `4 / 2` is `2`, the same as the body, so the two agree.
    let Some(o) = verify_src(
        "folded_nonzero_divisor",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x == 4,\n    ensures: ret == x / (1 + 1),\n}\npub fn folded_nonzero_divisor(x: u8) -> u8 { x / 2 }\n",
    ) else {
        return;
    };
    assert!(o.is_verified(), "a folded non-zero divisor must be read and modelled, got: {o}");

    // And the *body* folds the same way: `x >> 1 + 1` lowers to a constant shift,
    // not a barrel shifter, so the query is decided rather than left incomplete.
    let Some(o) = verify_src(
        "folded_body_shift",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x == 8,\n    ensures: ret == 2,\n}\npub fn folded_body_shift(x: u8) -> u8 { x >> 1 + 1 }\n",
    ) else {
        return;
    };
    assert!(
        o.is_verified(),
        "a folded shift amount in the body must be lowered as a constant, got: {o}"
    );
}

/// A radix literal must be read at its radix, and the *control* is the point.
///
/// `0xFF` used to read as `0`, so `requires: x == 0xFF` became `x == 0` and
/// `ensures: ret == 0` was **proved** for a function returning `255` -- a false
/// proof, the worst outcome this crate can produce. The verifying entries show the
/// value is now right; the control shows the truncated value is gone, because it is
/// the entry that used to be a false proof and must now be refuted.
#[test]
fn a_radix_literal_is_read_at_its_radix() {
    let verified = [
        "contract_hex_literal_is_255",
        "contract_binary_literal_is_ten",
        "contract_octal_literal_is_fifteen",
        "contract_hex_underscore_is_65535",
        "contract_hex_with_suffix_is_255",
        "contract_hex_arithmetic_is_folded",
        "contract_hex_shift_amount",
        "contract_hex_mask_keeps_low_nibble",
        "contract_negative_hex_literal",
        "contract_uppercase_hex_prefix",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&["contract_hex_literal_is_not_zero_control"]) else {
        return;
    };
    let o = outcome(&report, "contract_hex_literal_is_not_zero_control");
    let FnOutcome::Failed { kind, detail, .. } = o else {
        panic!("the control must be refuted -- verifying it is the false proof, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the control got: {o}");
    // The witness is `255`, the value `0xFF` *should* be. Under the old truncating
    // read it would have been a proof, so the witness is the evidence the literal
    // is now read at radix 16.
    assert!(detail.contains("= 255"), "the witness should be `255`, got: {detail}");
}

/// A literal that does not fit the operand's signed width is refused, and the
/// false proof it used to allow is the point.
///
/// `128` for an `i8` is the bit pattern `0x80`, which is `-128` signed. A reader
/// that asked only whether the literal fits in eight *unsigned* bits accepted it, so
/// `x <= 128` was read as `x <= -128` and `ensures: ret <= 127` was *proved* for a
/// body returning `x`. rustc rejects `x <= 128` for an `i8` ("literal out of range
/// for `i8`"), so the correct outcome is a refusal. The `i8::MIN` boundary shares
/// the bit pattern and must still read, which is what keeps the fix from refusing
/// every `0x80`.
#[test]
fn an_out_of_range_literal_is_refused_not_wrapped() {
    let refused = [
        "contract_out_of_range_literal_is_refused",
        "contract_out_of_range_negation_is_refused",
        "contract_constant_vs_constant_out_of_range",
        "contract_constant_sum_overflow_is_refused",
        "contract_constant_underflow_is_refused",
        "contract_constant_div_overflow_is_refused",
        "contract_constant_signed_sum_overflow_is_refused",
        "contract_signed_literal_vs_unsigned_is_refused",
        "contract_signed_constant_sum_vs_unsigned_is_refused",
        "contract_signed_constant_mask_vs_unsigned_is_refused",
        // A negation of a constant is checked against the value it denotes, so a
        // negation that overflows its own type is refused (`-(i8::MIN)`, and the
        // wrapping shift `-(3 << 7)` that shares its bit pattern).
        "contract_negation_of_min_is_refused",
        "contract_negation_of_wrapping_shift_is_refused",
        // A shift *amount* is a value of its own `i32`, so an amount that wraps at
        // the operand's width but not at `i32` (`2 << 7` is `256`) is refused. A
        // nested suffix is in the inner shift's amount, so it does not fix the
        // outer amount's type (`2 << 7u8` is still the `i32` `256`), and a cast
        // fixes the type and overrides what it casts (`(1u8) as u16` is a `u16`,
        // so the amount is `257u16`).
        "contract_nested_shift_amount_overflow_is_refused",
        "contract_nested_shift_amount_sum_overflow_is_refused",
        "contract_nested_amount_suffix_does_not_fix_the_outer_width",
        "contract_cast_amount_operand_fixes_the_width",
    ];
    let Some(report) = verify_realistic(&refused) else { return };
    for name in refused {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "`{name}` must be refused, not verified -- verifying it is the false proof, got: {o}"
        );
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "`{name}` must be skipped (unreadable contract), got: {o}"
        );
    }
    let read = [
        "contract_min_bound_still_reads",
        "contract_negative_bound_reads_at_i16",
        "contract_constant_vs_constant_in_range",
        "contract_constant_sum_in_range_reads",
        "contract_constant_sum_wider_operand_reads",
        "contract_unsigned_literal_still_reads",
        "contract_unsigned_constant_sum_still_reads",
        "contract_unsigned_mask_still_reads",
        // The controls for the two classes above: an in-range negation and an
        // amount that fits `i32` both still read, so the refusals are pinned to
        // the overflow and not to the shape. A *typed* amount operand fixes the
        // amount's width, so `1u8 + (2 << 7)` is a `u8` amount (`2 << 7` is `0u8`)
        // and the shift rustc accepts must read rather than be refused.
        "contract_negation_of_max_still_reads",
        "contract_fitting_shift_amount_still_reads",
        "contract_typed_amount_operand_fixes_the_width",
    ];
    let Some(report) = verify_realistic(&read) else { return };
    for name in read {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must still read and verify, got: {o}");
    }
}

/// A signed element of a slice or array must be read as signed *in the contract*.
///
/// `bind_indexed_elem` (and the symbolic-index chain) recorded an element's
/// signedness for the executor's seeds but not for the parser's name table, so
/// `is_signed_name` reported an `i8` element as unsigned. A postcondition that
/// compares it with zero then reads as an unsigned comparison, which is *always
/// true* -- so `ensures: xs[0] >= 0` was reported verified for a body that returns
/// the element, a false proof with `i8::MIN` as the counterexample.
///
/// The existing `signed_slice_element_tripwire` did not catch this: its body reads
/// the element itself, so the *body's* (correct, executor-side) reading dominated
/// the verdict and it was already FAILED for the right reason. The bug only shows
/// when the element appears on the contract side alone, which is what these two
/// entries pin. Both are sensitive: removing either sign record makes them verify.
#[test]
fn a_signed_element_is_read_as_signed_in_the_contract() {
    let refuted = ["signed_slice_element_ensures_tripwire", "signed_array_chain_ensures_tripwire"];
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, detail, .. } = o else {
            panic!(
                "`{name}` is false at `i8::MIN` and must be refuted -- verifying it is \
                 the unsigned-reading false proof, got: {o}"
            );
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
        // The witness is `128`, the bit pattern of `i8::MIN`. Under the unsigned
        // reading the comparison is trivially true and there is no witness at all.
        assert!(detail.contains("= 128"), "the witness should be `128` (`i8::MIN`), got: {detail}");
    }
}

/// The corpus entries that pin *where* `!` binds, asserted end to end.
///
/// `!` is bitwise NOT on a value and negation on a predicate, and it binds tighter
/// than `==`, `&` and `as`. Each entry below separates one of those bindings, so a
/// reader that got one wrong would either fail to parse or return the other value.
/// The control is the `==` case: it is *false* under Rust's reading and must be
/// refuted, which is what makes the verifying entry next to it evidence rather than
/// a tool that proves everything.
#[test]
fn a_bang_binds_by_rusts_precedence_in_the_corpus() {
    let verified = [
        "contract_bang_binds_tighter_than_eq",
        "contract_bang_is_bitwise_not",
        "contract_bang_still_negates_a_predicate",
        "contract_bang_binds_tighter_than_a_cast",
        "contract_bang_binds_tighter_than_and",
        "contract_bang_paren_arithmetic_is_a_value",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let Some(report) = verify_realistic(&["contract_bang_binds_tighter_than_eq_control"]) else {
        return;
    };
    let o = outcome(&report, "contract_bang_binds_tighter_than_eq_control");
    let FnOutcome::Failed { .. } = o else {
        panic!(
            "`contract_bang_binds_tighter_than_eq_control` is false and must be refuted, got: {o}"
        );
    };
}

/// Two names of different signedness are refused, and the same-signedness pair
/// still reads.
///
/// `a > b` for an `i8` and a `u8` is `E0308: mismatched types` in rustc. The
/// reader used to pick a sign and decide it; the body reads each operand at its
/// own signedness, so the contract and the body could disagree about the operator's
/// meaning. Refusing keeps the answer "the tool could not run" rather than a verdict
/// on a program that does not compile. The control is the same comparison with both
/// operands `i8`: it is legal and must still verify, so the refusal is not a blanket
/// ban on two-name comparisons.
#[test]
fn a_mixed_signedness_comparison_is_refused_and_the_same_signedness_pair_reads() {
    let refused = [
        "contract_mixed_signedness_compare_is_refused",
        "contract_mixed_signedness_add_is_refused",
    ];
    let Some(report) = verify_realistic(&refused) else { return };
    for name in refused {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "`{name}` must be refused (skipped), not given a verdict, got: {o}"
        );
    }
    let Some(report) = verify_realistic(&["contract_same_signedness_compare_still_reads"]) else {
        return;
    };
    let o = outcome(&report, "contract_same_signedness_compare_still_reads");
    assert!(o.is_verified(), "the same-signedness control must still verify, got: {o}");
}

/// An untyped constant's complement is refused in an *equality*, not just an
/// ordering.
///
/// `!0` has no type of its own. Rust types an untyped constant as `i32`, so `!0`
/// is `-1` and `!0 == 255` is `false`: the postcondition holds for no input. The
/// reader carried the complement as a bit pattern at the scope's width, built
/// `255u8 == 255`, and *verified* it -- a false proof. `==`/`!=` "compare bit
/// patterns" was the reason given for leaving them readable, but here the two
/// readings are different *values* (`-1` vs `255`), so the shape is refused. The
/// control fixes the reading with a typed operand and must still verify.
#[test]
fn an_untyped_complement_equality_is_refused_and_a_typed_partner_reads() {
    let Some(report) = verify_realistic(&["contract_untyped_complement_equality_is_refused"])
    else {
        return;
    };
    let o = outcome(&report, "contract_untyped_complement_equality_is_refused");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "`!0 == 255` is `false` in Rust; it must be refused, never given a verdict, got: {o}"
    );
    let Some(report) =
        verify_realistic(&["contract_complement_of_literal_with_typed_partner_reads"])
    else {
        return;
    };
    let o = outcome(&report, "contract_complement_of_literal_with_typed_partner_reads");
    assert!(o.is_verified(), "a typed partner fixes the reading and must verify, got: {o}");
}

/// The complement of an *out-of-range* literal is refused, while a fitting one
/// still reads and a wider operand is untouched.
///
/// `!128` for an `i8` is a rustc `literal out of range for i8` error -- `128` does
/// not fit a signed eight-bit type -- even though the complement's *value* `127`
/// does. The reader built `!128` as the constant `127` and let the resize truncate
/// it with no check, so `y <= !128` read as `y <= 127` (`i8::MAX`) and *verified*
/// for a program rustc rejects. Two controls keep the refusal at the range: `!127`
/// fits an `i8`, and `!128` fits an `i16`, so both must be *decided* (each is a
/// real predicate, not a tautology, so the verdict is `Failed` with a witness) --
/// a blanket ban on `!`-of-`128` would leave them `Skipped`.
#[test]
fn a_complement_of_an_out_of_range_literal_is_refused() {
    let Some(report) = verify_realistic(&[
        "contract_complement_of_out_of_range_literal_is_refused",
        "contract_fitting_complement_still_reads",
        "contract_complement_reads_at_a_wider_operand",
    ]) else {
        return;
    };
    let o = outcome(&report, "contract_complement_of_out_of_range_literal_is_refused");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "`y <= !128` for an `i8` is a rustc range error; it must be refused, never given a \
         verdict, got: {o}"
    );
    for name in
        ["contract_fitting_complement_still_reads", "contract_complement_reads_at_a_wider_operand"]
    {
        let o = outcome(&report, name);
        assert!(
            !matches!(o, FnOutcome::Skipped { .. }),
            "{name} fits the operand type and must be decided, got: {o}"
        );
    }
}

/// Unary `-` on an *unsigned* name is refused, and a *signed* negation still reads.
///
/// `-x` for a `u8` is `E0600: cannot apply unary operator `-` to type `u8``. The
/// reader modelled it as `0 - x`, a value Rust never produces, so the shape is
/// refused rather than decided -- the same answer as a mixed-signedness pair. The
/// control negates a signed name, which is legal, and must still verify.
#[test]
fn an_unsigned_negation_is_refused_and_a_signed_negation_reads() {
    let Some(report) = verify_realistic(&["contract_unsigned_negation_is_refused"]) else { return };
    let o = outcome(&report, "contract_unsigned_negation_is_refused");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "`-x` for a `u8` does not compile and must be refused, got: {o}"
    );
    let Some(report) = verify_realistic(&["contract_signed_negation_still_reads"]) else { return };
    let o = outcome(&report, "contract_signed_negation_still_reads");
    assert!(o.is_verified(), "a negation of a signed name must still verify, got: {o}");
}

/// A contract literal widened to meet a *signed* operand zero-fills.
///
/// The fill comes from the constant's own signedness, not the operand it meets.
/// Rust's `(255u8 as i16)` is `255`, so `(x as i16) == 255` holds for every `u8`
/// `x`. Widening the literal from the operand's signed `i16` sign-extended it to
/// `65535` and *refuted* a postcondition Rust accepts -- a false refutation. The
/// control `254` is neither reading and must FAIL, so the fix is not "verify
/// everything".
#[test]
fn a_literal_widened_to_a_signed_operand_zero_fills() {
    let Some(report) = verify_realistic(&["contract_literal_widened_to_signed_zero_fills"]) else {
        return;
    };
    let o = outcome(&report, "contract_literal_widened_to_signed_zero_fills");
    assert!(o.is_verified(), "`255` widened to i16 is `255` and must verify, got: {o}");
    let Some(report) = verify_realistic(&["contract_literal_widened_to_signed_tripwire"]) else {
        return;
    };
    let o = outcome(&report, "contract_literal_widened_to_signed_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`254` is neither reading and must FAIL, got: {o}"
    );
}

/// Every literal and every constant `+ - *` intermediate is range-checked against
/// the type the expression meets, not only the value the fold produces.
///
/// The reader folds a constant expression to one value and used to range-check
/// only that value. Rust checks each literal and each intermediate: `2 & 128` for
/// an `i8` is a `literal out of range` error although the fold's value is `0`, and
/// `128 - 63` is rejected although its value `65` fits. The reader decided both --
/// a wrong verdict on a program rustc rejects, where the previous fix's class was
/// a false *proof*. Two controls keep the refusal at the range: the same literals
/// under a `u8` partner fit, and `-128` is rescued by the unary `-` because the
/// negated value, not the magnitude, is what meets the type.
#[test]
fn a_literal_inside_a_constant_fold_is_range_checked_too() {
    let refused = [
        "contract_literal_in_fold_out_of_range_is_refused",
        "contract_masked_literal_out_of_range_is_refused",
        "contract_constant_sum_value_out_of_range_is_refused",
        "contract_literal_in_difference_out_of_range_is_refused",
        "contract_literal_in_negated_fold_is_refused",
        "contract_complement_shift_amount_is_refused",
    ];
    let Some(report) = verify_realistic(&refused) else { return };
    for name in refused {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "`{name}` is a rustc range error and must be refused, never given a verdict, got: {o}"
        );
    }
    for name in
        ["contract_fold_literals_in_range_still_read", "contract_bare_negated_bound_still_reads"]
    {
        let Some(report) = verify_realistic(&[name]) else { return };
        let o = outcome(&report, name);
        assert!(o.is_verified(), "{name} fits the type it meets and must verify, got: {o}");
    }
}

/// A constant fold that mixes an *untyped* complement with a plain operand is
/// refused when its value depends on the signedness Rust infers for it.
///
/// A complement has no signedness of its own: it takes the one the type it meets
/// gives it. The reader guesses it from the other operand, and when no operand
/// fixes a sign the guess can disagree with the reading the fold finally gets.
/// `!127 - 63` is `128 - 63 = 65` unsigned but `i8::MIN - 63` -- a rustc overflow --
/// signed, so the reader decided `65` for a program rustc rejects: a wrong verdict.
/// `!127 * 2` is the same shape. A negated bare literal beside a complement
/// (`!100 * -0`) is `E0277` for a `u16` -- legal only at a signed type -- so it is
/// refused too. Two controls keep the refusal at the ambiguity: the same fold under
/// a wider partner is in range under both readings and reads, and a fold that
/// agrees under both readings (`(!0) - 1`) still reads.
#[test]
fn a_sign_ambiguous_untyped_fold_is_refused() {
    for name in [
        "contract_sign_ambiguous_fold_is_refused",
        "contract_sign_ambiguous_mul_is_refused",
        "contract_complement_with_negated_literal_is_refused",
    ] {
        let Some(report) = verify_realistic(&[name]) else { return };
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "`{name}` is sign-ambiguous and must be refused, never given a verdict, got: {o}"
        );
    }
    for name in [
        "contract_sign_ambiguous_fold_at_wider_width_reads",
        "contract_agreeing_untyped_fold_still_reads",
    ] {
        let Some(report) = verify_realistic(&[name]) else { return };
        let o = outcome(&report, name);
        assert!(o.is_verified(), "{name} agrees under both readings and must verify, got: {o}");
    }
}

/// A complement's *provisional* unsigned value must not be range-checked as if it
/// were a written literal, while a literal *under* the fold still is.
///
/// `y == !(!1 + 1)` for an `i8` `y` is valid Rust: `!1 + 1` is `-1` at `i8` and
/// `!(-1)` is `0`, so the contract is `y == 0`. The reader evaluates the fold
/// unsigned (`255`) because its type is not known until it meets the `i8`, and
/// range-checking that guess refused the contract although no `255` is written. The
/// fold now records only its operands' envelopes, so the guess is not checked -- the
/// control shows a genuine literal under the fold (`!128`) is still range-checked
/// against the type the complement meets and is refused.
#[test]
fn an_opaque_folds_provisional_value_is_not_range_checked() {
    let Some(report) =
        verify_realistic(&["contract_opaque_fold_provisional_value_is_not_range_checked"])
    else {
        return;
    };
    let o = outcome(&report, "contract_opaque_fold_provisional_value_is_not_range_checked");
    assert!(o.is_verified(), "`y == !(!1 + 1)` is `y == 0` and must verify, got: {o}");
    let Some(report) =
        verify_realistic(&["contract_literal_under_complement_is_still_range_checked"])
    else {
        return;
    };
    let o = outcome(&report, "contract_literal_under_complement_is_still_range_checked");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "`!128` is an `i8` range error and must be refused, got: {o}"
    );
}

/// The written magnitude of a suffixed literal is what Rust range-checks, and a
/// complement's operand envelope must not leak onto an unrelated literal that
/// shares the complement's value term.
///
/// `128i8` alone is a `literal out of range for i8` error and only `-128i8` is
/// legal, because the negation is what meets the type. Recording the *signed value*
/// (`-128`) instead of the written magnitude made the negation add `+128` to the
/// envelope and refuse the valid `-128i8`; it also made the positive `128i8`, which
/// rustc rejects, read as the in-range `-128` -- a wrong verdict in both directions.
/// The complement is worse: at eight bits `!128` is the constant `127`, which the
/// engine hash-conses with a separately written bare `127`, so recording the
/// operand envelope (`128`) on that shared id skipped the valid
/// `x == !128 && y == 127`. The envelope now travels in the operand's own payload.
///
/// Two follow-ups. A *nested* complement whose operand is a fold must union the
/// envelope it inherited with the one the fold recorded on its own term, or the
/// fold's out-of-range literal is dropped and the reader decides a contract rustc
/// rejects (`y == !(!1 - 200)` for an `i8`). And a *named bound* (`i8::MIN`) shares
/// its bit pattern with a bare or suffixed `128`, so the term-keyed envelope map
/// charged the literal's `128` to the bound and skipped a valid contract; the bound
/// is now built as a term of its own.
#[test]
fn a_suffixed_minimum_and_a_complement_operand_are_checked_where_they_are_written() {
    for name in [
        "contract_suffixed_positive_min_magnitude_is_refused",
        "contract_double_negated_min_is_refused",
        "contract_complement_operand_out_of_range_is_refused",
        "contract_negated_complement_operand_is_refused",
        "contract_nested_complement_fold_operand_is_refused",
    ] {
        let Some(report) = verify_realistic(&[name]) else { return };
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "`{name}` is a rustc range error and must be refused, never given a verdict, got: {o}"
        );
    }
    for name in [
        "contract_suffixed_min_literal_still_reads",
        "contract_suffixed_positive_literal_still_reads",
        "contract_complement_does_not_pollute_a_bare_literal",
        "contract_named_min_after_suffixed_min_reads",
        "contract_suffixed_min_after_named_min_reads",
        "contract_named_min_after_bare_128_reads",
    ] {
        let Some(report) = verify_realistic(&[name]) else { return };
        let o = outcome(&report, name);
        assert!(o.is_verified(), "{name} is valid Rust and must verify, got: {o}");
    }
}

/// An *opaque* constant (a complement) widened to a wider operand is refused, and
/// a *fold* is not.
///
/// A complement is taken at the *operand's* width, but the reader holds it at the
/// *scope's*. `!0` against a `u16` is `65535`, so `(x as u16 + !0) == 255` is false
/// in Rust; the reader held `255` and zero-extended it, and *verified* the equality
/// -- a false proof. The signed case fails the same way when the literal's top bit
/// is clear (`!128` against an `i16` is `-129`, not `127`). Both are refused. A
/// *fold* (`200 + 100`) is a value and must still verify.
#[test]
fn an_opaque_widening_is_refused_but_a_fold_widens() {
    let Some(report) = verify_realistic(&[
        "contract_opaque_widened_to_unsigned_is_refused",
        "contract_opaque_widened_to_signed_is_refused",
        "contract_fold_widens_to_unsigned_reads",
    ]) else {
        return;
    };
    for name in [
        "contract_opaque_widened_to_unsigned_is_refused",
        "contract_opaque_widened_to_signed_is_refused",
    ] {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "{name} must not verify -- the reader cannot model the complement at the operand width, got: {o}"
        );
    }
    let o = outcome(&report, "contract_fold_widens_to_unsigned_reads");
    assert!(o.is_verified(), "a fold widens exactly and must verify, got: {o}");
}

/// A *suffixed* literal keeps its own width, so a cast of it is not re-read from
/// the names in scope.
///
/// `128i16` is a sixteen-bit `128`, and `128i16 as i32` is `128` in Rust. Sizing
/// the literal from the scope instead -- eight bits here, the only names in scope
/// -- made `128i16` the bit pattern `0x80`, which the widening cast sign-extended
/// to `-128`, and *verified* `ensures: 128i16 as i32 == -128`, a postcondition Rust
/// calls false. The true counterpart (`== 128`) must verify, so the fix is not
/// "refuse every suffixed literal".
#[test]
fn a_suffixed_literal_keeps_its_own_width() {
    let Some(report) = verify_realistic(&[
        "contract_suffixed_literal_keeps_its_width",
        "contract_suffixed_literal_is_its_own_value",
    ]) else {
        return;
    };
    let o = outcome(&report, "contract_suffixed_literal_keeps_its_width");
    assert!(
        !o.is_verified(),
        "`128i16 as i32` is `128`, so `== -128` is false and must not verify, got: {o}"
    );
    let o = outcome(&report, "contract_suffixed_literal_is_its_own_value");
    assert!(o.is_verified(), "`128i16 as i32 == 128` is true and must verify, got: {o}");
}

/// A fold that touches a complement is a width-dependent bit pattern, so its
/// widening is refused; the valid masked and shifted shapes still read.
///
/// `!0 + 2` is `1` in Rust (the complement is `-1`), so
/// `(x as i16 + 2) == !0 + 2` is false; the reader held the complement at the
/// scope's width, added `2` to get `257`, and a later resize truncated it into
/// `i16`'s `1`, *verifying* the false equality. `!0 & 1` is `1` at any width and
/// `!0 >> 0` is `!0`, so both of those must still verify -- the refusal is drawn
/// at the width *depending* on the operand, not at the complement.
#[test]
fn a_complement_fold_widening_is_refused_but_masks_and_shifts_read() {
    let Some(report) = verify_realistic(&[
        "contract_complement_fold_widening_is_refused",
        "contract_complement_mask_widens_exactly",
        "contract_complement_shift_by_zero_reads",
        "contract_complement_division_with_typed_operand_reads",
    ]) else {
        return;
    };
    let o = outcome(&report, "contract_complement_fold_widening_is_refused");
    assert!(!o.is_verified(), "`(x as i16 + 2) == !0 + 2` is false and must not verify, got: {o}");
    for name in [
        "contract_complement_mask_widens_exactly",
        "contract_complement_shift_by_zero_reads",
        "contract_complement_division_with_typed_operand_reads",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "{name} is a valid contract and must verify, got: {o}");
    }
}

/// An untyped fold that *overflows* the operand width is refused, while a fold
/// that fits still reads.
///
/// `!0 + 1` is `256` at the scope's width; against a `u8` that is a rustc
/// `arithmetic operation will overflow` error (`!0` is `255`), but the reader
/// truncated the scope-width fold to the partner's width and read `(!0 + 1) < 1u8`
/// as `0 < 1` -- *verified* for a program rustc rejects. `(!0 + 2) == 1u8` failed
/// the same way (`257` truncated to `1`). Both must be refused. `200 + 100` is
/// `300` at any width holding it, so it is width-independent and must still read.
#[test]
fn an_untyped_fold_overflow_is_refused_but_a_fitting_fold_reads() {
    let Some(report) = verify_realistic(&[
        "contract_untyped_fold_overflow_is_refused",
        "contract_untyped_fold_overflow_equality_is_refused",
        "contract_fitting_fold_still_reads",
    ]) else {
        return;
    };
    for name in [
        "contract_untyped_fold_overflow_is_refused",
        "contract_untyped_fold_overflow_equality_is_refused",
    ] {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "{name} folds an untyped constant into a value that overflows the operand width \
             (`E0308`/overflow in Rust) and must be refused, got: {o}"
        );
    }
    let o = outcome(&report, "contract_fitting_fold_still_reads");
    assert!(o.is_verified(), "`200 + 100` is width-independent and must verify, got: {o}");
}

/// A shift of an *untyped* constant whose width Rust infers is refused when it is
/// only valid at the scope's width, while a shift that is valid at every width
/// reads.
///
/// `255 >> 8` is fine at the scope's width (32, from a `u32` name in scope), but
/// the operand has no type of its own: against a `u8` partner `255` is a `u8`, and
/// a shift by its own width is a rustc `arithmetic operation will overflow`. The
/// reader verified `255 >> 8 <= x` on a program rustc rejects. `(255 >> 1) >= y`
/// for an `i8` `y` failed the same way (`255` is a rustc `literal out of range`).
/// Both must be refused. `1 << 4` is `16` at any width holding it, and a shift of a
/// typed name has a known width, so both must still read.
#[test]
fn an_untyped_shift_that_needs_a_wider_operand_is_refused_but_a_fitting_shift_reads() {
    let Some(report) = verify_realistic(&[
        "contract_untyped_shift_amount_over_narrow_width_is_refused",
        "contract_untyped_left_shift_amount_over_narrow_width_is_refused",
        "contract_untyped_shift_operand_out_of_narrow_range_is_refused",
        "contract_fitting_untyped_shift_still_reads",
        "contract_typed_shift_still_reads",
    ]) else {
        return;
    };
    for name in [
        "contract_untyped_shift_amount_over_narrow_width_is_refused",
        "contract_untyped_left_shift_amount_over_narrow_width_is_refused",
        "contract_untyped_shift_operand_out_of_narrow_range_is_refused",
    ] {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "{name} shifts an untyped constant by an amount (or with a value) that is only \
             valid at the scope's width, not the width Rust infers from the partner, and must \
             be refused, got: {o}"
        );
    }
    for name in ["contract_fitting_untyped_shift_still_reads", "contract_typed_shift_still_reads"] {
        let o = outcome(&report, name);
        assert!(
            o.is_verified(),
            "{name} is a shift whose width is known or whose value fits every width, and must \
             verify, got: {o}"
        );
    }
}

/// A `u128`-suffixed literal is *refused*, not panicked.
///
/// The suffix records width 128, and the range check that guards the literal
/// computes `1u128 << w`. At `w == 128` that shift panics in a debug build (it
/// wraps to a wrong `max` in release, which then lets a 128-bit literal reach
/// `smt::word` -- itself an assertion). The refusal has to come *before* the
/// shift. The two literals here are both small, so the value is not the problem;
/// the *type* is. This pins that the reader reports the function as skipped
/// instead of taking the run down, which is what a panic does.
#[test]
fn a_u128_suffix_literal_is_refused_not_panicked() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: 0u128 == 0u128,\n}\npub fn f(x: u8) -> u8 { x }";
    let Some(o) = verify_src("f", src) else { return };
    let FnOutcome::Skipped { reason } = o else {
        panic!("a `u128`-suffixed literal must be refused, got: {o}");
    };
    assert!(
        reason.contains("128") && reason.contains("64-bit"),
        "the refusal should name the width and the engine limit, got: {reason}"
    );
}

/// A *symbolic* masked operand keeps its type, so a signed/unsigned pairing is
/// refused rather than given a signed reading.
///
/// `x & 128` for a `u8` is a `u8`; masking does not change its operand's type.
/// Marking the result untyped (`Sign::Literal`) let `refuse_mixed_signedness`
/// accept `(x & 128) == y` for a signed `y` -- a pairing rustc rejects (E0308) --
/// and decide it as a signed comparison. The contract must be refused, and the
/// valid *constant* mask (`(!0 & 1)`, width-independent) must still read.
#[test]
fn a_symbolic_mask_keeps_its_type_but_a_constant_mask_still_widens() {
    let Some(report) = verify_realistic(&[
        "contract_symbolic_mask_keeps_its_type",
        "contract_complement_mask_widens_exactly",
    ]) else {
        return;
    };
    let o = outcome(&report, "contract_symbolic_mask_keeps_its_type");
    assert!(
        !o.is_verified(),
        "`(x & 128) == y` pairs a `u8` with an `i8` and must be refused, got: {o}"
    );
    let o = outcome(&report, "contract_complement_mask_widens_exactly");
    assert!(
        o.is_verified(),
        "a constant width-independent mask still widens and must verify, got: {o}"
    );
}

/// A constant whose *type is fixed* may not meet a partner of another width.
///
/// `-1i8` is an `i8`, so `-1i8 < (x as i16)` is `E0308` even though both operands
/// are signed; `refuse_mixed_signedness` passes them, so the width is the only
/// remaining evidence, and `align_widths` used to resize the constant and erase it
/// — *verifying* the contract. A *bare* negation (`-1`) has no width of its own, so
/// it still meets a wider operand. The mismatch and the valid control are asserted
/// together, because the rule must refuse only a fixed width.
#[test]
fn a_fixed_width_constant_may_not_meet_a_partner_of_another_width() {
    let Some(report) = verify_realistic(&[
        "contract_fixed_width_constant_vs_wider_cast_is_refused",
        "contract_two_fixed_width_constants_are_refused",
        "contract_bare_negation_meets_a_wider_operand",
    ]) else {
        return;
    };
    for name in [
        "contract_fixed_width_constant_vs_wider_cast_is_refused",
        "contract_two_fixed_width_constants_are_refused",
    ] {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "{name} compares a fixed-width constant with a differently-sized operand \
             (`E0308`) and must be refused, got: {o}"
        );
    }
    let o = outcome(&report, "contract_bare_negation_meets_a_wider_operand");
    assert!(
        o.is_verified(),
        "a bare negation infers its width and is well-typed, so it must verify, got: {o}"
    );
}

/// A *typed* constant mask keeps its type, so a pairing of the other signedness is
/// refused rather than decided — in **both** directions.
///
/// `-1i8 & 1` is an `i8` and `1u8 & 1` is a `u8`, even though both compute the
/// small positive `1`: the mask takes the typed operand's type and `==` never
/// coerces. Marking the constant result `Literal` hid the type, so a pairing with
/// the *other* signedness -- `E0308` in Rust -- was read as `1 == y` and
/// *verified*. The first fix excluded only a *signed* typed operand, leaving the
/// unsigned half open; both must be refused, and the same mask against a partner of
/// its own signedness must still verify.
#[test]
fn a_typed_constant_mask_keeps_its_type() {
    let Some(report) = verify_realistic(&[
        "contract_signed_mask_vs_unsigned_is_refused",
        "contract_signed_mask_with_signed_partner_reads",
        "contract_unsigned_mask_vs_signed_is_refused",
        "contract_unsigned_mask_with_unsigned_partner_reads",
    ]) else {
        return;
    };
    for name in [
        "contract_signed_mask_vs_unsigned_is_refused",
        "contract_unsigned_mask_vs_signed_is_refused",
    ] {
        let o = outcome(&report, name);
        assert!(
            !o.is_verified(),
            "{name} pairs a typed mask with the other signedness \
                                    (`E0308`) and must be refused, got: {o}"
        );
    }
    for name in [
        "contract_signed_mask_with_signed_partner_reads",
        "contract_unsigned_mask_with_unsigned_partner_reads",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "{name} is well-typed and must verify, got: {o}");
    }
}
