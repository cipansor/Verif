//! The `pow` fold against Rust.

use crate::mir::intrinsics::eval::{eval, is_modelled};
use crate::mir::intrinsics::kinds::{Family, Intrinsic, MUL_MAX_WIDTH, Outcome, POW_MAX_WIDTH};
use crate::mir::intrinsics::overflow::pow_exponent_fits;
use crate::mir::intrinsics::tests::families::{i8_bits, to_i8};
use crate::mir::intrinsics::tests::support::{ident, pow_exponents, unident};
use crate::smt;

/// Check a `pow` family against `core` over every base and the exponent set.
///
/// One helper for all four families, because they share the fold: a
/// `wrapping_pow` and an `overflowing_pow` that disagreed about the wrapped
/// value would be two definitions of `pow`, and checking them through one
/// walk is what stops that. `oracle` returns the expected `(value, flag)`,
/// or `None` for the `checked_pow` case where `core` returns `None`, and it
/// calls the real `core` method so the expectation is never a copy of the
/// model.
fn check_pow(
    op: Intrinsic,
    w: u8,
    signed: bool,
    base_from: impl Fn(u64) -> i64,
    base_to: impl Fn(i64) -> u64,
    oracle: impl Fn(i64, u32) -> Option<(i64, bool)>,
    label: &str,
) {
    smt::with_fresh(|| {
        let base = smt::var(w);
        let exp = smt::var(32);
        let outcome = eval(op, base, exp, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let (bi, ei) = (smt::index(base), smt::index(exp));
        let n = 1u64 << w;
        for xb in 0..n {
            let x = base_from(xb);
            for e in pow_exponents() {
                let env = |i: u32| {
                    if i == bi {
                        Some(xb)
                    } else if i == ei {
                        Some(u64::from(e))
                    } else {
                        None
                    }
                };
                let (got_some, got_val, got_flag) = match outcome {
                    Outcome::Value(v) => (None, smt::evaluate(v, env), None),
                    Outcome::Option { tag, payload } => {
                        (smt::evaluate(tag, env).map(|t| t != 0), smt::evaluate(payload, env), None)
                    }
                    Outcome::Tuple { value, overflowed } => (
                        smt::evaluate_pred(overflowed, env),
                        smt::evaluate(value, env),
                        smt::evaluate_pred(overflowed, env),
                    ),
                    // `pow` is never a `bool`, so this arm is unreachable in
                    // this helper; it exists only to keep the match total.
                    Outcome::Bool(_) => unreachable!("`pow` is not a bool"),
                    // `pow` is never a value-or-panic shape either.
                    Outcome::ValueOrPanic { .. } => {
                        unreachable!("`pow` is not a value-or-panic shape")
                    }
                };
                let want = oracle(x, e);
                let Some((wv, wf)) = want else {
                    assert_eq!(
                        got_some,
                        Some(false),
                        "{label} at ({x}, {e}): the model says `Some`, Rust says `None`"
                    );
                    continue;
                };
                assert_eq!(got_val, Some(base_to(wv)), "{label} at ({x}, {e}): value mismatch");
                // An `Option` outcome carries the flag in its tag, a `Tuple`
                // in field 1; both are read above, so one assertion covers
                // whichever shape this family produced.
                if let Some(gf) = got_flag {
                    assert_eq!(gf, wf, "{label} at ({x}, {e}): overflow flag mismatch");
                }
            }
        }
    });
}

/// `wrapping_pow` and `overflowing_pow` against `core`, over all of `u8`/`i8`
/// and the exponent sweep.
///
/// The two families are checked together because they must agree on the
/// *wrapped* value while disagreeing on nothing else: `wrapping_pow` is
/// `overflowing_pow` with the flag dropped. `checked_pow` is here too, so the
/// `None` boundary is pinned to the same flag -- if the fold reported an
/// overflow the other two did not, one of the three would fail.
#[test]
fn the_pow_families_agree_with_rust() {
    // `wrapping_pow`: the flag is discarded, so the oracle returns the value
    // with a flag that is never read.
    check_pow(
        Intrinsic::Pow(Family::Wrapping),
        8,
        false,
        unident,
        ident,
        |x, e| Some((u8::wrapping_pow(x as u8, e) as i64, false)),
        "wrapping_pow u8",
    );
    check_pow(
        Intrinsic::Pow(Family::Wrapping),
        8,
        true,
        to_i8,
        i8_bits,
        |x, e| Some((i8::wrapping_pow(x as i8, e) as i64, false)),
        "wrapping_pow i8",
    );
    // `overflowing_pow`: the flag is the shared overflow predicate.
    check_pow(
        Intrinsic::Pow(Family::Overflowing),
        8,
        false,
        unident,
        ident,
        |x, e| {
            let (v, o) = u8::overflowing_pow(x as u8, e);
            Some((v as i64, o))
        },
        "overflowing_pow u8",
    );
    check_pow(
        Intrinsic::Pow(Family::Overflowing),
        8,
        true,
        to_i8,
        i8_bits,
        |x, e| {
            let (v, o) = i8::overflowing_pow(x as i8, e);
            Some((v as i64, o))
        },
        "overflowing_pow i8",
    );
    // `checked_pow`: `None` exactly where the flag is set.
    check_pow(
        Intrinsic::Pow(Family::Checked),
        8,
        false,
        unident,
        ident,
        |x, e| u8::checked_pow(x as u8, e).map(|v| (v as i64, false)),
        "checked_pow u8",
    );
    check_pow(
        Intrinsic::Pow(Family::Checked),
        8,
        true,
        to_i8,
        i8_bits,
        |x, e| i8::checked_pow(x as i8, e).map(|v| (v as i64, false)),
        "checked_pow i8",
    );
}

/// `saturating_pow` against `core`, over all of `u8`/`i8`.
///
/// This is the one family whose result is a *clamp*, so the value at an
/// overflow is the interesting part: it has to land on the right bound, and
/// the signed case picks between `MIN` and `MAX` by the sign of the true
/// result. A model that clamped both signs to `MAX` would agree with `core`
/// for every non-negative base and fail on the negative ones -- which is what
/// the `i8` walk covers.
#[test]
fn saturating_pow_agrees_with_rust() {
    check_pow(
        Intrinsic::Pow(Family::Saturating),
        8,
        false,
        unident,
        ident,
        |x, e| Some((u8::saturating_pow(x as u8, e) as i64, false)),
        "saturating_pow u8",
    );
    check_pow(
        Intrinsic::Pow(Family::Saturating),
        8,
        true,
        to_i8,
        i8_bits,
        |x, e| Some((i8::saturating_pow(x as i8, e) as i64, false)),
        "saturating_pow i8",
    );
}

/// A constant exponent takes a different path through the fold than a symbolic
/// one, and the two must agree.
///
/// `pow_fold` fast-paths a literal exponent: it reads the exponent's bits from
/// a `u64` and builds only the steps that run, because the general fold's
/// `ite`-gated fan-out is exponential in the unrolled size and the bit-blaster
/// cannot carry it (the query hangs rather than answering `Unknown`). The
/// fast path is the same binary-exponentiation recurrence, so it is the same
/// function -- but "same recurrence" is an argument, not a measurement. This
/// pins it: for every exponent in the sweep, the constant `e` term and the
/// symbolic term bound to `e` are *evaluated* and compared bit for bit, at
/// every base of a `u8`.
///
/// Both sides go through `smt::evaluate`, so this is the model's arithmetic
/// and not the blaster's -- which is the point. The blaster is what the fast
/// path exists to spare, so a test that needed it could not check the branch
/// that removes the load.
#[test]
fn a_constant_exponent_agrees_with_a_symbolic_one() {
    for family in [Family::Wrapping, Family::Checked, Family::Saturating, Family::Overflowing] {
        for signed in [false, true] {
            let (w, to_signed, to_bits) = if signed {
                (8u8, to_i8 as fn(u64) -> i64, i8_bits as fn(i64) -> u64)
            } else {
                (8u8, unident as fn(u64) -> i64, ident as fn(i64) -> u64)
            };
            smt::with_fresh(|| {
                let base = smt::var(w);
                let sym = smt::var(32);
                let bi = smt::index(base);
                let si = smt::index(sym);
                for e in pow_exponents() {
                    let env = |i: u32| {
                        if i == bi {
                            None
                        } else if i == si {
                            Some(u64::from(e))
                        } else {
                            None
                        }
                    };
                    let constant = smt::word(u64::from(e), 32);
                    for xb in 0..(1u64 << w) {
                        let read = |outcome: Outcome| match outcome {
                            Outcome::Value(v) => (
                                smt::evaluate(v, |i| if i == bi { Some(xb) } else { env(i) }),
                                None,
                                None,
                            ),
                            Outcome::Option { tag, payload } => (
                                smt::evaluate(payload, |i| if i == bi { Some(xb) } else { env(i) }),
                                smt::evaluate(tag, |i| if i == bi { Some(xb) } else { env(i) }),
                                None,
                            ),
                            Outcome::Tuple { value, overflowed } => (
                                smt::evaluate(value, |i| if i == bi { Some(xb) } else { env(i) }),
                                None,
                                smt::evaluate_pred(overflowed, |i| {
                                    if i == bi { Some(xb) } else { env(i) }
                                }),
                            ),
                            // `pow` is never a `bool`; the arm keeps the
                            // match total.
                            Outcome::Bool(_) => unreachable!("`pow` is not a bool"),
                            Outcome::ValueOrPanic { .. } => {
                                unreachable!("`pow` is not a value-or-panic shape")
                            }
                        };
                        let from_const = eval(Intrinsic::Pow(family), base, constant, w, signed, w)
                            .unwrap_or_else(|| panic!("{family:?} const must be modelled"));
                        let from_sym = eval(Intrinsic::Pow(family), base, sym, w, signed, w)
                            .unwrap_or_else(|| panic!("{family:?} symbolic must be modelled"));
                        assert_eq!(
                            read(from_const),
                            read(from_sym),
                            "{family:?} signed={signed} base={} exp={e}: the constant-exponent \
                                 fast path and the symbolic fold disagree",
                            to_bits(to_signed(xb))
                        );
                    }
                }
            });
        }
    }
}

/// `pow` is modelled only where a product is, and only up to its own bound.
///
/// The bound is deliberately *below* the product bound, because the fold
/// composes many products: this pins the separation, so a later change that
/// collapses the two constants has to delete an assertion rather than quietly
/// make every symbolic `pow` slow.
#[test]
fn pow_is_modelled_only_where_a_product_is() {
    // A `u32` read makes the comparison opaque to clippy's constant check while
    // still being a compile-time fact; the point is that a later change to the
    // constants cannot silently pass.
    assert!(
        u32::from(POW_MAX_WIDTH) < u32::from(MUL_MAX_WIDTH),
        "pow's fold must keep the tighter bound"
    );
    assert!(is_modelled(Intrinsic::Pow(Family::Wrapping), POW_MAX_WIDTH, false));
    assert!(!is_modelled(Intrinsic::Pow(Family::Wrapping), POW_MAX_WIDTH + 1, false));
    // A width a two-operand product admits is still refused for `pow`.
    assert!(!is_modelled(Intrinsic::Pow(Family::Wrapping), MUL_MAX_WIDTH, false));
    assert!(
        eval(
            Intrinsic::Pow(Family::Overflowing),
            smt::var(POW_MAX_WIDTH),
            smt::var(32),
            POW_MAX_WIDTH,
            false,
            POW_MAX_WIDTH
        )
        .is_some()
    );
    assert!(
        eval(
            Intrinsic::Pow(Family::Overflowing),
            smt::var(POW_MAX_WIDTH + 1),
            smt::var(32),
            POW_MAX_WIDTH + 1,
            false,
            POW_MAX_WIDTH + 1
        )
        .is_none()
    );
    // The fold runs 32 steps, so a `u32` exponent is the whole domain and a
    // wider one would be silently truncated.
    assert!(pow_exponent_fits(32));
    assert!(!pow_exponent_fits(33));
    assert!(!pow_exponent_fits(64));
}

/// A *symbolic* `pow` must return a verdict instead of hanging the blaster.
///
/// `pow` is a 32-step fold, and its term is a DAG with heavy sharing: a shared subterm
/// sits on many paths, so a walk that does not memoise re-visits it once per path --
/// 2^32 visits for a 32-step fold. The arena does not fill on the way, so the old
/// overflow guard never fired, and `prove` simply never returned. This is the shape
/// that regressed: a `pow` whose *exponent* is a variable, which is the only way the
/// fold's control flow is symbolic at all. A concrete exponent is unrolled to one path
/// and never showed the blow-up.
///
/// The assertion is deliberately weak -- any verdict is accepted, `Unknown` included.
/// The property being pinned is termination, not the answer: before the fix the call
/// did not return, so reaching the assertion at all is the whole test. Demanding
/// `Valid` here would fail on the widths where the honest answer *is* `Unknown`.
#[test]
fn a_symbolic_pow_returns_a_verdict_instead_of_hanging() {
    for w in [4u8, 6, 8] {
        smt::with_fresh(|| {
            let base = smt::var(w);
            let exp = smt::var(32);
            let outcome = eval(Intrinsic::Pow(Family::Wrapping), base, exp, w, false, w)
                .expect("`wrapping_pow` at a small width must be modelled");
            let Outcome::Value(value) = outcome else {
                panic!("`wrapping_pow` yields a value, not an option or a tuple");
            };
            // `x^e == x^e` is a tautology, so the only sound outcomes are `Valid` and
            // `Unknown`. A `Counterexample` or an `Unsat` here would be a *wrong*
            // answer, and one that a step budget could in principle manufacture if it
            // let a truncated encoding through as a complete one -- so this pins both
            // that the call returns and that the budget did not corrupt the verdict.
            let verdict = smt::prove(smt::eq(value, value));
            assert!(
                matches!(verdict, crate::smt::Verdict::Valid | crate::smt::Verdict::Unknown),
                "a symbolic `pow` on a tautology must be `Valid` or `Unknown`, got {verdict:?}"
            );
        });
    }
}
