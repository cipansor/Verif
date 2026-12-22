//! Drivers that compare a model with Rust, pair by pair.

use crate::mir::intrinsics::eval::eval;
use crate::mir::intrinsics::kinds::{Intrinsic, Outcome};
use crate::smt;

/// Walk every pair of `w`-bit inputs, calling `f(x, y)` for each.
pub(crate) fn each_pair(w: u8, mut f: impl FnMut(u64, u64)) {
    let n = 1u64 << w;
    for x in 0..n {
        for y in 0..n {
            f(x, y);
        }
    }
}

/// The concrete meaning of an outcome under one input pair.
///
/// The outcome holds *terms*; `smt::evaluate` turns "the model computed
/// this" into "the model computed this value", which is what can be compared
/// against Rust.
pub(crate) fn read(
    outcome: Outcome,
    ai: u32,
    bi: u32,
    x: u64,
    y: u64,
) -> (Option<bool>, Option<u64>) {
    let env = |i: u32| {
        if i == ai {
            Some(x)
        } else if i == bi {
            Some(y)
        } else {
            None
        }
    };
    match outcome {
        Outcome::Value(v) => (None, smt::evaluate(v, env)),
        Outcome::Option { tag, payload } => {
            (smt::evaluate(tag, env).map(|t| t != 0), smt::evaluate(payload, env))
        }
        // A `(T, bool)`: the value is read like a plain one, and the flag is
        // reported through the same `Option<bool>` channel the `Option` tag
        // uses. The two are distinguishable by the caller because a `Tuple`
        // never has a `None` flag -- it is always `Some` -- while an `Option`
        // outcome's tag can be `0`. `check_tuple` reads it that way.
        Outcome::Tuple { value, overflowed } => {
            (smt::evaluate_pred(overflowed, env), smt::evaluate(value, env))
        }
        // A `bool`: there is no value channel, so it is reported through the
        // `Option<bool>` channel the tag uses. `check_bool` reads it that way.
        Outcome::Bool(p) => (smt::evaluate_pred(p, env), None),
        // A value-or-panic outcome is the unary `abs` or the three-operand
        // `clamp`, neither of which is served by this two-channel reader.
        Outcome::ValueOrPanic { .. } => {
            unreachable!("a value-or-panic outcome is read by its own helper")
        }
    }
}

/// Build `op`'s term once, then check every input pair against `rust`.
///
/// `rust` answers with the `core` result for a pair: `Some(v)` when the
/// operation is defined, `None` when `checked_*` would return `None`. A
/// saturating or wrapping operation always answers `Some`, which is the point
/// -- those never fail. `from_bits`/`to_bits` reinterpret the bit pattern as
/// the signed type for the oracle and back.
pub(crate) fn check(
    op: Intrinsic,
    w: u8,
    signed: bool,
    from_bits: impl Fn(u64) -> i64,
    to_bits: impl Fn(i64) -> u64,
    rust: impl Fn(i64, i64) -> Option<i64>,
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let b = smt::var(w);
        let outcome = eval(op, a, b, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(w, |xb, yb| {
            let (x, y) = (from_bits(xb), from_bits(yb));
            let want = rust(x, y);
            let (got_some, got_val) = read(outcome, ai, bi, xb, yb);
            match (got_some, want) {
                // An `Option` outcome, checked against a `checked_*`.
                (Some(true), Some(r)) => assert_eq!(
                    got_val,
                    Some(to_bits(r)),
                    "{label} at ({x}, {y}): the model says {got_val:?}, Rust says {r}"
                ),
                (Some(true), None) => {
                    panic!("{label} at ({x}, {y}): the model says `Some`, Rust says `None`")
                }
                (Some(false), Some(r)) => {
                    panic!("{label} at ({x}, {y}): the model says `None`, Rust says `{r}`")
                }
                (Some(false), None) => {}
                // A plain value, checked against a total operation.
                (None, Some(r)) => assert_eq!(
                    got_val,
                    Some(to_bits(r)),
                    "{label} at ({x}, {y}): the model says {got_val:?}, Rust says {r}"
                ),
                (None, None) => {
                    panic!("{label}: a plain outcome cannot match a failing oracle")
                }
            }
        });
    });
}

/// The unsigned reinterpretations: a bit pattern is the value, both ways.
pub(crate) fn ident(v: i64) -> u64 {
    v as u64
}

pub(crate) fn unident(bits: u64) -> i64 {
    bits as i64
}

/// Check a two-operand `(T, bool)` model against `rust` over every input pair.
///
/// The generic [`check`] cannot serve here. It reads a `Tuple`'s flag through
/// the same `Option<bool>` channel an `Option` tag uses, and its arms treat
/// `false` as "the operation is undefined" -- which is right for a `checked_*`
/// but wrong for an `overflowing_*`, whose value is defined everywhere and
/// whose flag is a *result*, not a definedness bit. So the flag is compared on
/// its own, at every pair, as the pair `overflowing_*` actually returns.
pub(crate) fn check_tuple(
    op: Intrinsic,
    w: u8,
    signed: bool,
    from_bits: impl Fn(u64) -> i64,
    to_bits: impl Fn(i64) -> u64,
    rust: impl Fn(i64, i64) -> (i64, bool),
    label: &str,
) {
    smt::with_fresh(|| {
        let a = smt::var(w);
        let b = smt::var(w);
        let outcome = eval(op, a, b, w, signed, w)
            .unwrap_or_else(|| panic!("{label} at {w} bits must be modelled"));
        let Outcome::Tuple { value, overflowed } = outcome else {
            panic!("{label} must produce a tuple");
        };
        let (ai, bi) = (smt::index(a), smt::index(b));
        each_pair(w, |xb, yb| {
            let (x, y) = (from_bits(xb), from_bits(yb));
            let (want_val, want_flag) = rust(x, y);
            let env = |i: u32| {
                if i == ai {
                    Some(xb)
                } else if i == bi {
                    Some(yb)
                } else {
                    None
                }
            };
            assert_eq!(
                smt::evaluate(value, env),
                Some(to_bits(want_val)),
                "{label} at ({x}, {y}): value mismatch"
            );
            assert_eq!(
                smt::evaluate_pred(overflowed, env),
                Some(want_flag),
                "{label} at ({x}, {y}): overflow flag mismatch"
            );
        });
    });
}

/// The exponents a `pow` walk sweeps.
///
/// `pow`'s exponent is a `u32`, so the full cross product is `2^32` per base
/// and cannot be walked. The sweep is instead the range where the fold's
/// *control flow* can differ -- every exponent up to 256 covers all values
/// whose low eight bits vary -- plus the boundaries where a step's gating
/// changes: `2^k - 1`, `2^k`, `2^k + 1` for every `k` in the fold, and the
/// extremes. Between them those exercise every branch of the unrolled fold,
/// including the "no higher bit remains" cut at each position.
pub(crate) fn pow_exponents() -> Vec<u32> {
    let mut e: Vec<u32> = (0..=256).collect();
    // The `2^k +/- 1` boundaries only matter where the *gate* flips, and the
    // low 17 positions are where a `u8`/`i8` base can still be in range; past
    // that every exponent overflows every base, and the extremes below pin the
    // high gates.
    for k in 0..=16u32 {
        let p = 1u32 << k;
        e.push(p.wrapping_sub(1));
        e.push(p);
        e.push(p.wrapping_add(1));
    }
    e.extend([u32::MAX, u32::MAX - 1, u32::MAX / 2, u32::MAX / 2 + 1, 1 << 30, (1 << 24) + 1]);
    e.sort_unstable();
    e.dedup();
    e
}
