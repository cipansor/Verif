//! Arithmetic, its overflow conditions and conversions, against Rust's own.

use crate::mir::exec::arith::{binary, overflow_pred};
use crate::mir::exec::rvalue::convert;
use crate::mir::exec::value::Value;
use crate::mir::parse::{BinOp, Int};
use crate::smt::{self, Var};

const INTS: [Int; 8] =
    [Int::U8, Int::I8, Int::U16, Int::I16, Int::U32, Int::I32, Int::U64, Int::I64];

/// The number a pattern stands for.
fn number(bits: u64, int: Int) -> i128 {
    let w = int.width();
    let low = i128::from(bits) & ((1i128 << w) - 1);
    if int.is_signed() && low >> (w - 1) == 1 { low - (1i128 << w) } else { low }
}

fn pattern(k: i128, int: Int) -> u64 {
    (k & ((1i128 << int.width()) - 1)) as u64
}

fn range(int: Int) -> std::ops::RangeInclusive<i128> {
    let w = int.width();
    if int.is_signed() {
        -(1i128 << (w - 1))..=(1i128 << (w - 1)) - 1
    } else {
        0..=(1i128 << w) - 1
    }
}

/// All values at eight bits; the ends, the middle and the powers of two otherwise.
fn samples(int: Int) -> Vec<u64> {
    if int.width() == 8 {
        return (0..256).collect();
    }
    let ends = [*range(int).start(), *range(int).end(), 0];
    let mut v: Vec<i128> = ends.iter().flat_map(|e| (-2..=2).map(move |d| e + d)).collect();
    v.extend((2..int.width()).step_by(3).flat_map(|k| [1 << k, (1 << k) - 1, -(1 << k)]));
    let mut v: Vec<u64> = v.into_iter().map(|k| pattern(k, int)).collect();
    v.sort_unstable();
    v.dedup();
    v
}

/// `x op y`, or something out of every range when not even an `i128` holds it.
fn exact(op: BinOp, x: i128, y: i128) -> i128 {
    match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        _ => x.checked_mul(y).unwrap_or(i128::MAX),
    }
}

/// The condition is what stands between an overflowing function and "cannot panic", so it
/// is compared at every pair, both ways: with two inputs, and with a constant on either
/// side, which the multiplication treats apart.
#[test]
fn an_overflow_is_exactly_a_result_out_of_range() {
    for int in INTS {
        let (w, points) = (int.width(), samples(int));
        for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
            let check = |x: Var, y: Var, xb: &[u64], yb: &[u64]| {
                let over =
                    overflow_pred(op, x, y, int.is_signed()).expect("these have a condition");
                let (xi, yi) =
                    (smt::is_var(x).then(|| smt::index(x)), smt::is_var(y).then(|| smt::index(y)));
                for &a in xb {
                    for &b in yb {
                        let env =
                            |i| if Some(i) == xi { Some(a) } else { (Some(i) == yi).then_some(b) };
                        let want = !range(int).contains(&exact(op, number(a, int), number(b, int)));
                        let got = smt::evaluate_pred(over, env);
                        // A 64-bit product goes through a divider deeper than the walk.
                        if got.is_none() && w == 64 && op == BinOp::Mul {
                            continue;
                        }
                        assert_eq!(got, Some(want), "{} {op:?} of {a:#x}, {b:#x}", int.name());
                    }
                }
            };
            smt::with_fresh(|| check(smt::var(w), smt::var(w), &points, &points));
            for &c in points.iter().step_by(if w == 8 { 3 } else { 1 }) {
                // A product by a constant leaves the range next to a multiple of it, so
                // that is where the other operand is tried.
                let k = number(c, int);
                let near = [*range(int).start(), *range(int).end()]
                    .into_iter()
                    .filter(|_| k != 0)
                    .flat_map(|e| (-2..=2).map(move |d| e / k + d))
                    .filter(|x| range(int).contains(x))
                    .map(|x| pattern(x, int));
                let at: Vec<u64> = points.iter().copied().chain(near).collect();
                smt::with_fresh(|| {
                    check(smt::var(w), smt::word(c, w), &at, &[c]);
                });
                smt::with_fresh(|| {
                    check(smt::word(c, w), smt::var(w), &[c], &at);
                });
            }
        }
    }
}

/// `check` above reads a constant operand from the term, so its own value is what counts.
/// This pins the two cases a formula by division gets wrong.
#[test]
fn a_constant_product_at_its_edges() {
    let over = |x: i128, c: i128, int: Int| {
        smt::with_fresh(|| {
            let v = smt::var(int.width());
            let p = overflow_pred(
                BinOp::Mul,
                v,
                smt::word(pattern(c, int), int.width()),
                int.is_signed(),
            );
            smt::evaluate_pred(p.unwrap(), |_| Some(pattern(x, int)))
        })
    };
    for int in [Int::I8, Int::I64] {
        let min = *range(int).start();
        assert_eq!(over(min, -1, int), Some(true), "`MIN * -1` is one past `MAX`");
        assert_eq!(over(min + 1, -1, int), Some(false));
        assert_eq!(over(min, 0, int), Some(false));
        assert_eq!(over(min / 2, 2, int), Some(false));
        assert_eq!(over(min / 2 - 1, 2, int), Some(true));
    }
}

#[test]
fn every_operator_computes_what_rust_does() {
    use BinOp::*;
    for int in INTS {
        let (w, points) = (int.width(), samples(int));
        smt::with_fresh(|| {
            let (x, y) = (smt::var(w), smt::var(w));
            let (xi, yi) = (smt::index(x), smt::index(y));
            for op in
                [Add, Sub, Mul, Div, Rem, BitAnd, BitOr, BitXor, Eq, Ne, Lt, Le, Gt, Ge, Shl, Shr]
            {
                // The divider at 64 bits is deeper than the evaluator walks.
                if matches!(op, Div | Rem) && w > 32 {
                    continue;
                }
                let got = binary(op, &Value::Word(x, int), &Value::Word(y, int));
                for &a in &points {
                    for &b in &points {
                        let env = |i| if i == xi { Some(a) } else { (i == yi).then_some(b) };
                        let (p, q) = (number(a, int), number(b, int));
                        // rustc puts an `assert` in front of these.
                        if matches!(op, Div | Rem) && (q == 0 || !range(int).contains(&(p / q))) {
                            continue;
                        }
                        let shift = (b & u64::from(w - 1)) as u32;
                        let want = match op {
                            Add | Sub => pattern(exact(op, p, q), int),
                            Mul => pattern(p.wrapping_mul(q), int),
                            Div => pattern(p / q, int),
                            Rem => pattern(p % q, int),
                            BitAnd => a & b,
                            BitOr => a | b,
                            BitXor => a ^ b,
                            Shl => pattern(p << shift, int),
                            Shr => pattern(p >> shift, int),
                            Eq => u64::from(p == q),
                            Ne => u64::from(p != q),
                            Lt => u64::from(p < q),
                            Le => u64::from(p <= q),
                            Gt => u64::from(p > q),
                            Ge => u64::from(p >= q),
                        };
                        let got = match got {
                            Value::Word(v, t) => {
                                assert_eq!(t, int, "{op:?} keeps the type");
                                smt::evaluate(v, env)
                            }
                            Value::Bool(p) => smt::evaluate_pred(p, env).map(u64::from),
                            ref v => panic!("{op:?} gave {v:?}"),
                        };
                        assert_eq!(got, Some(want), "{} {op:?} of {a:#x}, {b:#x}", int.name());
                    }
                }
            }
        });
    }
}

/// `as` extends by the sign of what it converts *from*.
#[test]
fn a_conversion_extends_by_its_source() {
    for from in INTS {
        for to in INTS {
            smt::with_fresh(|| {
                let v = convert(smt::var(from.width()), from, to);
                for a in samples(from) {
                    let want = pattern(number(a, from), to);
                    let got = smt::evaluate(v, |_| Some(a));
                    assert_eq!(got, Some(want), "{a:#x} from `{}` to `{}`", from.name(), to.name());
                }
            });
        }
    }
}
