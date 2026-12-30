//! Arithmetic, its overflow conditions and conversions, against Rust's own.

use crate::mir::exec::arith::{binary, overflow_pred};
use crate::mir::exec::rvalue::convert;
use crate::mir::exec::value::Value;
use crate::mir::parse::{BinOp, Int};
use crate::smt::{self, Var};

const INTS: [Int; 10] = [
    Int::U8,
    Int::I8,
    Int::U16,
    Int::I16,
    Int::U32,
    Int::I32,
    Int::U64,
    Int::I64,
    Int::U128,
    Int::I128,
];

/// A number of any of the types, with its sign apart so that a `u128` fits as well.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Number {
    negative: bool,
    size: u128,
}

impl Number {
    fn of(k: i128) -> Number {
        Number { negative: k < 0, size: k.unsigned_abs() }
    }

    fn neg(self) -> Number {
        Number { negative: !self.negative && self.size != 0, ..self }
    }
}

/// The number a pattern stands for.
fn number(bits: u128, int: Int) -> Number {
    let unused = 128 - u32::from(int.width());
    match int.is_signed() {
        true => Number::of((bits << unused) as i128 >> unused),
        false => Number { negative: false, size: bits },
    }
}

fn pattern(k: Number, int: Int) -> u128 {
    let bits = if k.negative { k.size.wrapping_neg() } else { k.size };
    bits & (u128::MAX >> (128 - int.width()))
}

fn less(x: Number, y: Number) -> bool {
    match (x.negative, y.negative) {
        (true, true) => x.size > y.size,
        (false, false) => x.size < y.size,
        (negative, _) => negative,
    }
}

/// The least and the largest number of a type.
fn ends(int: Int) -> [Number; 2] {
    let all = u128::MAX >> (128 - int.width());
    match int.is_signed() {
        true => [
            Number { negative: true, size: all / 2 + 1 },
            Number { negative: false, size: all / 2 },
        ],
        false => [Number::of(0), Number { negative: false, size: all }],
    }
}

fn contains(int: Int, k: Number) -> bool {
    let [least, most] = ends(int);
    k.size <= if k.negative { least.size } else { most.size }
}

/// All values at eight bits; the ends, the middle and the powers of two otherwise.
fn samples(int: Int) -> Vec<u128> {
    if int.width() == 8 {
        return (0..256).collect();
    }
    let all = u128::MAX >> (128 - int.width());
    let around = [0, all / 2, all / 2 + 1].into_iter();
    let mut v: Vec<u128> =
        around.flat_map(|e| (0..5).map(move |d| e.wrapping_add(d).wrapping_sub(2) & all)).collect();
    v.extend(
        (2..int.width())
            .step_by(if int.width() > 64 { 7 } else { 3 })
            .flat_map(|k| [1 << k, (1 << k) - 1, (1u128 << k).wrapping_neg() & all]),
    );
    v.sort_unstable();
    v.dedup();
    v
}

/// `x op y`, or nothing when it is out of every range.
fn exact(op: BinOp, x: Number, y: Number) -> Option<Number> {
    let sum = |x: Number, y: Number| {
        if x.negative == y.negative {
            return Some(Number { size: x.size.checked_add(y.size)?, ..x });
        }
        let (more, less) = if x.size >= y.size { (x, y) } else { (y, x) };
        let size = more.size - less.size;
        Some(Number { negative: more.negative && size != 0, size })
    };
    match op {
        BinOp::Add => sum(x, y),
        BinOp::Sub => sum(x, y.neg()),
        _ => {
            let size = x.size.checked_mul(y.size)?;
            Some(Number { negative: x.negative != y.negative && size != 0, size })
        }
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
            let check = |x: Var, y: Var, xb: &[u128], yb: &[u128]| {
                let over =
                    overflow_pred(op, x, y, int.is_signed()).expect("these have a condition");
                let (xi, yi) =
                    (smt::is_var(x).then(|| smt::index(x)), smt::is_var(y).then(|| smt::index(y)));
                for &a in xb {
                    for &b in yb {
                        let env =
                            |i| if Some(i) == xi { Some(a) } else { (Some(i) == yi).then_some(b) };
                        let exact = exact(op, number(a, int), number(b, int));
                        let want = !exact.is_some_and(|k| contains(int, k));
                        let got = smt::evaluate_pred(over, env);
                        // A wide product goes through a divider deeper than the walk.
                        if got.is_none() && w >= 64 && op == BinOp::Mul {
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
                let near = ends(int).into_iter().filter(|_| k.size != 0).flat_map(|e| {
                    let edge = e.size / k.size;
                    let sizes = (0..5).map(move |d| edge.saturating_add(d).saturating_sub(2));
                    let both = sizes.map(|size| Number { negative: false, size });
                    let both = both.flat_map(|x| [x, x.neg()]);
                    both.filter(|x| contains(int, *x)).map(|x| pattern(x, int))
                });
                let at: Vec<u128> = points.iter().copied().chain(near).collect();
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
        let bits = |k| pattern(Number::of(k), int);
        smt::with_fresh(|| {
            let v = smt::var(int.width());
            let p = overflow_pred(BinOp::Mul, v, smt::word(bits(c), int.width()), int.is_signed());
            smt::evaluate_pred(p.unwrap(), |_| Some(bits(x)))
        })
    };
    for (int, min) in
        [(Int::I8, i8::MIN.into()), (Int::I64, i64::MIN.into()), (Int::I128, i128::MIN)]
    {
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
            let all = u128::MAX >> (128 - w);
            let of = |negative, size| pattern(Number { negative, size }, int);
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
                        let minus_one = Number::of(-1);
                        if matches!(op, Div | Rem)
                            && (q.size == 0 || q == minus_one && p == ends(int)[0])
                        {
                            continue;
                        }
                        let shift = (b & u128::from(w - 1)) as u32;
                        let want = match op {
                            Add => a.wrapping_add(b) & all,
                            Sub => a.wrapping_sub(b) & all,
                            Mul => a.wrapping_mul(b) & all,
                            Div => of(p.negative != q.negative, p.size / q.size),
                            Rem => of(p.negative, p.size % q.size),
                            BitAnd => a & b,
                            BitOr => a | b,
                            BitXor => a ^ b,
                            Shl => a << shift & all,
                            Shr if p.negative => ((a | !all) as i128 >> shift) as u128 & all,
                            Shr => a >> shift,
                            Eq => u128::from(a == b),
                            Ne => u128::from(a != b),
                            Lt => u128::from(less(p, q)),
                            Le => u128::from(!less(q, p)),
                            Gt => u128::from(less(q, p)),
                            Ge => u128::from(!less(p, q)),
                        };
                        let got = match got {
                            Value::Word(v, t) => {
                                assert_eq!(t, int, "{op:?} keeps the type");
                                smt::evaluate(v, env)
                            }
                            Value::Bool(p) => smt::evaluate_pred(p, env).map(u128::from),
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
