//! What is said of a product that is not computed has to be true of every product.

use crate::smt::engine::with_engine;
use crate::smt::semantics::apply;
use crate::smt::term::Op;
use crate::smt::*;

/// A repeatable stream of numbers.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 >> 11
    }

    /// Numbers of every length, and those at the edges.
    fn number(&mut self, w: u8) -> u128 {
        let all = u128::MAX >> (128 - w);
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => all - u128::from(self.next() % 3),
            _ => (u128::from(self.next()) & all) >> (self.next() % u64::from(w)),
        }
    }
}

/// Two products that are what they are. The facts must allow them, whichever numbers they
/// are said about, or something false could be proved.
#[test]
fn every_fact_is_true_of_what_the_operator_gives() {
    let mut r = Random(0x2545_f491_4f6c_dd1d);
    let rounds = if cfg!(feature = "std") { 6000 } else { 300 };
    for round in 0..rounds {
        let w = [7, 8, 16][round % 3];
        let op = [Op::Mul, Op::UDiv, Op::URem, Op::Mul][round / 3 % 4];
        let all = u128::MAX >> (128 - w);
        let (a, b) = (r.number(w), r.number(w));
        // The second is often next to the first.
        let mut near = |x: u128| match r.next() % 4 {
            0 => x,
            1 => (x + 1) & all,
            2 => x.wrapping_sub(1) & all,
            _ => r.number(w),
        };
        let (mut c, mut d) = (near(a), near(b));
        if r.next() % 2 == 0 {
            (c, d) = (d, c);
        }
        with_fresh(|| {
            let mut points = std::vec::Vec::new();
            let mut p = truth(true);
            for (i, (x, y)) in [(a, b), (c, d)].into_iter().enumerate() {
                let of = |k: u32| var_named(3 * i as u32 + k, w);
                let (vx, vy) = (of(0), of(1));
                let out = match op {
                    Op::Mul => mul(vx, vy),
                    Op::UDiv => udiv(vx, vy),
                    _ => urem(vx, vy),
                };
                let is = apply(op, x, y, 0, w, w).unwrap();
                for (v, k) in [(vx, x), (vy, y), (of(2), is)] {
                    p = and(p, eq_const(v, k));
                }
                p = and(p, eq(out, of(2)));
                let about = |r: &mut Random, x| if r.next() % 2 == 0 { x } else { r.number(w) };
                let (x, y) = (about(&mut r, x), about(&mut r, y));
                points.push((x, y));
            }
            let allowed = with_engine(|e| {
                let p = e.terms.open(p.0);
                e.allows(p, &points)
            });
            assert!(allowed, "round {round}: {op:?} of {a}, {b} and {c}, {d} at {w} bits");
        });
    }
}

/// The same of products and quotients of different widths, with factors that were widened
/// and with factors next to a quotient of the other.
#[test]
fn every_fact_is_true_across_widths() {
    let mut r = Random(0x1234_5678_9abc_def1);
    let mut kinds = [0; 6];
    for round in 0..if cfg!(feature = "std") { 12_000 } else { 200 } {
        let (v, w) = [(8, 16), (7, 14), (8, 8), (10, 16), (8, 20)][round % 5];
        let all = |w: u8| u128::MAX >> (128 - w);
        let (a, b) = (r.number(v), r.number(v));
        let quotient = apply(Op::UDiv, a, b, 0, v, v).unwrap();
        // A factor near a quotient by the other, or the operand itself.
        let x = match r.next() % 6 {
            0 | 1 => a,
            2 => quotient,
            3 => (quotient + 1) & all(v),
            4 => quotient.wrapping_sub(1) & all(v),
            _ => r.number(v),
        };
        let signed = r.next() % 2 == 0;
        let first = [Op::Mul, Op::UDiv, Op::UDiv][r.next() as usize % 3];
        let swap = r.next() % 2 == 0;
        kinds[usize::from(first == Op::Mul) * 2 + usize::from(signed)] += 1;
        with_fresh(|| {
            let mut p = truth(true);
            let mut known = |i: u32, w: u8, k: u128| {
                let v = var_named(i, w);
                p = and(p, eq_const(v, k));
                v
            };
            let (va, vb, vx) = (known(0, v, a), known(1, v, b), known(2, v, x));
            let magnitude = |v: Var, k: u128, w: u8| {
                let k = crate::smt::semantics::signed(k, w).unsigned_abs();
                (ite(negative(v), sub(word(0, w), v), v), k)
            };
            let one = match (first, signed) {
                (Op::Mul, _) => (mul(va, vb), Op::Mul, a, b),
                (_, true) => {
                    let ((sa, ka), (sb, kb)) = (magnitude(va, a, v), magnitude(vb, b, v));
                    (udiv(sa, sb), Op::UDiv, ka, kb)
                }
                _ => (udiv(va, vb), Op::UDiv, a, b),
            };
            let wide = |t: Var, k: u128| match signed {
                true => (sign_extend(t, w), apply(Op::Extend, k, 0, 0, v, w).unwrap()),
                false => (truncate(t, w), k),
            };
            let ((wx, kx), (wy, ky)) = (wide(vx, x), wide(vb, b));
            let other = match swap {
                true => (mul(wy, wx), Op::Mul, ky, kx),
                false => (mul(wx, wy), Op::Mul, kx, ky),
            };
            let mut points = std::vec::Vec::new();
            for (i, (term, op, x, y)) in [one, other].into_iter().enumerate() {
                let width = bits(term);
                let is = apply(op, x, y, 0, width, width).unwrap();
                p = and(p, eq_const(term, is));
                let about = |r: &mut Random, x| if i == 0 { x } else { r.number(width) };
                let (x, y) = (about(&mut r, x), about(&mut r, y));
                points.push((x, y));
            }
            let allowed = with_engine(|e| {
                let p = e.terms.open(p.0);
                e.allows(p, &points)
            });
            assert!(
                allowed,
                "round {round}: {first:?} of {a}, {b} at {v} bits and {x} * {b} at {w} bits, \
                 signed: {signed}"
            );
        });
    }
    if cfg!(feature = "std") {
        assert!(kinds[..4].iter().all(|k| *k > 500), "{kinds:?}");
    }
}

/// A product can be asked about at its own width, at a wider one, and as a division. The
/// three are one question, for signed numbers as well.
#[cfg(feature = "std")]
#[test]
fn a_product_is_one_number_at_every_width() {
    with_fresh(|| {
        let (x, y) = (var(32), var(32));
        let (z, s) = ((truncate(x, 64), truncate(y, 64)), (sign_extend(x, 64), sign_extend(y, 64)));
        let (u, i) = (mul(z.0, z.1), mul(s.0, s.1));
        let some = not(eq_const(y, 0));
        let over = and(some, ult(udiv(word(u128::from(u32::MAX), 32), y), x));
        assert_eq!(prove(iff(over, ugt_const(u, u128::from(u32::MAX)))), Verdict::Valid);
        for wide in [u, i] {
            assert_eq!(prove(eq(truncate(wide, 32), mul(x, y))), Verdict::Valid);
        }
        let fits = eq(sign_extend(mul(x, y), 64), i);
        let small =
            |v| and(slt(v, word(1000, 32)), sgt(v, word(0u32.wrapping_sub(1000).into(), 32)));
        assert_eq!(prove_implies(and(small(x), small(y)), fits), Verdict::Valid);
        assert!(matches!(prove(fits), Verdict::Counterexample(_)));
    });
}

/// What is left of a number, whether it is rounded down or up to a multiple.
#[cfg(feature = "std")]
#[test]
fn rounding_to_a_multiple_leaves_less_than_the_divisor() {
    with_fresh(|| {
        let (a, b) = (var(64), var(64));
        let small = and(ult_const(a, 100_000), and(ult_const(b, 1000), not(eq_const(b, 0))));
        let one = word(1, 64);
        let up = ite(eq_const(urem(a, b), 0), udiv(a, b), add(udiv(a, b), one));
        let whole = mul(up, b);
        let near = and(ule(a, whole), ult(whole, add(a, b)));
        assert_eq!(prove_implies(small, near), Verdict::Valid);
        let nearer = and(ule(a, whole), ult(add(whole, one), add(a, b)));
        assert!(matches!(prove_implies(small, nearer), Verdict::Counterexample(_)));
        let down = sub(a, urem(a, b));
        assert_eq!(prove(eq_const(urem(down, b), 0)), Verdict::Valid);
        assert_eq!(prove(eq(udiv(down, b), udiv(a, b))), Verdict::Valid);
    });
}

/// A quotient times what was divided by, and the rest, with every number for each.
#[test]
fn a_quotient_and_its_rest_are_the_whole() {
    let mut r = Random(77);
    for round in 0..if cfg!(feature = "std") { 2000 } else { 100 } {
        let (a, b) = (r.number(8), r.number(8));
        with_fresh(|| {
            let (x, y, z) = (var(8), var(8), var(8));
            let q = apply(Op::UDiv, a, b, 0, 8, 8).unwrap();
            let p = and(eq_const(x, a), eq_const(y, b));
            let p = and(p, eq_const(z, (q * b) & 255));
            let p = and(p, eq(mul(udiv(x, y), y), z));
            let allowed = with_engine(|e| {
                let p = e.terms.open(p.0);
                e.allows(p, &[])
            });
            assert!(allowed, "round {round}: {a} / {b}");
        });
    }
    if cfg!(feature = "std") {
        with_fresh(|| {
            let (x, y) = (var(64), var(64));
            let some = not(eq_const(y, 0));
            let whole = eq(add(mul(udiv(x, y), y), urem(x, y)), x);
            assert_eq!(prove(whole), Verdict::Valid);
            assert_eq!(prove_implies(some, ult(sub(x, mul(udiv(x, y), y)), y)), Verdict::Valid);
            let by = |k| (udiv(x, word(k, 64)), urem(x, word(k, 64)));
            let ((q, r), hundred) = (by(10), by(100).0);
            assert_eq!(prove(eq(add(mul(q, word(10, 64)), r), x)), Verdict::Valid);
            assert_eq!(prove(ule(hundred, q)), Verdict::Valid);
        });
    }
}

/// Where the facts leave an input that is none, they learn from it, and what they say in
/// the end is what the circuit says.
#[test]
fn a_product_set_apart_is_the_product() {
    with_fresh(|| {
        let (x, y) = (var(8), var(8));
        for k in 1..60 {
            let p = and(eq(mul(x, y), word(k, 8)), and(ult_const(x, 16), ult_const(y, 16)));
            let found = (1..16).any(|a| k % a == 0 && k / a < 16);
            match find_model(p) {
                Verdict::Counterexample(c) => {
                    let (a, b) = (c.value_of(0).unwrap(), c.value_of(1).unwrap());
                    assert!(found && a * b % 256 == k && a < 16 && b < 16, "{k}: {c}");
                }
                v => assert!(v == Verdict::Unsat && !found, "{k}: {v}"),
            }
        }
        // The largest there is is 999 * 999.
        let (x, y) = (truncate(var(16), 32), truncate(var(16), 32));
        let small = and(ult_const(x, 1000), ult_const(y, 1000));
        assert_eq!(prove_implies(small, ult_const(mul(x, y), 998_002)), Verdict::Valid);
        let v = prove_implies(small, ult_const(mul(x, y), 998_001));
        assert!(matches!(v, Verdict::Counterexample(_)), "{v}");
    });
}
