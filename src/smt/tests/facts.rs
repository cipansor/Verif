//! What is said of a product that is not computed has to be true of every product.

use crate::smt::blast::Lessons;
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
    fn number(&mut self, w: u8) -> u64 {
        let all = u64::MAX >> (64 - w);
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => all - self.next() % 3,
            _ => (self.next() & all) >> (self.next() % u64::from(w)),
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
        let all = u64::MAX >> (64 - w);
        let (a, b) = (r.number(w), r.number(w));
        // The second is often next to the first.
        let mut near = |x: u64| match r.next() % 4 {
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
            let mut lessons = Lessons::NONE;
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
                lessons.push(with_engine(|e| e.terms.open(out.0)), x, y);
            }
            let allowed = with_engine(|e| {
                let p = e.terms.open(p.0);
                e.allows(p, &lessons)
            });
            assert!(allowed, "round {round}: {op:?} of {a}, {b} and {c}, {d} at {w} bits");
        });
    }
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
                e.allows(p, &Lessons::NONE)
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
