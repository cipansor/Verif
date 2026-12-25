//! What is said of terms against numbers, and what has to be found.

use crate::smt::engine::with_engine;
use crate::smt::linear::read::Reader;
use crate::smt::linear::sum::Sum;
use crate::smt::linear::system::Is;
use crate::smt::term::Id;
use crate::smt::tests::random::Random;
use crate::smt::*;

/// A word of `w` bits made of the variables with any operation there is.
fn word_of(r: &mut Random, vars: &[Var], w: u8, depth: u32) -> Var {
    if depth == 0 || r.below(5) == 0 {
        return match r.below(4) {
            0 => word(r.below(1 << w).into(), w),
            _ => truncate(vars[r.below(vars.len() as u64) as usize], w),
        };
    }
    let depth = depth - 1;
    let a = word_of(r, vars, w, depth);
    match r.below(18) {
        0 => ite(fact(r, vars, depth), a, word_of(r, vars, w, depth)),
        1 | 2 => bxor(a, all_ones(w)),
        3 => shl(a, r.below(u64::from(w) + 1) as u32),
        4 => lshr(a, r.below(u64::from(w) + 1) as u32),
        5 => ashr(a, r.below(u64::from(w) + 1) as u32),
        6 => truncate(sign_extend(a, w + 2), w),
        7 => truncate(word_of(r, vars, w + 2, depth), w),
        8 => {
            let narrow = w.saturating_sub(2).max(1);
            let x = word_of(r, vars, narrow, depth);
            if r.below(2) == 0 { truncate(x, w) } else { sign_extend(x, w) }
        }
        n => {
            let b = match r.below(3) {
                0 => word(r.below(1 << w).into(), w),
                _ => word_of(r, vars, w, depth),
            };
            match n {
                9 | 10 => add(a, b),
                11 => sub(a, b),
                12 => mul(a, b),
                13 => udiv(a, b),
                14 => urem(a, b),
                15 => band(a, b),
                16 => bor(a, b),
                _ => bxor(a, b),
            }
        }
    }
}

/// A word of 128 bits, which is less than zero as often as not. The numbers are small, so that
/// some of these are the same.
fn wide_of(r: &mut Random, vars: &[Var], depth: u32) -> Var {
    if depth == 0 || r.below(4) == 0 {
        let w = 1 + r.below(4) as u8;
        return truncate(word_of(r, vars, w, depth), 128);
    }
    let a = wide_of(r, vars, depth - 1);
    match r.below(7) {
        0 | 1 => add(a, wide_of(r, vars, depth - 1)),
        2 => mul(a, word(r.below(4).into(), 128)),
        3 => shl(a, r.below(3) as u32),
        _ => sub(a, wide_of(r, vars, depth - 1)),
    }
}

fn fact(r: &mut Random, vars: &[Var], depth: u32) -> Pred {
    if r.below(8) == 0 {
        let (a, b) = (wide_of(r, vars, depth + 1), wide_of(r, vars, depth));
        return match r.below(5) {
            0 => eq(a, b),
            1 => not(eq(a, b)),
            2 => ult(a, b),
            3 => ult(b, a),
            _ => ult(truncate(a, 4), truncate(b, 4)),
        };
    }
    if depth > 0 && r.below(4) == 0 {
        let (p, q) = (fact(r, vars, depth - 1), fact(r, vars, depth - 1));
        return match r.below(4) {
            0 => and(p, q),
            1 => or(p, q),
            2 => not(iff(p, q)),
            _ => implies(p, q),
        };
    }
    let w = 1 + r.below(4) as u8;
    let (a, b) = (word_of(r, vars, w, depth), word_of(r, vars, w, depth));
    match r.below(7) {
        // Whether a product is too large is asked like this.
        n @ (5 | 6) => {
            let most = if n == 5 { all_ones(w) } else { word_of(r, vars, w, depth) };
            let is_too_large = ult(udiv(most, a), b);
            if r.below(3) == 0 { is_too_large } else { not(is_too_large) }
        }
        0 => eq(a, b),
        1 => not(eq(a, b)),
        2 => ult(a, b),
        3 => ule(a, b),
        _ => slt(a, b),
    }
}

/// The numbers of all atoms for one input.
fn numbers(is: &[Is], input: &dyn Fn(u32) -> u128) -> Vec<i128> {
    let mut out: Vec<i128> = Vec::new();
    for atom in is {
        let of = |s: &Sum| value(s, &out);
        let n = match atom {
            Is::Term(id) => {
                let t = with_engine(|e| e.terms.close(*id));
                evaluate(Var(t), |i| Some(input(i))).unwrap() as i128
            }
            Is::Over(s, by) => of(s).div_euclid(*by),
            Is::Holds(s) => (of(s) <= 0).into(),
            Is::Product(x, y) => out[*x as usize] * out[*y as usize],
        };
        out.push(n);
    }
    out
}

fn value(s: &Sum, atoms: &[i128]) -> i128 {
    s.plus + s.of.iter().map(|(x, n)| atoms[*x as usize] * n).sum::<i128>()
}

/// Every statement, and every room, is right for each input that the facts allow. One that is
/// not would prove what is false.
#[test]
fn what_is_said_is_true() {
    let mut r = Random(0x9e37_79b9_7f4a_7c15);
    let (mut statements, mut never, mut found) = (0, 0, 0);
    for round in 0..6000 {
        with_fresh(|| {
            let vars = [var(3), var(3), var(3)];
            let input = |k: u32| move |i: u32| u128::from(k >> (3 * i) & 7);
            let mut p = truth(true);
            for _ in 0..1 + r.below(4) {
                p = and(p, fact(&mut r, &vars, 2));
            }
            let allowed = |k: &u32| evaluate_pred(p, |i| Some(input(*k)(i))).unwrap();
            let allowed: Vec<u32> = (0..1 << 9).filter(allowed).collect();
            let facts: Vec<Id> = with_engine(|e| {
                let p = e.terms.open(p.0);
                e.terms.conjuncts(p)
            });
            let (mut system, is) = with_engine(|e| {
                let mut reader = Reader::new(&e.terms);
                for f in &facts {
                    if !reader.system.wrong {
                        reader.add(*f);
                    }
                }
                {
                    let is = reader.system.is.clone();
                    (reader.system, is)
                }
            });
            never += u32::from(allowed.is_empty());
            if system.wrong {
                assert!(allowed.is_empty(), "round {round}: {:?}", allowed[0]);
                found += 1;
                return;
            }
            statements += system.says.len();
            for k in &allowed {
                let numbers = numbers(&is, &input(*k));
                for (x, (n, (from, to))) in numbers.iter().zip(&system.rooms).enumerate() {
                    assert!(from <= n && n <= to, "round {round}, input {k}: {:?}", is[x]);
                }
                for s in &system.says {
                    assert!(value(s, &numbers) <= 0, "round {round}, input {k}: {s:?} {is:?}");
                }
            }
            if system.is_contradiction() {
                assert!(allowed.is_empty(), "round {round}: {:?}", allowed[0]);
                found += 1;
            }
        });
    }
    assert!(statements > 20_000, "{statements} statements");
    assert!(never > 1000 && found * 4 > never * 3, "{found} of {never} were found");
}

/// Whether arithmetic finds that `p` is true for every input.
fn is_found(p: Pred) -> bool {
    with_engine(|e| {
        let p = e.terms.open(p.0);
        let mut system = e.arithmetic(p, false);
        system.is_wrong() || system.is_contradiction()
    })
}

#[track_caller]
fn finds(pre: Pred, post: Pred) {
    assert!(is_found(implies(pre, post)));
}

#[test]
fn what_code_needs_is_found() {
    with_fresh(|| {
        let [i, j, n, m] = [0; 4].map(|_| var(64));
        let one = word(1, 64);
        finds(ult(i, n), ule(add(i, one), n));
        finds(and(ult(i, n), ule(n, m)), ult(i, m));
        finds(and(ult(i, j), and(ult(j, n), ule(n, m))), ult(add(i, one), m));
        // The middle of two, as it is written without an overflow.
        let middle = add(i, lshr(sub(j, i), 1));
        finds(ule(i, j), and(ule(i, middle), ule(middle, j)));
        finds(and(ult(i, j), ule(j, n)), ult(middle, n));
        // What is left gets less.
        finds(and(ult(i, n), ult_const(n, 1 << 60)), ult(sub(n, add(i, one)), sub(n, i)));
        // And by one, in as many bits as a number of steps has.
        let wide = |x| truncate(x, 128);
        let left = |i| ite(ult(i, n), sub(wide(n), wide(i)), word(0, 128));
        let by = |k| eq_const(sub(left(i), left(add(i, one))), k);
        finds(ult(i, n), by(1));
        assert!(!is_found(implies(ult(i, n), by(2))));
        assert!(!is_found(not(eq_const(sub(left(i), left(j)), u128::MAX))));
        // Something is taken away, and something smaller added.
        finds(and(ule(j, i), and(ule(i, n), ult(m, j))), ule(add(sub(i, j), m), n));
        finds(ule_const(i, 1000), ule_const(mul(i, word(4000, 64)), 4_000_000));
        // Rounding up to a multiple of eight.
        let up = band(add(i, word(7, 64)), word(u64::MAX.into(), 64) - word(7, 64));
        finds(ult_const(i, 1 << 60), and(ule(i, up), ult(up, add(i, word(8, 64)))));
    });
}

/// Quotients and remainders by constants.
#[test]
fn hours_minutes_and_seconds_are_found() {
    with_fresh(|| {
        let s = var(32);
        let by = |a: Var, n: u128| udiv(a, word(n, 32));
        let left = |a: Var, n: u128| urem(a, word(n, 32));
        finds(truth(true), eq(by(by(s, 60), 60), by(s, 3600)));
        let (h, m) = (by(s, 3600), left(by(s, 60), 60));
        let hours = mul(h, word(3600, 32));
        let all = add(add(hours, mul(m, word(60, 32))), left(s, 60));
        finds(truth(true), eq(all, s));
        finds(ult_const(s, 86400), ult_const(h, 24));
        assert!(!is_found(ult_const(h, 1000)));
    });
}

/// The upper half of a product, from products of halves.
#[test]
fn a_high_product_is_found() {
    for w in [8, 16, 31] {
        with_fresh(|| {
            let (a, b, half) = (var(2 * w), var(2 * w), u32::from(w));
            let is_not_too_large = |x, y| not(ult(udiv(all_ones(2 * w), y), x));
            let (up, low) = (|x| lshr(x, half), |x| band(x, word((1 << w) - 1, 2 * w)));
            let mid = add(mul(up(a), low(b)), up(mul(low(a), low(b))));
            let last = add(mul(low(a), up(b)), low(mid));
            let high = add(add(mul(up(a), up(b)), up(mid)), up(last));
            finds(truth(true), is_not_too_large(low(a), low(b)));
            let whole = mul(truncate(a, 4 * w), truncate(b, 4 * w));
            finds(truth(true), eq(truncate(high, 4 * w), lshr(whole, 2 * half)));
            // Without what the lower half of `mid` carries it is another number.
            let wrong = add(add(mul(up(a), up(b)), up(mid)), up(mul(low(a), up(b))));
            assert!(!is_found(eq(truncate(wrong, 4 * w), lshr(whole, 2 * half))));
        });
    }
}

#[test]
fn signs_are_found() {
    with_fresh(|| {
        let [a, b] = [0; 2].map(|_| var(32));
        let of = |n: i32| word(n as u32 as u128, 32);
        let within = |x: Var| and(sle(of(-1000), x), sle(x, of(1000)));
        let both = and(within(a), within(b));
        finds(both, and(sle(of(-2000), add(a, b)), sle(add(a, b), of(2000))));
        // The sum in more bits is the same number.
        let wide = add(sign_extend(a, 64), sign_extend(b, 64));
        finds(both, eq(wide, sign_extend(add(a, b), 64)));
        let size = ite(slt(a, of(0)), sub(of(0), a), a);
        finds(within(a), and(sle(of(0), size), sle(size, of(1000))));
        assert!(!is_found(implies(within(a), sle(size, of(999)))));
    });
}

/// A thousand additions, each of which is asked about, are not a thousand times a thousand
/// gates.
#[test]
fn a_long_sum_is_found() {
    with_fresh(|| {
        let bits: Vec<Var> = (0..200).map(|_| truncate(var(1), 32)).collect();
        let mut path = truth(true);
        let mut sum = word(0, 32);
        for b in bits {
            let next = add(sum, b);
            finds(path, ule(sum, next));
            path = and(path, ule(sum, next));
            sum = next;
        }
        finds(path, ule_const(sum, 200));
        assert!(!is_found(implies(path, ule_const(sum, 199))));
    });
}
