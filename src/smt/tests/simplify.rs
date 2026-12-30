//! A question that was made smaller against every input of the one that was asked.

use crate::sat::Budget;
use crate::smt::engine::with_engine;
use crate::smt::tests::random::Random;
use crate::smt::*;

#[test]
fn a_smaller_question_has_the_same_answers() {
    let mut r = Random(0x9e37_79b9_7f4a_7c15);
    let mut kinds = [0; 2];
    for round in 0..3000 {
        with_fresh(|| {
            let vars = [var(3), var(3), var(3)];
            let flag = var(1);
            let n = 2 + r.below(4);
            let mut p = truth(true);
            for _ in 0..n {
                p = and(p, r.fact(&vars, 2));
            }
            if r.below(3) == 0 {
                p = and(p, iff(flag.eq_val(1), r.fact(&vars, 1)));
            }
            let holds = |of: &dyn Fn(u32) -> u128| evaluate_pred(p, |i| Some(of(i))).unwrap();
            let all = 1u128 << 10;
            let number = |k: u128| move |i: u32| k >> (3 * i) & if i == 3 { 1 } else { 7 };
            let answers = (0..all).filter(|k| holds(&number(*k))).count() as u128;
            // The arena is as it was, with this among its terms.
            let terms = term_count();
            let (found, input) = with_engine(|e| {
                let id = e.terms.open(p.0);
                e.smaller_for_test(id, &Budget::default(), round % 2 == 0)
            });
            assert_eq!(term_count(), terms);
            match found {
                Some(true) => {
                    kinds[0] += 1;
                    assert!(holds(&|i| input[i as usize]), "round {round}: {input:?}");
                }
                Some(false) => {
                    kinds[1] += 1;
                    assert_eq!(answers, 0, "round {round}");
                }
                None => panic!("round {round}: no answer"),
            }
        });
    }
    assert!(kinds.iter().all(|k| *k > 500), "{kinds:?}");
}

/// `10 <= x && x <= 13` leaves two bits of `x` open, whichever way the ends are compared.
#[test]
fn what_is_in_a_short_range_is_found_by_its_low_bits() {
    let mut r = Random(0x2545_f491_4f6c_dd1d);
    let mut kinds = [0; 2];
    for round in 0..500 {
        with_fresh(|| {
            let (x, y) = (var(7), var(7));
            let mut p = r.fact(&[x, y], 2);
            for v in [x, y] {
                let (from, len) = (r.below(128) as u8, r.below(9) as u8);
                let to = (from + len) % 128;
                let of = |k: u8| word(k.into(), 7);
                // Where the range goes over an end there is nothing in it.
                let both = match r.below(4) {
                    0 => and(ule(of(from), v), ule(v, of(to))),
                    1 => and(sle(of(from), v), slt(v, of(to))),
                    2 => and(ult(of(from), v), ult(v, of(to))),
                    _ => and(not(slt(v, of(from))), not(slt(of(to), v))),
                };
                p = and(both, p);
            }
            let holds = |k: u128| evaluate_pred(p, |i| Some(k >> (7 * i) & 127)).unwrap();
            let (found, input) = with_engine(|e| {
                let id = e.terms.open(p.0);
                e.smaller_for_test(id, &Budget::default(), round % 2 == 0)
            });
            match found.unwrap_or_else(|| panic!("round {round}: no answer")) {
                true => {
                    kinds[0] += 1;
                    assert!(holds(input[0] | input[1] << 7), "round {round}: {input:?}");
                }
                false => {
                    kinds[1] += 1;
                    assert!(!(0..1 << 14).any(holds), "round {round}");
                }
            }
        });
    }
    assert!(kinds.iter().all(|k| *k > 100), "{kinds:?}");
}

/// What a loop leaves is an equation, and what it says about a product then holds of all.
#[test]
fn what_equations_say_is_used() {
    with_fresh(|| {
        let (s, i, n) = (var(64), var(64), var(64));
        let one = word(1, 64);
        // `s == i * (i - 1) && n < i && i <= n + 1` where the sum stops at `n`.
        let left = and(eq(s, mul(i, sub(i, one))), and(ult(n, i), ule(i, add(n, one))));
        assert_eq!(prove_implies(left, eq(s, mul(n, add(n, one)))), Verdict::Valid);
        let wrong = prove_implies(left, eq(s, mul(n, n)));
        let Verdict::Counterexample(c) = wrong else { panic!("{wrong}") };
        let of = |i| c.value_of(i).unwrap();
        assert_eq!(of(1), of(2) + 1, "{c}");
        assert_eq!(of(0), (of(1) * of(2)) & u128::from(u64::MAX), "{c}");
    });
}

/// Of two paths what both have to have is on the outside, and it is the same condition.
#[test]
fn what_two_conditions_share_is_on_the_outside() {
    let mut r = Random(0x6a09_e667_f3bc_c909);
    for round in 0..2000 {
        with_fresh(|| {
            let vars = [var(3), var(3), var(3)];
            let begun = and(r.fact(&vars, 1), not(or(r.fact(&vars, 1), r.fact(&vars, 1))));
            let mut paths = [begun; 2];
            // One can have on the outside what the other has inside of something.
            let facts: [Pred; 4] = core::array::from_fn(|_| r.fact(&vars, 1));
            for _ in 0..5 {
                let p = facts[r.below(4) as usize];
                let q = facts[r.below(4) as usize];
                let path = &mut paths[r.below(2) as usize];
                *path = match r.below(4) {
                    0 => and(*path, not(or(p, q))),
                    1 => and(*path, or(p, q)),
                    _ => and(*path, p),
                };
            }
            let [p, q] = paths;
            let (either, same) = (either(p, q), or(p, q));
            for k in 0..1u128 << 9 {
                let number = |i: u32| Some(k >> (3 * i) & 7);
                let of = |p: Pred| evaluate_pred(p, number).unwrap();
                assert_eq!(of(either), of(same), "round {round}");
            }
        });
    }
    with_fresh(|| {
        let [a, b, c, d] = core::array::from_fn(|_| var(1).eq_val(1));
        let begun = and(and(a, b), c);
        let paths = either(and(and(begun, d), not(a)), and(begun, not(d)));
        // The one with `a && !a` cannot be taken.
        assert_eq!(paths, and(begun, not(d)));
        let e = var(1).eq_val(1);
        let paths = either(and(begun, and(d, e)), and(begun, not(d)));
        assert_eq!(paths, and(begun, or(and(d, e), not(d))));
    });
}
