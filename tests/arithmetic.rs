//! `verif-arithmetic`: its facts by trying every input, and by the solver.

use verif::arith::prove::{self, Verdict as Tried};
use verif::prelude::*;
use verif::smt::{self, implies, truth};

/// The facts of `prove` as formulas about `w`-bit words, with their name and arguments.
fn formula(name: &str, w: u8, k: [u64; 2]) -> Verdict {
    let k = k.map(u128::from);
    smt::with_fresh(|| {
        let (a, b) = (var(w), var(w));
        let (sum, ones) = (a + b, all_ones(w));
        // Whether the sum is too large, from one with another bit.
        let over = |x: Var, y: Var| {
            let wide = |v| smt::truncate(v, w + 1);
            (wide(x) + wide(y)).gt(wide(ones))
        };
        let saturating = |x: Var, y: Var| ite((x + y).lt(x), ones, x + y);
        let within = |v: Var| v.ge_val(k[0]) & v.le_val(k[1]);
        let (known, fact) = match name {
            "exact" => (truth(true), sum.lt(a).iff(over(a, b)) & sum.lt(b).iff(over(a, b))),
            "bounds" => (truth(true), saturating(a, b).ge(a) & saturating(a, b).ge(b)),
            "monotone" => {
                let k = word(k[0], w);
                (a.le(b), saturating(a, k).le(saturating(b, k)))
            }
            "sum" => (a.le_val(k[0]) & b.le_val(k[0]), !over(a, b)),
            "difference" => {
                let kept = b.le(a) & within(a - b);
                (within(a) & within(b), kept.iff(b.le(a) & (a - b).ge_val(k[0])))
            }
            "zero" => {
                let same = a;
                (truth(true), (a - same).eq_val(0))
            }
            _ => panic!("{name}"),
        };
        match find_model(known) {
            Verdict::Unsat => Verdict::Unknown,
            _ => prove(implies(known, fact)),
        }
    })
}

/// Where every input can be tried, the solver says the same.
#[test]
fn the_solver_agrees_with_trying_every_input() {
    let mut facts: Vec<(&str, u8, [u64; 2], Tried)> = Vec::new();
    facts.push(("bounds", 8, [0; 2], prove::saturating_add_bounds()));
    for w in [1, 2, 5, 8, 12] {
        facts.push(("exact", w, [0; 2], prove::safe_add_is_exact(w)));
        facts.push(("zero", w, [0; 2], prove::sub_self_is_zero(w)));
        let top = (1 << w) - 1;
        for k in [0, 1, top / 2, top / 2 + 1, top] {
            facts.push(("monotone", w, [k, 0], prove::saturating_add_monotone(w, k)));
            facts.push(("sum", w, [k, 0], prove::accumulator_no_overflow(w, k)));
        }
    }
    for (min, max) in [(0, 255), (10, 100), (5, 200), (255, 255), (0, 0), (9, 5)] {
        facts.push(("difference", 8, [min, max], prove::bounded_sub_is_total(min, max)));
    }
    for (name, w, k, tried) in facts {
        let solved = formula(name, w, k);
        assert_eq!(solved.is_proved(), tried.is_proved(), "{name} {w} {k:?}: {solved} {tried:?}");
        assert_eq!(solved.is_decided(), tried.is_decided(), "{name} {w} {k:?}");
    }
}

/// Two words of 32 bits are too many to try, and no more trouble to the solver than 8.
#[test]
fn the_solver_goes_where_trying_does_not() {
    assert_eq!(prove::safe_add_is_exact(32), Tried::Unknown);
    let top = (1 << 32) - 1;
    for (name, k) in [
        ("exact", [0; 2]),
        ("bounds", [0; 2]),
        ("monotone", [7, 0]),
        ("sum", [1 << 31, 0]),
        ("difference", [0, top]),
        ("difference", [10, 1000]),
    ] {
        let found = formula(name, 32, k);
        assert_eq!(found.is_proved(), name != "sum", "{name} {k:?}: {found}");
    }
    assert!(formula("sum", 32, [(1 << 31) - 1, 0]).is_proved());
}
