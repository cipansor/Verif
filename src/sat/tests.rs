//! The solver against every assignment of small formulas, and its clean-up.

use crate::sat::watch::{Watches, pair};
use crate::sat::{Answer, Budget, Lit, PAIRS, Solver};
use crate::smt::gates::Gates;

/// A repeatable stream of numbers.
struct Random(u64);

impl Random {
    fn below(&mut self, n: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 33) % u64::from(n)) as u32
    }
}

/// Give the solver these clauses in place of any it had.
fn load(s: &mut Solver, vars: u32, clauses: &[Vec<Lit>]) {
    s.reset();
    (0..vars).for_each(|_| _ = s.fresh());
    clauses.iter().for_each(|c| s.add(c));
}

/// Whether some assignment satisfies every clause, by trying all of them.
fn satisfiable(vars: u32, clauses: &[Vec<Lit>]) -> bool {
    let holds = |m: u32, l: Lit| (m >> ((l >> 1) - 1) & 1 == 1) != (l & 1 == 1);
    (0..1u32 << vars).any(|m| clauses.iter().all(|c| c.iter().any(|&l| holds(m, l))))
}

/// Formulas of three literals a clause around the ratio where half of them have a
/// solution.
#[test]
fn it_agrees_with_trying_everything() {
    let mut r = Random(0x9e37_79b9_7f4a_7c15);
    let mut yes = 0;
    let mut s = Solver::new();
    let rounds = 1500;
    for _ in 0..rounds {
        let vars = 3 + r.below(9);
        let n = vars * 4 + r.below(vars);
        let mut literal = || (1 + r.below(vars)) << 1 | r.below(2);
        let clauses: Vec<Vec<Lit>> = (0..n).map(|_| (0..3).map(|_| literal()).collect()).collect();
        load(&mut s, vars, &clauses);
        let answer = s.solve(&Budget::default());
        let expected = satisfiable(vars, &clauses);
        assert_eq!(answer == Answer::Satisfiable, expected, "{clauses:?}");
        assert_ne!(answer, Answer::GaveUp);
        if expected {
            yes += 1;
            assert!(clauses.iter().all(|c| c.iter().any(|&l| s.is_set(l))), "{clauses:?}");
        }
    }
    assert!(yes > rounds / 5 && yes < rounds * 4 / 5, "{yes} of {rounds} had a solution");
}

/// More pigeons than holes. There is no short proof, so this learns and drops a great many
/// clauses.
#[test]
fn it_survives_dropping_what_it_learnt() {
    let holes = 7;
    let at = |pigeon: u32, hole: u32| (1 + pigeon * holes + hole) << 1;
    let mut clauses: Vec<Vec<Lit>> =
        (0..=holes).map(|p| (0..holes).map(|h| at(p, h)).collect()).collect();
    for h in 0..holes {
        for p in 0..=holes {
            clauses.extend((0..p).map(|q| vec![at(p, h) ^ 1, at(q, h) ^ 1]));
        }
    }
    let mut s = Solver::new();
    load(&mut s, (holes + 1) * holes, &clauses);
    assert_eq!(s.solve(&Budget::default()), Answer::Unsatisfiable);
    // One pigeon less, and there is a solution.
    clauses.remove(0);
    load(&mut s, (holes + 1) * holes, &clauses);
    assert_eq!(s.solve(&Budget::default()), Answer::Satisfiable);
    assert!(clauses.iter().all(|c| c.iter().any(|&l| s.is_set(l))));
}

/// The lists of the literals against as many arrays, while they grow, are cut and are laid out.
#[test]
fn a_list_has_what_was_put_on_it() {
    const LISTS: usize = 12;
    const MOST: usize = 40;
    let mut r = Random(0x2545_f491_4f6c_dd1d);
    let mut lists = Watches::new();
    let mut other = [[(0, 0); MOST]; LISTS];
    let mut len = [0; LISTS];
    let mut laid_out = 0;
    for step in 0..60_000 {
        let l = r.below(LISTS as u32);
        let i = l as usize;
        if len[i] < MOST && r.below(4) > 0 {
            let new = (step % 1000, r.below(1000));
            assert!(lists.push(l, pair(new.0, new.1)));
            other[i][len[i]] = new;
            len[i] += 1;
        } else {
            len[i] = r.below(len[i] as u32 + 1) as usize;
            lists.cut(l, len[i]);
        }
        if lists.is_scattered() || r.below(500) == 0 {
            laid_out += 1;
            assert!(lists.lay_out(LISTS, |put| {
                for (l, (other, len)) in other.iter().zip(len).enumerate() {
                    other[..len].iter().for_each(|p| put(l as Lit, pair(p.0, p.1)));
                }
            }));
        }
        assert_eq!(lists.len(l), len[i]);
        for (k, want) in other[i][..len[i]].iter().enumerate() {
            assert_eq!(lists.at(lists.from(l) + k), *want);
        }
    }
    assert!(laid_out > 50, "{laid_out}");
}

/// Without room for a list there is no answer, and not a wrong one.
#[test]
fn there_is_no_answer_without_room_for_the_lists() {
    let mut s = Solver::new();
    s.reset();
    let (a, b) = (s.fresh(), s.fresh());
    s.add(&[a, b]);
    let mut n = 1;
    while !s.is_full() {
        // The same one again and again, which is satisfied by each of the two.
        s.add(&[a, b]);
        n += 1;
        assert!(n <= PAIRS, "it was never full");
    }
    assert_eq!(s.solve(&Budget::default()), Answer::GaveUp);
    s.reset();
    let (a, b) = (s.fresh(), s.fresh());
    for m in 0..4 {
        s.add(&[a ^ (m & 1), b ^ (m >> 1)]);
    }
    assert_eq!(s.solve(&Budget::default()), Answer::Unsatisfiable);
}

#[test]
fn it_stops_when_it_is_told_to() {
    let holes = 10;
    let at = |pigeon: u32, hole: u32| (1 + pigeon * holes + hole) << 1;
    let mut clauses: Vec<Vec<Lit>> =
        (0..=holes).map(|p| (0..holes).map(|h| at(p, h)).collect()).collect();
    for h in 0..holes {
        for p in 0..=holes {
            clauses.extend((0..p).map(|q| vec![at(p, h) ^ 1, at(q, h) ^ 1]));
        }
    }
    let mut s = Solver::new();
    load(&mut s, (holes + 1) * holes, &clauses);
    let few = Budget { visits: 100_000, ..Budget::default() };
    assert_eq!(s.solve(&few), Answer::GaveUp);
}

/// Where nothing follows from a choice, making it takes time all the same.
#[test]
fn a_choice_is_an_effort_as_well() {
    let mut s = Solver::new();
    load(&mut s, 1000, &[]);
    let few = Budget { visits: 100, ..Budget::default() };
    assert_eq!(s.solve(&few), Answer::GaveUp);
    let mut s = Solver::new();
    load(&mut s, 1000, &[]);
    assert_eq!(s.solve(&Budget::default()), Answer::Satisfiable);
}

/// Every gate, with every choice of constants, equal and opposite inputs, against what it
/// is for.
#[test]
fn a_gate_is_what_it_is_called() {
    let inputs = |a: Lit, b: Lit| [0, 1, a, a ^ 1, b, b ^ 1];
    type Gate = (&'static str, fn(&mut Solver, [Lit; 3]) -> Lit, fn(bool, bool, bool) -> bool);
    let gates: [Gate; 6] = [
        ("and", |s, [a, b, _]| s.and(a, b), |a, b, _| a & b),
        ("or", |s, [a, b, _]| s.or(a, b), |a, b, _| a | b),
        ("xor", |s, [a, b, _]| s.xor(a, b), |a, b, _| a ^ b),
        ("ite", |s, [a, b, c]| s.ite(a, b, c), |a, b, c| if a { b } else { c }),
        ("sum", |s, [a, b, c]| s.sum(a, b, c), |a, b, c| a ^ b ^ c),
        ("majority", |s, [a, b, c]| s.majority(a, b, c), |a, b, c| a & b | a & c | b & c),
    ];
    let (mut s, mut t) = (Solver::new(), Solver::new());
    for (name, gate, meaning) in gates {
        for m in 0..6 * 6 * 7usize {
            s.reset();
            let (a, b, c) = (s.fresh(), s.fresh(), s.fresh());
            let of = inputs(a, b);
            let third = [0, 1, a, a ^ 1, b, b ^ 1, c][m / 36];
            let x = [of[m % 6], of[m / 6 % 6], third];
            let out = gate(&mut s, x);
            // The same gate again is the same output.
            assert_eq!(gate(&mut s, x), out, "{name} {x:?}");
            for row in 0..8u32 {
                let value = |l: Lit| match l >> 1 {
                    0 => l & 1 == 0,
                    v => (row >> (v - 1) & 1 == 1) != (l & 1 == 1),
                };
                let want = meaning(value(x[0]), value(x[1]), value(x[2]));
                for claim in [false, true] {
                    // Asking for the inputs and one output has a solution when it is right.
                    t.reset();
                    let same = [t.fresh(), t.fresh(), t.fresh()];
                    assert_eq!(same, [a, b, c]);
                    let out = gate(&mut t, x);
                    for (i, l) in same.into_iter().enumerate() {
                        t.add(&[l | u32::from(row >> i & 1 == 0)]);
                    }
                    t.add(&[out ^ u32::from(!claim)]);
                    let found = t.solve(&Budget::default()) == Answer::Satisfiable;
                    assert_eq!(found, claim == want, "{name} {x:?} row {row}");
                }
            }
        }
    }
}
