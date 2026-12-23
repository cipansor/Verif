//! Deciding a formula.

use crate::sat::{Answer, Budget};
use crate::smt::engine::{Engine, Why};
use crate::smt::gates::{FALSE, TRUE};
use crate::smt::limits::EFFORT;
use crate::smt::term::{FIRST, FULL, ILL_FORMED, Id, Op, Term};
use crate::smt::verdict::{Cex, Verdict};

/// For which inputs a one-bit term has the value that was looked for.
enum Found {
    All,
    None,
    /// For some, and the engine's `model` is one.
    Some,
    Unknown(Why),
}

impl Engine {
    /// Whether `p` is true for every input.
    pub(super) fn prove(&mut self, p: Term, budget: &Budget) -> Verdict {
        let p = self.terms.open(p);
        let found = self.search(p, false, budget);
        self.verdict(found, [Verdict::Unsat, Verdict::Valid])
    }

    /// An input for which `p` is true.
    pub(super) fn find(&mut self, p: Term, budget: &Budget) -> Verdict {
        let p = self.terms.open(p);
        let found = self.search(p, true, budget);
        self.verdict(found, [Verdict::Valid, Verdict::Unsat])
    }

    fn verdict(&mut self, found: Found, [all, none]: [Verdict; 2]) -> Verdict {
        self.why = None;
        match found {
            Found::All => all,
            Found::None => none,
            Found::Some => Verdict::Counterexample(self.assignment()),
            Found::Unknown(why) => {
                self.why = Some(why);
                Verdict::Unknown
            }
        }
    }

    /// Look for an input that makes `p` be `want`.
    fn search(&mut self, p: Id, want: bool, budget: &Budget) -> Found {
        if p < FIRST {
            return Found::Unknown(match p {
                ILL_FORMED => Why::IllFormed,
                FULL => Why::ArenaFull,
                _ => Why::Stale,
            });
        }
        if self.terms.width(p) != 1 {
            return Found::Unknown(Why::IllFormed);
        }
        if let Some(v) = self.terms.value(p) {
            return if (v == 1) == want { Found::All } else { Found::None };
        }
        self.cone.collect(&self.terms, [p].into_iter());
        let mut found = Found::Unknown(Why::GaveUp);
        for (steps, part) in EFFORT {
            found = match self.by_diagram(p, want, steps) {
                Some(found) => found,
                None => {
                    let visits = budget.visits / part;
                    self.by_search(p, want, &budget.with(visits))
                }
            };
            if !matches!(found, Found::Unknown(Why::GaveUp)) {
                break;
            }
        }
        if let Found::Some = found {
            // The input is checked by running the formula on it. A mistake in a circuit or
            // in either engine cannot become a counterexample that is none.
            self.evaluate(|e, i| Some(e.model[i as usize]));
            if self.result(p) != Some(u64::from(want)) {
                debug_assert!(false, "the engine found an input that is none");
                return Found::Unknown(Why::GaveUp);
            }
        }
        found
    }

    /// Clear the input of every variable the formula has.
    fn no_input(&mut self) {
        for &id in self.cone.ids() {
            let n = self.terms.node(id);
            if n.op == Op::Var {
                self.model[n.a as usize] = 0;
            }
        }
    }

    /// Decide by building the diagram. `None` when it grew too large.
    fn by_diagram(&mut self, p: Id, want: bool, steps: u32) -> Option<Found> {
        self.diagram.begin(steps);
        let built = self.bits.build(
            &self.terms,
            &self.cone,
            &mut self.diagram,
            |d, var, bit| d.input(var, bit),
            |d| d.full,
        );
        if !built {
            return None;
        }
        let root = self.bits.of(&self.terms, p)[0] ^ u32::from(!want);
        Some(match root {
            TRUE => Found::All,
            FALSE => Found::None,
            _ => {
                self.no_input();
                let model = &mut self.model;
                self.diagram.satisfy(root, |var, bit, set| {
                    model[var as usize] |= u64::from(set) << bit;
                });
                Found::Some
            }
        })
    }

    /// Decide by search.
    fn by_search(&mut self, p: Id, want: bool, budget: &Budget) -> Found {
        self.solver.reset();
        let built = self.bits.build(
            &self.terms,
            &self.cone,
            &mut self.solver,
            |s, _, _| s.fresh(),
            |s| s.is_full(),
        );
        if !built {
            return Found::Unknown(Why::GaveUp);
        }
        let root = self.bits.of(&self.terms, p)[0] ^ u32::from(!want);
        self.solver.add(&[root]);
        match self.solver.solve(budget) {
            Answer::Unsatisfiable => Found::None,
            Answer::GaveUp => Found::Unknown(Why::GaveUp),
            Answer::OutOfTime => Found::Unknown(Why::OutOfTime),
            Answer::Satisfiable => {
                self.no_input();
                for i in 0..self.cone.len() {
                    let id = self.cone.get(i);
                    let n = self.terms.node(id);
                    if n.op == Op::Var {
                        let bits = self.bits.of(&self.terms, id).iter().enumerate();
                        let set = bits.filter(|(_, b)| self.solver.is_set(**b));
                        self.model[n.a as usize] = set.fold(0, |v, (i, _)| v | 1 << i);
                    }
                }
                Found::Some
            }
        }
    }

    /// The number a variable of the last query has in the input that was found.
    #[cfg(feature = "std")]
    pub(super) fn input(&self, index: u32) -> Option<u64> {
        let id = self.terms.term_of(index as usize)?;
        self.cone.has(id).then(|| self.model[index as usize])
    }

    /// The input that was found, as a caller gets it.
    fn assignment(&self) -> Cex {
        let mut cex = Cex::EMPTY;
        for &id in self.cone.ids() {
            let n = self.terms.node(id);
            if n.op == Op::Var {
                cex.push(n.a, n.width, self.model[n.a as usize]);
            }
        }
        cex
    }
}
