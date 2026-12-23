//! Deciding a formula.

use crate::sat::{Answer, Budget};
use crate::smt::blast::{Bits, Lessons};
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
        if let Some(found) = self.by_diagram(p, want, EFFORT[0].0) {
            return self.checked(p, want, found);
        }
        #[cfg(feature = "std")]
        let found = self.search_smaller(p, want, budget);
        #[cfg(not(feature = "std"))]
        let found = self.effort(p, want, budget);
        self.checked(p, want, found)
    }

    /// Look for an input of a question that is made smaller first.
    #[cfg(feature = "std")]
    fn search_smaller(&mut self, p: Id, want: bool, budget: &Budget) -> Found {
        let (before, ill_formed) = (self.terms.len, self.terms.ill_formed);
        let asked = if want { p } else { self.terms.not(p) };
        let (q, gone) = self.simplify(asked);
        self.cone.collect(&self.terms, [p].into_iter());
        self.no_input();
        let found = match self.terms.value(q) {
            Some(0) => Found::None,
            Some(_) => Found::All,
            None => {
                self.cone.collect(&self.terms, [q].into_iter());
                self.effort(q, true, budget)
            }
        };
        let found = match found {
            // For all inputs that have what is gone be what it was replaced by. That is how
            // it will be with the zeros that the input starts with.
            Found::All if !gone.is_empty() => Found::Some,
            found => found,
        };
        if let Found::Some = found {
            self.recover(&gone);
        }
        self.terms.forget(before);
        self.terms.ill_formed = ill_formed;
        self.cone.collect(&self.terms, [p].into_iter());
        found
    }

    /// Put both engines on a question that is not a constant, for longer and longer.
    fn effort(&mut self, p: Id, want: bool, budget: &Budget) -> Found {
        let mut found = Found::Unknown(Why::GaveUp);
        let mut apart = Bits::sets_apart(&self.terms, &self.cone);
        for (steps, part) in EFFORT {
            if let Some(by_diagram) = self.by_diagram(p, want, steps) {
                return by_diagram;
            }
            let budget = budget.with(budget.visits / part);
            if apart {
                found = self.set_apart(p, want, &budget);
                if !matches!(found, Found::Unknown(Why::GaveUp)) {
                    break;
                }
                apart = false;
            }
            found = self.by_search(p, want, None, &budget);
            if !matches!(found, Found::Unknown(Why::GaveUp)) {
                break;
            }
        }
        found
    }

    /// An answer about `p`, unless it is an input that is none.
    fn checked(&mut self, p: Id, want: bool, found: Found) -> Found {
        if matches!(found, Found::Some) && !self.is_input(p, want) {
            // A mistake in a circuit or in either engine cannot become a counterexample that
            // is none.
            debug_assert!(false, "the engine found an input that is none");
            return Found::Unknown(Why::GaveUp);
        }
        found
    }

    /// Decide without the circuits of the products, learning from each input that is none.
    fn set_apart(&mut self, p: Id, want: bool, budget: &Budget) -> Found {
        let mut lessons = Lessons::NONE;
        loop {
            let found = self.by_search(p, want, Some(&lessons), budget);
            if !matches!(found, Found::Some) || self.is_input(p, want) {
                return found;
            }
            let is_set = |b| self.solver.is_set(b);
            if !lessons.learn(&self.bits, &self.terms, &self.cone, is_set) {
                return Found::Unknown(Why::GaveUp);
            }
        }
    }

    /// Whether the facts about products, with some lessons, leave an input for `p`.
    #[cfg(test)]
    pub(super) fn allows(&mut self, p: Id, lessons: &Lessons) -> bool {
        self.cone.collect(&self.terms, [p].into_iter());
        !matches!(self.by_search(p, true, Some(lessons), &Budget::default()), Found::None)
    }

    /// Whether there is an input for `p`, and which, by way of a smaller question.
    #[cfg(all(test, feature = "std"))]
    pub(super) fn smaller_for_test(
        &mut self,
        p: Id,
        budget: &Budget,
    ) -> (Option<bool>, std::vec::Vec<u64>) {
        self.cone.collect(&self.terms, [p].into_iter());
        let found = match self.search_smaller(p, true, budget) {
            Found::All | Found::Some => Some(true),
            Found::None => Some(false),
            Found::Unknown(_) => None,
        };
        (found, self.model[..8].to_vec())
    }

    /// Whether running the formula on the input that was found gives what was looked for.
    fn is_input(&mut self, p: Id, want: bool) -> bool {
        self.evaluate(|e, i| Some(e.model[i as usize]));
        self.result(p) == Some(u64::from(want))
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
            None,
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

    /// Decide by search. With `apart`, products are not computed, so an input may be none.
    fn by_search(&mut self, p: Id, want: bool, apart: Option<&Lessons>, budget: &Budget) -> Found {
        self.solver.reset();
        let built = self.bits.build(
            &self.terms,
            &self.cone,
            apart,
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
