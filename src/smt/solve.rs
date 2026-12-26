//! Deciding a formula.

use crate::sat::{Answer, Budget};
use crate::smt::apart::Products;
use crate::smt::blast::Bits;
use crate::smt::engine::{Engine, Why};
use crate::smt::gates::{FALSE, TRUE};
use crate::smt::limits::{DIAGRAMS, FIRST_TURN, LONGER, MAX_TRIED, MOST_TRIED};
use crate::smt::term::{FIRST, FULL, ILL_FORMED, Id, Op, Term};
use crate::smt::verdict::{Cex, Verdict};

/// How often a query is searched again with what the last input taught.
const MOST_ROUNDS: usize = 200;

/// For which inputs a one-bit term has the value that was looked for.
pub(super) enum Found {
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
        let found = self.search(p, false, false, budget);
        self.verdict(found, [Verdict::Unsat, Verdict::Valid])
    }

    /// An input for which `p` is true.
    pub(super) fn find(&mut self, p: Term, budget: &Budget) -> Verdict {
        let p = self.terms.open(p);
        let found = self.search(p, true, false, budget);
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

    /// Look for an input that makes `p` be `want`: any that is found `soon`, or one that a
    /// person will read.
    pub(super) fn search(&mut self, p: Id, want: bool, soon: bool, budget: &Budget) -> Found {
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
        #[cfg(feature = "std")]
        if self.terms.is_ruled_out(p, want) {
            return Found::None;
        }
        #[cfg(feature = "std")]
        let mut arithmetic = self.arithmetic(p, want);
        #[cfg(feature = "std")]
        if arithmetic.is_wrong() {
            return Found::None;
        }
        self.cone.collect(&self.terms, [p].into_iter());
        if let Some(found) = self.by_diagram(p, want, DIAGRAMS[0]) {
            return self.checked(p, want, found);
        }
        #[cfg(feature = "std")]
        if let Some(found) = self.by_arithmetic(p, want, &mut arithmetic, soon) {
            return if found { Found::Some } else { Found::None };
        }
        #[cfg(feature = "std")]
        let found = self.search_smaller(p, want, budget, true);
        #[cfg(not(feature = "std"))]
        let found = {
            let _ = soon;
            self.by_trying(p, want).unwrap_or_else(|| self.effort(p, want, budget))
        };
        self.checked(p, want, found)
    }

    /// Look for an input of a question that is made smaller first. `tries` is off for a test of
    /// what is done with a question that has too many inputs.
    #[cfg(feature = "std")]
    fn search_smaller(&mut self, p: Id, want: bool, budget: &Budget, tries: bool) -> Found {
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
                let tried = if tries { self.by_trying(q, true) } else { None };
                let tried = tried.or_else(|| {
                    let found = self.by_cases(q);
                    self.cone.collect(&self.terms, [q].into_iter());
                    Some(if found? { Found::Some } else { Found::None })
                });
                tried.unwrap_or_else(|| self.effort(q, true, budget))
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

    /// Try every input there is, where there are few. `None` where there are more.
    ///
    /// Nothing about a term makes this harder but its size, and a circuit of a division or of
    /// a floating point operation is large for one input as well.
    fn by_trying(&mut self, p: Id, want: bool) -> Option<Found> {
        // Each variable, and how many of its bits something reads.
        let mut vars = [(0u32, 0u8); MOST_TRIED];
        let mut n = 0;
        for i in 0..self.cone.len() {
            let node = self.terms.node(self.cone.get(i));
            if node.op == Op::Var {
                *vars.get_mut(n)? = (self.cone.get(i), 0);
                n += 1;
                continue;
            }
            for x in node.operands() {
                if let Some(var) = vars[..n].iter_mut().find(|(v, _)| *v == x) {
                    let w = self.terms.width(x);
                    let read = if node.op == Op::Resize { node.width.min(w) } else { w };
                    var.1 = var.1.max(read);
                }
            }
        }
        // The question can be a variable.
        vars[..n].iter_mut().filter(|(v, _)| *v == p).for_each(|v| v.1 = 1);
        let vars = &vars[..n];
        let bits: u32 = vars.iter().map(|(_, bits)| u32::from(*bits)).sum();
        if bits > MOST_TRIED as u32 || self.cone.len() << bits > MAX_TRIED {
            return None;
        }
        let place = |k: u32, e: &mut Engine| {
            let mut left = k;
            for &(v, bits) in vars {
                let index = e.terms.node(v).a as usize;
                e.model[index] = u128::from(left) & crate::smt::arena::mask(bits.max(1));
                left = left.checked_shr(bits.into()).unwrap_or(0);
            }
        };
        let (mut hit, mut missed) = (None, false);
        for k in 0..1u32 << bits {
            place(k, self);
            match self.is_input(p, want) {
                true if hit.is_none() => hit = Some(k),
                true => {}
                false => missed = true,
            }
            if hit.is_some() && missed {
                break;
            }
        }
        Some(match hit {
            None => Found::None,
            Some(_) if !missed => Found::All,
            Some(k) => {
                place(k, self);
                Found::Some
            }
        })
    }

    /// Put both engines on a question that is not a constant, for longer and longer.
    fn effort(&mut self, p: Id, want: bool, budget: &Budget) -> Found {
        let apart = Bits::sets_apart(&self.terms, &self.cone);
        let ways = 1 + u64::from(apart);
        let (mut left, mut turn) = (budget.visits, FIRST_TURN);
        for round in 0.. {
            if let Some(&steps) = DIAGRAMS.get(round) {
                if let Some(found) = self.by_diagram(p, want, steps) {
                    return found;
                }
            }
            let is_last = left / ways < 2 * turn || !apart && round + 1 >= DIAGRAMS.len();
            if is_last {
                turn = left / ways;
            }
            let budget = budget.with(turn);
            if apart {
                let found = self.set_apart(p, want, &budget);
                if !matches!(found, Found::Unknown(Why::GaveUp)) {
                    return found;
                }
            }
            let found = match self.circuits(p, want, None) {
                true => self.by_search(&budget),
                false => Found::Unknown(Why::GaveUp),
            };
            if is_last || !matches!(found, Found::Unknown(Why::GaveUp)) {
                return found;
            }
            left -= ways * turn;
            turn *= LONGER;
        }
        unreachable!("the last turn has an end")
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
        let mut products = Products::new();
        if !self.circuits(p, want, Some(&mut products)) {
            return Found::Unknown(Why::GaveUp);
        }
        products.begin(&self.terms, &self.bits, &mut self.solver);
        for _ in 0..MOST_ROUNDS {
            let found = self.by_search(budget);
            if !matches!(found, Found::Some) || self.is_input(p, want) {
                return found;
            }
            if !products.learn(&self.terms, &self.bits, &mut self.solver) {
                break;
            }
        }
        Found::Unknown(Why::GaveUp)
    }

    /// Whether everything that is said of products leaves an input for `p`.
    #[cfg(test)]
    pub(super) fn allows(&mut self, p: Id, points: &[(u128, u128)]) -> bool {
        self.cone.collect(&self.terms, [p].into_iter());
        let mut products = Products::new();
        assert!(self.circuits(p, true, Some(&mut products)));
        products.begin(&self.terms, &self.bits, &mut self.solver);
        products.say_all(&self.terms, &self.bits, points, &mut self.solver);
        !matches!(self.by_search(&Budget::default()), Found::None)
    }

    /// Whether there is an input for `p`, and which, by way of a smaller question.
    #[cfg(all(test, feature = "std"))]
    pub(super) fn smaller_for_test(
        &mut self,
        p: Id,
        budget: &Budget,
        tries: bool,
    ) -> (Option<bool>, std::vec::Vec<u128>) {
        self.cone.collect(&self.terms, [p].into_iter());
        let found = match self.search_smaller(p, true, budget, tries) {
            Found::All | Found::Some => Some(true),
            Found::None => Some(false),
            Found::Unknown(_) => None,
        };
        (found, self.model[..8].to_vec())
    }

    /// Whether running the formula on the input that was found gives what was looked for.
    pub(super) fn is_input(&mut self, p: Id, want: bool) -> bool {
        self.evaluate(|e, i| Some(e.model[i as usize]));
        self.result(p) == Some(u128::from(want))
    }

    /// Clear the input of every variable the formula has.
    pub(super) fn no_input(&mut self) {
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
                    model[var as usize] |= u128::from(set) << bit;
                });
                Found::Some
            }
        })
    }

    /// Give the solver the clauses of a formula. With `apart`, products are not computed, so
    /// an input that it finds may be none. False when there is no room.
    fn circuits(&mut self, p: Id, want: bool, apart: Option<&mut Products>) -> bool {
        self.solver.reset();
        let built = self.bits.build(
            &self.terms,
            &self.cone,
            apart,
            &mut self.solver,
            |s, _, _| s.fresh(),
            |s| s.is_full(),
        );
        if built {
            let root = self.bits.of(&self.terms, p)[0] ^ u32::from(!want);
            self.solver.add(&[root]);
        }
        built
    }

    /// Decide what the solver was given.
    fn by_search(&mut self, budget: &Budget) -> Found {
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
    pub(super) fn input(&self, index: u32) -> Option<u128> {
        let at = self.found.binary_search_by_key(&index, |(v, _)| *v).ok()?;
        Some(self.found[at].1)
    }

    /// The input that was found, as a caller gets it.
    fn assignment(&mut self) -> Cex {
        let mut cex = Cex::EMPTY;
        #[cfg(feature = "std")]
        self.found.clear();
        for &id in self.cone.ids() {
            let n = self.terms.node(id);
            if n.op == Op::Var {
                cex.push(n.a, n.width, self.model[n.a as usize]);
                #[cfg(feature = "std")]
                self.found.push((n.a, self.model[n.a as usize]));
            }
        }
        #[cfg(feature = "std")]
        self.found.sort_unstable();
        cex
    }
}
