//! What is settled by a few of the many conditions of a path.
//!
//! A path through a function that reads a text has hundreds of them, each about some bytes. That
//! one of these is a digit hangs on what is said of this one and on the indices. The engine finds that
//! out at once among those, and takes seconds among all.

use crate::mir::exec::quantifier::MAX_INSTANCES;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::Index;
use crate::smt::{self, Pred};
use std::collections::BTreeSet;

/// From how many conditions on that is worth a question of its own.
const MANY: usize = 10;
/// How often more is added. One fact can lead from an element to the one of another sequence at
/// the same index, and another one from there.
const STEPS: usize = 3;

impl Symbols<'_> {
    /// Whether `wrong` cannot be on `path`, as the conditions tell that are about the same
    /// elements and about no others. `ask` says whether what it is given can be.
    ///
    /// It is a yes only where the whole is one: nothing is asked for that the path does not say
    /// or that is not a fact.
    pub(crate) fn few_rule_out(
        &self,
        path: Pred,
        wrong: Pred,
        ask: &dyn Fn(Pred) -> Option<bool>,
    ) -> bool {
        // A property that is run has its own questions on the way.
        if self.is_asking.get() {
            return false;
        }
        let conditions = smt::conjuncts(path);
        if conditions.len() < MANY {
            return false;
        }
        let about = |p: Pred| self.mentions(p, &[]).elements;
        let conditions: Vec<(Pred, Vec<u32>)> =
            conditions.into_iter().map(|c| (c, about(c))).collect();
        let mut budget = MAX_INSTANCES;
        // Where it is that something does not hold of all, it is about the one of which it does not.
        let m = self.mentions(wrong, &[]);
        let mut known = self.instances(&m, &self.read(&m.elements), &[], &mut budget);
        let mut near: BTreeSet<u32> = about(smt::and(wrong, known)).into_iter().collect();
        let mut last = None;
        for _ in 0..=STEPS {
            let some = conditions.iter().filter(|(_, of)| of.iter().all(|e| near.contains(e)));
            let some: Vec<Pred> = some.map(|(c, _)| *c).chain([wrong, known]).collect();
            let question = smt::all(&some);
            if last.replace(question) == Some(question) {
                return false;
            }
            match ask(question) {
                Some(true) => {}
                answer => return answer == Some(false),
            }
            let m = self.mentions(question, &[]);
            let facts = self.instances(&m, &self.read(&m.elements), &[], &mut budget);
            let at: Vec<Vec<Index>> = near.iter().filter_map(|e| self.indices_of(*e)).collect();
            let beside = |e: &u32| self.indices_of(*e).is_some_and(|i| at.contains(&i));
            for fact in smt::conjuncts(facts) {
                let of = about(fact);
                if of.iter().all(|e| near.contains(e) || beside(e)) {
                    near.extend(of);
                    known = smt::and(known, fact);
                }
            }
        }
        false
    }

    /// The indices that lead to an element.
    fn indices_of(&self, element: u32) -> Option<Vec<Index>> {
        Some(self.placed.borrow().get(&element)?.place.at.clone())
    }
}
