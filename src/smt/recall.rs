//! Questions that only need a yes or no, of which a frontend asks many that are alike.
//!
//! Most are whether a path can be taken, and the next one is about the same path and a little
//! more. An input that was found for the last question is often one for this as well. It is run
//! through the formula, so it does not matter where it is from.

use crate::sat::Budget;
use crate::smt::arena::mask;
use crate::smt::engine::{Engine, Why};
use crate::smt::solve::Found;
use crate::smt::term::{FIRST, Id, Op, Term};
use std::collections::{BTreeMap, VecDeque};
use std::vec::Vec;

/// How many inputs are kept.
const KEPT: usize = 8;
/// How many of them are changed a little, where none is one for the next question.
const CHANGED: usize = 2;

/// What was asked in this arena, and inputs that were found.
pub(super) struct Asked {
    /// Whether there is an input, by the question.
    answers: BTreeMap<Id, bool>,
    /// The number of each variable, by its index. The one that helped last is the first.
    inputs: VecDeque<Vec<u128>>,
}

impl Asked {
    pub(super) const fn new() -> Asked {
        Asked { answers: BTreeMap::new(), inputs: VecDeque::new() }
    }
}

impl Engine {
    /// Whether there is an input for `p`. `None` when that was not decided.
    pub(super) fn is_possible(&mut self, p: Term, budget: &Budget) -> Option<bool> {
        let p = self.terms.open(p);
        self.why = None;
        if p < FIRST {
            self.why = Some(Why::Stale);
            return None;
        }
        if let Some(answer) = self.asked.answers.get(&p) {
            return Some(*answer);
        }
        let answer = self.is_answered_before(p) || self.is_nearby(p) || {
            match self.search(p, true, true, budget) {
                Found::All | Found::Some => {
                    self.keep_input();
                    true
                }
                Found::None => false,
                Found::Unknown(why) => {
                    self.why = Some(why);
                    return None;
                }
            }
        };
        self.asked.answers.insert(p, answer);
        Some(answer)
    }

    /// Whether an input that was found for something else is one for this.
    fn is_answered_before(&mut self, p: Id) -> bool {
        if self.terms.width(p) != 1 {
            return false;
        }
        self.cone.collect(&self.terms, [p].into_iter());
        for i in 0..self.asked.inputs.len() {
            self.take_input(i);
            if self.is_input(p, true) {
                self.asked.inputs.swap(0, i);
                return true;
            }
        }
        false
    }

    /// Whether one is after a few changes.
    fn is_nearby(&mut self, p: Id) -> bool {
        for i in 0..self.asked.inputs.len().min(CHANGED) {
            self.take_input(i);
            if self.is_input(p, true) || self.go_nearby(p, true) {
                self.keep_input();
                return true;
            }
        }
        false
    }

    /// Give each variable of the question the number it has in an input that was kept. False
    /// when there is none.
    pub(super) fn take_input(&mut self, i: usize) -> bool {
        let Some(input) = self.asked.inputs.get(i) else { return false };
        for &id in self.cone.ids() {
            let n = self.terms.node(id);
            if n.op == Op::Var {
                let known = input.get(n.a as usize).copied().unwrap_or(0);
                self.model[n.a as usize] = known & mask(n.width);
            }
        }
        true
    }

    #[cfg(test)]
    pub(super) fn inputs_kept(&self) -> usize {
        self.asked.inputs.len()
    }

    /// Keep the input that was found. Of the variables that it does not have, those of the one
    /// before are as good as any.
    fn keep_input(&mut self) {
        let mut input = self.asked.inputs.front().cloned().unwrap_or_default();
        for &id in self.cone.ids() {
            let n = self.terms.node(id);
            if n.op == Op::Var {
                let index = n.a as usize;
                if input.len() <= index {
                    input.resize(index + 1, 0);
                }
                input[index] = self.model[index];
            }
        }
        self.asked.inputs.truncate(KEPT - 1);
        self.asked.inputs.push_front(input);
    }
}
