//! Questions that only need a yes or no, of which a frontend asks many that are alike.
//!
//! Most are whether a path can be taken, and the next one is about the same path and a little
//! more. An input that was found for the last question is often one for this as well. It is run
//! through the formula, so it does not matter where it is from.

use crate::sat::Budget;
use crate::smt::arena::{Terms, mask};
use crate::smt::engine::{Engine, Why};
use crate::smt::semantics::apply;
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
    /// The one that helped last is the first.
    inputs: VecDeque<Input>,
}

/// An input, and what terms are for it. A term is the same for it whenever it is asked about,
/// so what the last question was about need not be computed for the next.
struct Input {
    /// The number of each variable, by its index. One that is not here is zero.
    numbers: Vec<u128>,
    /// The number of each term, by its id, once it was computed.
    terms: Vec<Option<u128>>,
}

impl Input {
    fn number(&self, index: u32, width: u8) -> u128 {
        self.numbers.get(index as usize).copied().unwrap_or(0) & mask(width)
    }

    /// What a term is for this input.
    fn value(&mut self, terms: &Terms, id: Id) -> Option<u128> {
        if self.terms.len() <= id as usize {
            self.terms.resize(id as usize + 1, None);
        }
        let mut left = std::vec![id];
        while let Some(&id) = left.last() {
            if self.terms[id as usize].is_some() {
                left.pop();
                continue;
            }
            let n = terms.node(id);
            let before = left.len();
            left.extend(n.operands().filter(|x| self.terms[*x as usize].is_none()));
            if left.len() > before {
                continue;
            }
            let of = |x: Id| self.terms[x as usize].unwrap_or(0);
            let number = match n.op {
                Op::Var => self.number(n.a, n.width),
                Op::Const => terms.number_of(&n)?,
                _ => {
                    let y = if n.op.arity() > 1 { of(n.b) } else { 0 };
                    let z = if n.op.arity() > 2 { of(n.c) } else { 0 };
                    apply(n.op, of(n.a), y, z, terms.width(n.a), n.width)?
                }
            };
            self.terms[id as usize] = Some(number);
        }
        self.terms[id as usize]
    }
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
        match self.asked.answers.get(&p).copied() {
            Some(false) => return Some(false),
            // The input may be gone by now, and it can be asked for.
            Some(true) if self.is_answered_before(p) => return Some(true),
            _ => {}
        }
        let is_known = self.is_answered_before(p) || self.is_nearby(p);
        let answer = is_known || {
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

    /// The number of a variable in the input for which the last question was a yes.
    pub(super) fn held(&self, index: u32) -> u128 {
        let last = self.asked.inputs.front();
        last.and_then(|input| input.numbers.get(index as usize).copied()).unwrap_or(0)
    }

    /// Whether an input that was found for something else is one for this.
    fn is_answered_before(&mut self, p: Id) -> bool {
        if self.terms.width(p) != 1 {
            return false;
        }
        let mut inputs = self.asked.inputs.iter_mut();
        let Some(i) = inputs.position(|input| input.value(&self.terms, p) == Some(1)) else {
            return false;
        };
        self.asked.inputs.swap(0, i);
        true
    }

    /// Whether one is after a few changes.
    fn is_nearby(&mut self, p: Id) -> bool {
        self.cone.collect(&self.terms, [p].into_iter());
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
                self.model[n.a as usize] = input.number(n.a, n.width);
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
        let last = self.asked.inputs.front();
        let mut numbers = last.map_or(Vec::new(), |input| input.numbers.clone());
        for &id in self.cone.ids() {
            let n = self.terms.node(id);
            if n.op == Op::Var {
                let index = n.a as usize;
                if numbers.len() <= index {
                    numbers.resize(index + 1, 0);
                }
                numbers[index] = self.model[index];
            }
        }
        self.asked.inputs.truncate(KEPT - 1);
        self.asked.inputs.push_front(Input { numbers, terms: Vec::new() });
    }
}
