//! What arithmetic alone tells about a question.
//!
//! Most of what is asked about code is whether an index is within a length or a sum is too
//! large, and why it is not is a few additions: `i < n`, so `i + 1 <= n`. To a solver of bits
//! each of these is a chain of gates, and a function with a hundred of them takes it long. Here
//! they are whole numbers. A question goes three ways, one after another:
//!
//! 1. `read.rs` writes each fact as sums that are at most zero.
//! 2. `system.rs` narrows what each number can be, from one statement at a time.
//! 3. `simplex.rs` takes all of them together, and where a number can be one of two, first the
//!    one and then the other.
//!
//! The answer is that no input makes all facts true, or a guess at one that does.

mod read;
mod simplex;
mod sum;
mod system;
#[cfg(test)]
mod tests;

use crate::smt::arena::{Terms, mask};
use crate::smt::engine::Engine;
use crate::smt::linear::read::Reader;
use crate::smt::linear::simplex::{Point, Ratio};
use crate::smt::linear::sum::{Room, Sum};
use crate::smt::linear::system::{Is, System};
use crate::smt::term::{Id, Op};

/// How often one of two cases is taken in one question.
const CASES: u32 = 48;
/// How many statements are looked at for whether one sum is above zero.
const NEAR: usize = 48;
/// How many steps the search for points takes in one question.
const STEPS: u32 = 2000;

/// What arithmetic tells about some conditions that are all true.
fn read(terms: &Terms, facts: &[Id]) -> System {
    let mut reader = Reader::new(terms);
    for fact in facts {
        reader.add(*fact);
        if reader.system.wrong {
            break;
        }
    }
    reader.system
}

impl Terms {
    /// Whether a condition is about variables and constants and nothing between them. The low
    /// bits of a variable are as good as one.
    fn is_flat(&self, p: Id) -> bool {
        let mut n = self.node(p);
        if n.op == Op::Not {
            n = self.node(n.a);
        }
        n.operands().all(|mut x| {
            while self.op(x) == Op::Resize {
                x = self.node(x).a;
            }
            self.op(x).arity() == 0
        })
    }
}

impl Engine {
    /// What arithmetic tells about an input that makes `p` be `want`.
    pub(super) fn arithmetic(&mut self, p: Id, want: bool) -> System {
        let (before, ill_formed) = (self.terms.len, self.terms.ill_formed);
        let asked = if want { p } else { self.terms.not(p) };
        let mut facts = self.terms.conjuncts(asked);
        // What is about variables alone makes the most of the others simple, and so does what
        // was known first.
        facts.sort_by_cached_key(|f| (!self.terms.is_flat(*f), *f));
        let system = read(&self.terms, &facts);
        self.terms.forget(before);
        self.terms.ill_formed = ill_formed;
        system
    }
}

impl Engine {
    /// Whether arithmetic tells that there is no input that makes `p` be `want`, or gives one,
    /// which is the input at hand then. `None` where it does neither.
    ///
    /// The search for a point begins with no input, for one that is easy to read, or with one
    /// that was found for something else, for one that is found soon.
    pub(super) fn by_arithmetic(
        &mut self,
        p: Id,
        want: bool,
        system: &mut System,
        soon: bool,
    ) -> Option<bool> {
        for known in [soon, !soon] {
            if !(known && self.take_input(0)) {
                if known {
                    continue;
                }
                self.no_input();
            }
            self.evaluate(|e, i| Some(e.model[i as usize]));
            if !known || system.begin_at(&|id| self.result(id)).is_none() {
                system.begin.clear();
            }
            if system.is_contradiction() {
                return Some(false);
            }
            let Some(point) = &system.found else { continue };
            for (is, number) in system.is.iter().zip(point) {
                let Is::Term(id) = is else { continue };
                let n = self.terms.node(*id);
                if let (Op::Var, Ok(v)) = (n.op, u128::try_from(*number)) {
                    self.model[n.a as usize] = v & mask(n.width);
                }
            }
            if self.is_input(p, want) || self.go_nearby(p, want) {
                return Some(true);
            }
        }
        None
    }
}

struct Work {
    cases: u32,
    steps: u32,
}

impl System {
    /// Whether single statements contradict each other.
    pub(super) fn is_wrong(&self) -> bool {
        self.wrong
    }

    /// Whether they are never true together, with a look at some cases.
    pub(super) fn is_contradiction(&mut self) -> bool {
        self.found = None;
        self.is_never(&mut Work { cases: CASES, steps: STEPS })
    }

    /// Whether a sum is above zero whenever what was said about its atoms, and about those that
    /// this is about, is true. It is remembered that it is.
    fn is_above_zero(&mut self, sum: Option<Sum>, steps: &mut u32) -> bool {
        let Some(sum) = sum else { return false };
        let near = self.near(&sum);
        let all = std::iter::once(&sum).chain(near.iter().map(|i| &self.says[*i as usize]));
        let is_above = matches!(simplex::find(all, &self.rooms, &[], steps), Point::None);
        if is_above {
            self.say(Sum::number(1).and(&sum, -1));
        }
        is_above
    }

    /// Whether the statements are never true together.
    fn is_never(&mut self, work: &mut Work) -> bool {
        if self.wrong {
            return true;
        }
        // What was said last is what is asked about.
        let all = self.says.iter().rev();
        let point = match simplex::find(all, &self.rooms, &self.begin, &mut work.steps) {
            Point::None => return true,
            Point::Unknown => return false,
            Point::At(point) => point,
        };
        // Of a statement that was left out and does not hold there, one atom has to change. Or
        // one that has to be a whole number and is not.
        let changes = self.says.iter().rev().find_map(|s| self.to_change(s, &point));
        let Some((x, below)) = changes.or_else(|| self.to_round(&point)) else {
            self.found = Some(point.iter().map(|n| n.floor()).collect());
            return false;
        };
        let (from, to) = self.rooms[x as usize];
        for room in [(from, below), (below + 1, to)] {
            if work.cases == 0 {
                return false;
            }
            work.cases -= 1;
            let before = self.rooms.clone();
            self.guess(x, room);
            let never = self.is_never(work);
            self.rooms = before;
            self.wrong = false;
            if !never {
                return false;
            }
        }
        true
    }

    /// An atom that is not a whole number at a point, of those that can be the fewest.
    fn to_round(&self, point: &[Ratio]) -> Option<(u32, i128)> {
        let broken = point.iter().enumerate().filter(|(_, n)| !n.is_whole());
        let (x, n) = broken.min_by_key(|(x, _)| {
            let (from, to) = self.rooms[*x];
            to.saturating_sub(from)
        })?;
        Some((x as u32, n.floor()))
    }

    /// An atom of a statement that is above zero at a point, and where to divide its room.
    fn to_change(&self, s: &Sum, point: &[Ratio]) -> Option<(u32, i128)> {
        let room = |x: u32| -> Room { self.rooms[x as usize] };
        if !s.at(point)?.is_above_zero() {
            return None;
        }
        let open = s.of.iter().filter(|(x, _)| room(*x).0 < room(*x).1);
        let (x, _) = open.max_by_key(|(_, n)| n.unsigned_abs())?;
        let (from, to) = room(*x);
        Some((*x, point[*x as usize].floor().clamp(from, to - 1)))
    }
}
