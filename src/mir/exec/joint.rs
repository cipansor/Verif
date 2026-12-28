//! An index of a loop that is made of two numbers, and one that comes to where a character of a
//! text begins.
//!
//! `at + len` is where a scanner is that knows where the word began: neither number alone says
//! that this is in front of the end. And that `&text[at..]` does not panic is said by no order of
//! numbers, but by the byte that is there. Both are guessed and shown like the rest, see
//! [`infer`](crate::mir::exec::infer).

use crate::mir::exec::infer::{Fact, Guesses, Number, Of, Way};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::{Loc, Seq, Value};
use crate::mir::parse::{BinOp, Int, LocalIdx, MirFn, Operand, Rvalue, Stmt};
use crate::smt::{self, Pred, Var};

/// The most sums, and the most texts, that something is guessed of in one loop.
const MAX_SUMS: usize = 2;
const MAX_TEXTS: usize = 2;

impl<'a> Machine<'_, 'a> {
    /// What can be so of the sums that a function makes of the numbers of a loop, and of where
    /// these are in a text.
    pub(super) fn guess_joint(
        &self,
        frame: &Frame<'a>,
        st: &State,
        (mine, near): (&[Number], &[Number]),
        guesses: &Guesses,
    ) -> Vec<Fact> {
        let is_index = |n: &&Number| {
            n.of == Of::Value(Int::Usize)
                && matches!(self.cx.force(&st.mem.read(self.cx, &n.at)), Value::Word(..))
        };
        let index: Vec<&Number> = mine.iter().filter(is_index).collect();
        let of = |local| index.iter().find(|n| n.at == frame.local(local)).copied();
        let mut sums: Vec<Vec<&Number>> = Vec::new();
        for (x, y) in added(frame.f) {
            let Some((x, y)) = of(x).zip(of(y)).filter(|(x, y)| x != y) else { continue };
            if sums.len() < MAX_SUMS && !sums.contains(&vec![x, y]) {
                sums.push(vec![x, y]);
            }
        }
        let texts = near.iter().filter(|n| self.text_at(st, &n.at).is_some()).take(MAX_TEXTS);
        let mut out = Vec::new();
        for text in texts {
            let one = index.iter().map(|n| vec![*n]);
            for of in one.chain(sums.iter().cloned()) {
                let of = of.into_iter().cloned().collect();
                out.push(Fact::Begins(of, text.at.clone()));
            }
        }
        // Where only one of them is guessed to go up, the other one alone is of no use either.
        for sum in &sums {
            if sum.iter().any(|n| guesses.way(n) == Some(Way::Down)) {
                continue;
            }
            for end in near.iter().filter(|n| n.int() == Some(Int::Usize) && !mine.contains(n)) {
                let [x, y] = sum[..] else { continue };
                out.push(Fact::Together([x.clone(), y.clone()], end.clone()));
            }
        }
        out
    }

    /// Whether the sum of some numbers is where a character of the text there begins, or its end.
    pub(super) fn begins_there(&self, st: &State, of: &[Number], text: &Loc) -> Option<Pred> {
        let text = self.text_at(st, text)?;
        let at = self.sum_of(st, of)?;
        // A sum that is no index says nothing.
        let is_one = smt::ult_const(at, 1 << 64);
        Some(smt::and(is_one, self.cx.is_boundary(&text, smt::truncate(at, 64))?))
    }

    /// The sum of some numbers, of which each has 64 bits, in 128.
    pub(super) fn sum_of(&self, st: &State, of: &[Number]) -> Option<Var> {
        let mut out = smt::word(0, 128);
        for n in of {
            out = smt::add(out, self.number_in(st, n)?);
        }
        Some(out)
    }

    /// The text that there is at a place, or that a reference there leads to.
    fn text_at(&self, st: &State, at: &Loc) -> Option<Seq> {
        match self.cx.follow(&st.mem, &st.mem.read(self.cx, at)) {
            Value::Seq(s) if s.is_text() => Some(s),
            _ => None,
        }
    }
}

/// The variables that a function adds to each other. Each is copied before that.
fn added(f: &MirFn) -> Vec<(LocalIdx, LocalIdx)> {
    let mut out = Vec::new();
    for b in &f.blocks {
        let copied = |v: &Operand| {
            let local = v.as_local()?;
            let from = b.stmts.iter().rev().find_map(|s| match s {
                Stmt::Assign(to, Rvalue::Use(from)) if to.local == local => from.as_local(),
                _ => None,
            });
            Some(from.unwrap_or(local))
        };
        for s in &b.stmts {
            let Stmt::Assign(
                _,
                Rvalue::Binary(BinOp::Add, x, y) | Rvalue::CheckedBinary(BinOp::Add, x, y),
            ) = s
            else {
                continue;
            };
            out.extend(copied(x).zip(copied(y)));
        }
    }
    out
}
