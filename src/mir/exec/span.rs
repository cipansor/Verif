//! A slice that a loop makes shorter: `rest = &rest[1..]`.
//!
//! Where a variable leads is forgotten when a loop writes to it, unless every round leaves it
//! in the sequence that it was in. Then it is any part of that one, and what is known of its
//! elements is still known.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{Show, Symbols};
use crate::mir::exec::value::{Loc, Seq, Step, Target, Value, constant};
use crate::mir::parse::{Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};

/// What stays of a value that is forgotten.
#[derive(Clone, Copy)]
pub(crate) enum Keeps<'m> {
    /// Nothing: it can be another one altogether.
    Nothing,
    /// What a write to a part of it cannot change, in this memory.
    Shape(&'m Memory),
}

impl Keeps<'_> {
    pub(crate) fn nothing(self) -> bool {
        matches!(self, Keeps::Nothing)
    }
}

/// A part of a sequence.
pub(crate) struct Span {
    of: Loc,
    all: Seq,
    pub(crate) from: Var,
    pub(crate) len: Var,
    /// Whether it begins and ends between two characters. `None` for all of the sequence.
    text: Option<bool>,
}

impl Symbols<'_> {
    /// What a reference to a slice or a text leads to.
    pub(crate) fn span(&self, mem: &Memory, at: &Loc) -> Option<Span> {
        let all = |of: &Loc| match mem.held(self, of) {
            Value::Seq(s) => Some(s),
            _ => None,
        };
        if let Some(Step::Window(from, len, text)) = at.path.last() {
            let of = at.before(at.path.len() - 1);
            let (all, text) = (all(&of)?, Some(*text));
            return Some(Span { of, all, from: *from, len: *len, text });
        }
        let all = all(at)?;
        Some(Span { of: at.clone(), from: usize_word(0), len: all.len, all, text: None })
    }

    /// Any part of the sequence that a reference of some type leads to a part of. `None` when
    /// it is not known to be a slice or a text.
    pub(crate) fn any_span(
        &self,
        mem: &Memory,
        at: &Target,
        ty: Option<&Ty>,
        label: &str,
    ) -> Option<Target> {
        let Target::At(loc) = at.there() else { return None };
        let span = self.span(mem, loc)?;
        let text = match ty {
            Some(Ty::Ref { to, .. }) => match self.layouts.shape(to) {
                Shape::Str => true,
                Shape::Slice(_) => false,
                _ => return None,
            },
            // A `&[u8; 4]` leads to a part that is never shorter.
            _ => span.text.filter(|_| constant(span.len).is_none())?,
        };
        let len = match label {
            "" => self.hidden(USIZE_WIDTH),
            _ => self.var(USIZE_WIDTH, &format!("{label}.len()"), Show::Int(Int::Usize)),
        };
        Some(Target::At(span.of.step(Step::Window(self.hidden(USIZE_WIDTH), len, text))))
    }

    /// Whether one of these can be where a reference leads now.
    pub(crate) fn is_span_of(&self, any: &Loc, now: &Target) -> bool {
        let Some(Step::Window(_, _, text)) = any.path.last() else { return false };
        let of = any.before(any.path.len() - 1);
        now.cases().iter().all(|(_, loc)| match loc.path.last() {
            Some(Step::Window(_, _, now)) => {
                of == loc.before(loc.path.len() - 1) && (*now || !*text)
            }
            _ => of == **loc,
        })
    }

    /// That a reference leads to a part of what it was made of, which is still as long as that.
    pub(crate) fn is_inside(&self, mem: &Memory, at: &Target) -> Option<Pred> {
        let mut all = smt::truth(true);
        for (case, loc) in at.cases() {
            let Span { all: s, from, len, text, .. } = self.span(mem, loc)?;
            let Some(text) = text else { continue };
            let (most, end) = (self.settled(s.len), smt::add(from, len));
            let mut inside = smt::and(smt::ule(from, most), smt::ule(len, smt::sub(most, from)));
            if text {
                let ends = [self.is_boundary(&s, from)?, self.is_boundary(&s, end)?];
                inside = smt::and(inside, smt::all(&ends));
            }
            all = smt::and(all, smt::implies(case, inside));
        }
        Some(all)
    }

    /// The same for every reference that was kept in a value.
    fn all_inside(&self, mem: &Memory, any: &Value, now: &Value) -> Option<Pred> {
        match (any, self.force(now)) {
            (Value::Record(_, any), Value::Record(_, now)) => {
                let all = any.iter().zip(&now).map(|(a, n)| self.all_inside(mem, a, n));
                Some(smt::all(&all.collect::<Option<Vec<Pred>>>()?))
            }
            (Value::Boxed(any), Value::Boxed(now)) => self.all_inside(mem, any, &now),
            (Value::Closure(_, any), Value::Closure(_, now)) => {
                let all = any.iter().zip(&now).map(|(a, n)| self.all_inside(mem, a, n));
                Some(smt::all(&all.collect::<Option<Vec<Pred>>>()?))
            }
            (Value::Enum(any), Value::Enum(now)) => {
                let mut all = smt::truth(true);
                for (k, any) in &any.payload {
                    let Some(now) = now.payload.get(k).filter(|_| now.admits(*k)) else { continue };
                    for (a, n) in any.iter().zip(now) {
                        all = smt::and(all, self.all_inside(mem, a, n)?);
                    }
                }
                Some(all)
            }
            (Value::Ref(any), Value::Ref(now)) if any.is_window() => self.is_inside(mem, &now),
            _ => Some(smt::truth(true)),
        }
    }
}

impl Machine<'_, '_> {
    /// Whether a value of a state is one of those that an arbitrary one stands for.
    pub(crate) fn is_covered(&self, any: &Value, st: &State, now: &Value) -> bool {
        self.cx.stands_for(any, now)
            && self.cx.all_inside(&st.mem, any, now).is_some_and(|p| match smt::truth_of(p) {
                Some(holds) => holds,
                None => self.always(st.path, p),
            })
    }
}
