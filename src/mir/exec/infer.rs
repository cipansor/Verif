//! What holds at the head of a loop that nobody wrote an invariant for.
//!
//! It is guessed and then shown. A guess is about numbers that the loop changes: it only gets
//! larger, it is at most the length of a slice, it moves on no faster than another one. All that
//! are true when the loop is reached are taken to hold at its head, one round is run, and those
//! that it does not keep are left out, until it keeps all that are left. They hold in every
//! round then, like an invariant that was written.

use crate::mir::exec::machine::Machine;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::{Iter, Loc, Slot, Step, Target, Value};
use crate::mir::parse::{Const, Int, Operand, Rvalue, Stmt};
use crate::smt::{self, Pred, Var};

/// The most numbers that are looked at, of those that the loop changes and of all.
const MAX_CHANGED: usize = 8;
const MAX_NUMBERS: usize = 16;
/// The most places where one of them may stop, of either kind.
const MAX_LIMITS: usize = 6;
/// The most guesses about one loop.
const MAX_GUESSES: usize = 96;

/// A number that a state has, by the place where it is: a word, how many elements there are, what
/// an iterator went over already, or how many there are in front of a raw pointer. A slice has
/// two of them.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Number {
    at: Loc,
    /// The type, and none for the items of an iterator.
    int: Option<Int>,
    /// How many elements there are in front of a slice, and not how many it has.
    front: bool,
}

/// Where a number that a loop changes may stop.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Limit {
    Number(Number),
    /// One that something is compared with, as [`Machine::number_in`] gives it.
    Constant(u128, Int),
}

impl Limit {
    fn int(&self) -> Option<Int> {
        match self {
            Limit::Number(n) => n.int,
            Limit::Constant(_, int) => Some(*int),
        }
    }
}

/// Something about the numbers of one state, and of the one that the loop was reached in.
#[derive(Clone, Debug, PartialEq)]
enum Fact {
    /// The first is at most the second.
    AtMost(Number, Number),
    /// It is no less than at first, or no more.
    Grew(Number),
    Shrank(Number),
    /// Both grew, and the first by at most as much as the second.
    Paced(Number, Number),
    /// The first grew by at most as much as the second shrank, or shrank by as much as it grew.
    Traded(Number, Number),
    Returned(Number, Number),
    /// It went no further than there, up or down, unless it was beyond that at first.
    UpTo(Number, Limit),
    DownTo(Number, Limit),
    /// The value there has the invariant of its type.
    Holds(Loc),
}

/// The guesses about one loop that nothing spoke against by now.
#[derive(Debug, Default)]
pub(crate) struct Guesses {
    facts: Vec<Fact>,
    /// Those that were given up. What the loop changes is only known by and by.
    wrong: Vec<Fact>,
}

impl<'a> Machine<'_, 'a> {
    /// The value of a number in a state, in 128 bits, so that the least of its type is zero.
    pub(crate) fn number_in(&self, st: &State, n: &Number) -> Option<Var> {
        let v = self.cx.force(&st.mem.read(self.cx, &n.at));
        match (v, n.int) {
            (Value::Word(v, int), Some(as_)) if int == as_ => Some(unsigned(v, int)),
            (Value::Seq(s), Some(Int::Usize)) => Some(smt::truncate(s.len, 128)),
            (Value::Ref(Target::At(to)), Some(Int::Usize)) => {
                let part = self.cx.span(&st.mem, &to)?;
                Some(smt::truncate(if n.front { part.from } else { part.len }, 128))
            }
            (Value::Ptr(Target::At(to)), Some(Int::Usize)) => {
                Some(smt::truncate(to.cursor()?.1.at, 128))
            }
            (v, None) => {
                let it = self.as_iter(v).filter(|it| !matches!(it, Iter::At(_)))?;
                let left = self.positions_left(st, &it)?;
                Some(smt::sub(smt::word(1 << 65, 128), left))
            }
            _ => None,
        }
    }

    /// The number at a place, if there is one.
    pub(crate) fn number_at(&self, st: &State, at: &Loc) -> Option<Number> {
        let int = match self.cx.force(&st.mem.read(self.cx, at)) {
            Value::Word(_, int) if int != Int::Char && int.width() <= 64 => Some(int),
            Value::Seq(_) | Value::Ptr(_) | Value::Ref(_) => Some(Int::Usize),
            Value::Iter(_) | Value::Record(..) => None,
            _ => return None,
        };
        let n = Number { at: at.clone(), int, front: false };
        self.number_in(st, &n).map(|_| n)
    }

    /// Those that a loop changes, and that were there before it.
    pub(crate) fn numbers_of(&self, st: &State, changed: &[Loc]) -> Vec<Number> {
        let mut out = Vec::new();
        for loc in changed.iter().filter(|l| l.slot != Slot::Steps) {
            for n in 0..=loc.path.len() {
                let at = loc.before(n);
                let Some(n) = self.number_at(st, &at).filter(|n| !out.contains(n)) else {
                    continue;
                };
                let is_slice = matches!(self.cx.force(&st.mem.read(self.cx, &at)), Value::Ref(_));
                let front = is_slice.then(|| Number { front: true, ..n.clone() });
                out.extend([n].into_iter().chain(front));
            }
        }
        out
    }

    /// The numbers that the variables of a function hold, or lead to.
    fn numbers_near(&self, frame: &Frame<'a>, st: &State) -> Vec<Number> {
        let mut out: Vec<Number> = Vec::new();
        for b in &frame.f.debug_bindings {
            let Some(local) = b.value.as_ref().and_then(Operand::as_local) else { continue };
            let at = frame.local(local);
            if !st.mem.holds(&at.slot) {
                continue;
            }
            let mut open = vec![(at, 0)];
            while let Some((at, depth)) = open.pop() {
                if out.len() >= MAX_NUMBERS {
                    return out;
                }
                if let Some(n) = self.number_at(st, &at).filter(|n| n.int.is_some()) {
                    if !out.contains(&n) {
                        out.push(n);
                    }
                    continue;
                }
                match self.cx.force(&st.mem.read(self.cx, &at)) {
                    Value::Ref(Target::At(to)) if depth < 3 => open.push((to, depth + 1)),
                    Value::Record(_, parts) if depth < 3 && parts.len() <= 8 => {
                        let part = |i| (at.step(Step::Field(i as u32)), depth + 1);
                        open.extend((0..parts.len()).map(part));
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// Where the numbers that a loop changes may stop: at one that it does not change, or at a
    /// constant that the function compares something with.
    pub(crate) fn limits(&self, frame: &Frame<'a>, st: &State, mine: &[Number]) -> Vec<Limit> {
        let near = self.numbers_near(frame, st).into_iter().filter(|n| !mine.contains(n));
        let mut out: Vec<Limit> = near.take(MAX_LIMITS).map(Limit::Number).collect();
        let numbers = out.len();
        for s in frame.f.blocks.iter().flat_map(|b| &b.stmts) {
            let Stmt::Assign(_, Rvalue::Binary(op, a, b)) = &s else { continue };
            if !op.is_comparison() {
                continue;
            }
            for c in [a, b] {
                let Operand::Const(Const::UInt(n, Some(ty))) = c else { continue };
                let Some(int) = Int::of(ty).filter(|i| i.width() <= 64) else { continue };
                let n = smt::const_of(unsigned(
                    smt::word(*n & smt::mask(int.width()), int.width()),
                    int,
                ));
                let limit = n.map(|n| Limit::Constant(n, int));
                if out.len() < numbers + MAX_LIMITS {
                    out.extend(limit.filter(|l| !out.contains(l)));
                }
            }
        }
        out
    }

    pub(crate) fn limit_in(&self, st: &State, limit: &Limit) -> Option<Var> {
        match limit {
            Limit::Number(n) => self.number_in(st, n),
            Limit::Constant(n, _) => Some(smt::word(*n, 128)),
        }
    }

    /// Take up what can be guessed of the places that the loop changes, where it is true when
    /// the loop is reached.
    pub(crate) fn guess(
        &self,
        guesses: &mut Guesses,
        frame: &Frame<'a>,
        before: &State,
        changed: &[Loc],
    ) {
        let mut mine = self.numbers_of(before, changed);
        mine.truncate(MAX_CHANGED);
        let near = self.numbers_near(frame, before);
        let mut all = Vec::new();
        for x in &mine {
            all.push(Fact::Grew(x.clone()));
            all.push(Fact::Shrank(x.clone()));
        }
        for x in &mine {
            all.extend(mine.iter().filter(|y| *y != x).map(|y| Fact::Paced(x.clone(), y.clone())));
        }
        // What is left gets less by what was done.
        let only = |x: &Number, went: fn(Number) -> Fact, not: fn(Number) -> Fact| {
            guesses.wrong.contains(&not(x.clone())) && !guesses.wrong.contains(&went(x.clone()))
        };
        for x in mine.iter().filter(|x| only(x, Fact::Grew, Fact::Shrank)) {
            for y in mine.iter().filter(|y| only(y, Fact::Shrank, Fact::Grew)) {
                all.push(Fact::Traded(x.clone(), y.clone()));
                all.push(Fact::Returned(y.clone(), x.clone()));
            }
        }
        for x in mine.iter().filter(|x| x.int.is_some()) {
            for y in near.iter().filter(|y| *y != x && y.int == x.int) {
                all.push(Fact::AtMost(x.clone(), y.clone()));
                if !mine.contains(y) {
                    all.push(Fact::AtMost(y.clone(), x.clone()));
                }
            }
        }
        // One that went up and not down can only be stopped above, and the other way round.
        let limits = self.limits(frame, before, &mine);
        for x in &mine {
            let up = only(x, Fact::Grew, Fact::Shrank);
            if !up && !only(x, Fact::Shrank, Fact::Grew) {
                continue;
            }
            for limit in limits.iter().filter(|l| l.int() == x.int) {
                all.push(match up {
                    true => Fact::UpTo(x.clone(), limit.clone()),
                    false => Fact::DownTo(x.clone(), limit.clone()),
                });
            }
        }
        self.take_up(guesses, before, all);
    }

    fn take_up(&self, guesses: &mut Guesses, before: &State, all: Vec<Fact>) {
        for fact in all {
            let known = guesses.facts.contains(&fact) || guesses.wrong.contains(&fact);
            if !known && guesses.facts.len() < MAX_GUESSES {
                match self.keeps(&fact, before, before) {
                    true => guesses.facts.push(fact),
                    false => guesses.wrong.push(fact),
                }
            }
        }
    }

    /// The same for the invariant of each struct that the loop changes something in.
    pub(crate) fn guess_invariants(&self, guesses: &mut Guesses, before: &State, changed: &[Loc]) {
        if !self.cx.layouts.have_invariants() {
            return;
        }
        let mut all = Vec::new();
        for loc in changed.iter().filter(|l| l.slot != Slot::Steps) {
            let up = (0..=loc.path.len()).map(|n| loc.before(n));
            all.extend(up.filter(|at| self.cx.keeps_its_own(&before.mem, at).is_some()));
        }
        self.take_up(guesses, before, all.into_iter().map(Fact::Holds).collect());
    }

    fn says(&self, fact: &Fact, first: &State, now: &State) -> Option<Pred> {
        let two = |n: &Number| Some((self.number_in(first, n)?, self.number_in(now, n)?));
        Some(match fact {
            Fact::Holds(at) => self.cx.keeps_its_own(&now.mem, at)?,
            Fact::AtMost(x, y) => smt::ule(self.number_in(now, x)?, self.number_in(now, y)?),
            Fact::Grew(x) => {
                let (first, now) = two(x)?;
                smt::ule(first, now)
            }
            Fact::Shrank(x) => {
                let (first, now) = two(x)?;
                smt::ule(now, first)
            }
            Fact::Paced(x, y) => {
                let ((x0, x), (y0, y)) = (two(x)?, two(y)?);
                let grew = smt::and(smt::ule(x0, x), smt::ule(y0, y));
                // Two of these add up to something that fits. A difference has to be known to be
                // one before it says anything.
                smt::and(grew, smt::ule(smt::add(x, y0), smt::add(y, x0)))
            }
            // Neither sum can be too large for 128 bits.
            Fact::Traded(x, y) | Fact::Returned(y, x) => {
                let ((x0, x), (y0, y)) = (two(x)?, two(y)?);
                let went = smt::and(smt::ule(x0, x), smt::ule(y, y0));
                let (first, now) = (smt::add(x0, y0), smt::add(x, y));
                smt::and(
                    went,
                    match fact {
                        Fact::Traded(..) => smt::ule(now, first),
                        _ => smt::ule(first, now),
                    },
                )
            }
            Fact::UpTo(x, limit) => {
                let ((first, x), limit) = (two(x)?, self.limit_in(now, limit)?);
                smt::or(smt::ule(x, first), smt::ule(x, limit))
            }
            Fact::DownTo(x, limit) => {
                let ((first, x), limit) = (two(x)?, self.limit_in(now, limit)?);
                smt::or(smt::ule(first, x), smt::ule(limit, x))
            }
        })
    }

    fn keeps(&self, fact: &Fact, first: &State, now: &State) -> bool {
        self.says(fact, first, now).is_some_and(|p| match smt::truth_of(p) {
            Some(b) => b,
            None => self.never(smt::and(smt::and(now.path, self.cx.known()), smt::not(p))),
        })
    }

    /// What is left of the guesses, for the head of the loop.
    pub(crate) fn guessed(&self, guesses: &Guesses, first: &State, head: &State) -> Pred {
        let known = guesses.facts.iter().filter_map(|f| self.says(f, first, head));
        known.fold(smt::truth(true), smt::and)
    }

    /// Give up those that a round does not keep. False when there were any.
    pub(crate) fn kept(&self, guesses: &mut Guesses, first: &State, back: &[State]) -> bool {
        let facts = std::mem::take(&mut guesses.facts);
        let (kept, wrong): (Vec<Fact>, Vec<Fact>) =
            facts.into_iter().partition(|f| back.iter().all(|st| self.keeps(f, first, st)));
        guesses.facts = kept;
        let all = wrong.is_empty();
        guesses.wrong.extend(wrong);
        all
    }
}

/// A number of a type as one without a sign: the least one is zero.
fn unsigned(v: Var, int: Int) -> Var {
    let v = match int.is_signed() {
        true => smt::bxor(v, smt::word(1 << (int.width() - 1), int.width())),
        false => v,
    };
    smt::truncate(v, 128)
}
