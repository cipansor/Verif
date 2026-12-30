//! What holds at the head of a loop that nobody wrote an invariant for.
//!
//! It is guessed and then shown. A guess is about numbers that the loop changes: it only gets
//! larger, it is at most the length of a slice, it moves on no faster than another one. All that
//! are true when the loop is reached are taken to hold at its head, one round is run, and those
//! that it does not keep are left out, until it keeps all that are left. They hold in every
//! round then, like an invariant that was written.

use crate::mir::exec::callee::Resolved;
use crate::mir::exec::filled::Part;
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::said::Said;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::tied::Pace;
use crate::mir::exec::value::{Iter, Loc, Slot, Step, Target, Value};
use crate::mir::parse::path::{split_last, type_args};
use crate::mir::parse::{At, BinOp, Callee, Const, Int, MirFn, Operand, Rvalue, Stmt, Term};
use crate::smt::until::Effort;
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::rc::Rc;

/// The most numbers that are looked at, of those that the loop changes and of all.
const MAX_CHANGED: usize = 8;
const MAX_NUMBERS: usize = 16;
/// The most places where one of them may stop, of either kind.
const MAX_LIMITS: usize = 6;
/// The most constants that one of them may be inside of.
const MAX_BOUNDS: usize = 8;
/// The largest power of two that a number is guessed to go by, as in a loop over whole words, or
/// over a few vectors at a time. And how many other steps are tried.
const MAX_STRIDE: u128 = 256;
const MAX_STEPS: usize = 3;
/// The most guesses about one loop.
const MAX_GUESSES: usize = 96;
/// Of how many threes it is guessed that two share what the third does.
const MAX_SHARED: usize = 12;

/// Constants, each with its type.
pub(crate) type Bounds = Rc<Vec<(u128, Int)>>;

/// A number that a state has, by the place where it is.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Number {
    pub(super) at: Loc,
    pub(super) of: Of,
}

/// What it is there. A slice has two of them, and so has an iterator.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Of {
    /// A word, how many elements there are, or how many are in front of a raw pointer.
    Value(Int),
    /// How many elements there are in front of a slice, and not how many it has. And in front
    /// of the one that an iterator comes to next.
    Front,
    /// What an iterator went over already. Only another one can be compared with it.
    Gone,
    /// The number that its next item will have, if it counts them. More than any other one where
    /// there is none.
    Next,
    /// The variant that an enum is.
    Tag,
}

impl Number {
    /// The type that it has, if it has one.
    pub(super) fn int(&self) -> Option<Int> {
        match self.of {
            Of::Value(int) => Some(int),
            Of::Front | Of::Next => Some(Int::Usize),
            Of::Gone | Of::Tag => None,
        }
    }
}

/// Where a number that a loop changes may stop.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Limit {
    Number(Number),
    /// One more than that: where an index ends that goes on while it is `<= n`.
    After(Number),
    /// One that something is compared with, as [`Machine::number_in`] gives it.
    Constant(u128, Int),
}

impl Limit {
    fn int(&self) -> Option<Int> {
        match self {
            Limit::Number(n) | Limit::After(n) => n.int(),
            Limit::Constant(_, int) => Some(*int),
        }
    }
}

/// Something about the numbers of one state, and of the one that the loop was reached in.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Fact {
    /// The first is less than the second, or at most as much.
    Below(Number, Number),
    /// It is less, or both are zero: an index that begins at zero, of what may be empty.
    Within(Number, Number),
    AtMost(Number, Number),
    /// They are not the same.
    Differ(Number, Number),
    NotZero(Number),
    /// It is no less than at first, or no more.
    Grew(Number),
    Shrank(Number),
    /// Both grew, and the first by at most as much as the second.
    Paced(Number, Number),
    /// It went by a multiple of this.
    Strode(Number, u128),
    /// The first grew by at most as much as the second shrank, or shrank by as much as it grew.
    Traded(Number, Number),
    Returned(Number, Number),
    /// The first two together grew by as much as the third did, or by as much as it got less if
    /// that is the way that it goes. By at most as much, where they are not told to be the same.
    Shared([Number; 3], Way, bool),
    /// The first went this many times as far as the second.
    Tied(Number, Number, Pace),
    /// Both grew, and the first by at most this many times as much as the second.
    Slower(Number, Number, u128),
    /// It went no further than there, up or down, unless it was beyond that at first.
    UpTo(Number, Limit),
    DownTo(Number, Limit),
    /// It is no more than a constant, or no less, wherever it began.
    Under(Number, u128),
    Over(Number, u128),
    /// What it has left on its way down, or up, is no more than at first. One in a variant that
    /// is not there has nothing left.
    Left(Number, bool),
    /// The sum of the first two is no more than the other one.
    Together([Number; 2], Number),
    /// The sum of these is where a character of the text there begins, or its end.
    Begins(Vec<Number>, Loc),
    /// The value there has the invariant of its type.
    Holds(Loc),
    /// This part of the row there was written.
    Written(Loc, Part),
    /// What there is behind a `Vec` was written, from this place and where the number was at first
    /// up to where it is now. That is in the memory and no condition on numbers.
    Spare(Slot, Var, Number),
    /// What the contract says, as far as the loop came.
    Said(Box<Said>),
    /// That is so if the enum there is that variant.
    When(Loc, u32, Box<Fact>),
}

impl Fact {
    /// The same with other numbers for the calls whose variables it is about.
    fn in_calls(&self, calls: &dyn Fn(u32) -> Option<u32>) -> Fact {
        let loc = |at: &Loc| {
            let mut at = at.clone();
            if let Slot::Local { call, .. } = &mut at.slot {
                *call = calls(*call).unwrap_or(*call);
            }
            at
        };
        let n = |n: &Number| Number { at: loc(&n.at), of: n.of };
        let limit = |l: &Limit| match l {
            Limit::Number(x) => Limit::Number(n(x)),
            Limit::After(x) => Limit::After(n(x)),
            constant => constant.clone(),
        };
        match self {
            Fact::Below(x, y) => Fact::Below(n(x), n(y)),
            Fact::Within(x, y) => Fact::Within(n(x), n(y)),
            Fact::AtMost(x, y) => Fact::AtMost(n(x), n(y)),
            Fact::Differ(x, y) => Fact::Differ(n(x), n(y)),
            Fact::NotZero(x) => Fact::NotZero(n(x)),
            Fact::Grew(x) => Fact::Grew(n(x)),
            Fact::Shrank(x) => Fact::Shrank(n(x)),
            Fact::Paced(x, y) => Fact::Paced(n(x), n(y)),
            Fact::Strode(x, by) => Fact::Strode(n(x), *by),
            Fact::Traded(x, y) => Fact::Traded(n(x), n(y)),
            Fact::Returned(x, y) => Fact::Returned(n(x), n(y)),
            Fact::Shared(all, way, exact) => Fact::Shared(all.each_ref().map(n), *way, *exact),
            Fact::Tied(x, y, pace) => Fact::Tied(n(x), n(y), *pace),
            Fact::Slower(x, y, by) => Fact::Slower(n(x), n(y), *by),
            Fact::UpTo(x, l) => Fact::UpTo(n(x), limit(l)),
            Fact::DownTo(x, l) => Fact::DownTo(n(x), limit(l)),
            Fact::Left(x, up) => Fact::Left(n(x), *up),
            Fact::Under(x, c) => Fact::Under(n(x), *c),
            Fact::Over(x, c) => Fact::Over(n(x), *c),
            Fact::Together(both, end) => Fact::Together(both.each_ref().map(n), n(end)),
            Fact::Begins(of, text) => Fact::Begins(of.iter().map(n).collect(), loc(text)),
            Fact::Holds(at) => Fact::Holds(loc(at)),
            Fact::Written(at, part) => Fact::Written(
                loc(at),
                match part {
                    Part::All => Part::All,
                    Part::Before(x) => Part::Before(n(x)),
                    Part::From(x) => Part::From(n(x)),
                },
            ),
            Fact::Spare(slot, base, x) => Fact::Spare(*slot, *base, n(x)),
            Fact::Said(said) => Fact::Said(Box::new(said.in_calls(n, calls))),
            Fact::When(at, v, fact) => Fact::When(loc(at), *v, Box::new(fact.in_calls(calls))),
        }
    }

    /// What can still be so where this is not: what is not less than another one can be the same,
    /// and what does not go by eight can go by four.
    fn weaker(&self) -> Option<Fact> {
        match self {
            Fact::Below(x, y) => Some(Fact::Within(x.clone(), y.clone())),
            Fact::Within(x, y) => Some(Fact::AtMost(x.clone(), y.clone())),
            Fact::Strode(x, by) if by % 4 == 0 => Some(Fact::Strode(x.clone(), by / 2)),
            Fact::UpTo(x, Limit::Number(n)) => Some(Fact::UpTo(x.clone(), Limit::After(n.clone()))),
            Fact::Shared(all, way, true) => Some(Fact::Shared(all.clone(), *way, false)),
            Fact::When(at, variant, fact) => {
                Some(Fact::When(at.clone(), *variant, Box::new(fact.weaker()?)))
            }
            Fact::Said(said) => said.weaker().map(|s| Fact::Said(Box::new(s))),
            _ => None,
        }
    }
}

/// The guesses about one loop that nothing spoke against by now.
#[derive(Debug, Default)]
pub(crate) struct Guesses {
    pub(super) facts: Vec<Fact>,
    /// Those that were given up. What the loop changes is only known by and by.
    wrong: Vec<Fact>,
    /// Those that were too hard once. What is wrong of the others made them so as often as not.
    hard: Vec<Fact>,
}

/// How a number changes in a loop, whenever it does.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Way {
    Up,
    Down,
}

impl Guesses {
    pub(super) fn is_wrong(&self, fact: &Fact) -> bool {
        self.wrong.contains(fact)
    }

    /// Give one up, and say what is left to try of it. How two numbers compare is as `hard` to
    /// tell in each of the ways to ask.
    fn give_up(&mut self, fact: Fact, hard: bool) -> Option<Fact> {
        let next = fact.weaker();
        let is_alike = matches!(fact, Fact::Below(..) | Fact::Within(..));
        self.wrong.push(fact);
        if hard && is_alike {
            return next.and_then(|weaker| self.give_up(weaker, true)).and(None);
        }
        next
    }

    /// The way that a number goes, by the rounds that were looked at. `None` where it goes both
    /// ways, or does not change.
    pub(super) fn way(&self, n: &Number) -> Option<Way> {
        let is_wrong = |f: fn(Number) -> Fact| self.wrong.contains(&f(n.clone()));
        match (is_wrong(Fact::Grew), is_wrong(Fact::Shrank)) {
            (false, true) => Some(Way::Up),
            (true, false) => Some(Way::Down),
            _ => None,
        }
    }
}

/// Where a loop was reached: the statement in each of the bodies that the run is in, and the
/// first block of the loop.
type Place = (Vec<At>, usize);

/// What was given up about the loops inside of the one that the run is in.
///
/// Each round of the outer loop goes over the inner ones again, and with less known each time.
/// What was wrong of an inner one in the last round is wrong in this one too, and to find that
/// out again would take as many rounds of the inner loop: with three loops inside of each other
/// the product of them all. A guess that is not made is never a mistake.
#[derive(Debug, Default)]
pub(crate) struct GivenUp {
    /// By the last round, and by this one.
    before: Rc<BTreeMap<Place, Vec<Fact>>>,
    now: BTreeMap<Place, Vec<Fact>>,
}

impl GivenUp {
    /// For the loops inside of one that is about to be gone round.
    pub(crate) fn inside(&self) -> GivenUp {
        GivenUp { before: self.before.clone(), now: BTreeMap::new() }
    }

    /// The next round begins.
    pub(crate) fn again(&mut self) {
        self.before = Rc::new(std::mem::take(&mut self.now));
    }

    /// Go on outside of a loop with what was found out in it.
    pub(crate) fn outside(&mut self, inner: GivenUp) {
        for (place, wrong) in inner.now {
            self.add(place, wrong);
        }
    }

    /// Several paths can lead to a loop. What only one of them gave up can be true of another.
    fn add(&mut self, place: Place, wrong: Vec<Fact>) {
        match self.now.entry(place) {
            Entry::Vacant(e) => drop(e.insert(wrong)),
            Entry::Occupied(mut e) => e.get_mut().retain(|f| wrong.contains(f)),
        }
    }
}

impl<'a> Machine<'_, 'a> {
    /// The guesses about a loop to begin with: none, and what need not be tried.
    pub(crate) fn guesses_at(&self, at: &[At], header: usize) -> Guesses {
        let wrong = self.given_up.before.get(&(at.to_vec(), header));
        let calls = |n: u32| self.active.iter().rev().nth((u32::MAX - n) as usize).copied();
        let wrong = wrong.into_iter().flatten().map(|f| f.in_calls(&calls)).collect();
        Guesses { wrong, ..Guesses::default() }
    }

    /// Keep what was wrong for the next round of the loop around this one. The calls have
    /// other numbers then, so they are counted from the innermost one, and down from the last
    /// number there is.
    pub(crate) fn give_up(&mut self, at: &[At], header: usize, guesses: Guesses) {
        let calls = |c: u32| {
            let nth = self.active.iter().rev().position(|a| *a == c)?;
            Some(u32::MAX - nth as u32)
        };
        let wrong = guesses.wrong.iter().map(|f| f.in_calls(&calls)).collect();
        self.given_up.add((at.to_vec(), header), wrong);
    }

    /// The value of a number in a state, in 128 bits, so that the least of its type is zero.
    pub(crate) fn number_in(&self, st: &State, n: &Number) -> Option<Var> {
        let v = self.cx.force(&st.mem.read(self.cx, &n.at));
        match (v, n.of) {
            (Value::Word(v, int), Of::Value(as_)) if int == as_ => Some(unsigned(v, int)),
            (Value::Seq(s), Of::Value(Int::Usize)) => Some(smt::truncate(s.len, 128)),
            (Value::Ref(Target::At(to)), Of::Value(Int::Usize)) => {
                Some(smt::truncate(self.cx.span(&st.mem, &to)?.len, 128))
            }
            (Value::Ref(Target::At(to)), Of::Front) => {
                Some(smt::truncate(self.cx.span(&st.mem, &to)?.from, 128))
            }
            (Value::Ptr(Target::At(to)), Of::Value(Int::Usize)) => {
                Some(smt::truncate(to.cursor()?.1.at, 128))
            }
            (Value::Iter(it), Of::Next) => {
                let next = next_number(&it)?;
                // Where there is none, no other one was given behind it.
                let none = smt::eq_const(self.positions_left(st, &it)?, 0);
                Some(smt::ite(none, smt::word(1 << 66, 128), next))
            }
            (Value::Iter(it), Of::Front) => {
                Some(smt::truncate(self.place_of(st, &it, false)?, 128))
            }
            (v, Of::Gone) => Some(smt::sub(smt::word(1 << 65, 128), self.left_in(st, v)?)),
            (Value::Enum(e), Of::Tag) => Some(smt::truncate(e.tag?, 128)),
            _ => None,
        }
    }

    /// How many items an iterator still has at most, which are less after each that it gives.
    fn left_in(&self, st: &State, v: Value) -> Option<Var> {
        let (def, parts) = match v {
            Value::Record(def, parts) if def.is_walker() => (def, parts),
            v => {
                let it = Iter::of(v).filter(|it| !matches!(it, Iter::At(_)))?;
                return self.positions_left(st, &it);
            }
        };
        let left = |v: &Value| self.left_in(st, self.cx.force(v));
        let less = |a, b| smt::ite(smt::ult(a, b), a, b);
        let either = |a: Option<Var>, b: Option<Var>| match (a, b) {
            (Some(a), Some(b)) => Some(less(a, b)),
            (a, b) => a.or(b),
        };
        let none = smt::word(0, 128);
        // What is left of the one in an `Option`.
        let held = |v: &Value| {
            let Value::Enum(e) = self.cx.force(v) else { return None };
            match smt::truth_of(e.is(1)?) {
                Some(false) => Some(none),
                _ => Some(smt::ite(e.is(1)?, left(e.payload.get(&1)?.first()?)?, none)),
            }
        };
        match def.name.strip_prefix("std::iter::")? {
            "Take" => {
                let most = parts[1].word().map(|n| smt::truncate(n, 128));
                either(left(&parts[0]), most)
            }
            "Zip" => either(left(&parts[0]), left(&parts[1])),
            "Chain" => Some(smt::add(held(&parts[0])?, held(&parts[1])?)),
            "Fuse" => held(&parts[0]),
            "Peekable" => {
                let Value::Enum(peeked) = self.cx.force(&parts[1]) else { return None };
                let item = match peeked.payload.get(&1).and_then(|p| p.first()) {
                    _ if !peeked.admits(1) => smt::truth(false),
                    Some(item) => match self.cx.force(item) {
                        Value::Enum(item) => smt::and(peeked.is(1)?, item.is(1)?),
                        _ => return None,
                    },
                    None => return None,
                };
                Some(smt::add(left(&parts[0])?, smt::ite(item, smt::word(1, 128), none)))
            }
            // Each of the first one still brings as many as one like the others can have.
            "FlatMap" | "Flatten" => {
                let Value::Enum(near) = self.cx.force(&parts[1]) else { return None };
                let each =
                    self.cx.most_items(&near.def.variants.get(1)?.payload.fields.first()?.ty)?;
                let (first, near) =
                    (held(&parts[0])?, smt::add(held(&parts[1])?, held(&parts[2])?));
                // A slice has no more elements than that, and neither has an array.
                let is_so_many = |n| smt::ule_const(n, u128::from(u64::MAX));
                let all = smt::add(smt::mul(first, smt::truncate(each, 128)), near);
                Some(smt::ite(is_so_many(first), all, smt::word(u128::MAX, 128)))
            }
            "Cycle" | "Repeat" | "RepeatWith" | "Successors" => None,
            _ => left(&parts[0]),
        }
    }

    /// The number at a place, if there is one.
    pub(crate) fn number_at(&self, st: &State, at: &Loc) -> Option<Number> {
        let of = match self.cx.force(&st.mem.read(self.cx, at)) {
            Value::Word(_, int) if int != Int::Char && int.width() <= 64 => Of::Value(int),
            Value::Seq(_) | Value::Ptr(_) | Value::Ref(_) => Of::Value(Int::Usize),
            Value::Iter(_) | Value::Record(..) => Of::Gone,
            _ => return None,
        };
        let n = Number { at: at.clone(), of };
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
                let front = is_slice.then(|| Number { of: Of::Front, ..n.clone() });
                out.extend([n].into_iter().chain(front));
            }
        }
        out
    }

    /// The numbers that the variables of a function hold, or lead to.
    fn numbers_near(&self, frame: &Frame<'a>, st: &State) -> Vec<Number> {
        let mut out: Vec<Number> = Vec::new();
        let named = frame.f.debug_bindings.iter();
        let named = named.filter_map(|b| b.value.as_ref().and_then(Operand::as_local));
        // The variables of `library.mir` have no names.
        let given = frame.f.arg_locals.iter().copied();
        let given = given.filter(|_| frame.f.debug_bindings.is_empty());
        for local in named.chain(given) {
            let at = frame.local(local);
            if !st.mem.holds(&at.slot) {
                continue;
            }
            let mut open = vec![(at, 0)];
            while let Some((at, depth)) = open.pop() {
                if out.len() >= MAX_NUMBERS {
                    return out;
                }
                if let Some(n) = self.number_at(st, &at).filter(|n| n.of != Of::Gone) {
                    if !out.contains(&n) {
                        out.push(n);
                    }
                    continue;
                }
                match self.cx.force(&st.mem.read(self.cx, &at)) {
                    Value::Ref(Target::At(to)) if depth < 3 => open.push((to, depth + 1)),
                    Value::Record(_, parts) | Value::Closure(_, parts)
                        if depth < 3 && parts.len() <= 8 =>
                    {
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
            // Nothing is guessed of a number that has more than 64 bits, so this does not wrap.
            Limit::After(n) => Some(smt::add(self.number_in(st, n)?, smt::word(1, 128))),
            Limit::Constant(n, _) => Some(smt::word(*n, 128)),
        }
    }

    /// Take up what can be guessed of the places that the loop changes, where it is true when
    /// the loop is reached.
    pub(crate) fn guess(
        &self,
        guesses: &mut Guesses,
        frame: &Frame<'a>,
        (before, head): (&State, &State),
        changed: &[Loc],
        bounds: &Bounds,
    ) {
        let mut mine = self.numbers_of(before, changed);
        let said = self.guess_said(frame, before, &mine, guesses);
        self.take_up(guesses, before, said);
        let filled = self.guess_filled(head, changed, &mine);
        self.take_up(guesses, before, filled);
        self.take_up(guesses, before, self.guess_spare(before, changed, &mine));
        // Where a range begins says as much as how many numbers of it are gone.
        let start = |n: &Number| n.at.step(Step::Field(0));
        let is_said = |n: &Number| n.of == Of::Gone && mine.iter().any(|m| m.at == start(n));
        let said: Vec<Number> =
            mine.iter().filter(|n| self.is_range(before, n) && is_said(n)).cloned().collect();
        mine.retain(|n| !said.contains(n));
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
        let steps = steps(frame.f);
        for x in mine.iter().filter(|x| x.int() == Some(Int::Usize)) {
            all.extend(steps.iter().map(|by| Fact::Strode(x.clone(), *by)));
        }
        // What is left gets less by what was done.
        for x in mine.iter().filter(|x| guesses.way(x) == Some(Way::Up)) {
            for y in mine.iter().filter(|y| guesses.way(y) == Some(Way::Down)) {
                all.push(Fact::Traded(x.clone(), y.clone()));
                all.push(Fact::Returned(y.clone(), x.clone()));
            }
        }
        all.extend(shared(&mine, guesses));
        all.extend(self.guess_joint(frame, before, (&mine, &near), guesses));
        let next = mine.iter().map(|n| Number { of: Of::Next, ..n.clone() });
        let next: Vec<Number> = next.filter(|n| self.number_in(before, n).is_some()).collect();
        let near: Vec<&Number> = near.iter().chain(&next).collect();
        for x in mine.iter().filter(|x| x.of != Of::Gone) {
            for y in near.iter().filter(|y| **y != x) {
                let mut pairs = Vec::new();
                if can_be_compared(x, y) {
                    pairs.push((x, *y));
                    if !mine.contains(y) {
                        pairs.push((y, x));
                    }
                }
                for (x, y) in pairs {
                    all.push(Fact::Below(x.clone(), y.clone()));
                }
            }
        }
        for n in self.numbers_within(before, head, changed) {
            let is_in_one = |s: &Step| matches!(s, Step::Payload(_));
            if n.of == Of::Tag || n.at.path.iter().any(is_in_one) {
                all.extend([true, false].map(|up| Fact::Left(n.clone(), up)));
            }
        }
        let held = self.numbers_held(before, changed);
        for (at, variant, x) in &held {
            let beside = held.iter().filter(|(a, v, y)| a == at && v == variant && y != x);
            let known = near.iter().copied().chain(beside.map(|(.., y)| y));
            let known = known.filter(|y| can_be_compared(x, y));
            let below = known.map(|y| Fact::Below(x.clone(), y.clone()));
            for fact in below.chain([Fact::NotZero(x.clone())]) {
                all.push(Fact::When(at.clone(), *variant, Box::new(fact)));
            }
        }
        for (i, x) in mine.iter().enumerate().filter(|(_, x)| matches!(x.of, Of::Value(_))) {
            for y in mine[i + 1..].iter().filter(|y| y.of == x.of) {
                all.push(Fact::Differ(x.clone(), y.clone()));
            }
        }
        // One that went up and not down can only be stopped above, and the other way round.
        let limits = self.limits(frame, before, &mine);
        let casts = casts(frame.f);
        for x in &mine {
            let Some(way) = guesses.way(x) else { continue };
            let is_one = |l: &&Limit| match (l.int(), x.int()) {
                (Some(from), Some(to)) => from == to || casts.contains(&(from, to)),
                _ => false,
            };
            for limit in limits.iter().filter(is_one) {
                all.push(match way {
                    Way::Up => Fact::UpTo(x.clone(), limit.clone()),
                    Way::Down => Fact::DownTo(x.clone(), limit.clone()),
                });
            }
        }
        // One that goes both ways can still be inside of something.
        for x in mine.iter().filter(|x| matches!(x.of, Of::Value(_)) && guesses.way(x).is_none()) {
            for (c, int) in bounds.iter().filter(|(_, int)| Some(*int) == x.int()) {
                let of = |c: u128| smt::const_of(unsigned(smt::word(c, int.width()), *int));
                all.extend(of(*c).map(|c| Fact::Under(x.clone(), c)));
                if int.is_signed() {
                    let less = c.wrapping_neg() & smt::mask(int.width());
                    all.extend(of(less).map(|c| Fact::Over(x.clone(), c)));
                }
            }
        }
        self.take_up(guesses, before, all);
    }

    /// The constants that a number may stay inside of in a function, by what that does, what the
    /// closures do that it has, and what it calls: what is left of a division by one, what is
    /// masked with one, what is compared with one, and the largest of those that are all there is.
    pub(crate) fn bounds_in(&mut self, f: &'a MirFn) -> Bounds {
        if let Some(known) = self.bounds.get(&std::ptr::from_ref(f)) {
            return known.clone();
        }
        let mut all: Vec<&MirFn> = vec![f];
        let in_it = |f: &MirFn| f.locals.values().map(|ty| ty.referent().label()).collect();
        let mut tys: Vec<String> = in_it(f);
        while let Some(ty) = tys.pop() {
            if !ty.starts_with("{closure@") {
                tys.extend(type_args(&ty).iter().map(|ty| ty.referent().label()));
                continue;
            }
            // There can be another one in it.
            let Ok(body) = self.env.closure_body(&ty) else { continue };
            if !all.iter().any(|g| std::ptr::eq(*g, body)) {
                all.push(body);
                tys.extend::<Vec<String>>(in_it(body));
            }
        }
        for b in &f.blocks {
            let Term::Call { callee: Callee::Name(name), .. } = &b.term else { continue };
            if let Resolved::Body(i, _) = self.env.resolve(&self.cx.layouts, name) {
                all.push(self.env.at(i));
            }
        }
        let mut out: Vec<(u128, Int)> = Vec::new();
        let mut largest: Vec<(u128, Int)> = Vec::new();
        for b in all.iter().flat_map(|f| &f.blocks) {
            let mut found: Vec<(&Operand, u128)> = Vec::new();
            for s in &b.stmts {
                match s {
                    Stmt::Assign(_, Rvalue::Binary(BinOp::Rem, _, by)) => found.push((by, 1)),
                    Stmt::Assign(_, Rvalue::Binary(BinOp::BitAnd, a, by)) => {
                        found.extend([(a, 0), (by, 0)]);
                    }
                    Stmt::Assign(_, Rvalue::Binary(op, a, by)) if op.is_comparison() => {
                        found.extend([(a, 1), (a, 0), (by, 1), (by, 0)]);
                    }
                    Stmt::Assign(_, Rvalue::Use(Operand::Const(Const::UInt(n, Some(ty))))) => {
                        let Some(int) = Int::of(ty).filter(|i| !i.is_signed()) else { continue };
                        match largest.iter_mut().find(|(_, of)| *of == int) {
                            Some((most, _)) => *most = (*most).max(*n),
                            None => largest.push((*n, int)),
                        }
                    }
                    _ => {}
                }
            }
            if let Term::Call { callee: Callee::Name(name), args, .. } = &b.term {
                if matches!(split_last(name).1, "min" | "clamp") {
                    found.extend(args.iter().map(|c| (c, 0)));
                }
            }
            for (c, less) in found {
                let Some((n, int)) = self.constant_of(c) else { continue };
                let bound = (n.wrapping_sub(less) & smt::mask(int.width()), int);
                if out.len() < MAX_BOUNDS && !out.contains(&bound) {
                    out.push(bound);
                }
            }
        }
        largest.retain(|l| !out.contains(l));
        out.extend(largest);
        let out = Rc::new(out);
        self.bounds.insert(std::ptr::from_ref(f), out.clone());
        out
    }

    /// The number that an operand is, where it is one, by its name too.
    fn constant_of(&mut self, c: &Operand) -> Option<(u128, Int)> {
        let (v, int) = match c {
            Operand::Const(Const::UInt(n, Some(ty))) => {
                let int = Int::of(ty)?;
                (smt::word(*n & smt::mask(int.width()), int.width()), int)
            }
            Operand::Const(Const::Other(name)) => {
                // That it compiles is asked where it is used.
                let asked = self.compiled.len();
                let v = self.named_constant(name);
                self.compiled.truncate(asked);
                let Value::Word(v, int) = v else { return None };
                (v, int)
            }
            _ => return None,
        };
        smt::const_of(v).filter(|_| int.width() <= 64).map(|n| (n, int))
    }

    fn take_up(&self, guesses: &mut Guesses, before: &State, all: Vec<Fact>) {
        for fact in all {
            let mut next = Some(fact);
            while let Some(fact) = next.take() {
                if guesses.wrong.contains(&fact) {
                    next = fact.weaker();
                } else if !guesses.facts.contains(&fact)
                    && (guesses.facts.len() < MAX_GUESSES || matches!(fact, Fact::Said(_)))
                {
                    match self.keeps(&fact, before, before, worth(&fact)) {
                        Some(true) => guesses.facts.push(fact),
                        known => next = guesses.give_up(fact, known.is_none()),
                    }
                }
            }
        }
    }

    /// The numbers in the variants of the enums that a loop changes, as the `i` of a `Some(i)`.
    fn numbers_held(&self, st: &State, changed: &[Loc]) -> Vec<(Loc, u32, Number)> {
        let mut out = Vec::new();
        for at in changed.iter().filter(|l| l.slot != Slot::Steps) {
            let Value::Enum(e) = self.cx.force(&st.mem.read(self.cx, at)) else { continue };
            for (variant, v) in (0..).zip(&e.def.variants) {
                let mut open = vec![(at.step(Step::Payload(variant)), v.payload.clone(), 0)];
                while let Some((within, def, depth)) = open.pop() {
                    for (i, field) in (0..).zip(&def.fields) {
                        let part = within.step(Step::Field(i));
                        match self.cx.layouts.shape(&field.ty) {
                            Shape::Int(int) if int != Int::Char && int.width() <= 64 => {
                                let n = Number { at: part, of: Of::Value(int) };
                                out.push((at.clone(), variant, n));
                            }
                            Shape::Record(def) if depth < 2 => open.push((part, def, depth + 1)),
                            _ => {}
                        }
                    }
                }
            }
        }
        out.truncate(MAX_CHANGED);
        out
    }

    fn is_range(&self, st: &State, n: &Number) -> bool {
        let v = self.cx.force(&st.mem.read(self.cx, &n.at));
        matches!(v, Value::Record(def, _) if def.name == "std::ops::Range")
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
            Fact::Together(both, end) => {
                smt::ule(self.sum_of(now, both)?, self.number_in(now, end)?)
            }
            Fact::Begins(of, text) => self.begins_there(now, of, text)?,
            Fact::Written(at, part) => self.is_filled_to(now, at, part)?,
            Fact::Spare(..) => return None,
            Fact::Said(said) => smt::all(&self.says_of(said, first, now)?),
            Fact::When(at, variant, fact) => {
                let Value::Enum(e) = self.cx.force(&now.mem.read(self.cx, at)) else { return None };
                let is = e.is(*variant)?;
                match smt::truth_of(is) {
                    Some(false) => smt::truth(true),
                    _ => smt::or(smt::not(is), self.says(fact, first, now)?),
                }
            }
            Fact::Below(x, y) => smt::ult(self.number_in(now, x)?, self.number_in(now, y)?),
            Fact::AtMost(x, y) => smt::ule(self.number_in(now, x)?, self.number_in(now, y)?),
            Fact::Within(x, y) => {
                let (x, y) = (self.number_in(now, x)?, self.number_in(now, y)?);
                let none = smt::and(smt::eq_const(x, 0), smt::eq_const(y, 0));
                smt::or(smt::ult(x, y), none)
            }
            Fact::NotZero(x) => smt::not(smt::eq_const(self.number_in(now, x)?, 0)),
            Fact::Differ(x, y) => {
                smt::not(smt::eq(self.number_in(now, x)?, self.number_in(now, y)?))
            }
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
            Fact::Strode(x, by) => {
                let (first, now) = two(x)?;
                let beyond = |v| match by.is_power_of_two() {
                    true => smt::truncate(v, by.ilog2() as u8),
                    false => smt::urem(smt::truncate(v, 64), smt::word(*by, 64)),
                };
                smt::eq(beyond(first), beyond(now))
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
            Fact::Shared([x, y, z], way, exact) => {
                let ((x0, x), (y0, y), (z0, z)) = (two(x)?, two(y)?, two(z)?);
                let grew = smt::and(smt::ule(x0, x), smt::ule(y0, y));
                let (from, to) = if *way == Way::Up { (z0, z) } else { (z, z0) };
                let went = smt::add(smt::add(x, y), from);
                let had = smt::add(smt::add(x0, y0), to);
                smt::and(grew, if *exact { smt::eq(went, had) } else { smt::ule(went, had) })
            }
            Fact::Tied(x, y, pace) => {
                let (v, int) = self.tied_to((x, y, *pace), first, now)?;
                smt::eq(self.number_in(now, x)?, unsigned(v, int))
            }
            // Nothing here is too large for 128 bits either.
            Fact::Slower(x, y, by) => {
                let ((x0, x), (y0, y)) = (two(x)?, two(y)?);
                let grew = smt::and(smt::ule(x0, x), smt::ule(y0, y));
                let times = |v| smt::mul(v, smt::word(*by, 128));
                smt::and(grew, smt::ule(smt::add(x, times(y0)), smt::add(times(y), x0)))
            }
            Fact::UpTo(x, limit) => {
                let ((first, x), end) = (two(x)?, self.limit_in(now, limit)?);
                let is_up_to = smt::ule(x, end);
                // An index that begins at 1 is not further than one more than anything.
                match limit {
                    Limit::After(_) if smt::most(first) <= 1 => is_up_to,
                    _ => smt::or(smt::ule(x, first), is_up_to),
                }
            }
            Fact::Left(x, up) => smt::ule(self.left_of(now, x, *up)?, self.left_of(first, x, *up)?),
            Fact::Under(x, c) => smt::ule(self.number_in(now, x)?, smt::word(*c, 128)),
            Fact::Over(x, c) => smt::ule(smt::word(*c, 128), self.number_in(now, x)?),
            Fact::DownTo(x, limit) => {
                let ((first, x), limit) = (two(x)?, self.limit_in(now, limit)?);
                smt::or(smt::ule(first, x), smt::ule(limit, x))
            }
        })
    }

    /// Whether a guess is true after a round. `None` where that takes more than some effort.
    fn keeps(&self, fact: &Fact, first: &State, now: &State, effort: Effort) -> Option<bool> {
        let all = match fact {
            Fact::Spare(slot, base, n) => {
                return Some(self.is_spare_filled((first, now), (*slot, *base, n)));
            }
            Fact::Said(said) => self.says_of(said, first, now),
            _ => self.says(fact, first, now).map(|p| std::vec![p]),
        };
        let known = |p: &Pred| match smt::truth_of(*p) {
            Some(known) => Some(known),
            None => {
                let path = smt::and(now.path, self.cx.known());
                self.soon(smt::and(path, smt::not(*p)), effort)
            }
        };
        let Some(all) = all else { return Some(false) };
        let wrong = all.iter().map(known).find(|known| *known != Some(true));
        wrong.unwrap_or(Some(true))
    }

    /// What is left of the guesses, for the head of the loop.
    pub(crate) fn guessed(&self, guesses: &Guesses, first: &State, head: &mut State) -> Pred {
        self.write_tied(&guesses.facts, first, head);
        self.fill_spare(&guesses.facts, first, head);
        let known = guesses.facts.iter().filter_map(|f| self.says(f, first, head));
        known.fold(smt::truth(true), smt::and)
    }

    /// Give up those that a round does not keep. False when there were any.
    pub(crate) fn kept(&self, guesses: &mut Guesses, first: &State, back: &[State]) -> bool {
        let (before, asked) = (guesses.wrong.len(), guesses.facts.len());
        let mut hard = Vec::new();
        for fact in std::mem::take(&mut guesses.facts) {
            let effort = if guesses.hard.contains(&fact) { worth(&fact) } else { Effort::Little };
            self.keep(guesses, fact, (first, back), effort, &mut hard);
        }
        if guesses.wrong.len() == before {
            // Nothing makes these another question.
            guesses.hard.extend(hard.iter().cloned());
            for fact in std::mem::take(&mut hard) {
                let effort = worth(&fact);
                self.keep(guesses, fact, (first, back), effort, &mut hard);
            }
        } else {
            // What is wrong of the others made them hard as often as not.
            guesses.facts.extend(hard.iter().cloned());
            guesses.hard.append(&mut hard);
        }
        // Each of them was assumed for this round, so none may be missing.
        guesses.wrong.len() == before && guesses.facts.len() == asked
    }

    /// Keep a guess, or what is left of it, where a round does. One that is as `hard` for the
    /// first time goes there.
    fn keep(
        &self,
        guesses: &mut Guesses,
        fact: Fact,
        (first, back): (&State, &[State]),
        effort: Effort,
        hard: &mut Vec<Fact>,
    ) {
        // What is left of one that is wrong was true at the head as well. Finding out now
        // that a round does not keep that either saves going round once more.
        let mut next = Some(fact);
        while let Some(fact) = next.take() {
            if guesses.facts.contains(&fact) || guesses.wrong.contains(&fact) {
                break;
            }
            let mut each = back.iter().map(|st| self.keeps(&fact, first, st, effort));
            match each.find(|keeps| *keeps != Some(true)) {
                None => guesses.facts.push(fact),
                Some(None) if !guesses.hard.contains(&fact) && !hard.contains(&fact) => {
                    hard.push(fact);
                }
                Some(known) => next = guesses.give_up(fact, known.is_none()),
            }
        }
    }
}

/// How long a guess is worth to be looked at that is not decided soon.
fn worth(fact: &Fact) -> Effort {
    match fact {
        // Seldom wrong, for it was seen, and everything else is said in terms of it.
        Fact::Said(_) | Fact::Tied(..) | Fact::Slower(..) => Effort::Fair,
        _ => Effort::Little,
    }
}

/// What the numbers of a function may go by a multiple of: a power of two, and what there is
/// besides one in the constants that it adds to an index or takes from one.
fn steps(f: &MirFn) -> Vec<u128> {
    let mut out = vec![MAX_STRIDE];
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        let Stmt::Assign(_, Rvalue::Binary(op, _, by) | Rvalue::CheckedBinary(op, _, by)) = s
        else {
            continue;
        };
        let Operand::Const(Const::UInt(n, Some(ty))) = by else { continue };
        if !matches!(op, BinOp::Add | BinOp::Sub) {
            continue;
        }
        let odd = n >> n.trailing_zeros().min(127);
        if odd > 1 && Int::of(ty) == Some(Int::Usize) && !out.contains(&odd) {
            out.push(odd);
        }
    }
    out.truncate(1 + MAX_STEPS);
    out
}

/// Two numbers that share what is done in a round: the items of a row go to the one or to the
/// other.
fn shared(mine: &[Number], guesses: &Guesses) -> Vec<Fact> {
    let is_up = |n: &&Number| matches!(n.of, Of::Value(_)) && guesses.way(n) == Some(Way::Up);
    let up: Vec<&Number> = mine.iter().filter(is_up).collect();
    let mut out = Vec::new();
    for (i, x) in up.iter().enumerate() {
        for y in &up[i + 1..] {
            for z in mine.iter().filter(|z| z != x && z != y) {
                let Some(way) = guesses.way(z) else { continue };
                if out.len() < MAX_SHARED {
                    out.push(Fact::Shared([*x, *y, z].map(Number::clone), way, true));
                }
            }
        }
    }
    out
}

/// From which type of number without a sign to which larger one a function casts something.
fn casts(f: &MirFn) -> Vec<(Int, Int)> {
    let mut out = Vec::new();
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        let Stmt::Assign(_, Rvalue::Cast(Operand::Copy(from) | Operand::Move(from), to, _)) = s
        else {
            continue;
        };
        let from = f.ty_of(from.local).filter(|_| from.proj.is_empty()).and_then(Int::of);
        let (Some(from), Some(to)) = (from, Int::of(to)) else { continue };
        let is_same = !from.is_signed() && !to.is_signed() && from.width() <= to.width();
        if is_same && !out.contains(&(from, to)) {
            out.push((from, to));
        }
    }
    out
}

/// A number of a type as one without a sign: the least one is zero.
fn unsigned(v: Var, int: Int) -> Var {
    let v = match int.is_signed() {
        true => smt::bxor(v, smt::word(1 << (int.width() - 1), int.width())),
        false => v,
    };
    smt::truncate(v, 128)
}

/// Whether both are numbers of one type, or the second an index and the first one without a sign,
/// which can have been made of such an index.
fn can_be_compared(x: &Number, y: &Number) -> bool {
    match (x.int(), y.int()) {
        (Some(x), Some(y)) => x == y || (y == Int::Usize && !x.is_signed()),
        _ => false,
    }
}

/// The number that an iterator with an `enumerate` in it gives its next item, in 128 bits.
fn next_number(it: &Iter) -> Option<Var> {
    match it {
        Iter::Enumerate(_, n) => Some(smt::truncate(*n, 128)),
        // Those that are dropped are counted too.
        Iter::Skip(it, n) => Some(smt::add(next_number(it)?, smt::truncate(*n, 128))),
        Iter::Take(it, _)
        | Iter::StepBy(it, ..)
        | Iter::Copied(it)
        | Iter::Map(it, _)
        | Iter::Filter(it, _)
        | Iter::FilterMap(it, _)
        | Iter::TakeWhile(it, ..)
        | Iter::SkipWhile(it, ..)
        | Iter::Zip(it, ..) => next_number(it),
        _ => None,
    }
}
