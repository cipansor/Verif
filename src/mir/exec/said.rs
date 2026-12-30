//! What a contract says of a function that is done, guessed of a loop in it that is not.
//!
//! A loop that goes over the elements of something mostly makes true of one after the other what
//! the postcondition says of all. So what may hold at its head is the postcondition as far as the
//! loop came: where a clause goes over `0..xs.len()` or `xs.iter()`, it goes over `0..i` and
//! `xs[..i].iter()` there, with one of the numbers that the loop changes for `i` and the variable
//! that is going to be returned for `ret`. A loop that looks for something returns as soon as it
//! is there, so none of what it went by was that, and the same clause is guessed to be false.
//!
//! Like any other guess it has to be true when the loop is reached and after each round, or it is
//! dropped.

use crate::mir::contract::Expr;
use crate::mir::exec::infer::{Fact, Guesses, Number, Of, Way};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::root::Names;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::{Iter, Loc, Slot, Value};
use crate::mir::parse::{BinOp, Int, LocalIdx, MirFn, Operand, Rvalue, Stmt, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

/// What the place that the loop came to is called in a clause. No name in a source is that.
const HERE: &str = "<here>";
/// The most numbers that are tried for it, and variables for `ret`.
const MAX_PLACES: usize = 4;
const MAX_RETURNED: usize = 3;
/// The most guesses of this kind about a loop.
const MAX_SAID: usize = 64;

/// A clause of the contract as it may hold at the head of a loop.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Said {
    clause: Rc<Expr>,
    /// How far the loop came.
    at: Option<Number>,
    /// The argument that says how often it goes round, for which there is how often it did.
    rounds: Option<Rounds>,
    /// What is going to be returned, and by which call.
    ret: Option<(u32, Returned)>,
    /// Whether it is one of the precondition, which names the arguments as they are by now.
    given: bool,
    /// Whether it says something only where it means something, as where a subscript is inside
    /// of what it is one of. Otherwise that is a part of what it says.
    apart: bool,
}

impl Said {
    /// The same with other numbers for the calls whose variables it is about.
    pub(super) fn in_calls(
        &self,
        place: impl Fn(&Number) -> Number,
        calls: &dyn Fn(u32) -> Option<u32>,
    ) -> Said {
        let mut said = self.clone();
        if let Some((call, _)) = &mut said.ret {
            *call = calls(*call).unwrap_or(*call);
        }
        let numbers = said.at.iter_mut().chain(said.rounds.as_mut().map(|r| &mut r.by));
        numbers.for_each(|n| *n = place(n));
        said
    }

    /// What is left of one that does not always mean something.
    pub(super) fn weaker(&self) -> Option<Said> {
        (!self.apart).then(|| Said { apart: true, ..self.clone() })
    }
}

/// How often a loop went round, in the place of an argument: what a function returns for `n` is
/// mostly what its loop has for `i` after `i` rounds.
#[derive(Clone, Debug, PartialEq)]
struct Rounds {
    argument: String,
    /// The number that goes by one in each of them, and which way.
    by: Number,
    way: Way,
    as_: Instead,
}

/// What there is for the argument.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Instead {
    /// The rounds that there were, and so many in front of the first: a loop can begin at 2.
    Done(u8),
    /// What is left of the argument when there is one less for each.
    Left,
}

/// The variables that a function returns, as one or in a tuple.
#[derive(Clone, Debug, PartialEq)]
enum Returned {
    One(LocalIdx),
    Tuple(Vec<LocalIdx>),
}

/// Which part of what a clause goes over is done.
#[derive(Clone, Copy, PartialEq)]
enum Done {
    Before,
    From,
    /// And the one after them, for a clause that compares each with the next.
    Through,
    /// As much at the end as there is before it, for a loop that works from both ends.
    Mirrored,
}

impl Done {
    /// Whether that part of what a clause goes over can be done when a loop is not.
    fn is_of_use(self, clause: &Expr) -> bool {
        match self {
            Done::Before | Done::From => true,
            Done::Through => is_about_neighbours(clause),
            Done::Mirrored => is_about_the_other_end(clause),
        }
    }
}

impl<'a> Machine<'_, 'a> {
    /// The guesses about a loop of the function that is checked, or of one that it calls and that
    /// gives a value of the same type, which can be what it returns.
    pub(crate) fn guess_said(
        &self,
        frame: &Frame<'a>,
        before: &State,
        mine: &[Number],
        guesses: &Guesses,
    ) -> Vec<Fact> {
        let promises = &self.root.promises;
        let own = frame.call == 0;
        let gives_it =
            || self.root.f.is_some_and(|f| self.cx.layouts.is_one(&f.ret_ty, &frame.f.ret_ty));
        if promises.ensures.is_empty() && promises.requires.is_empty() || !own && !gives_it() {
            return Vec::new();
        }
        let returned = returned(frame.f).into_iter().map(|r| (frame.call, r));
        let returned = returned.filter(|r| self.value_of(before, r).is_some());
        let returned: Vec<(u32, Returned)> = returned.take(MAX_RETURNED).collect();
        let places = self.places_of(before, mine);
        let mut out: Vec<Said> = Vec::new();
        let mut add = |clause: Expr, at: Option<&Number>, rounds: Option<Rounds>, given| {
            let clause = Rc::new(clause);
            let names = clause.names();
            let rets = match names.iter().any(|n| matches!(*n, "ret" | "result")) {
                true => returned.iter().cloned().map(Some).collect(),
                false => vec![None],
            };
            for ret in rets {
                // From where it is to itself there is nothing.
                let one = |r: &Option<(u32, Returned)>, at: &Number| match r {
                    Some((_, Returned::One(l))) => at.at == frame.local(*l),
                    _ => false,
                };
                if at.is_some_and(|at| one(&ret, at)) && goes_from_here_to_ret(&clause) {
                    continue;
                }
                let (clause, at, rounds) = (clause.clone(), at.cloned(), rounds.clone());
                let said = Said { clause, at, rounds, ret, given, apart: false };
                if out.len() < MAX_SAID && !out.contains(&said) {
                    out.push(said);
                }
            }
        };
        let mut all = Vec::new();
        for c in promises.ensures.iter().filter(|c| !c.expr.counts_steps()) {
            conditions(&c.expr, true, &mut all);
        }
        let is_mirrored = all.iter().any(|c| Done::Mirrored.is_of_use(c));
        for place in &places {
            let ways: &[Done] = match self.way_of(before, place, guesses) {
                Some(Way::Up) => &[Done::Before, Done::Through, Done::Mirrored],
                Some(Way::Down) => &[Done::From],
                None => &[],
            };
            for &done in ways {
                for c in all.iter().filter(|c| done.is_of_use(c)) {
                    if let Some(clause) = so_far(c, done) {
                        if looks(c) {
                            add(Expr::Not(Box::new(clause.clone())), Some(place), None, false);
                        }
                        add(clause, Some(place), None, false);
                    }
                }
                // What it did not come to is as it was.
                let left = promises.ensures.iter().flat_map(|c| old(&c.expr));
                for of in left.filter(|_| done != Done::Mirrored || is_mirrored) {
                    let part = |e: Expr| {
                        let len = Expr::Method(Box::new(of.clone()), "len".into(), Vec::new());
                        let rest = match done {
                            Done::Before => Expr::Range(here(), None, false),
                            Done::From => Expr::Range(None, here(), false),
                            Done::Through => return None,
                            Done::Mirrored => {
                                let to = here().map(|here| less(Box::new(len), here));
                                Expr::Range(here(), to, false)
                            }
                        };
                        Some(Box::new(Expr::Index(Box::new(e), Box::new(rest))))
                    };
                    let was = Expr::Old(Box::new(of.clone()));
                    if let Some((now, was)) = part(of.clone()).zip(part(was)) {
                        add(Expr::Binary(BinOp::Eq, now, was), Some(place), None, false);
                    }
                }
            }
        }
        // What is returned for `n` can be what there is after `n` rounds, or what there is and
        // what there would be for the rest of them.
        for c in all.iter().filter(|c| is_of_ret(c)) {
            let rest = with_the_rest(c);
            let ways = [(*c, Instead::Done(0)), (*c, Instead::Done(1))];
            let ways: Vec<_> =
                ways.into_iter().chain(rest.iter().map(|c| (c, Instead::Left))).collect();
            for argument in c.names().into_iter().filter(|n| self.integer_of(n).is_some()) {
                for (by, way) in self.counts_of(before, mine, guesses) {
                    for (clause, as_) in &ways {
                        let (argument, by, as_) = (argument.into(), by.clone(), *as_);
                        let rounds = Rounds { argument, by, way, as_ };
                        add((*clause).clone(), None, Some(rounds), false);
                    }
                }
            }
        }
        // What is there somewhere can be there from the first round on.
        for c in all.iter().filter(|c| looks(c) || so_far(c, Done::Before).is_none()) {
            if is_of_ret(c) {
                add((*c).clone(), None, None, false);
            }
        }
        // And what is never touched is as it was all the time.
        for c in all.iter().filter(|c| !old(c).is_empty()) {
            add((*c).clone(), None, None, false);
        }
        // Only its own arguments are named in the contract.
        let moves = |name: &&str| {
            if !own {
                return false;
            }
            let arg = self.root.param_names.iter().position(|n| n == name);
            let arg = arg.and_then(|i| frame.f.arg_locals.get(i));
            arg.is_some_and(|l| mine.iter().any(|n| n.at.slot == frame.local(*l).slot))
        };
        let mut given = Vec::new();
        promises.requires.iter().for_each(|c| conditions(&c.expr, true, &mut given));
        for c in given.into_iter().filter(|c| c.names().iter().any(moves)) {
            add(c.clone(), None, None, true);
        }
        // The same where the argument itself gets less.
        for clause in all.iter().flat_map(|c| with_the_rest(c)) {
            if clause.names().iter().any(moves) {
                add(clause, None, None, true);
            }
        }
        out.into_iter().map(|said| Fact::Said(Box::new(said))).collect()
    }

    /// The numbers that can say how far a loop came: where an iterator is, or an index.
    fn places_of(&self, st: &State, mine: &[Number]) -> Vec<Number> {
        let is_iter = |n: &&Number| {
            let v = self.cx.force(&st.mem.read(self.cx, &n.at));
            n.of == Of::Gone && matches!(v, Value::Iter(_))
        };
        let of_iter = mine.iter().filter(is_iter);
        let front = of_iter.map(|n| Number { of: Of::Front, ..n.clone() });
        // An index, or where a slice begins that gets shorter.
        let word = |n: &&Number| {
            let v = self.cx.force(&st.mem.read(self.cx, &n.at));
            n.of == Of::Front || n.of == Of::Value(Int::Usize) && matches!(v, Value::Word(..))
        };
        let mut out: Vec<Number> = Vec::new();
        for n in front.chain(mine.iter().filter(word).cloned()) {
            if out.len() < MAX_PLACES && !out.contains(&n) && self.number_in(st, &n).is_some() {
                out.push(n);
            }
        }
        out
    }

    /// An argument that is an integer.
    fn integer_of(&self, name: &str) -> Option<(Var, Int)> {
        match self.cx.force(self.root.args.get(name)?) {
            Value::Word(v, int) if int != Int::Char => Some((v, int)),
            _ => None,
        }
    }

    /// The numbers that can say how often a loop went round: how much an iterator gave, or a
    /// counter.
    fn counts_of(&self, st: &State, mine: &[Number], guesses: &Guesses) -> Vec<(Number, Way)> {
        let all = mine.iter().filter_map(|n| {
            let is_one = match self.cx.force(&st.mem.read(self.cx, &n.at)) {
                Value::Iter(_) | Value::Record(..) => n.of == Of::Gone,
                Value::Word(..) => true,
                _ => false,
            };
            let way = guesses.way(n)?;
            is_one.then(|| (n.clone(), way))
        });
        all.take(MAX_PLACES).collect()
    }

    /// The way that such a number goes.
    fn way_of(&self, st: &State, n: &Number, guesses: &Guesses) -> Option<Way> {
        // Of an iterator it is only looked at how many items it gave.
        let Value::Iter(it) = self.cx.force(&st.mem.read(self.cx, &n.at)) else {
            return guesses.way(n);
        };
        let gone = Number { of: Of::Gone, ..n.clone() };
        (guesses.way(&gone) == Some(Way::Up))
            .then(|| if is_backwards(&it) { Way::Down } else { Way::Up })
    }

    fn value_of(&self, st: &State, (call, ret): &(u32, Returned)) -> Option<Value> {
        let read = |l: LocalIdx| {
            let at = Loc::slot(Slot::Local { call: *call, local: l });
            st.mem.holds(&at.slot).then(|| st.mem.read(self.cx, &at))
        };
        match ret {
            Returned::One(l) => read(*l),
            Returned::Tuple(ls) => {
                Some(Value::tuple(ls.iter().map(|l| read(*l)).collect::<Option<_>>()?))
            }
        }
    }

    /// When such a clause is true in a state: all of these have to be. Each is easier to ask
    /// about than all at once.
    pub(crate) fn says_of(&self, said: &Said, first: &State, st: &State) -> Option<Vec<Pred>> {
        let args = &self.root.args;
        let mut values = args.clone();
        if said.given {
            let f = self.root.f?;
            for (name, l) in self.root.param_names.iter().zip(&f.arg_locals) {
                let at = Loc::slot(Slot::Local { call: 0, local: *l });
                values.insert(name.clone(), st.mem.read(self.cx, &at));
            }
        }
        if let Some(n) = &said.at {
            let here = smt::truncate(self.number_in(st, n)?, USIZE_WIDTH);
            values.insert(HERE.into(), Value::Word(here, Int::Usize));
        }
        if let Some(Rounds { argument, by, way, as_ }) = &said.rounds {
            let (whole, int) = self.integer_of(argument)?;
            let (first, now) = (self.number_in(first, by)?, self.number_in(st, by)?);
            // In the bits that the argument has, which is as much as it can be equal to.
            let low = |v| smt::truncate(v, int.width());
            let went = match (by.of, way) {
                // What is left of an iterator is less by that.
                (Of::Gone, _) => {
                    let left = |n| low(smt::sub(smt::word(1 << 65, 128), n));
                    smt::sub(left(first), left(now))
                }
                (_, Way::Up) => smt::sub(low(now), low(first)),
                (_, Way::Down) => smt::sub(low(first), low(now)),
            };
            let there = match as_ {
                Instead::Done(more) => smt::add(went, smt::word((*more).into(), int.width())),
                Instead::Left => smt::sub(whole, went),
            };
            let rounds = Value::Word(there, int);
            values.insert(argument.clone(), rounds);
        }
        let ret = match &said.ret {
            Some(ret) => Some(self.value_of(st, ret)?),
            None => None,
        };
        let (unclear, words) = (BTreeMap::new(), &self.root.words);
        let entry = Some((args, &self.root.entry));
        let names = Names { values: &values, unclear: &unclear, words, entry, steps: None };
        let (truth, needs) = self.scope(names, &st.mem, ret.as_ref()).truth(&said.clause).ok()?;
        let mut needs: Vec<Pred> = needs.iter().map(|n| n.cond).collect();
        needs.retain(|n| smt::truth_of(*n) != Some(true));
        match said.apart {
            false => {
                needs.push(truth.yes);
                Some(needs)
            }
            // What always means something was wrong before it came to this.
            true if needs.is_empty() => None,
            true => Some(vec![smt::implies(smt::all(&needs), truth.yes)]),
        }
    }
}

/// The variables that what a function returns is made of, where it is one or a tuple.
fn returned(f: &MirFn) -> Vec<Returned> {
    let mut out = Vec::new();
    let assigned = |l: LocalIdx| {
        let stmts = f.blocks.iter().flat_map(|b| &b.stmts);
        stmts.filter_map(move |s| match s {
            Stmt::Assign(to, v) if to.local == l && to.proj.is_empty() => Some(v),
            _ => None,
        })
    };
    let named = |l: LocalIdx| f.local_names.contains_key(&l);
    // The variable that is moved into this one.
    let origin = |mut l: LocalIdx| {
        for _ in 0..4 {
            let mut from = assigned(l).filter_map(|v| match v {
                Rvalue::Use(from) => from.as_local(),
                _ => None,
            });
            match from.next().filter(|_| !named(l)) {
                Some(from) => l = from,
                None => break,
            }
        }
        l
    };
    out.push(Returned::One(0));
    for v in assigned(0) {
        let one = match v {
            Rvalue::Use(from) => from.as_local().map(|l| Returned::One(origin(l))),
            Rvalue::Tuple(parts) => {
                let parts: Option<Vec<LocalIdx>> =
                    parts.iter().map(|p| Operand::as_local(p).map(origin)).collect();
                parts.filter(|p| !p.is_empty()).map(Returned::Tuple)
            }
            _ => None,
        };
        out.extend(one.filter(|r| !out.contains(r)));
    }
    out
}

fn less(a: Box<Expr>, b: Box<Expr>) -> Box<Expr> {
    Box::new(Expr::Binary(BinOp::Sub, a, b))
}

fn here() -> Option<Box<Expr>> {
    Some(Box::new(Expr::Name(HERE.into())))
}

/// The parts of a clause that are true or false, each of which may be so of a loop. `whole` for
/// what the clause says and not only asks.
fn conditions<'e>(e: &'e Expr, whole: bool, out: &mut Vec<&'e Expr>) {
    match e {
        Expr::And(a, b) => {
            conditions(a, whole, out);
            conditions(b, whole, out);
        }
        Expr::Or(a, b) => {
            out.extend(whole.then_some(e));
            conditions(a, false, out);
            conditions(b, false, out);
        }
        Expr::Not(a) => {
            out.extend(whole.then_some(e));
            conditions(a, false, out);
        }
        Expr::If(c, a, b) => {
            out.extend(whole.then_some(e));
            [c, a, b].into_iter().for_each(|e| conditions(e, false, out));
        }
        // One about a name that a pattern gives says nothing where there is no such name.
        Expr::Match(_, arms) => {
            out.extend(whole.then_some(e));
            arms.iter().for_each(|arm| conditions(&arm.body, false, out));
        }
        Expr::Binary(op, a, b) if op.is_comparison() => {
            out.push(e);
            conditions(a, false, out);
            conditions(b, false, out);
        }
        Expr::Method(..) => out.push(e),
        _ => {}
    }
}

/// `ret + f(n) == old(f(n))` for `ret == f(n)`: what an argument has less by now is in what is
/// returned.
fn with_the_rest(e: &Expr) -> Option<Expr> {
    let Expr::Binary(BinOp::Eq, a, b) = e else { return None };
    let is_ret = |e: &Expr| matches!(e, Expr::Name(n) if matches!(n.as_str(), "ret" | "result"));
    let (ret, of) = [(a, b), (b, a)].into_iter().find(|(ret, of)| is_ret(ret) && !is_of_ret(of))?;
    let sum = Expr::Binary(BinOp::Add, ret.clone(), of.clone());
    Some(Expr::Binary(BinOp::Eq, Box::new(sum), Box::new(Expr::Old(of.clone()))))
}

/// Whether a clause is about what is returned.
fn is_of_ret(e: &Expr) -> bool {
    e.names().iter().any(|n| matches!(*n, "ret" | "result"))
}

/// Whether a range in it is one between how far the loop came and what is returned.
fn goes_from_here_to_ret(e: &Expr) -> bool {
    let mut any = false;
    e.visit(&mut |e| {
        if matches!(e, Expr::Range(..)) {
            let names = e.names();
            any |= names.contains(&HERE) && is_of_ret(e);
        }
    });
    any
}

/// Whether an iterator goes over what it is of from the end.
fn is_backwards(it: &Iter) -> bool {
    match it {
        Iter::Rev(it) => !is_backwards(it),
        Iter::Enumerate(it, _) | Iter::Copied(it) | Iter::Map(it, _) => is_backwards(it),
        Iter::Take(it, _) | Iter::Zip(it, ..) => is_backwards(it),
        Iter::Filter(it, _) | Iter::FilterMap(it, _) => is_backwards(it),
        Iter::TakeWhile(it, ..) | Iter::SkipWhile(it, ..) => is_backwards(it),
        _ => false,
    }
}

/// Whether a clause compares elements with those next to them.
fn is_about_neighbours(e: &Expr) -> bool {
    let mut any = false;
    e.visit(&mut |e| {
        any |= match e {
            Expr::Method(_, m, _) => matches!(m.as_str(), "is_sorted" | "windows"),
            Expr::Index(_, i) => {
                matches!(&**i, Expr::Binary(BinOp::Add | BinOp::Sub, _, by)
                    if matches!(**by, Expr::Int(..)))
            }
            _ => false,
        }
    });
    any
}

/// Whether a clause compares elements with those that are as far from the other end.
fn is_about_the_other_end(e: &Expr) -> bool {
    let mut any = false;
    e.visit(&mut |e| {
        if let Expr::Index(_, i) = e {
            i.visit(&mut |e| {
                any |=
                    matches!(e, Expr::Binary(BinOp::Sub, _, by) if matches!(**by, Expr::Name(_)));
            });
        }
    });
    any
}

/// Whether it asks for something that need not be there.
fn looks(e: &Expr) -> bool {
    matches!(e, Expr::Method(_, m, _) if matches!(m.as_str(), "any" | "contains"))
}

/// The same of what a loop is done with. `None` where the clause does not go over anything.
fn so_far(e: &Expr, done: Done) -> Option<Expr> {
    if let Some(same) = alike(e, done) {
        return Some(same);
    }
    let cut = |range: (Option<Box<Expr>>, Option<Box<Expr>>, bool)| match done {
        Done::Before => Expr::Range(range.0, here(), false),
        Done::From => Expr::Range(here(), range.1, range.2),
        Done::Through => {
            let next =
                here().map(|here| Expr::Binary(BinOp::Add, here, Box::new(Expr::Int(1, None))));
            Expr::Range(range.0, next.map(Box::new), false)
        }
        Done::Mirrored => {
            let from = range.1.clone().zip(here()).map(|(end, here)| less(end, here));
            Expr::Range(from, range.1, range.2)
        }
    };
    // Without an end it goes to that of what it is a part of.
    let end = |of: &Expr| Box::new(Expr::Method(Box::new(of.clone()), "len".into(), Vec::new()));
    Some(match e {
        Expr::Range(from, Some(to), closed) => cut((from.clone(), Some(to.clone()), *closed)),
        Expr::Method(of, name, args) => {
            let of = match &**of {
                Expr::Index(of, part) if goes_over(name) => {
                    let Expr::Range(from, to, closed) = &**part else { return None };
                    let to = to.clone().unwrap_or_else(|| end(of));
                    let part = cut((from.clone(), Some(to), *closed));
                    Expr::Index(of.clone(), Box::new(part))
                }
                of if goes_over(name) && is_place(of) => {
                    let part = cut((None, Some(end(of)), false));
                    Expr::Index(Box::new(of.clone()), Box::new(part))
                }
                of => so_far(of, done)?,
            };
            let args = args.iter().map(|a| match name.as_str() {
                "zip" | "chain" | "eq" => so_far(a, done).unwrap_or_else(|| a.clone()),
                _ => a.clone(),
            });
            Expr::Method(Box::new(of), name.clone(), args.collect())
        }
        Expr::Not(a) => Expr::Not(Box::new(so_far(a, done)?)),
        Expr::Cast(a, to) => Expr::Cast(Box::new(so_far(a, done)?), *to),
        Expr::And(a, b) | Expr::Or(a, b) | Expr::Binary(_, a, b) => {
            let (x, y) = (so_far(a, done), so_far(b, done));
            if x.is_none() && y.is_none() {
                return None;
            }
            let a = Box::new(x.unwrap_or_else(|| (**a).clone()));
            let b = Box::new(y.unwrap_or_else(|| (**b).clone()));
            match e {
                Expr::And(..) => Expr::And(a, b),
                Expr::Or(..) => Expr::Or(a, b),
                Expr::Binary(op, ..) => Expr::Binary(*op, a, b),
                _ => return None,
            }
        }
        _ => return None,
    })
}

/// Two sequences that are compared as they are. Of what is returned there is only what the loop
/// is done with.
fn alike(e: &Expr, done: Done) -> Option<Expr> {
    let (a, b) = match e {
        Expr::Binary(BinOp::Eq, a, b) => (&**a, &**b),
        Expr::Method(a, name, args) if name == "starts_with" => (&**a, args.first()?),
        _ => return None,
    };
    let is_ret = |e: &Expr| matches!(e, Expr::Name(n) if matches!(n.as_str(), "ret" | "result"));
    let part = |e: &Expr| {
        // Both sides begin at zero, or it is not the same of both that is done.
        let (e, to, closed) = match e {
            Expr::Index(of, part) => match &**part {
                Expr::Range(None, to, closed) => (&**of, to.clone(), *closed),
                _ => return None,
            },
            e => (e, None, false),
        };
        let of = match e {
            Expr::Deref(of) => of,
            e => e,
        };
        let part = match done {
            Done::Before if is_ret(of) => Expr::Range(None, None, false),
            Done::Before => Expr::Range(None, here(), false),
            Done::From if !is_ret(of) => Expr::Range(here(), to, closed),
            _ => return None,
        };
        (is_ret(of) || is_place(of))
            .then(|| Box::new(Expr::Index(Box::new(of.clone()), Box::new(part))))
    };
    Some(Expr::Binary(BinOp::Eq, part(a)?, part(b)?))
}

/// The methods of a sequence that are about each of its elements.
fn goes_over(method: &str) -> bool {
    matches!(method, "iter" | "bytes" | "contains" | "is_sorted" | "windows" | "is_ascii" | "chars")
}

/// Whether it names something that the function was given. What it is going to return has only
/// what the loop put there.
fn is_place(e: &Expr) -> bool {
    match e {
        Expr::Name(n) => !matches!(n.as_str(), "ret" | "result"),
        Expr::Field(e, _) | Expr::Deref(e) | Expr::Old(e) => is_place(e),
        _ => false,
    }
}

/// What a clause compares with how it was at first.
fn old(e: &Expr) -> Vec<&Expr> {
    let mut out: Vec<&Expr> = Vec::new();
    e.visit(&mut |e| {
        let Expr::Old(of) = e else { return };
        let mut of = &**of;
        while let Expr::Index(e, _) | Expr::Method(e, ..) | Expr::Deref(e) = of {
            of = e;
        }
        if is_place(of) && !out.contains(&of) {
            out.push(of);
        }
    });
    out
}
