//! How many steps a function takes, for `steps()` in a contract.
//!
//! A step is one round of a loop, one call of a function that has a body or a contract here, one
//! of code that the caller brings, or one element that a function of the library goes over. What
//! lies between two steps is at most the text of the program, so a bound on their number is one on
//! the time but for a constant factor, and for what the caller brings. The number is kept in the memory of a path, in a place of its own.
//!
//! A number that is not known exactly is taken from above. Where that is what a bound fails for,
//! it is reported as not known and not as broken, and what cannot be bounded at all never meets
//! a bound.

use crate::mir::contract::Measure;
use crate::mir::exec::infer::{Limit, Number, Of};
use crate::mir::exec::loops::LoopContract;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::trees::Pile;
use crate::mir::exec::value::{Loc, Step, Value, constant};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred, Var};

const MOST: u128 = u64::MAX as u128;

/// What is tried for the most steps of a round, for each that the measure goes down.
const ENOUGH: [u64; 14] = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 32, 64, 256, 4096];

/// The most numbers of which one after the other can get less, and how deep they are looked for.
const MAX_WITHIN: usize = 16;
const MAX_DEEP: u32 = 6;

/// How much more one of them is tried to count than the next one: as many as there are of the
/// next one for each of it, and one more.
const COUNTS_FOR: [u64; 9] = [2, 3, 5, 9, 17, 33, 65, 129, 257];
/// The most that are tried of those that get less together.
const MAX_EACH: usize = 3;

pub(crate) fn number(n: u64) -> Var {
    smt::word(n.into(), 64)
}

/// The sum, or the largest number where that is less.
pub(crate) fn plus(a: Var, b: Var) -> Var {
    let sum = smt::add(a, b);
    smt::ite(smt::ult(sum, a), smt::word(MOST, 64), sum)
}

/// The product, or the largest number where that is less.
pub(crate) fn times(n: Var, by: u64) -> Var {
    match by {
        0 => number(0),
        1 => n,
        _ => {
            let too_many = smt::ugt_const(n, MOST / u128::from(by));
            smt::ite(too_many, smt::word(MOST, 64), smt::mul(n, number(by)))
        }
    }
}

/// What goes down with each round of a loop.
struct Rounds {
    /// How far it went down until the loop is where it is.
    taken: Var,
    /// How far it goes down in each of the ways through one round, in 128 bits.
    each: Vec<Var>,
    /// Whether that is always by one, so that it counts the rounds.
    exact: bool,
    /// True of every round, because it goes down from one to the next.
    known: Pred,
}

impl Rounds {
    fn new(taken: Var, each: Vec<Var>, known: Pred) -> Rounds {
        let exact = each.iter().all(|d| constant(*d) == Some(1));
        Rounds { taken: narrow(taken), each, exact, known }
    }
}

/// What is known of all of them. Those that go down by one each time went down by the same.
fn known(all: &[Rounds]) -> Pred {
    let each = all.iter().map(|r| r.known).fold(smt::truth(true), smt::and);
    let exact: Vec<Var> = all.iter().filter(|r| r.exact).map(|r| r.taken).collect();
    let same = exact.windows(2).map(|two| smt::eq(two[0], two[1]));
    same.fold(each, smt::and)
}

/// What a loop took until one of its rounds.
pub(crate) struct Taken {
    steps: Var,
    known: Pred,
}

impl<'a> Machine<'_, 'a> {
    /// The steps that were taken by now, where they are counted.
    pub(crate) fn counting(&self, st: &State) -> Option<Var> {
        if self.quiet > 0 || self.owed.is_some() { None } else { st.mem.steps() }
    }

    pub(crate) fn takes(&self, st: &mut State, n: Var) {
        if let Some(now) = self.counting(st) {
            st.mem.set_steps(plus(now, n));
        }
    }

    /// The next thing that the path does takes some time, and it is not known how long.
    pub(crate) fn takes_unknown(&mut self, st: &mut State, why: String) {
        if let Some(now) = self.counting(st) {
            let steps = self.no_more_than(now, smt::word(MOST, 64), why);
            st.mem.set_steps(steps);
        }
    }

    /// A number of steps that is at least the one and at most the other.
    pub(crate) fn no_more_than(&mut self, least: Var, most: Var, why: String) -> Var {
        let all = self.cx.hidden(1).eq_val(1);
        self.unsaid.push((all, why));
        smt::ite(all, most, least)
    }

    /// What the rounds of a loop took that were before the one that was run, which began to
    /// count at zero. `own` when the invariant says it, and it is only asked whether the loop
    /// ends.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn rounds_take(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        (before, head): (&State, &State),
        (changed, measure): (&[Loc], Option<Measure>),
        back: &[State],
        own: bool,
    ) -> Result<Option<Taken>, String> {
        let counted = self.counting(before);
        if counted.is_none() && !contract.inferred {
            // A `variant:` is shown to get less where the round ends.
            let ends = measure.is_some()
                || self.goes_in_order(before, head, changed, back).is_some()
                || self.goes_into_a_tree(frame, &head.mem, changed, back)
                || self
                    .rounds(frame, contract, (before, head), changed, measure, back)
                    .is_ok_and(|all| !all.is_empty());
            if !ends && !self.mode.keeps {
                let at = self.trace.last().and_then(|at| self.env.place(*at));
                self.report.may_not_end.insert(at.unwrap_or_default());
            }
            return Ok(None);
        }
        let line = self.trace.last().map_or(0, |at| at.line);
        let rounds = self.rounds(frame, contract, (before, head), changed, measure, back)?;
        if rounds.is_empty() {
            let ends = self.goes_in_order(before, head, changed, back).is_some()
                || self.goes_into_a_tree(frame, &head.mem, changed, back);
            // A function that never comes back leaves nothing behind that it could have broken.
            if !ends && !self.mode.keeps {
                self.unknown(format!(
                    "whether the loop at line {line} ends is not known, and so not how many steps \
                     it takes: say in `variant:` what gets less with each round"
                ));
            }
            let why = match ends {
                true => format!(
                    "the loop at line {line} ends, but nothing simple bounds how many rounds it \
                     takes: say in `variant:` what gets less with each round"
                ),
                false => "a loop that may not end".into(),
            };
            let steps = match counted {
                Some(n) => self.no_more_than(n, smt::word(MOST, 64), why),
                None => number(0),
            };
            return Ok(Some(Taken { steps, known: smt::truth(true) }));
        }
        let known = known(&rounds);
        let Some(entry) = counted.filter(|_| !own) else {
            return Ok(Some(Taken { steps: number(0), known }));
        };
        // One that counts the rounds says all there is to say.
        let count = rounds.iter().position(|r| r.exact);
        let ask = count.map_or(&rounds[..], |i| &rounds[i..=i]);
        let mut most: Option<(Var, u64, bool)> = None;
        for r in ask {
            let Some((each, exact)) = self.one_round(back, &r.each) else { continue };
            let all = plus(entry, times(r.taken, each));
            most = Some(match most {
                None => (all, each, exact && r.exact),
                Some((other, _, _)) => (smt::ite(smt::ult(all, other), all, other), each, false),
            });
        }
        let steps = match most {
            Some((all, _, true)) => all,
            Some((all, each, false)) => {
                let why = format!(
                    "the loop at line {line} is only known to take at most {each} step(s) for \
                     each that its measure goes down; an `invariant:` about `steps()` can say \
                     it better"
                );
                self.no_more_than(entry, all, why)
            }
            None => {
                let why = format!(
                    "how many steps one round of the loop at line {line} takes depends on the \
                     input: say in its `invariant:` what `steps()` is at most"
                );
                self.no_more_than(entry, smt::word(MOST, 64), why)
            }
        };
        Ok(Some(Taken { steps, known }))
    }

    /// A path that leaves the loop took what the rounds before it did, and its own.
    pub(crate) fn leaves_after(&self, st: &mut State, taken: Option<&Taken>, own: bool) {
        let Some(taken) = taken else { return };
        st.assume(taken.known);
        if let (false, Some(last)) = (own, st.mem.steps()) {
            st.mem.set_steps(plus(taken.steps, last));
        }
    }

    /// A number so that no round takes more steps than so many for each that the measure goes
    /// down, and whether each takes as many. `None` where no small one is certainly enough.
    fn one_round(&self, back: &[State], down: &[Var]) -> Option<(u64, bool)> {
        let mut most = (0, true);
        for (i, (st, down)) in back.iter().zip(down).enumerate() {
            let steps = st.mem.steps()?;
            let (n, exact) = match (constant(self.cx.settled(steps)), constant(*down)) {
                (Some(n), Some(1)) => (n, true),
                _ => {
                    let enough = |n: &u64| {
                        let all = smt::mul(*down, smt::word((*n).into(), 128));
                        let over = smt::ult(all, smt::truncate(steps, 128));
                        self.never(smt::and(st.path, over))
                    };
                    // Of one that is not bounded at all it is asked once.
                    enough(ENOUGH.last()?).then_some(())?;
                    (ENOUGH.into_iter().find(enough)?, false)
                }
            };
            most = (most.0.max(n), most.1 && exact && (i == 0 || most.0 == n));
        }
        Some(most)
    }

    /// Find what gets less with each round: what an iterator still has to give, how far a number
    /// is from where it stops, or the `variant:`.
    fn rounds(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        (before, head): (&State, &State),
        changed: &[Loc],
        measure: Option<Measure>,
        back: &[State],
    ) -> Result<Vec<Rounds>, String> {
        if back.is_empty() {
            let known = smt::truth(true);
            return Ok(vec![Rounds { taken: number(0), each: Vec::new(), exact: true, known }]);
        }
        let mut all: Vec<Rounds> = Vec::new();
        // Each that never goes back, by the way it goes.
        let mut steady: Vec<(Number, bool)> = Vec::new();
        let mine = self.numbers_of(before, changed);
        for (n, up) in mine.iter().flat_map(|n| [(n, false), (n, true)]) {
            let one = (n.clone(), up);
            if self.goes_on(before, head, back, &one) {
                steady.push(one);
            }
        }
        let by_any = |left: &dyn Fn(&State) -> Option<Var>| {
            let (first, now) = (left(before)?, left(head)?);
            let after = back.iter().map(left).collect::<Option<Vec<Var>>>()?;
            let each = self.goes_down(back, now, &after)?;
            Some(Rounds::new(smt::sub(first, now), each, smt::ule(now, first)))
        };
        let by = |of: &[(Number, bool)]| by_any(&|st: &State| self.left(st, of));
        all.extend(steady.iter().filter_map(|one| by(std::slice::from_ref(one))));
        // Of two pointers now the one moves and now the other.
        for (i, x) in steady.iter().enumerate() {
            for y in &steady[i + 1..] {
                if x.0 != y.0 && !all.iter().any(|r| r.exact) {
                    all.extend(by(&[x.clone(), y.clone()]));
                }
            }
        }
        if all.is_empty() && steady.len() > 2 {
            all.extend(by(&steady));
        }
        // One that does not move on by one can stop beyond where it is told to.
        if !all.iter().any(|r| r.exact) {
            let limits = self.limits(frame, before, &mine);
            for (n, up) in &steady {
                for limit in &limits {
                    all.extend([0, 1].into_iter().find_map(|more| {
                        by_any(&|st: &State| self.left_until(st, n, limit, *up, more))
                    }));
                }
            }
        }
        // All items of a few lists: each list counts for more than there are items in one.
        if all.is_empty() {
            let order = self.goes_in_order(before, head, changed, back).unwrap_or_default();
            if let [first, second] = &order[..] {
                let pairs = first.iter().flat_map(|a| second.iter().map(move |b| (a, b)));
                all.extend(pairs.take(MAX_EACH * MAX_EACH).find_map(|(a, b)| {
                    let by = |weight: u64| {
                        by_any(&|st: &State| {
                            let (a, b) =
                                (self.left_of(st, &a.0, a.1)?, self.left_of(st, &b.0, b.1)?);
                            Some(smt::add(smt::mul(a, smt::word(weight.into(), 128)), b))
                        })
                    };
                    by(*COUNTS_FOR.last()?)?;
                    COUNTS_FOR.into_iter().find_map(by)
                }));
            }
        }
        if let Some(rounds) = self.rounds_by_variant(frame, contract, before, measure, back)? {
            all.push(rounds);
        }
        Ok(all)
    }

    /// Whether each round moves one number on, or leaves it and moves another one on, or leaves
    /// that as well and moves a third one on: as where a search begins again one place further, or
    /// the next item is in the next list. None can do that for ever: there are only so many
    /// numbers. How many rounds there are is another question. Those that move on first, those
    /// that do while the first ones stay, and so on, with the way that they go.
    fn goes_in_order(
        &self,
        before: &State,
        head: &State,
        changed: &[Loc],
        back: &[State],
    ) -> Option<Vec<Vec<(Number, bool)>>> {
        // Most numbers are none that do, and to find an input that says so can take long.
        let soon = |path, goal| self.soon_always(path, goal);
        let found = self.order_of(before, head, changed, back, &soon);
        found
            .or_else(|| self.order_of(before, head, changed, back, &|p, goal| self.always(p, goal)))
    }

    /// The same, where `always` says whether something holds wherever a path is.
    fn order_of(
        &self,
        before: &State,
        head: &State,
        changed: &[Loc],
        back: &[State],
        always: &dyn Fn(Pred, Pred) -> bool,
    ) -> Option<Vec<Vec<(Number, bool)>>> {
        let numbers = self.numbers_within(before, head, changed);
        let mut ways: Vec<_> = numbers.iter().flat_map(|n| [(n, false), (n, true)]).collect();
        // The rounds that left those as they are that were found so far.
        let mut stays: Vec<(&State, Pred)> = back.iter().map(|st| (st, st.path)).collect();
        let mut order = Vec::new();
        while !stays.is_empty() {
            let mut moved = Vec::new();
            let mut same = Vec::new();
            ways.retain(|(n, up)| {
                let Some(now) = self.left_of(head, n, *up) else { return false };
                let each = stays.iter().map(|(st, path)| {
                    let after = self.left_of(st, n, *up)?;
                    always(*path, smt::ule(after, now)).then(|| smt::eq(after, now))
                });
                let on = each.collect::<Option<Vec<Pred>>>();
                let Some(on) = on else { return true };
                let is_still = |same: &Pred| smt::truth_of(*same) == Some(true);
                if moved.len() < MAX_EACH && !on.iter().all(is_still) {
                    moved.push(((*n).clone(), *up));
                }
                same.push(on);
                false
            });
            if same.is_empty() {
                return None;
            }
            order.push(moved);
            for (i, (_, path)) in stays.iter_mut().enumerate() {
                *path = same.iter().fold(*path, |path, same| smt::and(path, same[i]));
            }
            stays.retain(|(_, path)| !self.never(*path));
        }
        Some(order)
    }

    /// The numbers in what a loop changes, in the variants of an enum too, and which variants
    /// these are.
    pub(super) fn numbers_within(
        &self,
        before: &State,
        head: &State,
        changed: &[Loc],
    ) -> Vec<Number> {
        let mut out: Vec<Number> = self.numbers_of(before, changed);
        let mut open: Vec<(Loc, u32)> = changed.iter().map(|l| (l.clone(), 0)).collect();
        while let Some((at, depth)) = open.pop() {
            if out.len() >= MAX_WITHIN {
                break;
            }
            if let Some(n) = self.number_at(head, &at) {
                if !out.contains(&n) {
                    out.push(n);
                }
                continue;
            }
            if depth > MAX_DEEP {
                continue;
            }
            match self.cx.force(&head.mem.read(self.cx, &at)) {
                Value::Record(_, parts) => {
                    let part = |i| (at.step(Step::Field(i as u32)), depth + 1);
                    open.extend((0..parts.len()).map(part));
                }
                Value::Enum(e) => {
                    for (k, parts) in &e.payload {
                        let at = at.step(Step::Payload(*k));
                        let part = |i| (at.step(Step::Field(i as u32)), depth + 1);
                        open.extend((0..parts.len()).map(part));
                    }
                    out.push(Number { at, of: Of::Tag });
                }
                _ => {}
            }
        }
        let known = |n: &Number| self.left_of(before, n, true).is_some();
        out.retain(known);
        out
    }

    /// How far a number can still go, up or down. One in a variant that is not there cannot.
    pub(super) fn left_of(&self, st: &State, n: &Number, up: bool) -> Option<Var> {
        let mut there = smt::truth(true);
        for (i, step) in n.at.path.iter().enumerate() {
            let Step::Payload(variant) = step else { continue };
            let of = self.cx.force(&st.mem.read(self.cx, &n.at.before(i)));
            let Value::Enum(e) = of else { return None };
            there = smt::and(there, e.is(*variant)?);
            if smt::truth_of(there) == Some(false) {
                return Some(smt::word(0, 128));
            }
        }
        let left = self.left(st, &[(n.clone(), up)])?;
        let one = smt::word(1, 128);
        Some(smt::ite(there, smt::add(left, one), smt::word(0, 128)))
    }

    fn pile_of<'m>(&self, mem: &'m Memory, of: &[(&Loc, Ty)]) -> Pile<'m> {
        let each = of.iter().map(|(loc, ty)| (mem.held(self.cx, loc), ty.clone()));
        Pile::new(mem, each.collect())
    }

    /// Whether there is less of a tree or a list in a variable after each round, or in all of
    /// them together.
    fn goes_into_a_tree(
        &self,
        frame: &Frame<'a>,
        head: &Memory,
        changed: &[Loc],
        back: &[State],
    ) -> bool {
        let layouts = &self.cx.layouts;
        let trees: Vec<(&Loc, Ty)> = changed
            .iter()
            .filter_map(|loc| Some((loc, self.type_at(frame, head, loc)?)))
            .filter(|(_, ty)| layouts.has_a_tree(ty) || layouts.refers_to_a_tree(ty))
            .collect();
        let gets_less = |of: &[(&Loc, Ty)]| {
            back.iter()
                .all(|st| self.is_less(st.path, self.pile_of(head, of), self.pile_of(&st.mem, of)))
        };
        trees.chunks(1).any(gets_less) || trees.len() > 1 && gets_less(&trees)
    }

    /// How far a number is from a limit on its way up or down, or from so many beyond it. Zero
    /// when it is there.
    fn left_until(
        &self,
        st: &State,
        n: &Number,
        limit: &Limit,
        up: bool,
        more: u128,
    ) -> Option<Var> {
        // No number is as large as that, and there is room below the least one.
        let far = |v: Var| smt::add(v, smt::word(1 << 66, 128));
        let (n, limit) = (far(self.number_in(st, n)?), far(self.limit_in(st, limit)?));
        let more = smt::word(more, 128);
        let (low, high) = match up {
            true => (n, smt::add(limit, more)),
            false => (smt::sub(limit, more), n),
        };
        Some(smt::ite(smt::ult(low, high), smt::sub(high, low), smt::word(0, 128)))
    }

    /// What these numbers have left together, each on its way down or up.
    fn left(&self, st: &State, of: &[(Number, bool)]) -> Option<Var> {
        let mut sum = smt::word(0, 128);
        for (n, up) in of {
            let n = self.number_in(st, n)?;
            // No number is as large as that.
            let left = if *up { smt::sub(smt::word(1 << 66, 128), n) } else { n };
            sum = smt::add(sum, left);
        }
        Some(sum)
    }

    /// Whether a number only goes one way, or stays.
    fn goes_on(&self, before: &State, head: &State, back: &[State], one: &(Number, bool)) -> bool {
        let of = std::slice::from_ref(one);
        let (Some(_), Some(now)) = (self.left(before, of), self.left(head, of)) else {
            return false;
        };
        back.iter().all(|st| {
            let after = self.left(st, of);
            after.is_some_and(|after| self.always(st.path, smt::ule(after, now)))
        })
    }

    /// How far a number goes down on each way through a round. `None` where it need not.
    fn goes_down(&self, back: &[State], now: Var, after: &[Var]) -> Option<Vec<Var>> {
        let mut each = Vec::new();
        for (st, after) in back.iter().zip(after) {
            let down = smt::sub(now, *after);
            if self.always(st.path, smt::eq_const(down, 1)) {
                each.push(smt::word(1, 128));
            } else if self.always(st.path, smt::ult(*after, now)) {
                each.push(down);
            } else {
                return None;
            }
        }
        Some(each)
    }

    /// The same for the `variant:`, which is shown to go down where it is written.
    fn rounds_by_variant(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        before: &State,
        measure: Option<Measure>,
        back: &[State],
    ) -> Result<Option<Rounds>, String> {
        let Some(now) = measure else { return Ok(None) };
        let Some(first) = self.loop_measure(frame, contract, &mut before.clone())? else {
            return Ok(None);
        };
        // That it goes down is an obligation of its own.
        let mut each = Vec::new();
        for st in back {
            let mut st = st.clone();
            let after = self.loop_measure(frame, contract, &mut st)?;
            let Some(down) = after.and_then(|after| now.down_to(after)) else { return Ok(None) };
            each.push(match self.always(st.path, smt::eq_const(down, 1)) {
                true => smt::word(1, 128),
                false => down,
            });
        }
        let (Some(taken), Some(more)) = (first.down_to(now), first.is_more_than(now)) else {
            return Ok(None);
        };
        let known = smt::or(more, smt::eq_const(taken, 0));
        Ok(Some(Rounds::new(taken, each, known)))
    }
}

/// A number of 128 bits as one of 64, or the largest one.
pub(crate) fn narrow(n: Var) -> Var {
    let fits = smt::ule_const(n, MOST);
    smt::ite(fits, smt::truncate(n, 64), smt::word(MOST, 64))
}
