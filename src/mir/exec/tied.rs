//! Numbers of a loop that go together: `j` gets less by one whenever `i` gets more by one.
//!
//! The one is then no other unknown at the head of the loop but `j0 - (i - i0)`, and a question
//! about the elements at both places is one about `i` alone. That is the difference between two
//! indices that meet in the middle and one that goes there, and to the solver it is a large one.
//!
//! It is seen in one round, taken for true in the next, and every round has to show it, as with
//! the other guesses.

use crate::mir::exec::infer::{Fact, Guesses, Number, Of, Way};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Loc, Value};
use crate::mir::parse::{Int, USIZE_WIDTH};
use crate::smt::until::Effort;
use crate::smt::{self, Var};

/// The most that a number may grow by in a round for [`Fact::Slower`] to say so. A sequence has
/// fewer than 2^64 elements, and that many times this fits into the numbers that are compared.
const MAX_GROWTH: u128 = u32::MAX as u128;

/// How far one number goes whenever another one goes by one, up or down.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Pace {
    /// In the type of the first. It is one number the whole time that the loop runs, and need not
    /// be a constant: `at` can go by the width of a row whenever `y` goes by one.
    by: Var,
    /// Whether the second one gets less.
    down: bool,
}

/// A number, and how far it went from the head of the loop to each place where it goes back.
struct Moved {
    n: Number,
    steps: Vec<Step>,
}

/// How far that is, and the number when it is the same one on all of that way.
struct Step {
    by: Var,
    known: Option<i128>,
}

impl Machine<'_, '_> {
    /// Look for numbers that went together from the head of the loop to where it goes back.
    pub(crate) fn tie(
        &self,
        guesses: &mut Guesses,
        (before, head): (&State, &State),
        changed: &[Loc],
        back: &[State],
    ) {
        // How much of an iterator is gone is nothing that something else could be made of.
        let (words, others): (Vec<Number>, Vec<Number>) =
            self.numbers_of(before, changed).into_iter().partition(|n| self.is_word(head, n));
        if words.iter().all(|n| guesses.has_tied(n) || guesses.ties_to(n)) {
            return;
        }
        let moved = |n: Number| {
            let steps: Option<Vec<Step>> =
                back.iter().map(|st| self.step_of(&n, head, st)).collect();
            Some(Moved { steps: steps?, n })
        };
        let words: Vec<Moved> = words.into_iter().filter_map(moved).collect();
        let by_one = |mut m: Moved| {
            // Nothing may be guessed of how much of a range is gone, and it only gets more.
            let gone = (m.n.of == Of::Gone).then_some(Way::Up);
            let way = guesses.way(&m.n).or(gone);
            self.goes_by_one(&mut m, way, head, back);
            m
        };
        let others: Vec<Moved> = others.into_iter().filter_map(moved).map(by_one).collect();
        let of_head = self.made_for(&words, before, head);
        // First each with those in front of it, and then with those behind it as well: there is
        // no going half as far.
        for again in [false, true] {
            for (i, x) in words.iter().enumerate() {
                if guesses.has_tied(&x.n) || guesses.ties_to(&x.n) {
                    continue;
                }
                let near = if again { &words[..] } else { &words[..i] };
                // Where the next number of a range is part of the range.
                let is_in =
                    |y: &Number| x.n.at.slot == y.at.slot && x.n.at.path.starts_with(&y.at.path);
                let with = || {
                    let all = others.iter().chain(near);
                    all.filter(|y| !is_in(&y.n) && !guesses.has_tied(&y.n))
                };
                let mut facts = with().filter_map(|y| {
                    let pace = self.pace(x, y, (head, back), of_head)?;
                    Some(Fact::Tied(x.n.clone(), y.n.clone(), pace))
                });
                let mut fact = facts.find(|f| !guesses.is_wrong(f));
                if again && fact.is_none() {
                    // As much as it can be at all says nothing.
                    let all = self.word_at(head, &x.n).map_or(0, |(_, int)| smt::mask(int.width()));
                    let mut facts = with().filter_map(|y| {
                        let by = growth(x, y).filter(|by| *by < all)?;
                        Some(Fact::Slower(x.n.clone(), y.n.clone(), by))
                    });
                    fact = facts.find(|f| !guesses.is_wrong(f) && !guesses.facts.contains(f));
                }
                guesses.facts.extend(fact);
            }
        }
    }

    /// The first of the variables that were made for the head of the loop.
    fn made_for(&self, words: &[Moved], before: &State, head: &State) -> Option<u32> {
        let of = |st: &State| {
            let all = words.iter().filter_map(|m| Some(self.word_at(st, &m.n)?.0.0));
            smt::variables(&all.collect::<Vec<_>>())
        };
        let old = of(before);
        of(head).into_iter().filter(|v| !old.contains(v)).min()
    }

    /// How far a number went from one state to another, in its own bits.
    fn step_of(&self, n: &Number, head: &State, now: &State) -> Option<Step> {
        let by = smt::sub(self.bits_of(n, now)?, self.bits_of(n, head)?);
        Some(Step { by, known: signed(by) })
    }

    /// Find out whether a number goes by one in each round, where that cannot be seen: what an
    /// iterator gives depends on whether it has something left, which is known on the way back.
    fn goes_by_one(&self, m: &mut Moved, way: Option<Way>, head: &State, back: &[State]) {
        let (one, then) = match (way, self.bits_of(&m.n, head)) {
            (Some(Way::Up), Some(then)) => (1, then),
            (Some(Way::Down), Some(then)) => (-1, then),
            _ => return,
        };
        for (step, now) in m.steps.iter_mut().zip(back) {
            let Some(next) = self.bits_of(&m.n, now) else { return };
            let there =
                smt::add(then, smt::word(one as u128 & smt::mask(USIZE_WIDTH), USIZE_WIDTH));
            let path = smt::and(now.path, self.cx.known());
            if step.known.is_none() {
                let other = smt::and(path, smt::not(smt::eq(next, there)));
                if !self.soon_never(other, Effort::Little) {
                    // What it does in the other rounds is of no use then.
                    return;
                }
                step.known = Some(one);
            }
        }
    }

    /// A number in the bits that it has, or in as many as an index.
    fn bits_of(&self, n: &Number, st: &State) -> Option<Var> {
        match self.word_at(st, n) {
            Some((v, _)) => Some(v),
            None => Some(smt::truncate(self.number_in(st, n)?, USIZE_WIDTH)),
        }
    }

    fn is_word(&self, st: &State, n: &Number) -> bool {
        self.word_at(st, n).is_some()
    }

    /// How much `x` changes whenever `y` changes by one, when that is the same on every way back.
    fn pace(
        &self,
        x: &Moved,
        y: &Moved,
        (head, back): (&State, &[State]),
        of_head: Option<u32>,
    ) -> Option<Pace> {
        let (_, int) = self.word_at(head, &x.n)?;
        let word = |v: i128| smt::word(v as u128 & smt::mask(int.width()), int.width());
        let mut out: Option<Pace> = None;
        for (st, (dx, dy)) in back.iter().zip(x.steps.iter().zip(&y.steps)) {
            let pace = match (dx.known, dy.known) {
                (Some(0), Some(0)) => continue,
                (_, Some(0)) | (Some(0), _) => return None,
                (Some(dx), Some(dy)) if dx % dy == 0 => {
                    Pace { by: word(dx / dy.abs()), down: dy < 0 }
                }
                // The same number every time, which nothing that the loop changes is a part of.
                (None, Some(dy @ (1 | -1))) => {
                    let of = smt::variables(&[dx.by.0]);
                    if of.iter().any(|v| of_head.is_none_or(|first| *v >= first)) {
                        return None;
                    }
                    Pace { by: dx.by, down: dy < 0 }
                }
                (None, None) => {
                    let narrow = |(_, of): (Var, Int)| of.width() < int.width();
                    if self.word_at(head, &y.n).is_some_and(narrow) {
                        // Which way it goes is not known.
                        return None;
                    }
                    let dy = smt::sub(self.low(st, &y.n, int)?, self.low(head, &y.n, int)?);
                    let is = |by| smt::truth_of(smt::eq(dx.by, smt::mul(by, dy))) == Some(true);
                    Pace { by: [word(1), word(-1)].into_iter().find(|by| is(*by))?, down: false }
                }
                _ => return None,
            };
            if *out.get_or_insert(pace) != pace {
                return None;
            }
        }
        out
    }

    /// A number that the code holds as one, or how many elements a vector has.
    fn word_at(&self, st: &State, n: &Number) -> Option<(Var, Int)> {
        match (self.cx.force(&st.mem.read(self.cx, &n.at)), n.of) {
            (Value::Word(v, int), Of::Value(as_)) if int == as_ => Some((v, int)),
            (Value::Seq(s), Of::Value(Int::Usize)) => {
                Some((smt::truncate(s.len, USIZE_WIDTH), Int::Usize))
            }
            _ => None,
        }
    }

    /// The lower bits of a number, as many as the type has. What it changes by is the same as for
    /// the number itself.
    fn low(&self, st: &State, n: &Number, int: Int) -> Option<Var> {
        match self.word_at(st, n) {
            Some((v, of)) if of == int => Some(v),
            _ => Some(smt::truncate(self.number_in(st, n)?, int.width())),
        }
    }

    /// What `x` is in a state when it went that often as far as `y` did.
    pub(super) fn tied_to(
        &self,
        (x, y, pace): (&Number, &Number, Pace),
        first: &State,
        now: &State,
    ) -> Option<(Var, Int)> {
        let (from, int) = self.word_at(first, x)?;
        let far = |first, now| if pace.down { smt::sub(first, now) } else { smt::sub(now, first) };
        let went = match (self.word_at(first, y), self.word_at(now, y)) {
            // All of the way that it went is known in its own bits.
            (Some((y0, of)), Some((y, _))) if of.width() < int.width() => {
                smt::truncate(far(y0, y), int.width())
            }
            _ => far(self.low(first, y, int)?, self.low(now, y, int)?),
        };
        Some((smt::add(from, smt::mul(pace.by, went)), int))
    }

    /// Write what is left of these guesses to the head of the loop.
    pub(super) fn write_tied(&self, facts: &[Fact], first: &State, head: &mut State) {
        for fact in facts {
            let Fact::Tied(x, y, pace) = fact else { continue };
            // Where it is not written the guess is a condition on it, as any other.
            if matches!(self.cx.force(&head.mem.read(self.cx, &x.at)), Value::Seq(_)) {
                continue;
            }
            if let Some((v, int)) = self.tied_to((x, y, *pace), first, head) {
                let _ = head.mem.write(self.cx, &x.at, Value::Word(v, int), || Value::Unknown);
            }
        }
    }
}

impl Guesses {
    fn has_tied(&self, n: &Number) -> bool {
        self.facts.iter().any(|f| matches!(f, Fact::Tied(x, ..) if x == n))
    }

    fn ties_to(&self, n: &Number) -> bool {
        self.facts.iter().any(|f| matches!(f, Fact::Tied(_, y, _) if y == n))
    }
}

/// The most that `x` grows by in a round, where `y` grows by one in each.
fn growth(x: &Moved, y: &Moved) -> Option<u128> {
    if y.steps.iter().any(|s| s.known != Some(1)) {
        return None;
    }
    let most = x.steps.iter().map(|s| smt::most(s.by)).max()?;
    // By one is what another guess says.
    (2..=MAX_GROWTH).contains(&most).then_some(most)
}

/// A constant, as a number with a sign.
fn signed(v: Var) -> Option<i128> {
    smt::const_of(smt::sign_extend(v, 128)).map(|v| v as i128)
}
