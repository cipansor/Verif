//! Questions that are answered by what single terms can be.
//!
//! Most of what is asked of a function follows from what it requires and what it tested last,
//! and each question comes with all that is known on the way to it. To read all of that again
//! takes longer the longer the function is. Here what the function requires is read once, and
//! what each term can be under that is computed once. A question that says the same adds what
//! else it says, about the terms that it says it of, and that is often the answer.

use crate::smt::arena::Terms;
use crate::smt::engine::with_engine;
use crate::smt::rooms::Room;
use crate::smt::term::{FIRST, Id, Op, Pred};
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

/// How many of the facts of a question are looked at: those that were made last.
const LAST: usize = 64;
/// How often they are. The first can say more once the last is known.
const ROUNDS: usize = 2;

/// Conditions, each with whether it holds.
type Facts = BTreeSet<(Id, bool)>;

/// What most questions say, and what each term can be where it is true.
#[derive(Default)]
pub(super) struct Usual {
    facts: Facts,
    said: BTreeMap<Id, Room>,
    /// By term, for as many as were asked about.
    rooms: Vec<Room>,
}

impl Usual {
    /// The terms from an id on are gone.
    pub(super) fn forget(&mut self, from: usize) {
        self.rooms.truncate(from);
    }
}

/// Say what most questions from here on have among the things that are true. It is only used
/// for those that do.
pub(crate) fn usually(p: Pred) {
    with_engine(|e| {
        let p = e.terms.open(p.0);
        e.terms.usual = Usual::default();
        if p < FIRST {
            return;
        }
        let facts = e.terms.facts_of(p, true);
        for _ in 0..ROUNDS {
            e.terms.go_on(p);
            let mut view = View::new(&e.terms, true);
            if !facts.iter().all(|(id, yes)| view.take(*id, *yes)) {
                e.terms.usual = Usual::default();
                return;
            }
            // What is not new is not in it.
            let new = view.said;
            e.terms.usual.said.extend(new);
            e.terms.usual.rooms.clear();
        }
        e.terms.usual.facts = facts;
    });
}

impl Terms {
    /// What has to hold, and what must not, for `p` to be `yes`.
    fn facts_of(&self, p: Id, yes: bool) -> Facts {
        let (mut out, mut seen, mut left) = (Facts::new(), Facts::new(), std::vec![(p, yes)]);
        while let Some((p, yes)) = left.pop() {
            let n = self.node(p);
            match (n.op, yes) {
                (Op::Not, _) => left.push((n.a, !yes)),
                (Op::And, true) | (Op::Or, false) => {
                    if seen.insert((p, yes)) {
                        left.extend([(n.a, yes), (n.b, yes)]);
                    }
                }
                _ => _ = out.insert((p, yes)),
            }
        }
        out
    }

    /// Compute what each term up to this one can be where the usual facts are true.
    fn go_on(&mut self, top: Id) {
        let mut rooms = std::mem::take(&mut self.usual.rooms);
        for id in rooms.len()..=top as usize {
            let room = match id < FIRST as usize {
                true => self.room(id as Id),
                false => {
                    let n = self.node(id as Id);
                    let made = self.room_of(&n, &|x| rooms[x as usize]);
                    let said = self.usual.said.get(&(id as Id));
                    // Where nothing is in both no input is meant, and any answer is right.
                    said.and_then(|said| meet(*said, made)).unwrap_or(made)
                }
            };
            rooms.push(room);
        }
        self.usual.rooms = rooms;
    }

    /// Whether no input makes `p` be `want`, as far as that is seen from what single terms can
    /// be.
    pub(super) fn is_ruled_out(&mut self, p: Id, want: bool) -> bool {
        let facts = self.facts_of(p, want);
        let is_usual = self.usual.facts.is_subset(&facts);
        if is_usual {
            self.go_on(p);
        }
        let mut view = View::new(self, is_usual);
        (0..ROUNDS).any(|_| facts.iter().rev().take(LAST).any(|(id, yes)| !view.take(*id, *yes)))
    }
}

/// What is in both.
fn meet(x: Room, y: Room) -> Option<Room> {
    let both = (x.0.max(y.0), x.1.min(y.1));
    (both.0 <= both.1).then_some(both)
}

/// What the terms can be where some facts are true.
struct View<'t> {
    terms: &'t Terms,
    /// Whether the usual ones are among them.
    is_usual: bool,
    said: BTreeMap<Id, Room>,
}

impl<'t> View<'t> {
    fn new(terms: &'t Terms, is_usual: bool) -> View<'t> {
        View { terms, is_usual, said: BTreeMap::new() }
    }

    /// What was said of a term, or what it can be without that.
    fn plain(&self, id: Id) -> Room {
        if let Some(room) = self.said.get(&id) {
            return *room;
        }
        match self.is_usual {
            true => self.terms.usual.rooms[id as usize],
            false => self.terms.room(id),
        }
    }

    /// The same, and what follows from what was said of its operands.
    fn room(&self, id: Id) -> Room {
        let (known, n) = (self.plain(id), self.terms.node(id));
        if known.0 == known.1 || !n.operands().any(|x| self.said.contains_key(&x)) {
            return known;
        }
        meet(known, self.terms.room_of(&n, &|x| self.plain(x))).unwrap_or(known)
    }

    /// Say that a term is within a room. False where it cannot be.
    fn say(&mut self, id: Id, room: Room) -> bool {
        let known = self.room(id);
        let Some(both) = meet(known, room) else { return false };
        if both != self.plain(id) {
            self.said.insert(id, both);
        }
        true
    }

    /// Say that a condition holds, or that it does not. False where that cannot be.
    fn take(&mut self, id: Id, yes: bool) -> bool {
        let n = self.terms.node(id);
        if !self.say(id, (yes.into(), yes.into())) {
            return false;
        }
        if !n.op.compares() {
            return true;
        }
        if self.terms.is_always(n.op, (n.a, n.b), &|x| self.room(x)) == Some(!yes) {
            return false;
        }
        let (x, y) = (self.room(n.a), self.room(n.b));
        let half = 1 << (self.terms.width(n.a) - 1);
        let (x, y) = match (n.op, yes) {
            (Op::Eq, true) => (y, x),
            (Op::Eq, false) => (without(x, y), without(y, x)),
            // With a sign it is the same only where neither has one.
            (Op::Slt, _) if x.1 >= half || y.1 >= half => return true,
            (_, true) => ((x.0, y.1 - 1), (x.0 + 1, y.1)),
            (_, false) => ((y.0, x.1), (y.0, x.1)),
        };
        x.0 <= x.1 && y.0 <= y.1 && self.say(n.a, x) && self.say(n.b, y)
    }
}

/// A room without the one number that something else is, where that is at an end of it.
fn without(room: Room, other: Room) -> Room {
    match other.0 == other.1 {
        true if room.0 == other.0 => (room.0.saturating_add(1), room.1),
        true if room.1 == other.0 => (room.0, room.1 - 1),
        _ => room,
    }
}
