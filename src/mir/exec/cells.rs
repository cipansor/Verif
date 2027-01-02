//! What a `Cell` and a `RefCell` have in them.
//!
//! A value of such a type is the place that its content is in, so whoever has a `&` to the cell
//! has the same content, and no copy of it is left anywhere that a write does not reach.
//!
//! Two that the function is given can be one: `f(&c, &c)`. So can what other code gives back and
//! one that it was shown before. What is written in one is then in the other as well. So a write
//! is one in each cell that may be the same, where it is. For two arguments that are a `&Cell`
//! each that is a question like any other, and one that a counterexample can answer. For others it
//! is left open: `a.x` can only be `b.x`, and then `a.y` is `b.y`, which nobody here notes.
//!
//! Which cells cannot be the same is said by their type, and by their [`Home`]: those that are
//! parts of what one `&` leads to are apart, and so are those that the function made or has a
//! `&mut` to.
//!
//! Code that nobody here has can write in all that the function was given, and in what it made
//! once it was shown that. Then what is in a cell is not known before it is read again.
//!
//! What is in a `RefCell` stays as it is while the function has a `Ref` or a `RefMut` of it. So
//! those that it has are counted, in [`Slot::Lent`]. The count may be too low: that only means
//! that less is known.

use crate::mir::exec::layout::{CellKind, CellOf, Shape, ty_label};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{GUESSED, Show, Symbols, counted_as, plain};
use crate::mir::exec::value::{
    Contents, Grant, Loc, Maker, Owner, Rest, Slot, Step, Target, Value,
};
use crate::mir::parse::{BinOp, Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// How many values in one another are opened to look for cells there, and how many values are
/// looked at for that.
const MAX_DEPTH: u32 = 6;
const MAX_LOOKED: u32 = 2_000;

/// How deep the arguments are looked into to find the cells that the function is given.
const MAX_GIVEN: u32 = 5;

/// In how many other cells something can be written at once. What is in more of them is not known.
const MAX_ALIKE: usize = 8;

/// Why something is not known after such code ran.
const WAY_IN: &str = "code that is not here can write through a pointer that is in a cell";

/// Why nothing is said where something is freed that a cell had.
const FREED: &str = "a raw pointer leads to what a cell owned, and it can be freed by now";

/// Why a raw pointer is not followed that is made of a reference which a call gave, or a round of a
/// loop left. It leads to one of the places that were there before, and what is there is looked at
/// as if it had a place of its own. It has, for as long as the reference is used.
pub(crate) const STANDS: &str =
    "a raw pointer to what a reference leads to that a call gave or a round of a loop left";

/// Why a raw pointer to what is in a cell is not followed.
pub(crate) const MOVES: &str = "a raw pointer to what is in a cell or an `Rc`, which can be moved, freed or replaced before \
     it is used";

const ABROAD: &str = "other code can have the address of something here, and write there";

/// Which other cells one can be.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Home {
    /// None that is in sight: the function made it, or it has the only way to it.
    #[default]
    Own,
    /// It is behind this `&` of those that the function was given. One behind another of them
    /// can be the same.
    Behind(u32),
    /// Any at all, but for those that came with it, and for those that nobody was shown.
    Anywhere(u32),
    /// Any at all, but for those that came with it. A loop put a reference to it where there was
    /// another one before.
    Round(u32),
}

impl Home {
    /// Whether one from here and another one from there can be the same.
    fn meets(self, other: Home) -> bool {
        match (self, other) {
            (Home::Own, Home::Own | Home::Behind(_)) | (Home::Behind(_), Home::Own) => false,
            (Home::Round(_), Home::Own) | (Home::Own, Home::Round(_)) => true,
            (a, b) => a != b,
        }
    }
}

/// A cell, by the number of its [`Slot::Cell`].
#[derive(Debug)]
pub(crate) struct Kept {
    home: Home,
    /// What it had in it when the function was called, or when it was made.
    first: Value,
    /// The type of all that is in it.
    ty: Ty,
    label: Rc<str>,
    /// Whether the function made it, so that there was none before.
    made: bool,
    /// Whether it has a number in it, or a `bool`.
    simple: bool,
    kind: CellKind,
}

impl Kept {
    /// Whether the count of who has borrowed it is in it too.
    fn counts(&self) -> bool {
        self.kind == CellKind::Counting
    }
}

/// Which one of the two a cell is that says how many `Rc`s or `Weak`s there are.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Tally {
    pub(super) weak: bool,
    /// Whether somebody asked how many there are.
    pub(super) asked: bool,
}

/// What an `Rc` leads to that the function did not make.
#[derive(Clone, Debug)]
pub(crate) struct Shared {
    /// The home of the `Rc`, which says whether another one is in another place.
    from: Home,
    /// The cell that says how many there are.
    strong: Option<u32>,
    /// Whether that was so many when the function was called.
    is_first: bool,
    content: Value,
}

impl Shared {
    /// One that is not looked at yet.
    pub(super) fn led_to_from(from: Home) -> Shared {
        Shared { from, strong: None, is_first: false, content: Value::Unknown }
    }

    pub(super) fn has(&mut self, parts: &[Value], is_first: bool) {
        if let [Value::Cell(Target::At(Loc { slot: Slot::Cell(n), .. })), _, content] = parts {
            (self.strong, self.is_first, self.content) = (Some(*n), is_first, content.clone());
        }
    }
}

/// Whether two cells can be the same, as far as their types say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Alikeness {
    Apart,
    /// What is in one is in the other, if they are.
    Whole,
    /// One can be a part of the other: `Cell::as_array_of_cells` gives those out. And of two
    /// parameters it is not known whether they are one type.
    Part,
}

impl Kept {
    /// Whether an argument is a `&` to it, or several of them.
    fn is_an_argument(&self) -> bool {
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        matches!(self.home, Home::Behind(_))
            && !self.label.is_empty()
            && self.label.chars().all(is_word)
    }
}

/// Two cells that may be one, by their numbers, the smaller one first.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Alike {
    of: (u32, u32),
    are_one: Var,
    /// What then is true of all else that is there with them, where they are in two `Rc`s.
    content: Pred,
    /// Whether the function is given both, but not each by itself. Then it takes more to make
    /// them one than what is noted here, and that they are not is always possible.
    is_apart: bool,
}

/// Who may have written where a cell can be another one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum By {
    #[default]
    Nobody,
    /// Who has the cells behind this `&` only.
    Behind(u32),
    /// Who has any that the function was given.
    Given,
    /// Code that nobody here has. It has none that it was never shown.
    Others,
    /// The same, or who has any that the function was given.
    Anybody,
    /// Who has a cell that a loop left, which can be each that there is.
    Round,
}

impl By {
    /// Whether it can be one that has a cell which was found somewhere.
    fn is_any(self) -> bool {
        matches!(self, By::Anybody | By::Round)
    }

    fn or(self, other: By) -> By {
        let rank = |by| match by {
            By::Nobody => 0,
            By::Behind(_) => 1,
            By::Given => 2,
            By::Others => 3,
            By::Anybody => 4,
            By::Round => 5,
        };
        match (self, other) {
            (By::Behind(a), By::Behind(b)) if a != b => By::Given,
            (a, b) if rank(a) >= rank(b) => a,
            (_, b) => b,
        }
    }
}

/// What may not be in the cells any more that was seen there.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Shaken {
    by: By,
    /// Whether whoever did it can have left anything there, and it is so that a counterexample can
    /// say what that is.
    freely: bool,
    /// Those that were read or written since.
    since: BTreeSet<Slot>,
    /// Whether others can have the address of something that is known here, to write there: it was
    /// made a number, or a raw pointer to it was put where other threads look. Who they are, and
    /// what they do with it, is not followed.
    abroad: bool,
    /// Whether a function of the crate can be where others look, and so in what they leave or give
    /// back.
    ours: bool,
    /// Once some `Rc`s were made or dropped, and it is not known of what.
    counted: Option<Recount>,
    /// The counts that need not have been what they are here, with those that were written since
    /// and can be the same.
    missed: BTreeMap<Slot, BTreeSet<Slot>>,
}

/// Some `Rc`s were made or dropped, and it is not known of what.
#[derive(Clone, Debug, PartialEq)]
struct Recount {
    /// When that was so, and not only when it would be if one more were gone.
    when: Pred,
    /// The counts that were read or written since. The others need not be what they were, even if
    /// nobody else did anything.
    since: BTreeSet<Slot>,
    /// Those that nothing else can have changed.
    alone: BTreeSet<Slot>,
}

impl Shaken {
    fn sees(&mut self, slot: Slot) {
        self.since.insert(slot);
        self.missed.remove(&slot);
        self.counted.iter_mut().for_each(|all| all.since.extend([slot]));
    }
}

impl Symbols<'_> {
    /// A new cell, with what was in it at first.
    pub(crate) fn new_cell(&self, home: Home, first: Value, of: &CellOf, label: &str) -> Slot {
        if of.is_atomic() && matches!(home, Home::Round(_)) {
            self.gives_out_all();
        }
        let mut cells = self.cells.borrow_mut();
        cells.push(Kept {
            home,
            first,
            ty: of.content(),
            label: label.into(),
            made: false,
            simple: matches!(
                self.layouts.shape(&of.of),
                Shape::Int(_) | Shape::Float(_) | Shape::Bool
            ),
            kind: of.kind,
        });
        Slot::Cell(cells.len() as u32 - 1)
    }

    /// One that the function makes.
    pub(crate) fn made_cell(&self, has: Value, of: &CellOf) -> Slot {
        let slot = self.new_cell(Home::Own, has, of, "");
        if let Some(cell) = self.cells.borrow_mut().last_mut() {
            cell.made = true;
        }
        slot
    }

    /// How many there are by now.
    pub(crate) fn how_many_cells(&self) -> u32 {
        self.cells.borrow().len() as u32
    }

    /// Whether a place is what is in a cell that the function made after so many were there.
    pub(crate) fn is_made_after(&self, slot: Slot, there: u32) -> bool {
        let Slot::Cell(n) = slot else { return false };
        n >= there && self.cells.borrow().get(n as usize).is_some_and(|c| c.made)
    }

    /// What was in a cell when the function was called.
    pub(crate) fn cell_at_entry(&self, cell: u32) -> Option<Value> {
        Some(self.cells.borrow().get(cell as usize)?.first.clone())
    }

    /// The type of what is in a cell.
    pub(crate) fn type_in(&self, slot: Slot) -> Option<Ty> {
        let Slot::Cell(n) = slot else { return None };
        Some(self.cells.borrow().get(n as usize)?.ty.clone())
    }

    /// What a counterexample calls a cell, if it is one that the function was given.
    pub(crate) fn cell_label(&self, slot: Slot) -> String {
        let Slot::Cell(n) = slot else { return String::new() };
        self.cells.borrow().get(n as usize).map_or_else(String::new, |c| plain(&c.label))
    }

    /// Whether a place in a cell is all that one can read there: in a `RefCell` there is a count
    /// besides.
    pub(crate) fn is_all_of_a_cell(&self, loc: &Loc) -> bool {
        let of = self.cell_in(loc.slot);
        of.is_some_and(|of| match of.counts() {
            true => matches!(loc.path.as_slice(), [Step::Field(1)]),
            false => loc.path.is_empty(),
        })
    }

    /// What a cell is of.
    pub(crate) fn cell_in(&self, slot: Slot) -> Option<CellOf> {
        let Slot::Cell(n) = slot else { return None };
        let cells = self.cells.borrow();
        let cell = cells.get(n as usize)?;
        let of = match &cell.ty {
            Ty::Tuple(parts) if cell.counts() => parts.get(1)?.clone(),
            ty => ty.clone(),
        };
        Some(CellOf { kind: cell.kind, of })
    }

    /// Whether two cells can be one, as far as homes and types say.
    fn can_be_one(&self, a: Slot, b: Slot) -> bool {
        self.alikeness(a, b) != Alikeness::Apart
    }

    fn alikeness(&self, a: Slot, b: Slot) -> Alikeness {
        let (Slot::Cell(x), Slot::Cell(y)) = (a, b) else { return Alikeness::Apart };
        if a == b {
            return Alikeness::Whole;
        }
        let cells = self.cells.borrow();
        let (Some(x), Some(y)) = (cells.get(x as usize), cells.get(y as usize)) else {
            return Alikeness::Part;
        };
        // Each is in its place, where no reference leads to.
        let tallies = self.tallies.borrow();
        let (one, other) = (tallies.get(&a), tallies.get(&b));
        if one.map(|tally| tally.weak) != other.map(|tally| tally.weak) {
            return Alikeness::Apart;
        }
        // What is in an atomic is only known while no other can be the same. Of how many `Arc`s
        // there are it is known who has which.
        let atomic = [x, y].map(|cell| cell.kind == CellKind::Atomic);
        if atomic[0] != atomic[1] || atomic[0] && one.is_none() {
            return Alikeness::Apart;
        }

        // Nobody gives back what nobody was shown.
        let unseen = |slot: Slot, home: Home, other: Home| {
            home == Home::Own && !matches!(other, Home::Round(_)) && !self.is_given_out(slot)
        };
        let (left, right) = (unseen(a, x.home, y.home), unseen(b, y.home, x.home));
        if !x.home.meets(y.home) || left || right || x.counts() != y.counts() {
            return Alikeness::Apart;
        }
        match x.ty == y.ty {
            true => Alikeness::Whole,
            false if self.layouts.may_overlap(&x.ty, &y.ty) => Alikeness::Part,
            false => Alikeness::Apart,
        }
    }

    /// When a cell that is one of these is one of those. `None` where that is not known.
    pub(crate) fn is_the_same_cell(&self, a: &Target, b: &Target) -> Option<Pred> {
        let mut same = smt::truth(false);
        for (p, x) in a.cases() {
            for (q, y) in b.cases() {
                let one = match self.alikeness(x.slot, y.slot) {
                    Alikeness::Part => return None,
                    Alikeness::Apart => smt::truth(false),
                    Alikeness::Whole if x.slot == y.slot => smt::truth(true),
                    Alikeness::Whole => self.are_one(x.slot, y.slot),
                };
                same = smt::or(same, smt::and(one, smt::and(p, q)));
            }
        }
        Some(same)
    }

    /// When two cells are one, of which that is not known. It is the same each time.
    fn are_one(&self, a: Slot, b: Slot) -> Pred {
        let (Slot::Cell(a), Slot::Cell(b)) = (a, b) else { return smt::truth(false) };
        let of = (a.min(b), a.max(b));
        let (same, are_given, is_asked, label) = {
            let cells = self.cells.borrow();
            let (x, y) = (&cells[of.0 as usize], &cells[of.1 as usize]);
            let are_given = [x, y].iter().all(|c| matches!(c.home, Home::Behind(_)));
            // Both had something in them when the function was called.
            let is_simple = x.simple && y.simple;
            let same = match (are_given, &x.first, &y.first) {
                (true, a, b) if is_simple => self.order(&Memory::default(), a, b, BinOp::Eq),
                // How often it is borrowed.
                (true, Value::Record(_, a), Value::Record(_, b)) if x.counts() && y.counts() => {
                    self.order(&Memory::default(), &a[0], &b[0], BinOp::Eq)
                }
                _ => None,
            };
            let label = match x.label.is_empty() || y.label.is_empty() {
                true => "two cells are one".to_string(),
                false => format!("`{}` and `{}` are one", plain(&x.label), plain(&y.label)),
            };
            let is_asked = is_simple && same.is_some() && x.is_an_argument() && y.is_an_argument();
            (same, are_given, is_asked, label)
        };
        // All that is in one place is there with all else.
        let whole = self.parts_of_two(of);
        if let Some((s, t)) = whole {
            self.are_one(Slot::Cell(s), Slot::Cell(t));
        }
        // By now that can have found this one too.
        if self.known_alike(a, b).is_none() {
            let whole = whole.and_then(|(s, t)| self.known_alike(s, t));
            let (are_one, is_apart) = whole.map(|p| (p.are_one, p.is_apart)).unwrap_or_else(|| {
                let label = match are_given {
                    true => label,
                    false => {
                        self.begins_to_guess();
                        format!("{GUESSED}{label}")
                    }
                };
                // Of two `Rc`s there is more to say.
                let is_all = is_asked && !self.is_count(Slot::Cell(a));
                (self.var(1, &label, Show::Bool), are_given && !is_all)
            });
            let known = Alike { of, are_one, is_apart, content: smt::truth(true) };
            self.alike.borrow_mut().push(known);
            if let Some([x, y]) = self.contents_of_two(of) {
                let outer = self.take_facts();
                let is_all = self.are_one_content(&x, &y, are_one.eq_val(1));
                let content = smt::all(&self.take_facts());
                outer.into_iter().for_each(|fact| self.assume(fact));
                // Their parts were found in the meantime.
                for p in self.alike.borrow_mut().iter_mut().filter(|p| p.are_one == are_one) {
                    p.is_apart = are_given && !(is_all && is_asked);
                    p.content = content;
                }
            }
        }
        let Some(known) = self.known_alike(a, b) else { return smt::truth(false) };
        self.assume(known.content);
        let p = known.are_one.eq_val(1);
        if let Some(same) = same {
            let is_asked = |n: u32| {
                let tallies = self.tallies.borrow();
                tallies.get(&Slot::Cell(n)).is_none_or(|tally| tally.asked)
            };
            if is_asked(a) || is_asked(b) {
                self.assume(smt::implies(p, same));
                self.are_as_many_as_are_seen(a);
                self.are_as_many_as_are_seen(b);
            }
            // Of three that are one in two ways, the other two are one as well.
            let find = |x: u32, y: u32| self.known_alike(x, y).map(|p| p.are_one.eq_val(1));
            for c in 0..self.how_many_cells() {
                if let (Some(q), Some(r)) = (find(a, c), find(b, c)) {
                    self.assume(smt::implies(smt::and(p, q), r));
                    self.assume(smt::implies(smt::and(p, r), q));
                    self.assume(smt::implies(smt::and(q, r), p));
                }
            }
        }
        p
    }

    fn known_alike(&self, a: u32, b: u32) -> Option<Alike> {
        let of = (a.min(b), a.max(b));
        self.alike.borrow().iter().find(|p| p.of == of).copied()
    }

    /// The cells that say how many `Rc`s there are of what two cells are in, where they are the
    /// same part of that. Then they are one just when that is.
    fn parts_of_two(&self, of: (u32, u32)) -> Option<(u32, u32)> {
        let (cells, shared) = (self.cells.borrow(), self.shared.borrow());
        let part = |n: u32| {
            let cell = &cells[n as usize];
            let strong = shared.get(&cell.home)?.strong.filter(|s| *s != n)?;
            let whole = &cells[strong as usize];
            Some((strong, &whole.ty, cell.label.strip_prefix(&*whole.label)?, &cell.ty))
        };
        let ((s, _, at, x), (t, _, there, y)) = (part(of.0)?, part(of.1)?);
        (s != t && at == there && x == y).then_some((s, t))
    }

    /// What two `Rc`s lead to, by the cells that say how many there are, where it is plain that
    /// there is no way out of that.
    fn contents_of_two(&self, of: (u32, u32)) -> Option<[Value; 2]> {
        let shared = self.shared.borrow();
        let content = |n: u32| {
            let all = shared.values();
            let of = all.into_iter().find(|s| s.strong == Some(n) && s.is_first)?;
            let Value::Lazy(l) = &of.content else { return None };
            self.is_closed(&l.ty).then(|| of.content.clone())
        };
        Some([content(of.0)?, content(of.1)?])
    }

    /// Whether a value of a type leads nowhere: there are only numbers in it, and cells of those.
    fn is_closed(&self, ty: &Ty) -> bool {
        let is_simple = |s: &Shape| matches!(s, Shape::Int(_) | Shape::Float(_) | Shape::Bool);
        self.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| match s {
            Shape::Record(_) | Shape::Enum(_) => true,
            Shape::Opaque(name) => self
                .layouts
                .cell(&Ty::Other(name.clone()))
                .is_some_and(|of| of.is_plain() && is_simple(&self.layouts.shape(&of.of))),
            s => is_simple(s),
        })
    }

    /// Say that there were as many `Rc`s when the function was called as it was given, by the cell
    /// that has their number. Two that are behind two `&` can be one `Rc`.
    fn are_as_many_as_are_seen(&self, strong: u32) {
        let shared = self.shared.borrow();
        let from = |n: u32| {
            let is_it = |s: &&Shared| s.strong == Some(n) && s.is_first;
            shared.values().find(is_it).map(|s| s.from)
        };
        let Some(own) = from(strong) else { return };
        let mut seen: BTreeMap<Home, Var> = BTreeMap::from([(own, smt::word(1, USIZE_WIDTH))]);
        for p in self.alike.borrow().iter() {
            let other = match p.of {
                (a, b) if a == strong => b,
                (a, b) if b == strong => a,
                _ => continue,
            };
            if let Some(from) = from(other) {
                let n = seen.entry(from).or_insert(smt::word(0, USIZE_WIDTH));
                *n = smt::add(
                    *n,
                    smt::ite(
                        p.are_one.eq_val(1),
                        smt::word(1, USIZE_WIDTH),
                        smt::word(0, USIZE_WIDTH),
                    ),
                );
            }
        }
        let certain = seen.remove(&Home::Own).unwrap_or(smt::word(0, USIZE_WIDTH));
        let Some(n) = self.cells.borrow()[strong as usize].first.word() else { return };
        self.assume(smt::ule(certain, n));
        for more in seen.into_values() {
            self.assume(smt::ule(smt::add(certain, more), n));
        }
    }

    /// The cells that say how many there are of an `Rc` or an `Arc`.
    fn count_slots(&self) -> Vec<Slot> {
        self.tallies.borrow().keys().copied().collect()
    }

    /// Whether somebody asked how many there are of an `Rc`, and this says so.
    fn is_asked_about(&self, slot: Slot) -> bool {
        self.tallies.borrow().get(&slot).is_some_and(|tally| tally.asked)
    }

    /// How many there are of an `Rc` is about to be read. Only then is it said that there are as
    /// many of another one that can be the same: what goes wrong without that hangs on neither.
    pub(crate) fn asks_how_many(&self, cell: &Target) {
        for (_, loc) in cell.cases() {
            match self.tallies.borrow_mut().get_mut(&loc.slot) {
                Some(tally) => tally.asked = true,
                None => continue,
            }
            let of: Vec<(u32, u32)> = self.alike.borrow().iter().map(|p| p.of).collect();
            for (a, b) in of.into_iter().map(|(a, b)| (Slot::Cell(a), Slot::Cell(b))) {
                if a == loc.slot || b == loc.slot {
                    self.are_one(a, b);
                }
            }
        }
    }

    /// When the cells that the function is given are apart, as far as it is not known how they
    /// could be one. `None` where there are no such.
    pub(crate) fn when_apart(&self) -> Option<Pred> {
        let all = self.alike.borrow();
        let apart = all.iter().filter(|p| p.is_apart).map(|p| p.are_one.eq_val(0));
        apart.reduce(smt::and)
    }

    /// Find the cells that a value of the caller leads to, so that each is there when something is
    /// written in one that may be the same.
    pub(crate) fn finds_cells(&self, v: &Value, depth: u32) {
        let v = match v {
            Value::Lazy(l) if !self.layouts.reaches_a_cell(&l.ty) => return,
            // Those further down are not found when such code is given them. Of one that others can
            // have as well that says nothing: when it is found, it can be any that was written.
            Value::Lazy(l) if depth > MAX_GIVEN => {
                if l.by.home == Home::Own {
                    self.gives_out_all();
                }
                return;
            }
            v => self.force(v),
        };
        let each = |vs: &[Value]| vs.iter().for_each(|v| self.finds_cells(v, depth + 1));
        match &v {
            Value::Record(_, vs) => each(vs),
            Value::Enum(e) => e.payload.values().for_each(|vs| each(vs)),
            Value::Boxed(v) => self.finds_cells(v, depth + 1),
            Value::Ref(Target::At(loc)) | Value::Cell(Target::At(loc)) if loc.path.is_empty() => {
                if let Some(v) = self.at_entry(loc.slot) {
                    self.finds_cells(&v, depth + 1);
                }
            }
            _ => {}
        }
    }

    /// The home of what is behind a `&` that `by` made.
    pub(crate) fn home_of(&self, by: &Maker) -> Home {
        let n = self.homes.get();
        self.homes.set(n + 1);
        match by.alone {
            true => Home::Behind(n),
            false if by.round => Home::Round(n),
            false => Home::Anywhere(n),
        }
    }

    fn home(&self, slot: Slot) -> Home {
        let Slot::Cell(n) = slot else { return Home::Own };
        self.cells.borrow().get(n as usize).map_or(Home::Own, |c| c.home)
    }

    /// Whether code that nobody here has may have seen a cell.
    fn is_given_out(&self, slot: Slot) -> bool {
        self.given_out.borrow().as_ref().is_none_or(|all| all.contains(&slot))
    }

    /// Whether nobody but the function has a way to a cell.
    pub(crate) fn is_ours(&self, slot: Slot) -> bool {
        self.home(slot) == Home::Own && !self.is_given_out(slot)
    }

    /// Everybody can have a way to any of them.
    pub(crate) fn gives_out_all(&self) {
        *self.given_out.borrow_mut() = None;
    }

    /// Everybody can have a way to those that were made after so many were there.
    pub(crate) fn gives_out_after(&self, there: u32) {
        if let Some(out) = self.given_out.borrow_mut().as_mut() {
            out.extend((there..self.how_many_cells()).map(Slot::Cell));
        }
    }

    /// The cells that there are, and those that such code may have seen.
    pub(crate) fn given_out_by_now(&self) -> (u32, Option<BTreeSet<Slot>>) {
        (self.cells.borrow().len() as u32, self.given_out.borrow().clone())
    }

    /// Whether it may have seen one more of those that there were.
    pub(crate) fn given_out_since(&self, (there, before): &(u32, Option<BTreeSet<Slot>>)) -> bool {
        let Some(before) = before else { return false };
        match &*self.given_out.borrow() {
            None => true,
            Some(now) => now.difference(before).any(|s| matches!(s, Slot::Cell(n) if n < there)),
        }
    }

    /// Whether such code can find a `&mut` or a raw pointer in a cell, to something that is known
    /// here.
    fn has_a_way_in(&self, mem: &Memory) -> bool {
        let all = (0..self.how_many_cells()).map(Slot::Cell);
        let mut open = all.filter(|slot| {
            mem.holds(slot)
                && !mem.is_stale(self, *slot)
                && (self.home(*slot) != Home::Own || self.is_given_out(*slot))
        });
        open.any(|slot| {
            let leads = self.type_in(slot).is_none_or(|ty| self.layouts.can_write_through(&ty));
            let mut left = MAX_LOOKED;
            leads && self.leads_somewhere(&mem.held(self, &Loc::slot(slot)), 0, &mut left)
        })
    }

    /// Whether one of these cells owns something on the heap that a raw pointer was made to.
    fn owns_what_is_pointed_at(&self, mem: &Memory, which: impl Fn(&Slot) -> bool) -> bool {
        self.heaps.get() != 0
            && (0..self.how_many_cells()).map(Slot::Cell).any(|slot| {
                mem.holds(&slot)
                    && which(&slot)
                    && self.owns_a_place(&mem.held(self, &Loc::slot(slot)), &mut { MAX_LOOKED })
            })
    }

    /// Whether something on the heap that a value owns has a place of its own, which it has from when
    /// there was a raw pointer to it.
    fn owns_a_place(&self, v: &Value, left: &mut u32) -> bool {
        let Some(less) = left.checked_sub(1) else { return true };
        *left = less;
        let mut one = |v: &Value| self.owns_a_place(v, left);
        match v {
            Value::Owned(..) | Value::Iter(_) | Value::Sink(_) => true,
            Value::Lazy(l) => match (&l.either, l.cell.get()) {
                (_, Some((v, _))) => one(v),
                (Some(_), None) => true,
                // Nobody looked at it yet.
                (None, None) => false,
            },
            Value::Boxed(v) => one(v),
            Value::Held(_, v) => one(v),
            Value::Record(_, vs) | Value::Closure(_, vs) => vs.iter().any(one),
            Value::Enum(e) => e.payload.values().flatten().any(one),
            Value::Seq(s) if !self.layouts.owns_heap(&s.elem) => false,
            Value::Seq(s) => match &*s.contents {
                Contents::Base { rest: Rest::Origin(_) | Rest::Nothing, writes } => {
                    writes.iter().any(|(_, v)| one(v))
                }
                _ => true,
            },
            _ => false,
        }
    }

    /// Whether what is at a place in a cell stays there for as long as the function runs: the cell
    /// is behind a `&` that it was given and in no other one, no `enum` is around the place, and
    /// nothing is written there through a pointer, which another cell that is the same would not
    /// be told of.
    pub(crate) fn stays_in_a_cell(&self, loc: &Loc) -> bool {
        let Some(of) = self.type_in(loc.slot) else { return true };
        let home = self.home(loc.slot);
        let cells = self.cells.borrow();
        let mut near = cells.iter().filter(|c| c.home == home);
        matches!(home, Home::Behind(_))
            && !self.has_shared()
            && loc.grant == Grant::Read
            && !self.layouts.reaches_a_cell(&of)
            && !near.any(|c| self.layouts.reaches_a_cell(&c.ty))
            && loc.path.iter().all(|step| !matches!(step, Step::Payload(_) | Step::Unbox))
    }

    /// Whether there is a pointer in a value to something that is known here. What nobody looked
    /// at yet has none.
    fn leads_somewhere(&self, v: &Value, depth: u32, left: &mut u32) -> bool {
        let Some(less) = left.checked_sub(1).filter(|_| depth <= MAX_DEPTH) else { return true };
        *left = less;
        let mut one = |v: &Value| self.leads_somewhere(v, depth, left);
        match v {
            Value::Word(..) | Value::Float(_) | Value::Bool(_) | Value::Tag(..) => false,
            Value::Fn(_) | Value::Message(_) | Value::Brought(_) => false,
            Value::Owned(_, Owner::Own) => false,
            Value::Lazy(l) if l.either.is_none() && l.cell.get().is_none() => match l.by.home {
                Home::Own => self.leads_somewhere(&self.force(v), depth + 1, left),
                home => matches!(home, Home::Round(_)),
            },
            Value::Lazy(_) => one(&self.force(v)),
            // It is looked at by itself.
            Value::Cell(_) => false,
            Value::Ref(at) | Value::Ptr(at) => {
                at.cases().iter().any(|(_, loc)| !matches!(loc.slot, Slot::Nowhere(_)))
            }
            Value::Boxed(v) => one(v),
            Value::Held(_, v) => one(v),
            Value::Record(_, vs) | Value::Closure(_, vs) => vs.iter().any(one),
            Value::Enum(e) => e.payload.values().flatten().any(one),
            Value::Seq(s) if !self.layouts.can_write_through(&s.elem) => false,
            Value::Seq(s) => match &*s.contents {
                Contents::Base { rest: Rest::Origin(_) | Rest::Nothing, writes } => {
                    writes.iter().any(|(_, v)| one(v))
                }
                _ => true,
            },
            Value::Unknown | Value::Owned(..) | Value::Guard(_) => true,
            Value::Iter(_) | Value::Sink(_) => true,
        }
    }

    /// Note that such code was given these values, with every cell that they lead to. Those of
    /// them that are found are given back.
    fn gives_out(&self, mem: &mut Memory, given: &[Value]) -> BTreeSet<Slot> {
        let mut found = Found::new();
        let mut look = |v: &Value| mem.cells_in(self, v, 0, &mut found).is_some();
        // The rest has to be looked at as well.
        let mut is_all = given.iter().fold(true, |all, v| all & look(v));
        // It can also get at what was put where it could look before.
        let cells = || (0..self.how_many_cells()).map(Slot::Cell);
        let is_hidden = |slot: &Slot| self.home(*slot) == Home::Own && !self.is_given_out(*slot);
        if mem.has_lent() || cells().any(|slot| is_hidden(&slot)) {
            for slot in cells().filter(|slot| !is_hidden(slot) && mem.holds(slot)) {
                is_all &= look(&Value::Cell(Target::At(Loc::slot(slot))));
            }
        }
        is_all &= !found.cells.iter().any(|slot| matches!(self.home(*slot), Home::Round(_)));
        let mut out = self.given_out.borrow_mut();
        match out.as_mut() {
            Some(known) if is_all => known.extend(&found.cells),
            _ => *out = None,
        }
        // Whoever has a `Ref` can drop it.
        mem.lets_go(|slot| !is_all || found.guards.contains(&slot));
        found.cells
    }
}

impl Memory {
    /// What a count was, and when that is what it is if nobody else made an `Rc` or dropped one
    /// since.
    pub(super) fn counted_before(&self, cx: &Symbols<'_>, slot: Slot) -> Option<(Var, Pred)> {
        let is_known = |slot: &Slot| match &self.shaken.counted {
            Some(all) if !all.since.contains(slot) => smt::not(all.when),
            _ => smt::truth(true),
        };
        let held = |slot| cx.force(&self.held(cx, &Loc::slot(slot))).word();
        let (mut was, mut known) = (held(slot)?, is_known(&slot));
        for other in self.shaken.missed.get(&slot).into_iter().flatten() {
            let are_one = match cx.alikeness(slot, *other) {
                Alikeness::Apart => continue,
                Alikeness::Whole => cx.are_one(slot, *other),
                Alikeness::Part => return None,
            };
            // It is as many as the other says, unless that missed something as well.
            known = smt::and(known, smt::implies(are_one, is_known(other)));
            match self.shaken.missed.contains_key(other) {
                true => known = smt::and(known, smt::not(are_one)),
                false => was = smt::ite(are_one, held(*other)?, was),
            }
        }
        (smt::truth_of(known) != Some(false)).then_some((was, known))
    }

    /// Whether nothing else than what this function did can have changed a count.
    fn is_counted_alone(&self, slot: Slot) -> bool {
        self.shaken.counted.as_ref().is_some_and(|all| all.alone.contains(&slot))
    }

    /// Whether something else can be in a cell by now than what was last seen there.
    pub(crate) fn is_stale(&self, cx: &Symbols<'_>, slot: Slot) -> bool {
        if self.shaken.since.contains(&slot) {
            return false;
        }
        match (cx.home(slot), self.shaken.by) {
            (Home::Anywhere(_) | Home::Round(_), _) | (_, By::Round) => true,
            (Home::Behind(n), By::Behind(m)) => n != m,
            (Home::Behind(_), by) => by != By::Nobody,
            // One that such code gave back can be one that it was given.
            (Home::Own, By::Others | By::Anybody) => cx.is_given_out(slot),
            (Home::Own, _) => false,
        }
    }

    /// Whether that is so of one of the places that this can be.
    pub(crate) fn is_any_stale(&self, cx: &Symbols<'_>, at: &Target) -> bool {
        at.cases().iter().any(|(_, loc)| self.is_stale(cx, loc.slot))
    }

    /// What is in a cell is known again.
    pub(crate) fn seen(&mut self, slot: Slot) {
        Rc::make_mut(&mut self.shaken).sees(slot);
    }

    /// Something was written in one of these cells, or in this part of what is there, and it was
    /// known what is in them.
    pub(crate) fn wrote_in(&mut self, cx: &Symbols<'_>, at: &Target) {
        let slots: Vec<Slot> = at.cases().iter().map(|(_, loc)| loc.slot).collect();
        let part = at.cases().first().map_or_else(Vec::new, |(_, loc)| loc.path.clone());
        let by = slots.iter().fold(By::Nobody, |by, slot| match cx.home(*slot) {
            Home::Own => by,
            Home::Behind(n) => by.or(By::Behind(n)),
            Home::Anywhere(_) => By::Anybody,
            Home::Round(_) => By::Round,
        });
        if by == By::Nobody && !slots.iter().any(|slot| cx.is_given_out(*slot)) {
            slots.iter().for_each(|slot| self.seen(*slot));
            return;
        }
        let missed = self.recount(cx, &slots);
        // What was known of the others is still known, or it is this now.
        let apart = |w: &Slot| !slots.iter().any(|s| s != w && cx.can_be_one(*s, *w));
        let mut since: BTreeSet<Slot> = slots.iter().copied().filter(apart).collect();
        let others = (0..cx.how_many_cells()).map(Slot::Cell);
        let others: Vec<Slot> =
            others.filter(|s| !slots.contains(s) && !self.is_stale(cx, *s)).collect();
        let mut freely = self.shaken.freely;
        let mut alike = Vec::new();
        for slot in others {
            let each = || slots.iter().map(|w| cx.alikeness(*w, slot));
            if each().any(|how| how == Alikeness::Part) {
                freely = false;
            } else if each().any(|how| how == Alikeness::Whole) {
                alike.push(slot);
            } else {
                since.insert(slot);
            }
        }
        if alike.len() > MAX_ALIKE {
            freely = false;
            alike.retain(|slot| !missed.contains_key(slot) && cx.is_count(*slot));
        }
        if since.len() < slots.len() {
            freely = false;
        } else {
            for slot in alike {
                // Those that somebody asked about have it already.
                let is_done = cx.is_count(slot) && !missed.contains_key(&slot);
                if is_done || self.wrote_in_one_of(cx, &slots, slot, &part).is_some() {
                    since.insert(slot);
                } else {
                    freely = false;
                }
            }
        }
        let Shaken { by: before, abroad, ours, counted, .. } = &*self.shaken;
        let (by, abroad, mut counted) = (before.or(by), *abroad, counted.clone());
        let ours = *ours || slots.iter().any(|slot| self.has_code_of_ours(cx, *slot));
        if let Some(all) = &mut counted {
            all.since.extend(&slots);
            all.alone.retain(|slot| !slots.contains(slot) && !missed.contains_key(slot));
        }
        let missed = missed.into_iter().filter(|(slot, _)| !since.contains(slot)).collect();
        self.shaken = Rc::new(Shaken { by, freely, since, abroad, ours, counted, missed });
    }

    /// Put in a cell what is in those `slots` by now that are the same, where one is. That is a
    /// `part` of what is in it, and the other parts are the same as they were, and so in both.
    fn wrote_in_one_of(
        &mut self,
        cx: &Symbols<'_>,
        slots: &[Slot],
        slot: Slot,
        part: &[Step],
    ) -> Option<()> {
        let place = |slot| part.iter().fold(Loc::slot(slot), |at, step| at.step(*step));
        let mut has = self.held(cx, &place(slot));
        for w in slots.iter().filter(|w| cx.can_be_one(**w, slot)) {
            has = cx.select(cx.are_one(*w, slot), &self.held(cx, &place(*w)), &has);
        }
        self.write(cx, &place(slot), has, || Value::Unknown).ok().map(drop)
    }

    /// One of these counts was written. Another one that can be the same is that many then, as
    /// far as somebody asked about it. The rest is what is missed of it.
    fn recount(&mut self, cx: &Symbols<'_>, slots: &[Slot]) -> BTreeMap<Slot, BTreeSet<Slot>> {
        let mut missed = self.shaken.missed.clone();
        missed.retain(|slot, _| !slots.contains(slot));
        if !slots.iter().any(|slot| cx.is_count(*slot)) {
            return missed;
        }
        let mut left = MAX_ALIKE;
        for slot in cx.count_slots().into_iter().filter(|slot| !slots.contains(slot)) {
            let how = || slots.iter().map(|w| cx.alikeness(*w, slot));
            if how().all(|how| how == Alikeness::Apart) {
                continue;
            }
            let is_whole = how().all(|how| how != Alikeness::Part);
            if is_whole && left > 0 && cx.is_asked_about(slot) {
                left -= 1;
                if self.wrote_in_one_of(cx, slots, slot, &[]).is_some() {
                    continue;
                }
            }
            missed.entry(slot).or_default().extend(slots);
        }
        missed
    }

    /// Code ran that nobody here has, and that is given nothing new. It is `free` to do what it
    /// likes, or somebody promises something of it.
    pub(crate) fn others_wrote(&mut self, cx: &Symbols<'_>, free: bool) {
        let shaken = Rc::make_mut(&mut self.shaken);
        shaken.freely = free && !shaken.by.is_any();
        shaken.by = shaken.by.or(By::Others);
        shaken.since.retain(|slot| cx.home(*slot) == Home::Own && !cx.is_given_out(*slot));
        shaken.counted.iter_mut().for_each(|all| all.alone.clear());
    }

    /// Whether every cell that may have changed since is one of which `head` says so.
    pub(crate) fn is_shaken_as(&self, cx: &Symbols<'_>, head: &Memory) -> bool {
        head.shaken.by.or(self.shaken.by) == head.shaken.by
            && (head.shaken.abroad || !self.shaken.abroad)
            && (head.shaken.ours || !self.shaken.ours)
            && match (&head.shaken.counted, &self.shaken.counted) {
                (_, None) => true,
                (None, _) => false,
                (Some(head), Some(now)) => {
                    (head.when == now.when || smt::truth_of(head.when) == Some(true))
                        && head.since.is_subset(&now.since)
                        && head.alone.is_subset(&now.alone)
                }
            }
            && head.shaken.since.iter().all(|slot| !self.is_stale(cx, *slot))
            && self.shaken.missed.iter().all(|(slot, now)| {
                head.shaken.missed.get(slot).is_some_and(|head| now.is_subset(head))
            })
    }

    /// Whether nothing was written since where a cell can be another one, by other code or in one.
    pub(crate) fn is_shaken_like(&self, before: &Memory) -> bool {
        Rc::ptr_eq(&self.shaken, &before.shaken) || self.shaken == before.shaken
    }

    /// Of which cells something is known in both. What is known of one round of a loop is not said
    /// of the others.
    pub(crate) fn both_shaken(
        cx: &Symbols<'_>,
        a: &Memory,
        b: &Memory,
        is_round: bool,
    ) -> Rc<Shaken> {
        if Rc::ptr_eq(&a.shaken, &b.shaken) || a.shaken == b.shaken {
            return a.shaken.clone();
        }
        let since = a.shaken.since.union(&b.shaken.since).copied();
        let since = since.filter(|slot| !a.is_stale(cx, *slot) && !b.is_stale(cx, *slot));
        let mut missed = a.shaken.missed.clone();
        for (slot, more) in &b.shaken.missed {
            missed.entry(*slot).or_default().extend(more);
        }
        // On one of the two ways it can be what it was.
        Rc::new(Shaken {
            missed,
            by: a.shaken.by.or(b.shaken.by),
            freely: false,
            since: since.collect(),
            abroad: a.shaken.abroad || b.shaken.abroad,
            ours: a.shaken.ours || b.shaken.ours,
            counted: match (&a.shaken.counted, &b.shaken.counted) {
                (None, None) => None,
                (Some(a), Some(b)) => Some(Recount {
                    when: match a.when == b.when {
                        true => a.when,
                        false if is_round => smt::truth(true),
                        false => smt::or(a.when, b.when),
                    },
                    since: &a.since & &b.since,
                    alone: &a.alone & &b.alone,
                }),
                (Some(one), None) | (None, Some(one)) => Some(Recount {
                    when: if is_round { smt::truth(true) } else { one.when },
                    since: one.since.clone(),
                    alone: BTreeSet::new(),
                }),
            },
        })
    }

    /// Others can have the address that a pointer is, and may write there.
    pub(crate) fn goes_abroad(&mut self, cx: &Symbols<'_>, at: &Target) {
        let leads = |loc: &Loc| {
            loc.grant != Grant::Read
                && !matches!(loc.slot, Slot::Nowhere(_))
                && !cx.is_frozen(loc.slot)
        };
        if at.cases().iter().any(|(_, loc)| leads(loc)) {
            self.all_abroad();
        }
    }

    /// The same, where it is not known which one it is.
    pub(crate) fn all_abroad(&mut self) {
        if !self.shaken.abroad {
            Rc::make_mut(&mut self.shaken).abroad = true;
        }
    }

    /// Whether a function in what others leave or give back can be one of the crate, which was put
    /// where they look.
    pub(crate) fn is_code_of_ours_out(&self) -> bool {
        self.shaken.ours
    }

    /// Others can look in every cell that they have a way to.
    fn gives_code(&mut self, cx: &Symbols<'_>) {
        if self.shaken.ours {
            return;
        }
        let mut cells = (0..cx.how_many_cells()).map(Slot::Cell);
        let is_open = |slot| !cx.is_ours(slot) && self.holds(&slot) && !self.is_stale(cx, slot);
        if cells.any(|slot| is_open(slot) && self.has_code_of_ours(cx, slot)) {
            Rc::make_mut(&mut self.shaken).ours = true;
        }
    }

    /// Whether there can be a function of the crate in a value of a type, or behind it. What is in
    /// a cell is looked at by itself.
    pub(super) fn is_ours(&self, cx: &Symbols<'_>, v: &Value, ty: &Ty) -> bool {
        self.is_code_of_ours(cx, v, ty, &mut { MAX_LOOKED })
    }

    fn has_code_of_ours(&self, cx: &Symbols<'_>, slot: Slot) -> bool {
        let has = self.held(cx, &Loc::slot(slot));
        cx.type_in(slot).is_none_or(|ty| self.is_ours(cx, &has, &ty))
    }

    /// Whether a value of a type has a function of the crate in it, or leads to one: there can be
    /// one, and it is not known to be one that somebody else brought along.
    fn is_code_of_ours(&self, cx: &Symbols<'_>, v: &Value, ty: &Ty, left: &mut u32) -> bool {
        if !cx.layouts.leads_to_code(ty) {
            return false;
        }
        let Some(less) = left.checked_sub(1) else { return true };
        *left = less;
        // Nobody looked at it yet.
        if let Value::Lazy(l) = v {
            if l.by.outside && l.either.is_none() && l.cell.get().is_none() {
                return false;
            }
        }
        let mut one = |v: &Value, ty: &Ty| self.is_code_of_ours(cx, v, ty, left);
        match (cx.layouts.shape(ty), cx.force(v)) {
            (_, Value::Brought(_) | Value::Owned(_, Owner::Own)) => false,
            // It is looked at by itself.
            (_, Value::Cell(_)) => false,
            (Shape::Pointer { to, .. }, Value::Ref(at) | Value::Ptr(at)) => {
                at.cases().iter().any(|(_, loc)| one(&self.held(cx, loc), &to))
            }
            (Shape::Box(to), Value::Boxed(v)) => one(&v, &to),
            (Shape::Record(def), Value::Record(_, parts)) => {
                parts.iter().zip(&def.fields).any(|(v, f)| one(v, &f.ty))
            }
            (Shape::Enum(def), Value::Enum(e)) => {
                let held = e.payload.iter().filter(|(k, _)| e.admits(**k));
                let mut held = held.filter_map(|(k, parts)| {
                    Some(parts.iter().zip(&def.variants.get(*k as usize)?.payload.fields))
                });
                held.any(|mut parts| parts.any(|(v, f)| one(v, &f.ty)))
            }
            (Shape::Vec(t) | Shape::Slice(t) | Shape::Array(t, _), Value::Seq(s)) => {
                match &*s.contents {
                    Contents::Base { rest, writes } => {
                        let is_others = match rest {
                            Rest::Nothing => true,
                            Rest::Origin(n) => cx.is_from_outside(*n),
                            _ => false,
                        };
                        !is_others || writes.iter().any(|(_, v)| one(v, &t))
                    }
                    _ => true,
                }
            }
            _ => true,
        }
    }

    /// The cells that who has a value can get at. `None` where that is not known.
    fn cells_in(&self, cx: &Symbols<'_>, v: &Value, depth: u32, out: &mut Found) -> Option<()> {
        out.left = out.left.checked_sub(1).filter(|_| depth <= MAX_DEPTH)?;
        let mut one = |v: &Value| self.cells_in(cx, v, depth, out);
        match v {
            Value::Word(..) | Value::Float(_) | Value::Bool(_) | Value::Tag(..) => Some(()),
            Value::Fn(_) | Value::Message(_) => Some(()),
            // What it leads to was there before, or was shown before.
            Value::Brought(_) => Some(()),
            // Nothing was put there since. There can still be cells there that nobody else had.
            Value::Lazy(l) if l.either.is_none() && l.cell.get().is_none() => {
                match l.by.home {
                    _ if !cx.layouts.reaches_a_cell(&l.ty) => Some(()),
                    Home::Own => self.cells_in(cx, &cx.force(v), depth + 1, out),
                    // Which ones these are is not known.
                    Home::Round(_) => None,
                    Home::Behind(_) | Home::Anywhere(_) => Some(()),
                }
            }
            Value::Lazy(_) => one(&cx.force(v)),
            Value::Cell(at) => {
                at.cases().iter().try_for_each(|(_, loc)| match out.cells.insert(loc.slot) {
                    true => self.cells_in(cx, &self.held(cx, loc), depth, out),
                    false => Some(()),
                })
            }
            Value::Ref(at) => at.cases().iter().try_for_each(|(_, loc)| one(&self.held(cx, loc))),
            Value::Guard(g) => {
                out.guards.extend(g.cell.cases().iter().map(|(_, loc)| loc.slot));
                self.cells_in(cx, &Value::Cell(g.cell.clone()), depth, out)?;
                self.cells_in(cx, &Value::Ref(g.value.clone()), depth, out)
            }
            Value::Owned(at, _) => one(&self.held_target(cx, at)),
            Value::Boxed(v) => one(v),
            Value::Held(_, v) => one(v),
            Value::Record(_, vs) | Value::Closure(_, vs) => vs.iter().try_for_each(one),
            Value::Enum(e) => {
                let held = e.payload.iter().filter(|(k, _)| e.admits(**k));
                held.flat_map(|(_, vs)| vs).try_for_each(one)
            }
            Value::Seq(s) if !cx.layouts.may_lead_to_a_cell(&s.elem) => Some(()),
            Value::Seq(s) => match &*s.contents {
                Contents::Base { rest: Rest::Origin(_) | Rest::Nothing, writes } => {
                    writes.iter().try_for_each(|(_, v)| one(v))
                }
                _ => None,
            },
            Value::Unknown | Value::Ptr(_) | Value::Iter(_) | Value::Sink(_) => None,
        }
    }
}

impl Machine<'_, '_> {
    /// Code runs that nobody here has, and it is given these. It is `free` to do what it likes, or
    /// somebody promises something of it.
    pub(super) fn others_run(&mut self, st: &mut State, given: &[Value], free: bool) {
        self.others_may_write(st);
        let found = self.cx.gives_out(&mut st.mem, given);
        st.mem.gives_code(self.cx);
        if self.cx.cells.borrow().is_empty() {
            return;
        }
        if self.cx.has_a_way_in(&st.mem) {
            self.unknown(WAY_IN);
        }
        let open = |slot: &Slot| !self.cx.is_ours(*slot);
        if self.cx.owns_what_is_pointed_at(&st.mem, open) {
            self.unknown(FREED);
        }
        self.others_may_drop(st);
        st.mem.others_wrote(self.cx, free);
        // What was made here only such code can write in that was given it.
        for slot in found.into_iter().filter(|slot| free && self.cx.home(*slot) == Home::Own) {
            let _ = self.looks_again(st, slot, true);
        }
    }

    /// The same as [`Memory::wrote_in`]. Another cell can be the same, and then what it had is
    /// gone as well.
    pub(super) fn wrote_in(&mut self, st: &mut State, at: &Target) {
        let all = at.cases();
        let is_other = |slot: &Slot| {
            let mut slots = all.iter().map(|(_, loc)| loc.slot);
            !slots.clone().any(|w| w == *slot) && slots.any(|w| self.cx.can_be_one(w, *slot))
        };
        if self.cx.owns_what_is_pointed_at(&st.mem, is_other) {
            self.unknown(FREED);
        }
        st.mem.wrote_in(self.cx, at);
    }

    /// The last `Rc` of something can be dropped where the function does not see it, if others can
    /// have one. What that owns is not certain to be there then.
    fn others_may_drop(&mut self, st: &mut State) {
        for slot in self.cx.shared_slots() {
            let held = |k| st.mem.held(self.cx, &Loc::slot(slot).step(Step::Field(k)));
            let is_ours = match self.cx.force(&held(0)) {
                Value::Cell(at) => at.cases().iter().all(|(_, loc)| self.cx.is_ours(loc.slot)),
                _ => false,
            };
            if !is_ours {
                let held = held(2);
                st.mem.free(self.cx, &held, None, smt::truth(true), false);
            }
        }
    }

    /// There are more or fewer `Rc`s of what these lead to where `when` holds, and it is not known
    /// of what. Such a thing can have an `Rc` of the function's own in it.
    pub(super) fn counts_change(&mut self, st: &mut State, of: &[Value], when: Pred) {
        self.cx.gives_out(&mut st.mem, of);
        if self.cx.owns_what_is_pointed_at(&st.mem, |slot| !self.cx.is_ours(*slot)) {
            self.unknown(FREED);
        }
        self.others_may_drop(st);
        let slots = (0..self.cx.how_many_cells()).map(Slot::Cell);
        let known = slots.filter(|slot| !st.mem.is_stale(self.cx, *slot));
        let (mut alone, same): (BTreeSet<Slot>, BTreeSet<Slot>) =
            known.partition(|slot| self.cx.is_count(*slot));
        let mut changed = when;
        if let Some(before) = &st.mem.shaken.counted {
            changed = smt::or(before.when, when);
            alone.extend(&before.alone);
        }
        st.mem.others_wrote(self.cx, false);
        same.into_iter().for_each(|slot| st.mem.seen(slot));
        let since = BTreeSet::new();
        Rc::make_mut(&mut st.mem.shaken).counted = Some(Recount { when: changed, since, alone });
    }

    /// Something runs that can write wherever others have the address of.
    pub(super) fn others_may_write(&mut self, st: &State) {
        if st.mem.shaken.abroad {
            self.unknown(ABROAD);
        }
    }

    /// The same as [`Self::look_in`] for each cell that these lead to, as far as they are known.
    pub(super) fn look_in_all(&mut self, st: &mut State, given: &[Value]) {
        if self.cx.cells.borrow().is_empty() {
            return;
        }
        let mut found = Found::new();
        for v in given {
            // Those that are not found stay as they are, which is not known.
            let _ = st.mem.cells_in(self.cx, v, 0, &mut found);
        }
        for slot in found.cells {
            let _ = self.look_in(st, &Target::At(Loc::slot(slot)));
        }
    }

    /// See to it that something is known of what is in a cell, if only that it is some value.
    pub(super) fn look_in(&mut self, st: &mut State, at: &Target) -> Option<()> {
        for (_, loc) in at.cases() {
            if !st.mem.is_stale(self.cx, loc.slot) {
                continue;
            }
            // What is lent stays as it is, and so does another one that is the same.
            for other in (0..self.cx.how_many_cells()).map(Slot::Cell) {
                if other != loc.slot
                    && smt::const_of(st.mem.lent(other)) != Some(0)
                    && st.mem.is_stale(self.cx, other)
                    && self.cx.can_be_one(other, loc.slot)
                {
                    self.looks_again(st, other, st.mem.is_left_freely(self.cx, other))?;
                }
            }
            self.looks_again(st, loc.slot, st.mem.is_left_freely(self.cx, loc.slot))?;
        }
        Some(())
    }

    /// Anything can be in a cell by now, but for what is known otherwise.
    fn looks_again(&mut self, st: &mut State, slot: Slot, free: bool) -> Option<()> {
        let others = (0..self.cx.how_many_cells()).map(Slot::Cell);
        let known = others.filter(|other| *other != slot && !st.mem.is_stale(self.cx, *other));
        let alike: Vec<(Slot, Alikeness)> = known
            .map(|other| (other, self.cx.alikeness(slot, other)))
            .filter(|(_, how)| *how != Alikeness::Apart)
            .collect();
        let is_whole = |(_, how): &(Slot, Alikeness)| *how == Alikeness::Whole;
        let is_simple = alike.len() <= MAX_ALIKE && alike.iter().all(is_whole);
        let outside = !st.mem.shaken.by.is_any() && !st.mem.is_code_of_ours_out();
        let was = match self.cx.is_count(slot) {
            true => st.mem.counted_before(self.cx, slot),
            false => None,
        };
        let mut has = self.cx.left_in(slot, outside, free && is_simple, was)?;
        let lent = st.mem.lent(slot);
        let is_lent = smt::not(smt::eq_const(lent, 0));
        if let (Value::Record(def, parts), true) = (&has, smt::truth_of(is_lent) != Some(false)) {
            let old = st.mem.held(self.cx, &Loc::slot(slot));
            let old = |k: u32| self.cx.force(&self.cx.part(&old, Step::Field(k)));
            let (is, was) = (self.cx.force(&parts[0]).word()?, old(0).word()?);
            let is_mut = smt::eq(lent, smt::all_ones(64));
            let more = smt::not(smt::slt(is, lent));
            let count = Value::Word(smt::ite(is_mut, was, is), Int::Isize);
            let value = self.cx.select(is_lent, &old(1), &parts[1]);
            has = Value::Record(def.clone(), vec![count, value]);
            st.assume(smt::implies(is_lent, smt::or(is_mut, more)));
        }
        if is_simple {
            for (other, _) in alike {
                let there = st.mem.held(self.cx, &Loc::slot(other));
                has = self.cx.select(self.cx.are_one(slot, other), &there, &has);
            }
        }
        if let (Some((was, is_known)), Value::Word(n, _)) = (was, &has) {
            if st.mem.is_counted_alone(slot) {
                st.assume(smt::implies(is_known, smt::eq(*n, was)));
            }
        }
        st.mem.set_cell(slot, has);
        st.mem.seen(slot);
        st.absorb(self.cx);
        Some(())
    }
}

/// The cells that a value leads to.
struct Found {
    cells: BTreeSet<Slot>,
    /// Those of which there is a `Ref` or a `RefMut` in it.
    guards: BTreeSet<Slot>,
    /// How many more values are looked at.
    left: u32,
}

impl Found {
    fn new() -> Found {
        Found { cells: BTreeSet::new(), guards: BTreeSet::new(), left: MAX_LOOKED }
    }
}

impl Memory {
    /// How many `Ref`s of a cell the function has, as in [`Slot::Lent`].
    fn lent(&self, slot: Slot) -> Var {
        let Slot::Cell(n) = slot else { return smt::word(0, 64) };
        self.there(Slot::Lent(n)).and_then(|v| v.word()).unwrap_or(smt::word(0, 64))
    }

    fn has_lent(&self) -> bool {
        self.lent_slots().any(|n| smt::const_of(self.lent(Slot::Cell(n))) != Some(0))
    }

    /// Say that there is none any more of the cells that this is true of.
    fn lets_go(&mut self, of: impl Fn(Slot) -> bool) {
        let gone: Vec<u32> = self.lent_slots().filter(|n| of(Slot::Cell(*n))).collect();
        for n in gone {
            self.set_cell(Slot::Lent(n), Value::usize(smt::word(0, 64)));
        }
    }

    /// The function gets a `Ref` or a `RefMut` of one of these cells, `when` that is so.
    pub(crate) fn lends(&mut self, at: &Target, when: Pred, mutable: bool) {
        self.counts_lent(at, when, |now| match mutable {
            true => smt::all_ones(64),
            false => smt::add(now, smt::word(1, 64)),
        });
    }

    /// It drops one.
    pub(crate) fn has_back(&mut self, at: &Target, mutable: bool) {
        self.counts_lent(at, smt::truth(true), |now| {
            let one_less = smt::sub(now, smt::word(1, 64));
            // It may have been let go before.
            let is_none = smt::eq_const(now, 0);
            let none = smt::word(0, 64);
            if mutable { none } else { smt::ite(is_none, none, one_less) }
        });
    }

    fn counts_lent(&mut self, at: &Target, when: Pred, by: impl Fn(Var) -> Var) {
        for (is, loc) in at.cases() {
            let Slot::Cell(n) = loc.slot else { continue };
            let now = self.lent(loc.slot);
            let then = smt::ite(smt::and(is, when), by(now), now);
            self.set_cell(Slot::Lent(n), Value::usize(then));
        }
    }

    /// Whether what was left in a cell can be anything, by whoever did it.
    fn is_left_freely(&self, cx: &Symbols<'_>, slot: Slot) -> bool {
        self.shaken.freely && matches!(cx.home(slot), Home::Behind(_))
    }
}

impl Symbols<'_> {
    /// Anything that can be in a cell, for one of which it is not known who wrote there.
    pub(crate) fn any_in(&self, mem: &Memory, slot: Slot) -> Option<Value> {
        self.left_in(slot, !mem.shaken.by.is_any() && !mem.is_code_of_ours_out(), false, None)
    }

    /// Any value in a cell that somebody left there: code from `outside`, or this. If it is not
    /// `free` to leave any, one that something is wrong for need not be one that there is.
    /// Where it says how many `Rc`s there are, there `was` as many before.
    fn left_in(
        &self,
        slot: Slot,
        outside: bool,
        free: bool,
        was: Option<(Var, Pred)>,
    ) -> Option<Value> {
        // There are as many `Rc`s as somebody made, and not any number.
        if let Some(is_weak) = self.tallies.borrow().get(&slot).map(|tally| tally.weak) {
            let which = counted_as(is_weak, self.cell_in(slot).is_some_and(|of| of.is_atomic()));
            return Some(self.any_count(which, "", was));
        }
        let label = self.cell_label(slot);
        let of = self.cell_in(slot)?;
        let which = match label.as_str() {
            "" => format!("a cell of `{}`", ty_label(&of.of)),
            label => format!("`{label}`"),
        };
        let guessed = if free { String::new() } else { GUESSED.to_string() };
        if !free {
            self.begins_to_guess();
        }
        let what = format!("{guessed}what is in {which} by then");
        let source = self.lets_loose.then(|| self.any_source());
        let by = Maker { outside, source, ..Maker::ANYWHERE };
        Some(self.any_content(&of, &what, &format!("{guessed}{which} by then"), by))
    }

    /// Any value in a cell, which a counterexample calls `label`. The cell itself is `which`.
    pub(crate) fn any_content(&self, of: &CellOf, label: &str, which: &str, by: Maker) -> Value {
        let has = self.any_at(&of.of, label, None, by);
        if !of.counts() {
            return has;
        }
        let is_mut = self.var(1, &format!("{which} is borrowed as mutable"), Show::Bool);
        let times = self.var(62, &format!("how often {which} is borrowed"), Show::Int(Int::U64));
        let times = smt::truncate(times, 64);
        // As it is counted, one `RefMut` is -1. To count up to 2^62 takes longer than any program
        // runs.
        let count = smt::ite(is_mut.eq_val(1), smt::bxor(times, smt::all_ones(64)), times);
        Value::tuple(vec![Value::Word(count, Int::Isize), has])
    }

    /// What a constant is where it is used. There a cell in it is another one each time.
    pub(crate) fn anew(&self, v: Value) -> Value {
        match self.cells.borrow().is_empty() || !v.owns() {
            true => v,
            false => Memory::default().whole(self, &v),
        }
    }

    /// The same value as another one: every cell in it is a new one, with what is in it now.
    pub(crate) fn cell_again(&self, mem: &Memory, at: &Target) -> Value {
        let Some((_, first)) = at.cases().first().copied() else { return Value::Unknown };
        let Some(of) = self.cell_in(first.slot) else { return Value::Unknown };
        let has = match mem.is_any_stale(self, at) {
            true => match self.any_in(mem, first.slot) {
                Some(any) => any,
                None => return Value::Unknown,
            },
            false => mem.whole(self, &mem.held_target(self, at)),
        };
        Value::Cell(Target::At(Loc::slot(self.made_cell(has, &of))))
    }
}
