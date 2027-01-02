//! What every place holds on one path.

use crate::mir::exec::cells::Shaken;
use crate::mir::exec::copies::Copies;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{
    Contents, EnumValue, Grant, Index, Loc, Owner, Rest, Seq, Slot, Step, Target, Text, Value,
    constant,
};
use crate::mir::parse::{Num, Ty};
use crate::smt::{self, Pred, Var};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// When what was in a place is not there any more.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Freed {
    pub(crate) surely: Pred,
    /// When it can be, with where it is.
    pub(crate) maybe: Pred,
}

impl Freed {
    pub(super) fn never() -> Freed {
        Freed { surely: smt::truth(false), maybe: smt::truth(false) }
    }

    pub(super) fn always() -> Freed {
        Freed { surely: smt::truth(true), maybe: smt::truth(true) }
    }

    /// The same where `when` holds.
    pub(crate) fn within(self, when: Pred) -> Freed {
        Freed { surely: smt::and(when, self.surely), maybe: smt::and(when, self.maybe) }
    }

    /// When nobody can tell.
    pub(crate) fn unsure(self) -> Pred {
        smt::and(self.maybe, smt::not(self.surely))
    }

    /// Where two things are so.
    pub(super) fn and(self, other: Freed) -> Freed {
        Freed {
            surely: smt::and(self.surely, other.surely),
            maybe: smt::and(self.maybe, other.maybe),
        }
    }

    /// The same where nobody can tell whether it is so.
    pub(super) fn at_most(self) -> Freed {
        Freed { surely: smt::truth(false), ..self }
    }

    pub(super) fn or(self, other: Freed) -> Freed {
        let either = |a, b| smt::or(a, b);
        Freed { surely: either(self.surely, other.surely), maybe: either(self.maybe, other.maybe) }
    }

    /// Whether nothing can be there.
    pub(super) fn is_all(self) -> bool {
        smt::truth_of(self.maybe) == Some(true)
    }
}

/// The store of one path. Cloning it is cheap: a path that forks shares every value
/// until one side writes it.
#[derive(Clone, Debug, Default)]
pub(crate) struct Memory {
    slots: BTreeMap<Slot, Rc<Value>>,
    /// What is not there any more.
    freed: Rc<BTreeMap<Slot, Freed>>,
    /// How many elements there is room for where those of a `Vec` are.
    room: Rc<BTreeMap<Slot, Var>>,
    /// The number of the `Vec` that has the elements at a place, when it is not the first.
    /// `unsafe` code can make another one of the same buffer, and each has a length.
    owner: Rc<BTreeMap<Slot, u32>>,
    /// The elements that a raw pointer put where those of a `Vec` are: from which one on, and
    /// how many. Some of them can be behind the last one. What the `Vec` does itself can
    /// overwrite those.
    spare: Rc<BTreeMap<Slot, Vec<(Var, Var)>>>,
    /// The variables that were in the place of another one of theirs, which is gone, by a
    /// number that no other has.
    lives: Rc<BTreeMap<Slot, u32>>,
    /// How often something may have left what a place has in it.
    left: Rc<BTreeMap<Slot, u32>>,
    /// How many of these times it was through a place that can stand for it, which is there still.
    own: Rc<BTreeMap<(Slot, Slot), u32>>,
    /// What was written to a place, the second one, through the first one that can stand for it.
    through: Rc<BTreeMap<(Slot, Slot), Rc<Value>>>,
    /// The numbers of the [`Source`]s that code which came from elsewhere can have kept references
    /// to.
    ///
    /// [`Source`]: crate::mir::exec::loose::Source
    pub(super) kept: Rc<BTreeSet<u32>>,
    /// What was last in the places that nothing is in any more, where that is one thing.
    last: Rc<BTreeMap<Slot, Rc<Value>>>,
    /// Which cells may have been written where they are another one.
    pub(super) shaken: Rc<Shaken>,
    /// What `unsafe` code made copies of.
    pub(super) copies: Rc<Copies>,
}

/// Why a write could not be carried out.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Lost;

/// Whether a step only says that something was written, of what has a place of its own. In a
/// `MaybeUninit` there is what was put there.
fn is_there_already(v: &Value, step: Step) -> bool {
    step == Step::Written && matches!(v, Value::Owned(..))
}

impl Memory {
    /// Whether nothing was written since one of the two was the other.
    pub(crate) fn is(&self, other: &Memory) -> bool {
        // The slots are in order.
        self.freed == other.freed
            && self.room == other.room
            && self.owner == other.owner
            && self.spare == other.spare
            && self.lives == other.lives
            && self.left == other.left
            && self.own == other.own
            && self.kept == other.kept
            && self.shaken == other.shaken
            && self.copies == other.copies
            && self.slots.len() == other.slots.len()
            && self
                .slots
                .iter()
                .zip(&other.slots)
                .all(|((a, v), (b, w))| a == b && Rc::ptr_eq(v, w))
    }

    /// The value at a place. [`Value::Unknown`] when nothing wrote it, or when a part
    /// was asked of a value that has no such part.
    ///
    /// It is for looking at. What is put in another place is what [`Memory::held`] gives.
    pub(crate) fn read(&self, cx: &Symbols<'_>, loc: &Loc) -> Value {
        settle(cx, self.opened(cx, self.held(cx, loc)))
    }

    /// What is at a place. It can own something that is in a place of its own.
    pub(crate) fn held(&self, cx: &Symbols<'_>, loc: &Loc) -> Value {
        let mut v = self.root(cx, loc.slot);
        for (i, step) in loc.path.iter().enumerate() {
            if is_there_already(&v, *step) {
                continue;
            }
            if let Value::Owned(at, owner) = &v {
                let to = at.inside(*owner, &loc.path[i..]).filter(|_| self.has(at, *owner));
                return to.map_or(Value::Unknown, |to| self.held_target(cx, &to));
            }
            v = cx.part(&v, *step);
        }
        cx.force(&v)
    }

    /// What was last at a place where nothing is any more.
    pub(super) fn last_at(&self, cx: &Symbols<'_>, loc: &Loc) -> Option<Value> {
        let root = (**self.last.get(&loc.slot)?).clone();
        Some(cx.force(&loc.path.iter().fold(root, |v, step| cx.part(&v, *step))))
    }

    /// What is at each place on the way to one, from the variable on.
    pub(crate) fn on_the_way(&self, cx: &Symbols<'_>, loc: &Loc) -> Vec<Value> {
        let mut out = Vec::with_capacity(loc.path.len());
        let mut v = self.root(cx, loc.slot);
        for (i, step) in loc.path.iter().enumerate() {
            let next = match &v {
                v if is_there_already(v, *step) => v.clone(),
                Value::Owned(at, owner) => {
                    let to = at.inside(*owner, &loc.path[i..=i]);
                    let to = to.filter(|_| self.has(at, *owner));
                    to.map_or(Value::Unknown, |to| self.held_target(cx, &to))
                }
                v => cx.part(v, *step),
            };
            out.push(cx.force(&std::mem::replace(&mut v, next)));
        }
        out
    }

    /// What is at a place, to be put in another one.
    ///
    /// An input that nothing is known of but its type stays one, since that much says that
    /// there is something in it.
    pub(crate) fn moved(&self, cx: &Symbols<'_>, t: &Target) -> Value {
        match self.held_target(cx, t) {
            Value::Unknown => self.unread(cx, t).unwrap_or(Value::Unknown),
            v => settle(cx, v),
        }
    }

    /// The input at a place, as long as nothing has looked at it.
    pub(crate) fn unread(&self, cx: &Symbols<'_>, t: &Target) -> Option<Value> {
        let Target::At(loc) = t.there() else { return None };
        let mut v = self.root(cx, loc.slot);
        for (i, step) in loc.path.iter().enumerate() {
            if is_there_already(&v, *step) {
                continue;
            }
            if let Value::Owned(at, owner) = &v {
                let to = at.inside(*owner, &loc.path[i..]).filter(|_| self.has(at, *owner));
                return self.unread(cx, &to?);
            }
            v = cx.part(&v, *step);
        }
        matches!(v, Value::Lazy(_)).then_some(v)
    }

    /// What was written to a slot on this path.
    pub(super) fn there(&self, slot: Slot) -> Option<&Value> {
        self.slots.get(&slot).map(|v| &**v)
    }

    /// The same, to ask later whether it [`still_has`](Memory::still_has) that.
    pub(super) fn what_is_at(&self, slot: Slot) -> Option<Rc<Value>> {
        self.slots.get(&slot).cloned()
    }

    /// Whether nothing else was written to a slot since this was there.
    pub(super) fn still_has(&self, slot: Slot, was: &Option<Rc<Value>>) -> bool {
        match (self.slots.get(&slot), was) {
            (Some(now), Some(was)) => Rc::ptr_eq(now, was) || now == was,
            (now, was) => now.is_none() && was.is_none(),
        }
    }

    /// The same, but for what was written through `by`, which can stand for the slot.
    pub(super) fn has_from(&self, by: Slot, slot: Slot) -> bool {
        self.through.get(&(by, slot)).is_some_and(|v| self.still_has(slot, &Some(v.clone())))
    }

    /// What is in a slot by now was written there through `by`.
    pub(super) fn is_from(&mut self, by: Slot, slot: Slot) {
        if let Some(v) = self.what_is_at(slot) {
            Rc::make_mut(&mut self.through).insert((by, slot), v);
        }
    }

    /// The cells of which the function has, or had, a `Ref`.
    pub(super) fn lent_slots(&self) -> impl Iterator<Item = u32> + '_ {
        self.slots.keys().filter_map(|s| match s {
            Slot::Lent(n) => Some(*n),
            _ => None,
        })
    }

    /// Say what is in a cell.
    pub(super) fn set_cell(&mut self, slot: Slot, has: Value) {
        self.slots.insert(slot, Rc::new(has));
    }

    pub(super) fn root(&self, cx: &Symbols<'_>, slot: Slot) -> Value {
        match self.slots.get(&slot) {
            Some(v) => (**v).clone(),
            None => cx.at_entry(slot).unwrap_or(Value::Unknown),
        }
    }

    pub(crate) fn held_target(&self, cx: &Symbols<'_>, t: &Target) -> Value {
        match t.there() {
            Target::At(loc) => self.held(cx, loc),
            Target::Either(c, a, b) => {
                cx.select(*c, &self.held_target(cx, a), &self.held_target(cx, b))
            }
        }
    }

    /// A `Box` with what it owns, a `Vec` with its elements, and anything else as it is.
    pub(crate) fn opened(&self, cx: &Symbols<'_>, v: Value) -> Value {
        match v {
            Value::Owned(at, Owner::Box) => Value::Boxed(Rc::new(self.held_target(cx, &at))),
            Value::Owned(at, Owner::Own) => self.held_target(cx, &at),
            Value::Owned(at, owner) if !self.has(&at, owner) => Value::Unknown,
            Value::Owned(at, Owner::Vec(_)) => match self.held_target(cx, &at) {
                Value::Seq(s) => Value::Seq(Seq { growable: true, room: self.room_of(&at), ..s }),
                _ => Value::Unknown,
            },
            v => cx.force(&v),
        }
    }

    /// The same value with everything it owns in it, which is what a clone of it is.
    pub(crate) fn whole(&self, cx: &Symbols<'_>, v: &Value) -> Value {
        self.with_all_in_it(cx, v, false)
    }

    /// The same value with everything it owns in it, but for what is known by its name only.
    pub(crate) fn same_whole(&self, cx: &Symbols<'_>, v: &Value) -> Value {
        self.with_all_in_it(cx, v, true)
    }

    fn with_all_in_it(&self, cx: &Symbols<'_>, v: &Value, keeps_names: bool) -> Value {
        let one = |v: &Value| self.with_all_in_it(cx, v, keeps_names);
        let each = |vs: &[Value]| vs.iter().map(one).collect();
        match v {
            Value::Owned(_, Owner::Own) if keeps_names => v.clone(),
            Value::Owned(..) => one(&self.opened(cx, v.clone())),
            Value::Cell(at) => cx.cell_again(self, at),
            Value::Boxed(v) => Value::Boxed(Rc::new(one(v))),
            Value::Held(written, v) => Value::Held(*written, Box::new(one(v))),
            Value::Record(def, vs) => Value::Record(def.clone(), each(vs)),
            Value::Closure(ty, vs) => Value::Closure(ty.clone(), each(vs)),
            Value::Enum(e) => {
                let payload = e.payload.iter().map(|(k, vs)| (*k, each(vs))).collect();
                Value::Enum(EnumValue { payload, ..e.clone() })
            }
            Value::Seq(s) if s.owns() => {
                let contents = s.contents.map(&mut |v| one(v));
                Value::Seq(Seq { contents, ..s.clone() })
            }
            v => v.clone(),
        }
    }

    /// Give what is at a place a place of its own on the heap, and leave a pointer to it.
    pub(super) fn spill(
        &mut self,
        cx: &Symbols<'_>,
        loc: &Loc,
        held: Value,
        owner: Owner,
    ) -> Option<Target> {
        let slot = cx.new_heap();
        if self.copies.is_doubted(owner) {
            self.forget_heap(slot);
        }
        cx.was_in.borrow_mut().insert(slot, loc.slot);
        if cx.is_alone(loc.slot) {
            cx.alone.borrow_mut().insert(slot);
        }
        if cx.frozen.borrow().contains(&loc.slot) {
            cx.frozen.borrow_mut().insert(slot);
        }
        let to = Target::At(Loc::slot(slot));
        // What the program sees there stays as it is.
        self.replace(cx, loc, Value::Owned(to.clone(), owner), || Value::Unknown).ok()?;
        if let (Value::Seq(s), Owner::Vec(_)) = (&held, owner) {
            Rc::make_mut(&mut self.room).insert(slot, s.room.unwrap_or_else(|| cx.room_for(s)));
        }
        self.slots.insert(
            slot,
            Rc::new(match held {
                // A buffer does not grow. The `Vec` gets another one.
                Value::Seq(s) if owner != Owner::Box => {
                    Value::Seq(Seq { growable: false, room: None, ..s })
                }
                held => held,
            }),
        );
        Some(to)
    }

    /// The place that a raw pointer to `at` points at, which stays that one when what owns
    /// it is moved. `elements` is for a pointer to the elements of what is at the place.
    pub(crate) fn pointed(&mut self, cx: &Symbols<'_>, at: &Target, elements: bool) -> Target {
        at.map(&mut |loc| self.pointed_at(cx, loc, elements))
    }

    fn pointed_at(&mut self, cx: &Symbols<'_>, loc: &Loc, elements: bool) -> Target {
        for i in 0..=loc.path.len() {
            let mut owner = match loc.path.get(i) {
                Some(Step::Unbox) => Owner::Box,
                Some(Step::Elem(_) | Step::Window(..) | Step::Cursor(_)) => Owner::Vec(0),
                None if elements => Owner::Vec(0),
                _ => continue,
            };
            let place = loc.before(i);
            let to = match (self.held(cx, &place), owner) {
                (Value::Owned(to, have), _) if (have == Owner::Box) == (owner == Owner::Box) => {
                    owner = have;
                    self.has(&to, have).then_some(to)
                }
                (Value::Boxed(v), Owner::Box) => {
                    self.spill(cx, &place, Rc::unwrap_or_clone(v), owner)
                }
                (Value::Seq(s), Owner::Vec(_)) if s.growable => {
                    self.spill(cx, &place, Value::Seq(s), owner)
                }
                _ => continue,
            };
            let inside = to.and_then(|to| to.inside(owner, &loc.path[i..]));
            // Where there is no place to point at, nothing can be read there.
            return match inside {
                Some(to) => self.pointed(cx, &to.granted(loc.grant), elements),
                None => Target::At(self.nowhere(cx)),
            };
        }
        Target::At(loc.clone())
    }

    /// A place on the heap that nothing is in.
    fn nowhere(&mut self, cx: &Symbols<'_>) -> Loc {
        let slot = cx.new_heap();
        self.end(slot, smt::truth(true), false);
        Loc::slot(slot)
    }

    /// Give each `Box` in a value a place of its own, so that a copy of the value owns the
    /// same. `None` where one of them cannot be named.
    pub(crate) fn shared(&mut self, cx: &Symbols<'_>, loc: &Loc) -> Option<Value> {
        let held = self.held(cx, loc);
        let mut boxes = Vec::new();
        owners_in(cx, &held, loc, false, &mut boxes)?;
        if boxes.is_empty() {
            return Some(held);
        }
        for at in boxes {
            let Value::Boxed(v) = self.held(cx, &at) else { return None };
            self.spill(cx, &at, Rc::unwrap_or_clone(v), Owner::Box)?;
        }
        Some(self.held(cx, loc))
    }

    /// Give each `Box` and each `Vec` in a value a place of its own.
    pub(crate) fn placed(&mut self, cx: &Symbols<'_>, loc: &Loc) -> Option<()> {
        let mut all = Vec::new();
        owners_in(cx, &self.held(cx, loc), loc, true, &mut all)?;
        for at in all {
            match self.held(cx, &at) {
                Value::Boxed(v) => self.spill(cx, &at, Rc::unwrap_or_clone(v), Owner::Box)?,
                v @ Value::Seq(_) => self.spill(cx, &at, v, Owner::Vec(0))?,
                _ => return None,
            };
        }
        Some(())
    }

    /// What is at a place, for another one that owns the same from now on. A `Vec` that is
    /// left has a length of its own, of which nothing is known any more.
    pub(crate) fn handed_over(&mut self, cx: &Symbols<'_>, loc: &Loc) -> Option<Value> {
        self.placed(cx, loc)?;
        let held = self.held(cx, loc);
        Some(self.taken_over(&held))
    }

    fn taken_over(&mut self, v: &Value) -> Value {
        if let Value::Owned(at, owner @ Owner::Vec(_)) = v {
            let owner = if self.has(at, *owner) { self.another_owner(at) } else { *owner };
            return Value::Owned(at.clone(), owner);
        }
        let mut each = |vs: &[Value]| vs.iter().map(|v| self.taken_over(v)).collect::<Vec<_>>();
        match v {
            Value::Record(def, vs) => Value::Record(def.clone(), each(vs)),
            Value::Closure(ty, vs) => Value::Closure(ty.clone(), each(vs)),
            Value::Enum(e) => {
                let payload = e.payload.iter().map(|(k, vs)| (*k, each(vs))).collect();
                Value::Enum(EnumValue { payload, ..e.clone() })
            }
            Value::Seq(s) if s.owns() => {
                let contents = s.contents.map(&mut |v| self.taken_over(v));
                Value::Seq(Seq { contents, ..s.clone() })
            }
            v => v.clone(),
        }
    }

    /// The next `Vec` that has the elements at a place. None that had them before does.
    pub(crate) fn another_owner(&mut self, at: &Target) -> Owner {
        let mut next = 0;
        at.each(&mut |loc| next = next.max(self.owner.get(&loc.slot).copied().unwrap_or(0) + 1));
        let all = Rc::make_mut(&mut self.owner);
        at.each(&mut |loc| {
            all.insert(loc.slot, next);
        });
        Owner::Vec(next)
    }

    /// Whether what a value owns is at a place still, as this owner has it.
    fn has(&self, at: &Target, owner: Owner) -> bool {
        let Owner::Vec(n) = owner else { return true };
        let mut has = true;
        at.each(&mut |loc| has &= self.owner.get(&loc.slot).copied().unwrap_or(0) == n);
        has
    }

    /// Free what a `Box` is in, and not what is in it.
    pub(crate) fn free_the_box(&mut self, cx: &Symbols<'_>, v: &Value) {
        match v {
            _ if cx.heaps.get() == 0 => {}
            Value::Boxed(_) => {}
            Value::Owned(at, _) => {
                for (case, loc) in at.cases() {
                    if cx.frozen.borrow().contains(&loc.slot) {
                        cx.thawed.set(true);
                    }
                    if matches!(loc.slot, Slot::Heap(_)) && loc.path.is_empty() {
                        self.end(loc.slot, case, true);
                    }
                }
            }
            _ => self.free_anything(cx, smt::truth(true)),
        }
    }

    /// Free something of which nothing is known. So nothing that is on the heap is certain to be
    /// there from now on.
    pub(crate) fn free_anything(&mut self, cx: &Symbols<'_>, when: Pred) {
        for slot in (1..=cx.heaps.get()).map(Slot::Heap) {
            if cx.frozen.borrow().contains(&slot) {
                cx.thawed.set(true);
            }
            self.end(slot, when, false);
        }
    }

    /// The closure that an iterator or a function of the library has for itself. One that changes
    /// what it holds is in a place, and a reference that somebody gave can lead to such a one too.
    pub(crate) fn of_its_own(
        &self,
        cx: &Symbols<'_>,
        f: &Value,
        certain: bool,
    ) -> Option<(Value, bool)> {
        match cx.force(f) {
            f @ (Value::Closure(..) | Value::Boxed(_)) => Some((f, certain)),
            Value::Ref(Target::At(at)) if matches!(at.slot, Slot::Outside(_)) => {
                let is_whole = at.path.is_empty();
                let f = is_whole.then(|| self.held(cx, &at))?;
                matches!(f, Value::Closure(..)).then_some((f, false))
            }
            _ => None,
        }
    }

    /// Whether something was freed that was not `before`.
    pub(crate) fn freed_since(&self, before: &Memory) -> bool {
        self.freed != before.freed
    }

    pub(crate) fn read_target(&self, cx: &Symbols<'_>, t: &Target) -> Value {
        match t.there() {
            Target::At(loc) => self.read(cx, loc),
            Target::Either(c, a, b) => {
                cx.select(*c, &self.read_target(cx, a), &self.read_target(cx, b))
            }
        }
    }

    /// Replace the value at a place, and with it every part of it.
    ///
    /// `shape` is what the slot starts as when nothing has been written to it yet.
    /// `Err` when the place is inside a value nothing is known about: the write
    /// happened, but there is nowhere to record it, so the caller must not go on as
    /// if it had not.
    pub(crate) fn write(
        &mut self,
        cx: &Symbols<'_>,
        loc: &Loc,
        value: Value,
        shape: impl FnOnce() -> Value,
    ) -> Result<(), Lost> {
        if loc.grant != Grant::Write || cx.frozen.borrow().contains(&loc.slot) {
            cx.thawed.set(true);
        }
        cx.notes_gaps(loc.slot, &value);
        self.is_back(loc);
        self.replace(cx, loc, value, shape)?;
        self.written_as_lent(cx, loc.slot)
    }

    pub(super) fn replace(
        &mut self,
        cx: &Symbols<'_>,
        loc: &Loc,
        value: Value,
        shape: impl FnOnce() -> Value,
    ) -> Result<(), Lost> {
        if cx.heaps.get() > 0 {
            if let Some(to) = self.owned_on_the_way(cx, loc) {
                return self.put(cx, &to?, value);
            }
        }
        if matches!(loc.slot, Slot::Heap(_) | Slot::Nowhere(_))
            && !self.slots.contains_key(&loc.slot)
        {
            return Err(Lost);
        }
        let slot = self
            .slots
            .entry(loc.slot)
            .or_insert_with(|| Rc::new(cx.at_entry(loc.slot).unwrap_or_else(shape)));
        update(cx, Rc::make_mut(slot), &loc.path, value)
    }

    /// The place on the heap that a path leads to, from the first value on it that owns one.
    pub(super) fn owned_on_the_way(
        &self,
        cx: &Symbols<'_>,
        loc: &Loc,
    ) -> Option<Result<Target, Lost>> {
        let mut v = self.root(cx, loc.slot);
        for (i, step) in loc.path.iter().enumerate() {
            if is_there_already(&v, *step) {
                continue;
            }
            if let Value::Owned(at, owner) = v {
                let to = at.inside(owner, &loc.path[i..]).filter(|_| self.has(&at, owner));
                return Some(to.ok_or(Lost));
            }
            v = cx.part(&v, *step);
        }
        None
    }

    /// Put a value in a place. When that can be one of several, each keeps what it has under the
    /// condition that it is not the one.
    ///
    /// They can be the same, as two elements, and one can be in another one, as the end of a list
    /// is. So what one of them has is looked at when those before it are written, or it would
    /// undo that. What is further in is first, for it is found where it was as long as nobody
    /// wrote over what is around it.
    pub(crate) fn put(&mut self, cx: &Symbols<'_>, t: &Target, value: Value) -> Result<(), Lost> {
        let mut cases = t.cases_there();
        if let [(_, loc)] = cases[..] {
            return self.write(cx, loc, value, || Value::Unknown);
        }
        cases.sort_by_key(|(_, loc)| Reverse(loc.path.len()));
        for (is, loc) in cases {
            let old = self.held(cx, loc);
            self.write(cx, loc, cx.select(is, &value, &old), || Value::Unknown)?;
        }
        Ok(())
    }

    /// Put a value in a place whose old value is gone: the buffer of the `Vec` that was
    /// there, if it was one, is not the one of the new value.
    pub(crate) fn write_target(
        &mut self,
        cx: &Symbols<'_>,
        t: &Target,
        value: Value,
    ) -> Result<(), Lost> {
        if cx.heaps.get() > 0 {
            if let v @ Value::Owned(..) = self.held_target(cx, t) {
                // What the elements own can be in the new value too.
                self.free_one(&v, true);
            }
        }
        self.put(cx, t, value)
    }

    /// Put the elements of a `Vec` in another buffer, or leave them where they are.
    pub(crate) fn may_move(&mut self, cx: &Symbols<'_>, t: &Target, s: Seq) -> Result<(), Lost> {
        self.free_one(&self.held_target(cx, t), false);
        self.put(cx, t, Value::Seq(s))
    }

    fn free_one(&mut self, v: &Value, certain: bool) {
        let Value::Owned(at, Owner::Box | Owner::Vec(_)) = v else { return };
        for (case, loc) in at.cases() {
            if matches!(loc.slot, Slot::Heap(_)) {
                self.end(loc.slot, case, certain);
            }
        }
    }

    /// Nothing is at a place on the heap from now on, where `when` holds.
    fn end(&mut self, slot: Slot, when: Pred, certain: bool) {
        let surely = if certain { when } else { smt::truth(false) };
        self.ends(slot, Freed { surely, maybe: when });
    }

    pub(super) fn ends(&mut self, slot: Slot, freed: Freed) {
        let now = self.freed(slot).or(freed);
        if now.is_all() {
            if let Some(last) = self.slots.remove(&slot) {
                Rc::make_mut(&mut self.last).insert(slot, last);
            }
        }
        if now != Freed::never() {
            Rc::make_mut(&mut self.freed).insert(slot, now);
        }
    }

    /// Put other elements where those of a sequence are, in the same buffer.
    pub(crate) fn refill(&mut self, cx: &Symbols<'_>, t: &Target, s: Seq) -> Result<(), Lost> {
        match self.held_target(cx, t) {
            Value::Owned(to, owner @ Owner::Vec(_)) => {
                if !self.has(&to, owner) {
                    return Err(Lost);
                }
                to.each(&mut |loc| self.overwrite_spare(loc.slot));
                self.put(cx, &to, Value::Seq(Seq { growable: false, room: None, ..s }))
            }
            _ => self.put(cx, t, Value::Seq(s)),
        }
    }

    /// Take away the last elements of a `Vec`. What was there stays there.
    pub(crate) fn shorten(&mut self, cx: &Symbols<'_>, t: &Target, s: Seq) -> Result<(), Lost> {
        let Value::Owned(to, owner @ Owner::Vec(_)) = self.held_target(cx, t) else {
            return self.put(cx, t, Value::Seq(s));
        };
        if !self.has(&to, owner) {
            return Err(Lost);
        }
        if let Target::At(Loc { slot, .. }) = to {
            match self.held(cx, &Loc::slot(slot)) {
                // What is taken out owns what is still there as well.
                Value::Seq(had) if cx.layouts.owns_heap(&had.elem) => self.overwrite_spare(slot),
                Value::Seq(had) => self.note_spare(slot, smt::word(0, 64), had.len),
                _ => {}
            }
        }
        self.put(cx, &to, Value::Seq(Seq { growable: false, room: None, ..s }))
    }

    /// How many elements fit where those of a `Vec` are. `None` for any other place.
    pub(crate) fn room(&self, slot: Slot) -> Option<Var> {
        self.room.get(&slot).copied()
    }

    /// The same for a place that can be one of two.
    fn room_of(&self, at: &Target) -> Option<Var> {
        match at {
            Target::At(loc) => self.room(loc.slot),
            Target::Either(c, a, b) => Some(smt::ite(*c, self.room_of(a)?, self.room_of(b)?)),
        }
    }

    /// Note that a raw pointer put elements where those of a `Vec` are.
    pub(crate) fn note_spare(&mut self, slot: Slot, from: Var, n: Var) {
        Rc::make_mut(&mut self.spare).entry(slot).or_default().push((from, n));
    }

    /// The elements that raw pointers put where those of a `Vec` are.
    pub(crate) fn spare(&self, slot: Slot) -> &[(Var, Var)] {
        self.spare.get(&slot).map_or(&[], Vec::as_slice)
    }

    /// Where it is not known any more later that they are there.
    pub(crate) fn spare_lost_in(&self, later: &Memory) -> Vec<Slot> {
        if Rc::ptr_eq(&self.spare, &later.spare) {
            return Vec::new();
        }
        let lost = |(slot, had): &(&Slot, &Vec<(Var, Var)>)| {
            let has = later.spare(**slot);
            had.iter().any(|r| !has.contains(r))
        };
        self.spare.iter().filter(lost).map(|(slot, _)| *slot).collect()
    }

    pub(crate) fn overwrite_spare(&mut self, slot: Slot) {
        if self.spare.contains_key(&slot) {
            Rc::make_mut(&mut self.spare).remove(&slot);
        }
    }

    /// A new place on the heap with something in it.
    pub(crate) fn allocate(&mut self, cx: &Symbols<'_>, held: Value) -> Slot {
        let slot = cx.new_heap();
        cx.alone.borrow_mut().insert(slot);
        self.slots.insert(slot, Rc::new(held));
        slot
    }

    /// A variable is gone, and with it what a raw pointer to it led to. The next one in its
    /// place is another one.
    pub(crate) fn bury(&mut self, cx: &Symbols<'_>, slot: Slot) {
        let last = self.slots.remove(&slot);
        if !cx.exposed.borrow().contains(&slot) && !cx.borrowed.borrow().contains(&slot) {
            return;
        }
        let grave = cx.new_heap();
        if let Slot::Heap(n) = grave {
            Rc::make_mut(&mut self.lives).insert(slot, n);
        }
        let mut found = false;
        let mut moved = Vec::new();
        for (at, held) in &self.slots {
            if let Some(new) = led_elsewhere(held, slot, grave) {
                moved.push((*at, Rc::new(new)));
                found = true;
            }
        }
        self.slots.extend(moved);
        if found {
            self.end(grave, smt::truth(true), true);
            if let Some(last) = last {
                Rc::make_mut(&mut self.last).insert(grave, last);
            }
        }
    }

    /// Let each reference that leads through a box or a `Vec` in one of these places lead to where
    /// what that owns is, for it is there when the place has it no more. A place is a slot and how
    /// many owners are on the way to it. `others` are values that are nowhere yet. One that leads
    /// through an owner in a slot which `may` be meant leads to where nothing may be.
    pub(super) fn repoint(
        &mut self,
        cx: &Symbols<'_>,
        places: &BTreeSet<(Slot, usize)>,
        may: &dyn Fn(Slot) -> bool,
        others: &mut [Value],
    ) {
        let is_past = |loc: &Loc| {
            let way = self.owners_on(cx, loc);
            let is = |(slot, n): &(Slot, usize)| {
                let mut of_it = places.iter().filter(|(at, _)| slot == at).peekable();
                match of_it.peek() {
                    Some(_) => of_it.any(|(_, own)| n > own).then_some(true),
                    None => (*n > 0 && may(*slot)).then_some(false),
                }
            };
            way.iter().filter_map(is).max()
        };
        let (mut all, mut none): (Vec<(Loc, bool)>, Vec<Loc>) = (Vec::new(), Vec::new());
        let mut find = |v: &Value| {
            led(v, &mut |loc, is_raw| {
                // What a raw pointer leads to has a place of its own since that was made, but for
                // those of rustc to what a box has.
                let is_new = !all.iter().any(|(at, _)| at == loc) && !none.contains(loc);
                if !is_raw && !loc.path.is_empty() && is_new {
                    match is_past(loc) {
                        Some(sure) => all.push((loc.clone(), sure)),
                        None => none.push(loc.clone()),
                    }
                }
                Target::At(loc.clone())
            });
        };
        self.slots.values().for_each(|v| find(v));
        others.iter().for_each(find);
        let mut new = Vec::new();
        for (loc, sure) in all {
            let to = match sure {
                true => self.pointed_at(cx, &loc, false),
                false => {
                    let at = self.nowhere(cx);
                    cx.let_loose.borrow_mut().insert(at.slot);
                    Target::At(at)
                }
            };
            if to != Target::At(loc.clone()) {
                new.push((loc, to));
            }
        }
        if new.is_empty() {
            return;
        }
        let mut is_led = false;
        let mut to = |loc: &Loc, _: bool| {
            let to = new.iter().find(|(from, _)| from == loc).map(|(_, to)| to.clone());
            is_led |= to.is_some();
            to.unwrap_or_else(|| Target::At(loc.clone()))
        };
        for v in self.slots.values_mut() {
            let now = led(v, &mut to);
            if now != **v {
                *v = Rc::new(now);
            }
        }
        others.iter_mut().for_each(|v| *v = led(v, &mut to));
        if is_led {
            // An iterator over them is one that nothing is known of.
            cx.loosened.set(true);
        }
    }

    /// The slots on the way to a place, each with how many owners what is there goes through from
    /// there on. The last ones are where it is.
    pub(super) fn owners_on(&self, cx: &Symbols<'_>, loc: &Loc) -> Vec<(Slot, usize)> {
        let mut n = 0;
        let mut next = self.root(cx, loc.slot);
        for (i, step) in loc.path.iter().enumerate() {
            let v = cx.force(&next);
            next = cx.part(&v, *step);
            if !matches!(step, Step::Unbox | Step::Elem(_) | Step::Window(..) | Step::Cursor(_)) {
                continue;
            }
            match v {
                Value::Owned(at, owner) => {
                    let to = at.inside(owner, &loc.path[i..]);
                    let mut all = vec![(loc.slot, n + 1)];
                    to.iter().for_each(|to| {
                        to.each(&mut |loc| {
                            let rest = self.owners_on(cx, loc);
                            all[0].1 = all[0].1.max(n + 1 + rest[0].1);
                            all.extend(rest);
                        });
                    });
                    return all;
                }
                Value::Seq(s) if !s.growable => {}
                _ => n += 1,
            }
        }
        vec![(loc.slot, n)]
    }

    /// How often something may have left what a place has in it, but for the times that it was
    /// through `by`, where that is another one that can stand for this one. The places in here are the
    /// [`Symbols::first_home`] of others.
    pub(super) fn left_but(&self, by: Option<Slot>, slot: Slot) -> u32 {
        // How often it may have left any place at all is counted where the steps are.
        let any = self.left.get(&Slot::Steps).copied().unwrap_or(0);
        self.left_by_others(by, slot) + any
    }

    fn left_by_others(&self, by: Option<Slot>, slot: Slot) -> u32 {
        let own = by.and_then(|by| self.own.get(&(by, slot)).copied()).unwrap_or(0);
        self.left.get(&slot).copied().unwrap_or(0) - own
    }

    /// Something may leave what a place has in it.
    pub(super) fn leaves(&mut self, slot: Slot) {
        *Rc::make_mut(&mut self.left).entry(slot).or_insert(0) += 1;
    }

    /// The same, through a place that can stand for it.
    pub(super) fn leaves_by(&mut self, by: Option<Slot>, slot: Slot) {
        self.leaves(slot);
        if let Some(by) = by {
            *Rc::make_mut(&mut self.own).entry((by, slot)).or_insert(0) += 1;
        }
    }

    /// The places that something may have left since a state was `before`.
    pub(super) fn left_since(&self, before: &Memory) -> Vec<Slot> {
        let is_new = |(slot, n): &(&Slot, &u32)| before.left.get(slot) != Some(*n);
        self.left.iter().filter(is_new).map(|(slot, _)| *slot).collect()
    }

    /// Whether two places are there at once and have nothing in common.
    pub(crate) fn are_apart(&self, cx: &Symbols<'_>, a: Slot, b: Slot) -> bool {
        let there = |s: Slot| match s {
            Slot::Outside(_) => true,
            Slot::Local { .. } | Slot::Heap(_) => self.slots.contains_key(&s),
            Slot::Nowhere(_) | Slot::Steps | Slot::Cell(_) | Slot::Lent(_) => false,
        };
        // What is moved to a call can stay where it was, and what it returns can be put
        // where the caller wants it.
        let one_frame = match (a, b) {
            (Slot::Local { call: x, .. }, Slot::Local { call: y, .. }) => x == y,
            _ => true,
        };
        let anywhere = |s: &Slot| cx.anywhere.borrow().contains(s);
        let is_alone = cx.is_alone(a) || cx.is_alone(b);
        a != b && there(a) && there(b) && one_frame && is_alone && !anywhere(&a) && !anywhere(&b)
    }

    /// How many steps were taken by now, where they are counted.
    pub(crate) fn steps(&self) -> Option<Var> {
        self.slots.get(&Slot::Steps)?.word()
    }

    pub(crate) fn set_steps(&mut self, n: Var) {
        self.slots.insert(Slot::Steps, Rc::new(Value::usize(n)));
    }

    /// Which of the variables that were in a place it is.
    pub(crate) fn life(&self, slot: Slot) -> u32 {
        self.lives.get(&slot).copied().unwrap_or(0)
    }

    /// The places that whoever called the function can look at and that something was written to.
    pub(crate) fn written_outside(&self, cx: &Symbols<'_>) -> Vec<Slot> {
        let open = |slot: &&Slot| match slot {
            Slot::Outside(_) => true,
            Slot::Cell(_) => !cx.is_ours(**slot),
            _ => false,
        };
        self.slots.keys().filter(open).copied().collect()
    }

    /// The places on the heap that something is in.
    pub(super) fn all_slots(&self) -> impl Iterator<Item = Slot> + '_ {
        self.slots.keys().copied()
    }

    pub(crate) fn heap(&self) -> impl Iterator<Item = Slot> + '_ {
        self.slots.keys().copied().filter(|s| matches!(s, Slot::Heap(_)))
    }

    /// When what was in a place is not there any more.
    pub(crate) fn freed(&self, slot: Slot) -> Freed {
        self.freed.get(&slot).copied().unwrap_or(Freed::never())
    }

    /// Whether what was in a place is there on every path.
    pub(crate) fn is_there(&self, slot: Slot) -> bool {
        !self.freed.contains_key(&slot)
    }

    /// Say that nothing is known of a place on the heap any more.
    pub(crate) fn forget_heap(&mut self, slot: Slot) {
        self.end(slot, smt::truth(true), false);
    }

    /// True when something was written to a slot on this path.
    pub(crate) fn holds(&self, slot: &Slot) -> bool {
        self.slots.contains_key(slot)
    }

    /// Forget a finished call's locals.
    pub(crate) fn release(&mut self, call: u32) {
        self.slots.retain(|s, _| !matches!(s, Slot::Local { call: c, .. } if *c == call));
    }

    /// The memory of whichever of two paths was taken.
    pub(crate) fn select(cx: &Symbols<'_>, c: Pred, a: &Memory, b: &Memory) -> Memory {
        let mut slots = BTreeMap::new();
        let freed = match Rc::ptr_eq(&a.freed, &b.freed) {
            true => a.freed.clone(),
            false => {
                let of = |s: &Slot| match (a.freed(*s), b.freed(*s)) {
                    (x, y) if x == y => (*s, x),
                    (x, y) => (*s, x.within(c).or(y.within(smt::not(c)))),
                };
                Rc::new(a.freed.keys().chain(b.freed.keys()).map(of).collect())
            }
        };
        let room = match Rc::ptr_eq(&a.room, &b.room) {
            true => a.room.clone(),
            false => {
                let mut room = (*b.room).clone();
                for (slot, x) in a.room.iter() {
                    let y = room.entry(*slot).or_insert(*x);
                    *y = if x == y { *x } else { smt::ite(c, *x, *y) };
                }
                Rc::new(room)
            }
        };
        let mut owner = a.owner.clone();
        if !Rc::ptr_eq(&a.owner, &b.owner) {
            let last = |m: &Memory, s: &Slot| {
                m.slots.contains_key(s).then(|| m.owner.get(s).copied().unwrap_or(0))
            };
            let all: BTreeSet<Slot> = a.owner.keys().chain(b.owner.keys()).copied().collect();
            let next = |s: Slot| match (last(a, &s), last(b, &s)) {
                // None that had it on one of the two has it for certain.
                (Some(x), Some(y)) if x != y => (s, x.max(y) + 1),
                (x, y) => (s, x.or(y).unwrap_or(0)),
            };
            owner = Rc::new(all.into_iter().map(next).collect());
        }
        let mut spare = a.spare.clone();
        if !Rc::ptr_eq(&a.spare, &b.spare) {
            let all = Rc::make_mut(&mut spare);
            for (slot, ranges) in all.iter_mut() {
                ranges.retain(|r| b.spare(*slot).contains(r));
            }
        }
        let mut lives = a.lives.clone();
        if !Rc::ptr_eq(&a.lives, &b.lives) {
            let all = Rc::make_mut(&mut lives);
            for (slot, life) in b.lives.iter() {
                let last = all.entry(*slot).or_insert(*life);
                *last = (*last).max(*life);
            }
        }
        let mut left = a.left.clone();
        if !Rc::ptr_eq(&a.left, &b.left) {
            let all = Rc::make_mut(&mut left);
            for (slot, n) in b.left.iter() {
                let last = all.entry(*slot).or_insert(*n);
                *last = (*last).max(*n);
            }
        }
        let mut own = a.own.clone();
        if !Rc::ptr_eq(&a.own, &b.own) || !Rc::ptr_eq(&a.left, &b.left) {
            let all = Rc::make_mut(&mut own);
            all.extend(b.own.keys().map(|key| (*key, 0)));
            for ((by, slot), n) in all.iter_mut() {
                // What was not through it stays at least as often as in either.
                let by_others = |m: &Memory| m.left_by_others(Some(*by), *slot);
                let others = by_others(a).max(by_others(b));
                *n = left.get(slot).copied().unwrap_or(0) - others;
            }
        }
        let mut kept = a.kept.clone();
        if !b.kept.is_subset(&kept) {
            Rc::make_mut(&mut kept).extend(&*b.kept);
        }
        let mut last = a.last.clone();
        if !Rc::ptr_eq(&a.last, &b.last) {
            let all = Rc::make_mut(&mut last);
            all.retain(|slot, x| b.last.get(slot).is_none_or(|y| Rc::ptr_eq(x, y)));
            let only = b.last.iter().filter(|(slot, _)| !a.last.contains_key(slot));
            all.extend(only.map(|(slot, y)| (*slot, y.clone())));
        }
        for slot in a.slots.keys().chain(b.slots.keys()) {
            if slots.contains_key(slot) || freed.get(slot).is_some_and(|f: &Freed| f.is_all()) {
                continue;
            }
            let of =
                |m: &Memory| m.slots.get(slot).cloned().or_else(|| cx.at_entry(*slot).map(Rc::new));
            let merged = match (of(a), of(b)) {
                (Some(x), Some(y)) if Rc::ptr_eq(&x, &y) => x,
                (Some(x), Some(y)) => {
                    Rc::new(cx.select(c, &a.as_part(cx, &x, &y), &b.as_part(cx, &y, &x)))
                }
                // Written on one path only, or freed on the other, so read on that path only.
                (Some(x), None) | (None, Some(x)) => x,
                (None, None) => continue,
            };
            slots.insert(*slot, merged);
        }
        let mut through = a.through.clone();
        if !Rc::ptr_eq(&a.through, &b.through) {
            Rc::make_mut(&mut through).retain(|(by, slot), v| {
                let is_last = a.has_from(*by, *slot) && b.has_from(*by, *slot);
                slots.get(slot).filter(|_| is_last).map(|now| *v = now.clone()).is_some()
            });
        }
        let shaken = Memory::both_shaken(cx, a, b, false);
        let copies = Copies::select(c, &a.copies, &b.copies);
        Memory {
            slots,
            freed,
            room,
            owner,
            spare,
            lives,
            left,
            own,
            through,
            kept,
            last,
            shaken,
            copies,
        }
    }

    /// A reference to a whole sequence as one to the part that is all of it, where the other one
    /// is to a part.
    fn as_part(&self, cx: &Symbols<'_>, whole: &Value, part: &Value) -> Value {
        let Value::Ref(Target::At(some)) = part else { return whole.clone() };
        if let Value::Ref(Target::At(all)) = &cx.force(whole) {
            if some.window().is_some_and(|w| w.0 == *all) {
                if let Value::Seq(s) = self.read(cx, all) {
                    let step = Step::Window(smt::word(0, 64), s.len, s.is_text());
                    return Value::Ref(Target::At(all.step(step)));
                }
            }
        }
        whole.clone()
    }

    /// Every place whose value differs from what `before` held, as narrowly as the
    /// two values show. A slot `before` does not have is not listed: nothing that
    /// started there could name it, and neither is a cell that was made when so many were there.
    pub(crate) fn changes_since(
        &self,
        cx: &Symbols<'_>,
        before: &Memory,
        cells: Option<u32>,
    ) -> Vec<Loc> {
        let mut out = Vec::new();
        for (slot, now) in &self.slots {
            if cells.is_some_and(|there| cx.is_made_after(*slot, there)) {
                continue;
            }
            let old = before.slots.get(slot).cloned().or_else(|| cx.at_entry(*slot).map(Rc::new));
            let Some(old) = old else { continue };
            if !Rc::ptr_eq(&old, now) {
                self.differences(cx, &old, now, Loc::slot(*slot), &mut out);
            }
        }
        out
    }

    /// The `Vec`s whose elements got a place of their own since another memory was as it is, and
    /// were changed there.
    pub(crate) fn placed_since(&self, cx: &Symbols<'_>, before: &Memory) -> Vec<Loc> {
        let mut all = self.changes_since(cx, before, None);
        let vec_of = |v: &Value| matches!(v, Value::Seq(s) if s.growable);
        all.retain(|at| {
            matches!(self.held(cx, at), Value::Owned(_, Owner::Vec(_)))
                && vec_of(&cx.force(&before.held(cx, at)))
        });
        all
    }

    /// The boxes and `Vec`s of another memory whose content is in one of some places here, and was
    /// in none of its own there.
    pub(super) fn placed_in(
        &self,
        cx: &Symbols<'_>,
        before: &Memory,
        slots: &BTreeSet<Slot>,
    ) -> Vec<Loc> {
        let mut all = Vec::new();
        for (slot, v) in &before.slots {
            // Where there are too many of them none is looked for.
            let _ = owners_in(cx, v, &Loc::slot(*slot), true, &mut all);
        }
        let step = |loc: Loc| match self.held(cx, &loc) {
            Value::Owned(at, owner) => {
                let mut is_one = false;
                at.each(&mut |at| is_one |= slots.contains(&at.slot));
                let inside = if owner == Owner::Box { loc.step(Step::Unbox) } else { loc };
                is_one.then_some(inside)
            }
            _ => None,
        };
        all.into_iter().filter_map(step).collect()
    }

    fn differences(&self, cx: &Symbols<'_>, old: &Value, now: &Value, at: Loc, out: &mut Vec<Loc>) {
        // An input that has been looked into since is still the same input, and what got a
        // place of its own since is still the same as well.
        let now = match (old, now) {
            (Value::Owned(..), now) => now.clone(),
            (_, now) => self.opened(cx, now.clone()),
        };
        let old = cx.force(old);
        if old == now {
            return;
        }
        match (&old, &now) {
            (Value::Record(_, xs), Value::Record(_, ys)) if xs.len() == ys.len() => {
                for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                    self.differences(cx, x, y, at.step(Step::Field(i as u32)), out);
                }
            }
            // What one closure has by now, which is not another one.
            (Value::Closure(f, xs), Value::Closure(g, ys)) if f == g && xs.len() == ys.len() => {
                for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                    self.differences(cx, x, y, at.step(Step::Field(i as u32)), out);
                }
            }
            (Value::Boxed(x), Value::Boxed(y)) => {
                self.differences(cx, x, y, at.step(Step::Unbox), out);
            }
            (Value::Word(x, _), Value::Word(y, _)) if cx.settled(*x) == cx.settled(*y) => {}
            _ => out.push(at),
        }
    }
}

/// Where the boxes in a value are that have no place of their own, the outermost of each, and
/// with them the `Vec`s if they are asked for. `None` when one is in a sequence of which it is
/// not known how long it is.
fn owners_in(cx: &Symbols<'_>, v: &Value, at: &Loc, vecs: bool, out: &mut Vec<Loc>) -> Option<()> {
    let owns = |ty: &Ty| if vecs { cx.layouts.owns_heap(ty) } else { cx.layouts.owns_a_box(ty) };
    let mut parts = |vs: &[Value], at: &Loc| {
        vs.iter()
            .enumerate()
            .try_for_each(|(i, v)| owners_in(cx, v, &at.step(Step::Field(i as u32)), vecs, out))
    };
    match v {
        Value::Boxed(_) => out.push(at.clone()),
        Value::Seq(s) if s.growable && vecs => out.push(at.clone()),
        Value::Lazy(l) if owns(&l.ty) => {
            owners_in(cx, &cx.force(v), at, vecs, out)?;
        }
        Value::Record(_, vs) | Value::Closure(_, vs) => parts(vs, at)?,
        Value::Enum(e) => {
            for (k, vs) in &e.payload {
                parts(vs, &at.step(Step::Payload(*k)))?;
            }
        }
        Value::Seq(s) if !s.growable && owns(&s.elem) => {
            let n = constant(cx.settled(s.len)).filter(|n| *n <= MAX_BOXES)?;
            for k in (0..n).map(Index::At) {
                owners_in(cx, &cx.element(s, k), &at.step(Step::Elem(k)), vecs, out)?;
            }
        }
        _ => {}
    }
    Some(())
}

/// The longest array of boxes that is copied.
const MAX_BOXES: u64 = 64;

/// Replace every variable the precondition fixes by its value.
fn settle(cx: &Symbols<'_>, v: Value) -> Value {
    match v {
        Value::Word(x, int) => Value::Word(cx.settled(x), int),
        Value::Float(x) => Value::Float(x.settled(|v| cx.settled(v))),
        Value::Seq(s) => Value::Seq(Seq { len: cx.settled(s.len), ..s }),
        other => other,
    }
}

/// Put a value where a path leads to in another one.
pub(crate) fn update(
    cx: &Symbols<'_>,
    v: &mut Value,
    path: &[Step],
    new: Value,
) -> Result<(), Lost> {
    let Some((step, rest)) = path.split_first() else {
        *v = new;
        return Ok(());
    };
    if matches!(v, Value::Lazy(_) | Value::Held(..)) {
        *v = cx.force(v);
    }
    if *step == Step::Written {
        // What is written there is, too, but not what is around it.
        return update(cx, v, rest, new);
    }
    if let Step::Seen(n) = step {
        return cx.write_seen(v, &cx.sight(*n), rest, new).ok_or(Lost);
    }
    match (v, step) {
        (Value::Record(_, fields) | Value::Closure(_, fields), Step::Field(i)) => {
            update(cx, fields.get_mut(*i as usize).ok_or(Lost)?, rest, new)
        }
        (Value::Enum(e), Step::Payload(k)) => {
            // Only a value known to be this variant has the payload to write to.
            let EnumValue { def, payload, .. } = e;
            let width = def.variants.get(*k as usize).ok_or(Lost)?.payload.fields.len();
            let fields = payload.entry(*k).or_insert_with(|| vec![Value::Unknown; width]);
            let Some((Step::Field(i), rest)) = rest.split_first() else { return Err(Lost) };
            update(cx, fields.get_mut(*i as usize).ok_or(Lost)?, rest, new)
        }
        (Value::Seq(s), Step::Elem(at)) => {
            let value = if rest.is_empty() {
                new
            } else {
                let mut elem = cx.force(&cx.element(s, *at));
                update(cx, &mut elem, rest, new)?;
                elem
            };
            s.text = Text::No;
            set_element(Rc::make_mut(&mut s.contents), *at, value);
            Ok(())
        }
        (Value::Seq(s), Step::Window(from, len, _)) if rest.is_empty() => {
            let Value::Seq(new) = new else { return Err(Lost) };
            let (outer, inner) = (s.contents.clone(), new.contents);
            s.text = Text::No;
            s.contents = Rc::new(Contents::Splice { from: *from, len: *len, inner, outer });
            Ok(())
        }
        (Value::Boxed(inner), Step::Unbox) => update(cx, Rc::make_mut(inner), rest, new),
        // One that is not there is not made one by writing a part of it.
        (Value::Held(_, inner), _) => update(cx, inner, path, new),
        // One value is a sequence of one.
        (v @ (Value::Word(..) | Value::Seq(_)), Step::Cursor(c)) if rest.is_empty() => {
            let one = !matches!(v, Value::Seq(_));
            let mut s = cx.as_sequence(v).ok_or(Lost)?;
            let Some(view) = c.view else {
                return update(cx, v, &[Step::Elem(Index::of(c.at))], new);
            };
            let Value::Word(new, _) = new else { return Err(Lost) };
            for (at, elem) in cx.scattered(&s, c.at, view, new).ok_or(Lost)? {
                set_element(Rc::make_mut(&mut s.contents), at, elem);
            }
            s.text = Text::No;
            *v = if one { cx.element(&s, Index::At(0)) } else { Value::Seq(s) };
            Ok(())
        }
        _ => Err(Lost),
    }
}

/// The same value with each pointer into one place leading to another one. `None` where there
/// is none in it.
fn led_elsewhere(v: &Value, from: Slot, to: Slot) -> Option<Value> {
    let mut found = false;
    let new = led(v, &mut |loc, _| {
        found |= loc.slot == from;
        Target::At(Loc { slot: if loc.slot == from { to } else { loc.slot }, ..loc.clone() })
    });
    found.then_some(new)
}

/// The same value with each pointer in it changed. `f` is told whether it is a raw one.
fn led(v: &Value, f: &mut dyn FnMut(&Loc, bool) -> Target) -> Value {
    let mut to = |at: &Target| at.map(&mut |loc| f(loc, false));
    match v {
        Value::Ptr(at) => return Value::Ptr(at.map(&mut |loc| f(loc, true))),
        Value::Ref(at) => return Value::Ref(to(at)),
        // One over what is not there any more gives nothing that is known.
        Value::Iter(it) => {
            let mut same = true;
            it.each_target(&mut |at| same &= to(at) == *at);
            return if same { v.clone() } else { Value::Unknown };
        }
        _ => {}
    }
    let mut each = |vs: &[Value]| -> Vec<Value> { vs.iter().map(|v| led(v, f)).collect() };
    match v {
        Value::Record(def, vs) => Value::Record(def.clone(), each(vs)),
        Value::Closure(ty, vs) => Value::Closure(ty.clone(), each(vs)),
        Value::Enum(e) => {
            let payload = e.payload.iter().map(|(k, vs)| (*k, each(vs))).collect();
            Value::Enum(EnumValue { payload, ..e.clone() })
        }
        Value::Boxed(v) => Value::Boxed(Rc::new(led(v, f))),
        Value::Held(written, v) => Value::Held(*written, Box::new(led(v, f))),
        Value::Seq(s) if Num::of(&s.elem).is_none() => {
            let contents = s.contents.map(&mut |v| led(v, f));
            Value::Seq(Seq { contents, ..s.clone() })
        }
        v => v.clone(),
    }
}

/// Record that the element at `at` is now `value`.
pub(crate) fn set_element(c: &mut Contents, at: Index, value: Value) {
    match c {
        Contents::Base { writes, .. } => {
            // A write at a constant index hides every earlier one there. A write at a
            // symbolic index does too, but only for that same index expression.
            writes.retain(|(i, _)| *i != at);
            writes.push((at, value));
        }
        Contents::From(by, inner) => set_element(Rc::make_mut(inner), at.plus(*by), value),
        Contents::Sure(inner) => set_element(Rc::make_mut(inner), at, value),
        Contents::Back(last, inner) => {
            let at = Index::of(smt::sub(*last, at.word()));
            set_element(Rc::make_mut(inner), at, value);
        }
        Contents::Either(..) | Contents::Splice { .. } => {
            let nothing = Contents::Base { rest: Rest::Nothing, writes: Vec::new() };
            let under = Rc::new(std::mem::replace(c, nothing));
            *c = Contents::Base { rest: Rest::Over(under), writes: vec![(at, value)] };
        }
    }
}
