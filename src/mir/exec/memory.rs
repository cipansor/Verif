//! What every place holds on one path.

use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{
    Contents, EnumValue, Index, Loc, Owner, Seq, Slot, Step, Target, Value, constant,
};
use crate::smt::{self, Pred};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The store of one path. Cloning it is cheap: a path that forks shares every value
/// until one side writes it.
#[derive(Clone, Debug, Default)]
pub(crate) struct Memory {
    slots: BTreeMap<Slot, Rc<Value>>,
    /// What was on the heap and is not there any more.
    freed: Rc<BTreeSet<Slot>>,
}

/// Why a write could not be carried out.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Lost;

impl Memory {
    /// Whether nothing was written since one of the two was the other.
    pub(crate) fn is(&self, other: &Memory) -> bool {
        // The slots are in order.
        self.freed == other.freed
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
            if let Value::Owned(at, owner) = &v {
                let to = at.inside(*owner, &loc.path[i..]);
                return to.map_or(Value::Unknown, |to| self.held_target(cx, &to));
            }
            v = cx.part(&v, *step);
        }
        cx.force(&v)
    }

    /// What is at a place, to be put in another one.
    pub(crate) fn moved(&self, cx: &Symbols<'_>, t: &Target) -> Value {
        settle(cx, self.held_target(cx, t))
    }

    fn root(&self, cx: &Symbols<'_>, slot: Slot) -> Value {
        match self.slots.get(&slot) {
            Some(v) => (**v).clone(),
            None => cx.at_entry(slot).unwrap_or(Value::Unknown),
        }
    }

    pub(crate) fn held_target(&self, cx: &Symbols<'_>, t: &Target) -> Value {
        match t {
            Target::At(loc) => self.held(cx, loc),
            Target::Either(c, a, b) => {
                cx.select(*c, &self.held_target(cx, a), &self.held_target(cx, b))
            }
        }
    }

    /// A `Box` with what it owns, a `Vec` with its elements, and anything else as it is.
    pub(crate) fn opened(&self, cx: &Symbols<'_>, v: Value) -> Value {
        match v {
            Value::Owned(at, Owner::Box) => Value::Boxed(Box::new(self.held_target(cx, &at))),
            Value::Owned(at, Owner::Vec) => match self.held_target(cx, &at) {
                Value::Seq(s) => Value::Seq(Seq { growable: true, ..s }),
                _ => Value::Unknown,
            },
            v => cx.force(&v),
        }
    }

    /// The same value with everything it owns in it, which is what a clone of it is.
    pub(crate) fn whole(&self, cx: &Symbols<'_>, v: &Value) -> Value {
        let each = |vs: &[Value]| vs.iter().map(|v| self.whole(cx, v)).collect();
        match v {
            Value::Owned(..) => self.whole(cx, &self.opened(cx, v.clone())),
            Value::Boxed(v) => Value::Boxed(Box::new(self.whole(cx, v))),
            Value::Record(def, vs) => Value::Record(def.clone(), each(vs)),
            Value::Closure(ty, vs) => Value::Closure(ty.clone(), each(vs)),
            Value::Enum(e) => {
                let payload = e.payload.iter().map(|(k, vs)| (*k, each(vs))).collect();
                Value::Enum(EnumValue { payload, ..e.clone() })
            }
            Value::Seq(s) if s.owns() => {
                let contents = s.contents.map(&mut |v| self.whole(cx, v));
                Value::Seq(Seq { contents, ..s.clone() })
            }
            v => v.clone(),
        }
    }

    /// Give what is at a place a place of its own on the heap, and leave a pointer to it.
    fn spill(&mut self, cx: &Symbols<'_>, loc: &Loc, held: Value, owner: Owner) -> Option<Target> {
        let slot = cx.new_heap();
        let to = Target::At(Loc::slot(slot));
        self.write(cx, loc, Value::Owned(to.clone(), owner), || Value::Unknown).ok()?;
        self.slots.insert(
            slot,
            Rc::new(match held {
                // A buffer does not grow. The `Vec` gets another one.
                Value::Seq(s) if owner == Owner::Vec => Value::Seq(Seq { growable: false, ..s }),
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
            let owner = match loc.path.get(i) {
                Some(Step::Unbox) => Owner::Box,
                Some(Step::Elem(_) | Step::Window(..)) => Owner::Vec,
                None if elements => Owner::Vec,
                _ => continue,
            };
            let place = Loc { slot: loc.slot, path: loc.path[..i].to_vec() };
            let to = match (self.held(cx, &place), owner) {
                (Value::Owned(to, have), _) if have == owner => Some(to),
                (Value::Boxed(v), Owner::Box) => self.spill(cx, &place, *v, owner),
                (Value::Seq(s), Owner::Vec) if s.growable => {
                    self.spill(cx, &place, Value::Seq(s), owner)
                }
                _ => continue,
            };
            let inside = to.and_then(|to| to.inside(owner, &loc.path[i..]));
            // Where there is no place to point at, nothing can be read there.
            return match inside {
                Some(to) => self.pointed(cx, &to, elements),
                None => Target::At(self.nowhere(cx)),
            };
        }
        Target::At(loc.clone())
    }

    /// A place on the heap that nothing is in.
    fn nowhere(&mut self, cx: &Symbols<'_>) -> Loc {
        let slot = cx.new_heap();
        Rc::make_mut(&mut self.freed).insert(slot);
        Loc::slot(slot)
    }

    /// Give each `Box` in a value a place of its own, so that a copy of the value owns the
    /// same. `None` where one of them cannot be named.
    pub(crate) fn shared(&mut self, cx: &Symbols<'_>, loc: &Loc) -> Option<Value> {
        let held = self.held(cx, loc);
        let mut boxes = Vec::new();
        boxes_in(cx, &held, loc, &mut boxes)?;
        if boxes.is_empty() {
            return Some(held);
        }
        for at in boxes {
            let Value::Boxed(v) = self.held(cx, &at) else { return None };
            self.spill(cx, &at, *v, Owner::Box)?;
        }
        Some(self.held(cx, loc))
    }

    /// Free what a value owns. Nothing is known through a pointer that leads there.
    pub(crate) fn free(&mut self, cx: &Symbols<'_>, v: &Value) {
        if cx.heaps.get() == 0 {
            return;
        }
        let mut all = vec![v.clone()];
        while let Some(v) = all.pop() {
            match v {
                Value::Owned(at, _) => at.each(&mut |loc| {
                    all.push(self.held(cx, loc));
                    if matches!(loc.slot, Slot::Heap(_)) && loc.path.is_empty() {
                        self.slots.remove(&loc.slot);
                        Rc::make_mut(&mut self.freed).insert(loc.slot);
                    }
                }),
                Value::Boxed(v) => all.push(*v),
                Value::Record(_, vs) | Value::Closure(_, vs) => all.extend(vs),
                Value::Enum(e) => all.extend(e.payload.into_values().flatten()),
                Value::Seq(s) if s.owns() => {
                    s.contents.map(&mut |v| {
                        all.push(v.clone());
                        v.clone()
                    });
                }
                _ => {}
            }
        }
    }

    pub(crate) fn read_target(&self, cx: &Symbols<'_>, t: &Target) -> Value {
        match t {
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
        if cx.heaps.get() > 0 {
            if let Some((owner, to, rest)) = self.owner_on_the_way(cx, loc) {
                let to = to.inside(owner, &loc.path[rest..]).ok_or(Lost)?;
                return self.put(cx, &to, value);
            }
        }
        if matches!(loc.slot, Slot::Heap(_)) && !self.slots.contains_key(&loc.slot) {
            return Err(Lost);
        }
        let slot = self
            .slots
            .entry(loc.slot)
            .or_insert_with(|| Rc::new(cx.at_entry(loc.slot).unwrap_or_else(shape)));
        update(cx, Rc::make_mut(slot), &loc.path, value)
    }

    /// The first step of a path that leads out of the value it starts at, to where something
    /// is on the heap.
    fn owner_on_the_way(&self, cx: &Symbols<'_>, loc: &Loc) -> Option<(Owner, Target, usize)> {
        let mut v = self.root(cx, loc.slot);
        for (i, step) in loc.path.iter().enumerate() {
            if let Value::Owned(at, owner) = v {
                return Some((owner, at, i));
            }
            v = cx.part(&v, *step);
        }
        None
    }

    /// Put a value in a place. When that can be one of two, each keeps its old value under
    /// the condition that it is not the one.
    pub(crate) fn put(&mut self, cx: &Symbols<'_>, t: &Target, value: Value) -> Result<(), Lost> {
        match t {
            Target::At(loc) => self.write(cx, loc, value, || Value::Unknown),
            Target::Either(c, a, b) => {
                let (old_a, old_b) = (self.held_target(cx, a), self.held_target(cx, b));
                self.put(cx, a, cx.select(*c, &value, &old_a))?;
                self.put(cx, b, cx.select(*c, &old_b, &value))
            }
        }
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
                self.free_one(&v);
            }
        }
        self.put(cx, t, value)
    }

    fn free_one(&mut self, v: &Value) {
        let Value::Owned(at, _) = v else { return };
        at.each(&mut |loc| {
            if matches!(loc.slot, Slot::Heap(_)) {
                self.slots.remove(&loc.slot);
                Rc::make_mut(&mut self.freed).insert(loc.slot);
            }
        });
    }

    /// Put other elements where those of a sequence are, in the same buffer.
    pub(crate) fn refill(&mut self, cx: &Symbols<'_>, t: &Target, s: Seq) -> Result<(), Lost> {
        match self.held_target(cx, t) {
            Value::Owned(to, Owner::Vec) => {
                self.put(cx, &to, Value::Seq(Seq { growable: false, ..s }))
            }
            _ => self.put(cx, t, Value::Seq(s)),
        }
    }

    /// When there is still something at a place, as far as it is on the heap: a `Vec` can be
    /// shorter than it was. `None` when it was freed.
    pub(crate) fn has(&self, cx: &Symbols<'_>, loc: &Loc) -> Option<Pred> {
        if !matches!(loc.slot, Slot::Heap(_)) {
            return Some(smt::truth(true));
        }
        match (&**self.slots.get(&loc.slot)?, loc.path.first()) {
            (Value::Seq(s), Some(Step::Elem(i))) => Some(smt::ult(i.word(), cx.settled(s.len))),
            _ => Some(smt::truth(true)),
        }
    }

    /// The places on the heap that something is in.
    pub(crate) fn heap(&self) -> impl Iterator<Item = Slot> + '_ {
        self.slots.keys().copied().filter(|s| matches!(s, Slot::Heap(_)))
    }

    /// Whether something was on the heap and is not there any more.
    pub(crate) fn is_freed(&self, slot: Slot) -> bool {
        self.freed.contains(&slot)
    }

    /// Say that nothing is known of a place on the heap any more.
    pub(crate) fn forget_heap(&mut self, slot: Slot) {
        self.slots.remove(&slot);
        Rc::make_mut(&mut self.freed).insert(slot);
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
            false => Rc::new(a.freed.union(&b.freed).copied().collect::<BTreeSet<Slot>>()),
        };
        for slot in a.slots.keys().chain(b.slots.keys()) {
            // What only one of the two freed is there or not, and so nothing is known of it.
            if slots.contains_key(slot) || freed.contains(slot) {
                continue;
            }
            let of =
                |m: &Memory| m.slots.get(slot).cloned().or_else(|| cx.at_entry(*slot).map(Rc::new));
            let merged = match (of(a), of(b)) {
                (Some(x), Some(y)) if Rc::ptr_eq(&x, &y) => x,
                (Some(x), Some(y)) => Rc::new(cx.select(c, &x, &y)),
                // Written on one path only, so read on that path only.
                (Some(x), None) | (None, Some(x)) => x,
                (None, None) => continue,
            };
            slots.insert(*slot, merged);
        }
        Memory { slots, freed }
    }

    /// Every place whose value differs from what `before` held, as narrowly as the
    /// two values show. A slot `before` does not have is not listed: nothing that
    /// started there could name it.
    pub(crate) fn changes_since(&self, cx: &Symbols<'_>, before: &Memory) -> Vec<Loc> {
        let mut out = Vec::new();
        for (slot, now) in &self.slots {
            let old = before.slots.get(slot).cloned().or_else(|| cx.at_entry(*slot).map(Rc::new));
            let Some(old) = old else { continue };
            if !Rc::ptr_eq(&old, now) {
                self.differences(cx, &old, now, Loc::slot(*slot), &mut out);
            }
        }
        out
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
            (Value::Boxed(x), Value::Boxed(y)) => {
                self.differences(cx, x, y, at.step(Step::Unbox), out);
            }
            (Value::Word(x, _), Value::Word(y, _)) if cx.settled(*x) == cx.settled(*y) => {}
            _ => out.push(at),
        }
    }
}

/// Where the boxes in a value are, the outermost of each. `None` when a box is in a sequence
/// of which it is not known how long it is.
fn boxes_in(cx: &Symbols<'_>, v: &Value, at: &Loc, out: &mut Vec<Loc>) -> Option<()> {
    let mut parts = |vs: &[Value], at: &Loc| {
        vs.iter()
            .enumerate()
            .try_for_each(|(i, v)| boxes_in(cx, v, &at.step(Step::Field(i as u32)), out))
    };
    match v {
        Value::Boxed(_) => out.push(at.clone()),
        Value::Lazy(l) if cx.layouts.owns_a_box(&l.ty) => {
            boxes_in(cx, &cx.force(v), at, out)?;
        }
        Value::Record(_, vs) | Value::Closure(_, vs) => parts(vs, at)?,
        Value::Enum(e) => {
            for (k, vs) in &e.payload {
                parts(vs, &at.step(Step::Payload(*k)))?;
            }
        }
        Value::Seq(s) if !s.growable && cx.layouts.owns_a_box(&s.elem) => {
            let n = constant(cx.settled(s.len)).filter(|n| *n <= MAX_BOXES)?;
            for k in (0..n).map(Index::At) {
                boxes_in(cx, &cx.element(s, k), &at.step(Step::Elem(k)), out)?;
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
        Value::Seq(s) => Value::Seq(Seq { len: cx.settled(s.len), ..s }),
        other => other,
    }
}

fn update(cx: &Symbols<'_>, v: &mut Value, path: &[Step], new: Value) -> Result<(), Lost> {
    let Some((step, rest)) = path.split_first() else {
        *v = new;
        return Ok(());
    };
    if matches!(v, Value::Lazy(_)) {
        *v = cx.force(v);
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
            s.text = None;
            set_element(Rc::make_mut(&mut s.contents), *at, value);
            Ok(())
        }
        (Value::Seq(s), Step::Window(from, len)) if rest.is_empty() => {
            let Value::Seq(new) = new else { return Err(Lost) };
            let (outer, inner) = (s.contents.clone(), new.contents);
            s.text = None;
            s.contents = Rc::new(Contents::Splice { from: *from, len: *len, inner, outer });
            Ok(())
        }
        (Value::Boxed(inner), Step::Unbox) => update(cx, inner, rest, new),
        _ => Err(Lost),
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
        Contents::Either(_, a, b) => {
            set_element(Rc::make_mut(a), at, value.clone());
            set_element(Rc::make_mut(b), at, value);
        }
        Contents::From(by, inner) => set_element(Rc::make_mut(inner), at.plus(*by), value),
        // Only one of the two is read at any index.
        Contents::Splice { from, inner, outer, .. } => {
            set_element(Rc::make_mut(inner), at.minus(*from), value.clone());
            set_element(Rc::make_mut(outer), at, value);
        }
    }
}
