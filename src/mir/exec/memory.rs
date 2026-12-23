//! What every place holds on one path.

use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Contents, EnumValue, Index, Loc, Seq, Slot, Step, Target, Value};
use crate::smt::Pred;
use std::collections::BTreeMap;
use std::rc::Rc;

/// The store of one path. Cloning it is cheap: a path that forks shares every value
/// until one side writes it.
#[derive(Clone, Debug, Default)]
pub(crate) struct Memory {
    slots: BTreeMap<Slot, Rc<Value>>,
}

/// Why a write could not be carried out.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Lost;

impl Memory {
    /// Whether nothing was written since one of the two was the other.
    pub(crate) fn is(&self, other: &Memory) -> bool {
        // The slots are in order.
        self.slots.len() == other.slots.len()
            && self
                .slots
                .iter()
                .zip(&other.slots)
                .all(|((a, v), (b, w))| a == b && Rc::ptr_eq(v, w))
    }

    /// The value at a place. [`Value::Unknown`] when nothing wrote it, or when a part
    /// was asked of a value that has no such part.
    pub(crate) fn read(&self, cx: &Symbols<'_>, loc: &Loc) -> Value {
        let root = match self.slots.get(&loc.slot) {
            Some(v) => (**v).clone(),
            None => cx.at_entry(loc.slot).unwrap_or(Value::Unknown),
        };
        let v = loc.path.iter().fold(root, |v, &step| cx.part(&v, step));
        settle(cx, cx.force(&v))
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
        let slot = self
            .slots
            .entry(loc.slot)
            .or_insert_with(|| Rc::new(cx.at_entry(loc.slot).unwrap_or_else(shape)));
        update(cx, Rc::make_mut(slot), &loc.path, value)
    }

    /// Write through a reference. When it may point at two places, each keeps its old
    /// value under the condition that it is not the one.
    pub(crate) fn write_target(
        &mut self,
        cx: &Symbols<'_>,
        t: &Target,
        value: Value,
    ) -> Result<(), Lost> {
        match t {
            Target::At(loc) => self.write(cx, loc, value, || Value::Unknown),
            Target::Either(c, a, b) => {
                let (old_a, old_b) = (self.read_target(cx, a), self.read_target(cx, b));
                self.write_target(cx, a, cx.select(*c, &value, &old_a))?;
                self.write_target(cx, b, cx.select(*c, &old_b, &value))
            }
        }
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
        for slot in a.slots.keys().chain(b.slots.keys()) {
            if slots.contains_key(slot) {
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
        Memory { slots }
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
                differences(cx, &old, now, Loc::slot(*slot), &mut out);
            }
        }
        out
    }
}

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

fn differences(cx: &Symbols<'_>, old: &Value, now: &Value, at: Loc, out: &mut Vec<Loc>) {
    if old == now {
        return;
    }
    // An input that has been looked into since is still the same input.
    let (old, now) = (cx.force(old), cx.force(now));
    if old == now {
        return;
    }
    match (&old, &now) {
        (Value::Record(_, xs), Value::Record(_, ys)) if xs.len() == ys.len() => {
            for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                differences(cx, x, y, at.step(Step::Field(i as u32)), out);
            }
        }
        (Value::Boxed(x), Value::Boxed(y)) => differences(cx, x, y, at.step(Step::Unbox), out),
        (Value::Word(x, _), Value::Word(y, _)) if cx.settled(*x) == cx.settled(*y) => {}
        _ => out.push(at),
    }
}
