//! References to what is not there any more.
//!
//! The compiler sees to it that there is none, as long as it is the one that says how long a
//! reference lives. `unsafe` code can say that itself: `&*p` of a raw pointer lives as long as
//! anybody likes. A reference to nothing is no value of its type, so that a program that returns
//! one, or makes a copy of one, has undefined behaviour even where nobody looks through it.

use crate::mir::exec::layout::{Field, Shape, ty_label};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::{Freed, Memory};
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{
    Contents, Index, Lazy, Loc, Maker, Owner, Rest, Seq, Slot, Step, Target, Value, constant,
};
use crate::mir::parse::{Num, Place, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred};
use std::collections::BTreeSet;
use std::rc::Rc;

/// A place that a reference in a value leads to.
struct Led {
    /// When the value has that reference.
    when: Pred,
    /// Whether it certainly has it then.
    sure: bool,
    at: Where,
    /// The type of what is there, where that is known.
    ty: Option<Ty>,
    how: How,
}

/// Where a reference leads.
enum Where {
    At(Loc),
    /// To one of the places of a [`Source`].
    Among(u32),
    /// Nothing is known of the value that has it but its type.
    Anywhere,
}

/// How a value has a reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum How {
    /// It is a part of the value.
    Part,
    /// It is in something that the value leads to or is a pointer that no rule asks to be good.
    Behind,
    /// It is in a `MaybeUninit`, where there can be anything.
    Anything,
    /// It is not known whether there is one.
    Unseen,
}

/// The places that a reference which is made up can lead to, for all that is known.
pub(crate) struct Source {
    places: Vec<OneOf>,
    /// Whether it can lead to no other one that can be gone by then.
    is_all: bool,
    /// Whether one of them can be in a cell or an `Rc`, and not only those that are known here.
    in_a_cell: bool,
}

/// Among some places that something can lead to, what is in a cell of which only the type is known.
const A_CELL: Slot = Slot::Cell(u32::MAX);

/// One of these places.
struct OneOf {
    slot: Slot,
    /// Which of the variables that were in it.
    life: u32,
    /// Whether what is there can free something.
    owns: bool,
    /// Whether whoever has the reference can do that.
    writes: bool,
    /// How often something had left it by then.
    left: u32,
    /// What was in it then.
    was: Option<Rc<Value>>,
}

impl OneOf {
    /// Whether nobody wrote there since, but through `by`.
    fn is_as_it_was(&self, cx: &Symbols<'_>, mem: &Memory, by: Option<Slot>) -> bool {
        // Others can have written to a cell, which is only seen when somebody looks there.
        let by_others = matches!(self.slot, Slot::Cell(_)) && mem.is_stale(cx, self.slot);
        let by = by.is_some_and(|by| mem.has_from(by, self.slot));
        !by_others && (by || mem.still_has(self.slot, &self.was))
    }
}

/// What somebody can take something out of.
#[derive(Default)]
struct Left {
    /// The places, each with how many owners are on the way there.
    places: BTreeSet<(Slot, usize)>,
    /// The number of each [`Source`] that it can be one of.
    among: BTreeSet<u32>,
    /// Whether it can be any place.
    any: bool,
    /// All that it can get to.
    seen: Vec<Loc>,
}

/// What a walk through a value found by now.
struct Walk<'s, 'm, 'a> {
    cx: &'s Symbols<'a>,
    mem: &'m Memory,
    all: Vec<Led>,
    /// Whether to look at what the value leads to as well.
    deep: bool,
    /// Whether to look at where raw pointers lead, too.
    raw: bool,
    /// The places that it was at, and when the value leads there.
    seen: Vec<(Loc, Pred)>,
    /// Whether it leads to code that is not here, or to what can have some.
    code: bool,
    /// The same as with the places for what is made up and was looked at.
    made: Vec<(*const (Value, Vec<Pred>), Pred)>,
}

/// Whether one that is `had` has to be looked at for another condition, and for which. Each is
/// looked at twice at most.
fn once<T: PartialEq>(had: &mut Vec<(T, Pred)>, one: T, when: Pred) -> Option<Pred> {
    let Some((_, before)) = had.iter_mut().find(|(at, _)| *at == one) else {
        had.push((one, when));
        return Some(when);
    };
    if *before == when || smt::truth_of(*before) == Some(true) {
        return None;
    }
    *before = smt::truth(true);
    Some(*before)
}

impl Walk<'_, '_, '_> {
    fn go(&mut self, v: &Value, ty: Option<&Ty>, when: Pred, sure: bool, how: How) {
        if smt::truth_of(when) == Some(false) {
            return;
        }
        let behind = how.max(How::Behind);
        let mut add = |at: &Loc, case: Pred, ty: Option<Ty>, how: How| {
            let at = Where::At(at.clone());
            self.all.push(Led { when: smt::and(when, case), sure, at, ty, how });
        };
        match v {
            Value::Ref(at) => {
                let to = ty.and_then(|ty| match self.cx.layouts.bare(ty) {
                    Ty::Ref { to, .. } => Some(*to),
                    _ => None,
                });
                at.cases().iter().for_each(|(case, loc)| add(loc, *case, to.clone(), how));
                self.there(at, to.as_ref(), when, sure);
            }
            Value::Iter(it) if self.deep => {
                it.each_target(&mut |at| {
                    at.cases().iter().for_each(|(case, loc)| add(loc, *case, None, behind));
                });
                it.functions().iter().for_each(|f| self.go(f, None, when, sure, how));
                for (_, v, ty) in it.items_left(self.cx) {
                    self.go(&v, ty.as_ref(), when, false, behind);
                }
            }
            Value::Record(def, vs) => {
                for (v, field) in vs.iter().zip(&def.fields) {
                    self.go(v, Some(&field.ty), when, sure, how);
                }
            }
            Value::Closure(name, vs) => {
                let tys = self.cx.captured.borrow().get(&**name).cloned().flatten();
                for (k, v) in vs.iter().enumerate() {
                    let ty = tys.as_ref().and_then(|tys| tys.get(k));
                    self.go(v, ty, when, sure, how);
                }
            }
            Value::Enum(e) => {
                for (k, vs) in &e.payload {
                    let is = e.is(*k).unwrap_or(smt::truth(true));
                    let fields = e.def.variants.get(*k as usize).map(|v| &v.payload.fields);
                    for (i, v) in vs.iter().enumerate() {
                        let ty = fields.and_then(|f| f.get(i)).map(|f| &f.ty);
                        self.go(v, ty, smt::and(when, is), sure, how);
                    }
                }
            }
            Value::Held(_, v) if self.deep => {
                let of = ty.and_then(|ty| self.cx.layouts.wrapped(ty));
                self.go(v, of.as_ref(), when, false, How::Anything);
            }
            Value::Boxed(v) if self.deep => {
                let of = ty.and_then(|ty| match self.cx.layouts.shape(ty) {
                    Shape::Box(of) => Some(of),
                    _ => None,
                });
                self.go(v, of.as_ref(), when, sure, behind);
            }
            Value::Seq(s) if self.deep || !s.growable => {
                self.elements(s, when, sure, if s.growable { behind } else { how });
            }
            // It is no place that anything can lead to, but the name of what is in this one.
            Value::Owned(at, Owner::Own) => {
                for (case, loc) in at.cases() {
                    let v = self.mem.held(self.cx, loc);
                    self.go(&v, ty, smt::and(when, case), sure, how);
                }
            }
            Value::Owned(at, _) => {
                let to = ty.and_then(|ty| self.cx.layouts.leads_to(ty));
                self.there(at, to.as_ref(), when, sure);
            }
            Value::Cell(at) => self.there(at, None, when, sure),
            Value::Unknown if ty.is_none_or(|ty| self.cx.may_refer(ty)) => {
                let at = Where::Anywhere;
                self.all.push(Led { when, sure: false, at, ty: None, how: How::Unseen });
            }
            Value::Lazy(l) => self.made_up(l, when, how),
            Value::Iter(_) | Value::Held(..) | Value::Boxed(_) | Value::Seq(_) => {}
            Value::Unknown | Value::Brought(_) => {
                self.code |= ty.is_none_or(|ty| self.cx.layouts.may_lead_to_code(ty));
            }
            // It has no reference, or none that anybody can get out of it.
            Value::Word(..) | Value::Float(_) | Value::Bool(_) | Value::Tag(..) => {}
            Value::Ptr(at) if self.raw => {
                at.cases().iter().for_each(|(case, loc)| add(loc, *case, None, How::Anything));
                self.there(at, None, when, sure);
            }
            Value::Ptr(_) | Value::Fn(_) => {}
            Value::Guard(g) if self.deep => {
                g.cell.cases().iter().for_each(|(case, loc)| add(loc, *case, None, behind));
                self.there(&g.value, None, when, sure);
            }
            Value::Guard(_) | Value::Message(_) | Value::Sink(_) => {}
        }
    }

    /// The same of a value that is made up. As long as nobody looked at it, it leads to where
    /// whoever made it can have let it lead.
    fn made_up(&mut self, l: &Lazy, when: Pred, how: How) {
        if let Some(made) = l.cell.get() {
            if let Some(when) = once(&mut self.made, std::ptr::from_ref(made), when) {
                self.go(&made.0, Some(&l.ty), when, false, how);
            }
            return;
        }
        if let Some((_, a, b)) = l.either.as_deref() {
            self.made_up(a, when, how);
            self.made_up(b, when, how);
        }
        if let Some(among) = l.among.as_deref() {
            self.elements(&among.of, when, false, how);
        }
        self.code |= self.cx.layouts.may_lead_to_code(&l.ty);
        self.one_of(l.by, &l.ty, when, how);
    }

    fn one_of(&mut self, by: Maker, ty: &Ty, when: Pred, how: How) {
        if let Some(n) = by.source.filter(|_| self.cx.may_refer(ty)) {
            self.all.push(Led { when, sure: false, at: Where::Among(n), ty: None, how });
        }
    }

    /// The same of what is at a place that the value leads to.
    fn there(&mut self, at: &Target, ty: Option<&Ty>, when: Pred, sure: bool) {
        if !self.deep {
            return;
        }
        for (case, loc) in &at.cases() {
            // What nobody wrote to has in it what it had when the function was called.
            if self.mem.there(loc.slot).is_none() {
                continue;
            }
            if let Some(when) = once(&mut self.seen, (*loc).clone(), smt::and(when, *case)) {
                let v = self.mem.held(self.cx, loc);
                self.go(&v, ty, when, sure, How::Behind);
            }
        }
    }

    fn elements(&mut self, s: &Seq, when: Pred, sure: bool, how: How) {
        if Num::of(&s.elem).is_some() {
            return;
        }
        let one = |i: &Index| matches!(i, Index::At(k) if constant(s.len).is_some_and(|n| *k < n));
        let is_plain = |writes: &[(Index, Value)]| writes.iter().all(|(i, _)| one(i));
        let sure =
            sure && matches!(&*s.contents, Contents::Base { writes, .. } if is_plain(writes));
        s.contents.has(&mut |c| {
            if let Contents::Base { rest, writes } = c {
                match rest {
                    Rest::Fill(v) => self.go(v, Some(&s.elem), when, false, how),
                    Rest::Each(_) | Rest::Unknown => {
                        self.go(&Value::Unknown, Some(&s.elem), when, false, how);
                    }
                    Rest::Origin(n) => {
                        let (by, read, among) = self.cx.known_of(*n);
                        read.iter().for_each(|v| self.go(v, Some(&s.elem), when, false, how));
                        if let Some(of) = among {
                            self.elements(&of, when, false, how);
                        }
                        self.one_of(by, &s.elem, when, how);
                    }
                    Rest::Nothing | Rest::Seen(..) | Rest::Over(_) => {}
                }
                writes.iter().for_each(|(_, v)| self.go(v, Some(&s.elem), when, sure, how));
            }
            None
        });
    }
}

impl<'a> Symbols<'a> {
    fn walk<'s, 'm>(&'s self, mem: &'m Memory, deep: bool, raw: bool) -> Walk<'s, 'm, 'a> {
        let (all, seen, made) = (Vec::new(), Vec::new(), Vec::new());
        Walk { cx: self, mem, all, deep, raw, seen, code: false, made }
    }

    /// Where the references in a value lead.
    fn all_led(&self, mem: &Memory, v: &Value, ty: Option<&Ty>, deep: bool) -> Vec<Led> {
        let mut walk = self.walk(mem, deep, false);
        walk.go(v, ty, smt::truth(true), true, How::Part);
        walk.all
    }

    /// The places that have something which whoever has a value can free or move: those that it
    /// can write to, and all cells.
    fn may_leave(&self, mem: &Memory, v: &Value, ty: Option<&Ty>, out: &mut Left) {
        let of_cells = |ty: Option<&Ty>| ty.is_none_or(|ty| self.layouts.reaches_a_cell(ty));
        let is_a_way = |ty: &Ty| self.layouts.can_write_through(ty) || of_cells(Some(ty));
        if !ty.is_none_or(is_a_way) {
            return;
        }
        let mut parts: Vec<(Value, Option<Ty>)> = Vec::new();
        let mut at_all = |at: &Target, to: Option<&Ty>, mutable: bool| {
            for (_, loc) in at.cases() {
                if matches!(loc.slot, Slot::Cell(_)) {
                    out.places.insert((loc.slot, 0));
                } else if mutable && to.is_none_or(|to| self.may_own(to)) {
                    out.places.extend(mem.owners_on(self, loc));
                }
                if !out.seen.contains(loc) {
                    out.seen.push((*loc).clone());
                    parts.push((mem.held(self, loc), to.cloned()));
                }
            }
        };
        let to = || ty.and_then(|ty| self.layouts.leads_to(ty));
        let each = |vs: &[Value], tys: &[Field]| -> Vec<(Value, Option<Ty>)> {
            let tys = tys.iter().map(|f| Some(f.ty.clone())).chain(std::iter::repeat(None));
            vs.iter().cloned().zip(tys).collect()
        };
        match v {
            Value::Ref(at) | Value::Ptr(at) => match ty.map(|ty| self.layouts.shape(ty)) {
                Some(Shape::Pointer { to, mutable, .. }) => at_all(at, Some(&to), mutable),
                _ => at_all(at, None, true),
            },
            Value::Cell(at) => {
                let ty = at.cases().first().and_then(|(_, loc)| self.type_in(loc.slot));
                at_all(at, ty.as_ref(), true);
            }
            Value::Owned(at, Owner::Own) => {
                parts.extend(at.cases().iter().map(|(_, loc)| (mem.held(self, loc), ty.cloned())));
            }
            Value::Owned(at, _) => at_all(at, to().as_ref(), false),
            Value::Boxed(v) => parts.push(((**v).clone(), to())),
            Value::Held(_, v) => {
                parts.push(((**v).clone(), ty.and_then(|ty| self.layouts.wrapped(ty))));
            }
            Value::Record(def, vs) => parts = each(vs, &def.fields),
            Value::Closure(name, vs) => {
                let tys = self.captured.borrow().get(&**name).cloned().flatten();
                let ty = |k: usize| tys.as_ref().and_then(|tys| tys.get(k).cloned());
                parts.extend(vs.iter().enumerate().map(|(k, v)| (v.clone(), ty(k))));
            }
            Value::Enum(e) => {
                for (k, vs) in &e.payload {
                    let of = e.def.variants.get(*k as usize);
                    parts.extend(each(vs, of.map_or(&[][..], |of| &of.payload.fields)));
                }
            }
            Value::Seq(s) if Num::of(&s.elem).is_none() => {
                let mut add = |v: &Value| parts.push((v.clone(), Some(s.elem.clone())));
                s.contents.has(&mut |c| {
                    if let Contents::Base { rest, writes } = c {
                        match rest {
                            Rest::Fill(v) => add(v),
                            Rest::Each(_) | Rest::Unknown => add(&Value::Unknown),
                            Rest::Origin(n) => {
                                let (by, read, of) = self.known_of(*n);
                                out.among.extend(by.source);
                                read.iter().for_each(&mut add);
                                of.iter().for_each(|of| add(&Value::Seq((**of).clone())));
                            }
                            Rest::Nothing | Rest::Seen(..) | Rest::Over(_) => {}
                        }
                        writes.iter().for_each(|(_, v)| add(v));
                    }
                    None
                });
            }
            Value::Lazy(l) => match (l.cell.get(), l.either.as_deref()) {
                (Some((made, _)), _) => parts.push((made.clone(), Some(l.ty.clone()))),
                (None, Some((_, a, b))) => {
                    parts.extend([a, b].map(|l| (Value::Lazy(l.clone()), Some(l.ty.clone()))));
                }
                (None, None) => {
                    if of_cells(Some(&l.ty)) {
                        out.places.insert((Slot::Cell(0), 0));
                    }
                    out.among.extend(l.by.source);
                    let of = l.among.iter().map(|among| Value::Seq((*among.of).clone()));
                    parts.extend(of.map(|of| (of, None)));
                }
            },
            Value::Guard(g) => at_all(&g.value, None, g.mutable),
            // What a value of the caller has in it is for `may_be_kept` to say.
            Value::Unknown => out.any |= ty.is_none_or(|ty| self.may_refer(ty)),
            Value::Iter(it) => {
                it.each_target(&mut |at| {
                    // What it is over stays where it is, but not what an element has.
                    let elem = at.cases().first().and_then(|(_, loc)| match mem.read(self, loc) {
                        Value::Seq(s) => Some((s.elem, s.len)),
                        _ => None,
                    });
                    match elem {
                        Some((elem, len)) => {
                            let step = Step::Window(smt::word(0, USIZE_WIDTH), len, false);
                            at_all(&at.step(step), Some(&Ty::Slice(Box::new(elem))), true);
                        }
                        None => at_all(at, None, true),
                    }
                });
                parts.extend(it.functions().into_iter().map(|f| (f, None)));
                parts.extend(it.items_left(self).into_iter().map(|(_, v, ty)| (v, ty)));
            }
            _ => {}
        }
        for (v, ty) in parts {
            self.may_leave(mem, &v, ty.as_ref(), out);
        }
    }

    /// The places that somebody who has these values can make a reference to, but for those that
    /// are there, and nobody writes to them, as long as the function runs. The second is whether
    /// that is all.
    pub(super) fn reach(
        &self,
        mem: &Memory,
        all: &[(&Value, Option<&Ty>)],
    ) -> (BTreeSet<Slot>, bool) {
        let ends = |slot: &Slot| match slot {
            // What is in a cell or an `Rc` is written by whoever has one, and gone with the last.
            Slot::Local { .. } | Slot::Heap(_) => true,
            slot if self.is_kept_in(slot) => true,
            // It is there for as long as anybody looks, but the function can write to it.
            Slot::Outside(_) if !self.frozen.borrow().contains(slot) => true,
            Slot::Outside(_) => self.has_an_owner(&mem.held(self, &Loc::slot(*slot))),
            Slot::Nowhere(_) | Slot::Steps | Slot::Lent(_) | Slot::Cell(_) => false,
        };
        self.reach_those(mem, all, &ends)
    }

    /// Whether a place is what a cell or an `Rc` has in it.
    fn is_kept_in(&self, slot: &Slot) -> bool {
        matches!(slot, Slot::Cell(_)) || self.is_in_shared(&Target::At(Loc::slot(*slot)))
    }

    /// The same of the places that are asked for.
    pub(super) fn reach_those(
        &self,
        mem: &Memory,
        all: &[(&Value, Option<&Ty>)],
        is_one: &dyn Fn(&Slot) -> bool,
    ) -> (BTreeSet<Slot>, bool) {
        let (found, is_all) = self.parts_reached(mem, all);
        // What a `Vec` has can have a place of its own on the heap, and that is written then.
        let on_the_way = found.iter().flat_map(|loc| mem.owners_on(self, loc));
        (on_the_way.map(|(slot, _)| slot).filter(is_one).collect(), is_all)
    }

    /// The same, with which part of each place it is.
    fn parts_reached(&self, mem: &Memory, all: &[(&Value, Option<&Ty>)]) -> (Vec<Loc>, bool) {
        let mut walk = self.walk(mem, true, true);
        all.iter().for_each(|(v, ty)| walk.go(v, *ty, smt::truth(true), true, How::Part));
        let mut found = Vec::new();
        let mut is_all = true;
        let mut open: Vec<Where> = walk.all.into_iter().map(|led| led.at).collect();
        open.extend(walk.seen.into_iter().map(|(at, _)| Where::At(at)));
        let mut lent = BTreeSet::new();
        while let Some(at) = open.pop() {
            let loc = match at {
                Where::At(at) => at,
                Where::Among(n) => {
                    is_all &= self.are_of(n, &mut found);
                    continue;
                }
                Where::Anywhere => {
                    is_all = false;
                    continue;
                }
            };
            // What it stands for is told for it, and none of those stands for another one.
            if let Some(n) = self.led_from.borrow().get(&loc.slot) {
                open.push(Where::Among(*n));
                continue;
            }
            if let Some(n) = self.lent_at.borrow().get(&loc.slot).filter(|n| lent.insert(**n)) {
                open.extend(self.lenders(*n).into_iter().map(|(loc, _)| Where::At(loc)));
            }
            found.push(loc);
        }
        (found, is_all)
    }

    /// Take up the places of a source. False when it has others.
    fn are_of(&self, n: u32, found: &mut Vec<Loc>) -> bool {
        let source = &self.sources.borrow()[n as usize];
        found.extend(source.places.iter().map(|p| Loc::slot(p.slot)));
        found.extend(source.in_a_cell.then_some(Loc::slot(A_CELL)));
        source.is_all
    }

    /// Whether one of some values leads to code that is not here, which can keep what the others
    /// lead to.
    pub(crate) fn reaches_code(&self, mem: &Memory, all: &[Value], tys: &[Ty]) -> bool {
        let mut walk = self.walk(mem, true, true);
        let is_plain = |(i, _): &(usize, &Value)| tys.get(*i).and_then(Num::of).is_some();
        for (i, v) in all.iter().enumerate().filter(|one| self.lets_keep && !is_plain(one)) {
            walk.go(v, tys.get(i), smt::truth(true), true, How::Part);
        }
        walk.code
    }

    /// The places that code which is not here can look at when it runs, given some values: what
    /// these lead to, what it kept, and what was behind a `&` before the function ran.
    pub(super) fn seen_by_others(
        &self,
        mem: &Memory,
        given: &[(&Value, Option<&Ty>)],
    ) -> (Vec<Loc>, bool) {
        let (mut found, mut is_all) = self.parts_reached(mem, given);
        for n in &*mem.kept {
            is_all &= self.are_of(*n, &mut found);
        }
        found.extend(self.frozen.borrow().iter().map(|slot| Loc::slot(*slot)));
        found.retain(|loc| loc.slot != A_CELL);
        (found, is_all)
    }

    /// `unsafe` code can say of the references in a value that they live as long as it likes.
    pub(crate) fn lets_go(&self, mem: &Memory, one: (&Value, Option<&Ty>)) {
        if self.lets_keep {
            let (places, _) = self.reach(mem, &[one]);
            self.let_loose.borrow_mut().extend(places);
        }
    }

    /// Those of some places that a reference can lead to which lives longer than they do, as far
    /// as the compiler sees.
    fn of_no_life(&self, mem: &Memory, places: BTreeSet<Slot>) -> BTreeSet<Slot> {
        let mut all = self.let_loose.borrow().clone();
        // A raw pointer to a reference makes one of that, too.
        let exposed: Vec<Slot> =
            all.iter().copied().filter(|at| mem.there(*at).is_some()).collect();
        for slot in exposed {
            all.extend(self.reach(mem, &[(&mem.held(self, &Loc::slot(slot)), None)]).0);
        }
        let is_one = |slot: &Slot| {
            let mut at = Some(*slot);
            while let Some(slot) = at {
                if all.contains(&slot) {
                    return true;
                }
                at = self.was_in.borrow().get(&slot).copied();
            }
            false
        };
        places.into_iter().filter(is_one).collect()
    }

    /// Whether a value can free something that a reference into it leads to.
    fn has_an_owner(&self, v: &Value) -> bool {
        let any = |vs: &[Value]| vs.iter().any(|v| self.has_an_owner(v));
        match v {
            Value::Lazy(l) => self.layouts.may_own_heap(&l.ty),
            Value::Boxed(_) | Value::Unknown | Value::Brought(_) => true,
            // It is asked for by itself.
            Value::Owned(..) => false,
            Value::Seq(s) => s.growable || self.layouts.may_own_heap(&s.elem),
            Value::Held(_, v) => self.has_an_owner(v),
            Value::Record(_, vs) | Value::Closure(_, vs) => any(vs),
            Value::Enum(e) => e.payload.values().any(|vs| any(vs)),
            _ => false,
        }
    }

    /// Those of some places that something can be taken out of by whoever has a value.
    pub(crate) fn writable(
        &self,
        mem: &Memory,
        (v, ty): (&Value, Option<&Ty>),
        of: &BTreeSet<Slot>,
    ) -> BTreeSet<Slot> {
        let mut left = Left::default();
        self.may_leave(mem, v, ty, &mut left);
        if left.any {
            return of.clone();
        }
        let mut all = BTreeSet::new();
        for (slot, _) in left.places {
            match self.led_from.borrow().get(&slot) {
                Some(n) => _ = left.among.insert(*n),
                None => _ = all.insert(slot),
            }
        }
        for n in left.among {
            let source = &self.sources.borrow()[n as usize];
            all.extend(source.places.iter().filter(|p| p.writes).map(|p| p.slot));
        }
        &all & of
    }

    /// Where it is counted for a place how often something may have left it. What a variable has in
    /// it can get a place of its own at any time, and is what it had then. A cell can be another
    /// one.
    fn first_home(&self, slot: Slot) -> Slot {
        let mut slot = slot;
        while let Some(before) = self.was_in.borrow().get(&slot).copied() {
            slot = before;
        }
        if matches!(slot, Slot::Cell(_)) { Slot::Cell(0) } else { slot }
    }

    /// A number for some places that a reference can lead to, and for those of them that something
    /// can be taken out of through it.
    pub(super) fn new_source(
        &self,
        mem: &Memory,
        (slots, writes): (&BTreeSet<Slot>, &BTreeSet<Slot>),
        is_all: bool,
    ) -> Option<u32> {
        if slots.is_empty() && is_all {
            return None;
        }
        let place = |slot: &Slot| OneOf {
            slot: *slot,
            life: mem.life(*slot),
            owns: self.has_an_owner(&mem.held(self, &Loc::slot(*slot))),
            writes: writes.contains(slot),
            left: mem.left_but(None, self.first_home(*slot)),
            was: mem.what_is_at(*slot),
        };
        let places = slots.iter().filter(|slot| **slot != A_CELL).map(place).collect();
        let in_a_cell = slots.iter().any(|slot| self.is_kept_in(slot));
        let mut all = self.sources.borrow_mut();
        all.push(Source { places, is_all, in_a_cell });
        Some(all.len() as u32 - 1)
    }

    /// Whether a place stands for other ones that are there as well, and what is written to it is
    /// not seen in those. While there is only the reference to it nobody looks there. Of what was
    /// [`written_as_lent`](Memory::written_as_lent) it is seen.
    pub(crate) fn stands_for_others(&self, at: &Target) -> bool {
        let (led, lent) = (self.led_from.borrow(), self.lent_at.borrow());
        let stands = |slot: &Slot| led.contains_key(slot) && !lent.contains_key(slot);
        !led.is_empty() && at.cases().iter().any(|(_, loc)| stands(&loc.slot))
    }

    /// Something is written through `by`. Of each place that can stand for others, those that are
    /// as good for it afterwards as they are now: for `by` all that nobody else wrote to, and for
    /// another one those that `by` does not lead to.
    pub(super) fn not_ended_by(&self, mem: &Memory, by: Slot) -> Vec<(Slot, Slot)> {
        let (led, sources) = (self.led_from.borrow(), self.sources.borrow());
        let Some(own) = led.get(&by).map(|n| &sources[*n as usize]) else { return Vec::new() };
        let may_lead = |slot: Slot| !own.is_all || own.places.iter().any(|p| p.slot == slot);
        let mut all = Vec::new();
        for (one, n) in led.iter() {
            let places = sources[*n as usize].places.iter();
            let good = places.filter(|p| *one == by || !may_lead(p.slot));
            let good = good.filter(|p| p.is_as_it_was(self, mem, Some(*one)));
            all.extend(good.map(|p| (*one, p.slot)));
        }
        all
    }

    /// Whether there is such a place by now.
    pub(crate) fn has_stand_ins(&self) -> bool {
        !self.led_from.borrow().is_empty()
    }

    /// Whether one of the places of a source may not be there as long as the function runs. Of a
    /// reference that is not followed only that matters, since nothing is known of what is there.
    pub(super) fn can_be_gone(&self, n: u32) -> bool {
        let source = &self.sources.borrow()[n as usize];
        let stays = |p: &OneOf| matches!(p.slot, Slot::Outside(_)) && !p.owns;
        !source.is_all || source.in_a_cell || !source.places.iter().all(stays)
    }

    /// Whether a place stands for others of which one can be in a cell or an `Rc`.
    pub(super) fn can_be_in_a_cell(&self, slot: Slot) -> bool {
        let n = self.led_from.borrow().get(&slot).copied();
        n.is_some_and(|n| self.sources.borrow()[n as usize].in_a_cell)
    }

    /// Whether there is a reference by now that can lead into one.
    pub(super) fn may_lead_into_cells(&self) -> bool {
        self.how_many_cells() > 0 || self.sources.borrow().iter().any(|s| s.in_a_cell)
    }

    /// A call is over that is not run here, and has written what it does.
    pub(super) fn has_written(&self, mem: &Memory) {
        if let Some(n) = self.source.get() {
            self.are_as_in(mem, n as usize);
        }
    }

    /// The sources from this one on are of places that have in them by now what is there.
    pub(super) fn are_as_in(&self, mem: &Memory, from: usize) {
        for source in &mut self.sources.borrow_mut()[from..] {
            source.places.iter_mut().for_each(|p| p.was = mem.what_is_at(p.slot));
        }
    }

    /// The number for a reference that can lead anywhere at all.
    pub(crate) fn any_source(&self) -> u32 {
        self.new_source(&Memory::default(), (&BTreeSet::new(), &BTreeSet::new()), false)
            .expect("not all")
    }

    /// Whoever left a value that is made now.
    pub(crate) fn anybody(&self) -> Maker {
        Maker { source: self.source.get(), ..Maker::ANYWHERE }
    }

    /// The same for an earlier round of a loop.
    pub(crate) fn a_round(&self) -> Maker {
        Maker { source: self.source.get(), ..Maker::ROUND }
    }

    /// Whether a value of a type can have a reference in it that somebody can look through here.
    /// Of a type parameter nobody can.
    fn may_refer(&self, ty: &Ty) -> bool {
        self.refers(ty, &mut BTreeSet::new())
    }

    fn refers(&self, ty: &Ty, seen: &mut BTreeSet<String>) -> bool {
        if let Some(held) = self.layouts.wrapped(ty) {
            return self.refers(&held, seen);
        }
        if !seen.insert(ty_label(ty)) {
            return false;
        }
        match self.layouts.shape(ty) {
            Shape::Int(_) | Shape::Float(_) | Shape::Bool | Shape::Str | Shape::String => false,
            Shape::Pointer { raw, .. } => !raw,
            Shape::Record(def) => def.fields.iter().any(|f| self.refers(&f.ty, seen)),
            Shape::Enum(def) => {
                let mut all = def.variants.iter().flat_map(|v| &v.payload.fields);
                all.any(|f| self.refers(&f.ty, seen))
            }
            Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) | Shape::Box(t) => {
                self.refers(&t, seen)
            }
            Shape::Iter { .. } | Shape::Chars => true,
            Shape::Opaque(name) if self.layouts.takes_no_reference(&name) => false,
            Shape::Opaque(name) => match self.layouts.cell(ty) {
                Some(of) => self.refers(&of.of, seen),
                None => !self.type_params.contains(&*name),
            },
        }
    }
}

impl<'a> Machine<'_, 'a> {
    /// What is in some places is moved or freed, so nothing leads there through them from now on.
    fn leads_past(&self, st: &mut State, left: &Left, others: &mut [Value]) {
        // One can stand for one of several others, or for any.
        let mut may = BTreeSet::new();
        let mut any = left.any;
        let home = |slot: Slot| self.cx.first_home(slot);
        let stands_for =
            |slot: &Slot| self.cx.led_from.borrow().get(slot).map(|n| (Some(*slot), *n));
        let by_place = left.places.iter().filter_map(|(slot, _)| stands_for(slot));
        for (by, n) in by_place.chain(left.among.iter().map(|n| (None, *n))) {
            let source = &self.cx.sources.borrow()[n as usize];
            may.extend(source.places.iter().filter(|p| p.writes).map(|p| (by, home(p.slot))));
            any |= !source.is_all;
        }
        let may_be = |slot: Slot| any || may.iter().any(|(_, at)| *at == home(slot));
        st.mem.repoint(self.cx, &left.places, &may_be, others);
        let of: BTreeSet<Slot> = left.places.iter().map(|(slot, _)| home(*slot)).collect();
        of.into_iter().for_each(|slot| st.mem.leaves(slot));
        may.iter().for_each(|(by, slot)| st.mem.leaves_by(*by, *slot));
        if any {
            st.mem.leaves(Slot::Steps);
        }
    }

    /// A value whose references to slices and texts lead to the elements that a `Vec` or a `String`
    /// has, and not to the variable that this is in.
    pub(crate) fn by_elements(&self, st: &State, v: &Value, ty: Option<&Ty>) -> Value {
        let of = |at: &Target| at.map(&mut |loc| self.elements_at(st, loc));
        let each = |vs: &[Value], tys: &[Field]| -> Vec<Value> {
            let tys = tys.iter().map(|f| Some(&f.ty)).chain(std::iter::repeat(None));
            vs.iter().zip(tys).map(|(v, ty)| self.by_elements(st, v, ty)).collect()
        };
        match v {
            Value::Ref(at) => match ty.map(|ty| self.cx.layouts.shape(ty)) {
                Some(Shape::Pointer { to, .. })
                    if matches!(self.cx.layouts.shape(&to), Shape::Slice(_) | Shape::Str) =>
                {
                    Value::Ref(of(at))
                }
                _ => v.clone(),
            },
            Value::Record(def, vs) => Value::Record(def.clone(), each(vs, &def.fields)),
            Value::Enum(e) => {
                let mut e = e.clone();
                for (k, vs) in &mut e.payload {
                    let fields = e.def.variants.get(*k as usize).map(|v| &v.payload.fields[..]);
                    *vs = each(vs, fields.unwrap_or(&[]));
                }
                Value::Enum(e)
            }
            Value::Iter(it) => {
                let mut it = it.clone();
                it.each_borrowed(&mut |at| *at = of(at));
                Value::Iter(it)
            }
            _ => v.clone(),
        }
    }

    /// The same for a place that a value is moved out of, or dropped at.
    pub(crate) fn leaves_place(&self, frame: &Frame<'a>, st: &mut State, p: &Place) {
        if self.place_ty(frame, p).is_some_and(|ty| self.cx.may_own(&ty)) {
            if let Some(at) = self.locate(frame, st, p) {
                let mut left = Left::default();
                at.each(&mut |loc| left.places.extend(st.mem.owners_on(self.cx, loc)));
                self.leads_past(st, &left, &mut []);
            }
        }
    }

    /// What somebody sees in a variable who has a reference to it when what it owned was moved out
    /// of it.
    pub(crate) fn is_left(&self, frame: &Frame<'a>, st: &mut State, p: &Place) {
        if self.place_ty(frame, p).is_none_or(|ty| !self.cx.may_own(&ty)) {
            return;
        }
        let Some(at) = self.locate(frame, st, p) else { return };
        let mut is_seen = false;
        at.each(&mut |loc| is_seen |= self.cx.borrowed.borrow().contains(&loc.slot));
        if is_seen {
            let _ = st.mem.put(self.cx, &at, Value::Unknown);
        }
    }

    /// A call begins that is not run here, but told what it does. It gets nothing through which it
    /// can look at what is gone, it may free what it can write to, and it can return or leave a
    /// reference to all that it was given.
    pub(crate) fn begins_to_look_away(
        &mut self,
        st: &mut State,
        args: &mut [Value],
        (tys, ret): (&[Ty], &Ty),
    ) {
        if !self.cx.lets_loose {
            return;
        }
        for (i, v) in args.iter().enumerate() {
            for (how, freed) in self.all_loose(st, (v, tys.get(i)), None, true) {
                if how == How::Behind || how == How::Unseen && self.cx.loosened.get() {
                    self.unless(st, freed.maybe, MAYBE_GONE);
                }
            }
        }
        let mut left = Left::default();
        for (i, v) in args.iter().enumerate() {
            self.cx.may_leave(&st.mem, v, tys.get(i), &mut left);
        }
        self.leads_past(st, &left, args);
        let writes =
            |ty: &Ty| self.cx.layouts.can_write_through(ty) && self.cx.may_refer(ty.referent());
        if self.cx.may_refer(ret) || tys.iter().any(writes) {
            let given: Vec<_> = args.iter().enumerate().map(|(i, v)| (v, tys.get(i))).collect();
            let (mut places, is_all) = self.cx.reach(&st.mem, &given);
            // Not each cell has a place here, and what is called can put others there.
            if tys.iter().any(|ty| self.cx.layouts.reaches_a_cell(ty)) {
                places.insert(A_CELL);
            }
            let writes = given.iter().flat_map(|one| self.cx.writable(&st.mem, *one, &places));
            let all = (&places, &writes.collect());
            self.cx.source.set(self.cx.new_source(&st.mem, all, is_all));
        }
    }

    /// Code that came from elsewhere is given some values, and can keep the references in them
    /// that live long enough.
    pub(crate) fn may_be_kept(&self, st: &mut State, args: &[Value], tys: &[Ty]) {
        if !self.cx.lets_keep {
            return;
        }
        let given: Vec<_> = args.iter().enumerate().map(|(i, v)| (v, tys.get(i))).collect();
        let (places, _) = self.cx.reach(&st.mem, &given);
        let places = self.cx.of_no_life(&st.mem, places);
        if let Some(n) = self.cx.new_source(&st.mem, (&places, &BTreeSet::new()), true) {
            Rc::make_mut(&mut st.mem.kept).insert(n);
        }
    }

    /// Such code runs again, or can do so from now on: show that what it may have kept leads to
    /// what is there still. `ending` is a call that returns.
    pub(crate) fn kept_none_loose(&mut self, st: &State, ending: Option<u32>) {
        for n in &*st.mem.kept.clone() {
            let lost = self.one_lost_of(st, *n, None, ending);
            self.unless(st, lost, KEPT);
        }
    }

    /// The places that a reference in a value of an earlier round can lead to. `None` where one
    /// of them need not be there in the next one.
    pub(crate) fn led_to_in_a_round(
        &self,
        (before, st): (&State, &State),
        v: &Value,
        ty: Option<&Ty>,
    ) -> Option<BTreeSet<Slot>> {
        let (found, is_all) = self.cx.reach(&st.mem, &[(v, ty)]);
        (is_all && found.iter().all(|slot| self.was_there(before, *slot))).then_some(found)
    }

    /// The places that a reference which a round leaves somewhere leads to, and that were not there
    /// before the loop.
    pub(crate) fn leads_to_new_ones(
        &self,
        (before, st): (&State, &State),
        loc: &Loc,
    ) -> BTreeSet<Slot> {
        let v = st.mem.held(self.cx, loc);
        let (found, _) = self.cx.reach(&st.mem, &[(&v, None)]);
        found.into_iter().filter(|slot| !self.was_there(before, *slot)).collect()
    }

    fn was_there(&self, before: &State, slot: Slot) -> bool {
        slot == A_CELL || before.mem.there(slot).is_some() || self.cx.at_entry(slot).is_some()
    }

    /// When one of the places is gone that `by` can stand for, or where it was there.
    pub(super) fn one_lost(&self, st: &State, by: Slot) -> Pred {
        let n = self.cx.led_from.borrow().get(&by).copied();
        n.map_or(smt::truth(false), |n| self.one_lost_of(st, n, Some(by), None))
    }

    /// When one of the places of a source is gone, but for what left it through `by`. `ending` is
    /// a call that returns.
    fn one_lost_of(&self, st: &State, n: u32, by: Option<Slot>, ending: Option<u32>) -> Pred {
        let source = &self.cx.sources.borrow()[n as usize];
        let mut any = vec![smt::truth(!source.is_all)];
        for p in &source.places {
            if matches!(p.slot, Slot::Local { call, .. } if ending == Some(call)) {
                return smt::truth(true);
            }
            let other = st.mem.life(p.slot) != p.life
                || p.owns && st.mem.left_but(by, self.cx.first_home(p.slot)) != p.left
                // To write there is the end of the reference, too.
                || !p.is_as_it_was(self.cx, &st.mem, by);
            any.push(smt::or(smt::truth(other), self.lost_itself(st, p.slot).maybe));
        }
        smt::any(&any)
    }

    /// When what a reference leads to is not there any more.
    pub(crate) fn lost(&self, st: &State, slot: Slot) -> Freed {
        let freed = self.lost_itself(st, slot);
        Freed { maybe: smt::or(freed.maybe, self.one_lost(st, slot)), ..freed }
    }

    /// The same, but for what the place can stand for.
    fn lost_itself(&self, st: &State, slot: Slot) -> Freed {
        match slot {
            // One of a call that goes on is moved to the heap when it is gone, or was never
            // written, as what takes no space is not.
            Slot::Local { call, .. } if self.active.contains(&call) => st.mem.freed(slot),
            slot => self.gone(st, slot),
        }
    }

    /// When what each reference in a value leads to is not there any more. `ending` is a call that
    /// returns, whose variables are gone after that.
    fn all_loose(
        &self,
        st: &State,
        (v, ty): (&Value, Option<&Ty>),
        ending: Option<u32>,
        deep: bool,
    ) -> Vec<(How, Freed)> {
        let mut out = Vec::new();
        for led in self.cx.all_led(&st.mem, v, ty, deep) {
            let certain = Freed { surely: smt::truth(true), maybe: smt::truth(true) };
            let gone = match &led.at {
                Where::Anywhere => certain,
                Where::At(Loc { slot: Slot::Local { call, .. }, .. }) if ending == Some(*call) => {
                    certain
                }
                Where::At(at) => {
                    let n = self.cx.led_from.borrow().get(&at.slot).copied();
                    let freed = self.lost_itself(st, at.slot);
                    let one = |n| self.one_lost_of(st, n, Some(at.slot), ending);
                    Freed { maybe: smt::or(freed.maybe, n.map_or(smt::truth(false), one)), ..freed }
                }
                Where::Among(n) => Freed {
                    maybe: self.one_lost_of(st, *n, None, ending),
                    surely: smt::truth(false),
                },
            };
            if smt::truth_of(gone.maybe) == Some(false) {
                continue;
            }
            let (needs, known) = match &led.at {
                Where::At(at) => self.cx.needs_bytes(&st.mem, at, led.ty.as_ref()),
                _ => (smt::truth(true), false),
            };
            let mut freed = gone.within(smt::and(led.when, needs));
            if !(led.sure && known) {
                freed.surely = smt::truth(false);
            }
            out.push((led.how, freed));
        }
        out
    }

    /// Whether a value has to be looked at when it is copied.
    pub(crate) fn may_have_loose(&self, st: &State, v: &Value) -> bool {
        self.cx.lets_loose && !self.all_loose(st, (v, None), None, false).is_empty()
    }

    /// Show that each reference in a value that is copied leads to something.
    pub(crate) fn none_loose(&mut self, st: &State, v: &Value, ty: Option<&Ty>) {
        for (how, freed) in self.all_loose(st, (v, ty), None, false) {
            match how {
                How::Part => self.none_gone(st, freed, GONE, MAYBE_GONE),
                How::Unseen if self.cx.loosened.get() => self.unless(st, freed.maybe, MAYBE_GONE),
                _ => {}
            }
        }
    }

    /// The same for a value that a call returns, and for all that it leads to.
    pub(crate) fn returns_none_loose(
        &mut self,
        st: &State,
        v: &Value,
        ty: Option<&Ty>,
        ending: Option<u32>,
    ) {
        if !self.cx.lets_loose {
            return;
        }
        for (how, freed) in self.all_loose(st, (v, ty), ending, true) {
            match how {
                How::Part => self.none_gone(st, freed, RETURNED, LOOSE),
                // It is no error by itself, but whoever is given it can read it and has no way to
                // know better.
                How::Behind => self.unless(st, freed.maybe, LOOSE_BEHIND),
                How::Unseen if self.cx.loosened.get() => self.unless(st, freed.maybe, LOOSE),
                How::Anything | How::Unseen => {}
            }
        }
    }

    /// Whether a reference in a value may lead to what is not there any more.
    pub(crate) fn may_be_loose(&self, st: &State, v: &Value, ty: Option<&Ty>) -> bool {
        let all = match self.cx.lets_loose {
            true => self.all_loose(st, (v, ty), None, true),
            false => Vec::new(),
        };
        all.iter().any(|(_, freed)| !self.never(smt::and(st.path, freed.maybe)))
    }

    /// Show that each reference which a function that returns leaves in what it was given leads to
    /// something.
    pub(crate) fn leaves_none_loose(&mut self, st: &State, ending: u32) {
        for slot in st.mem.written_outside(self.cx) {
            let v = st.mem.held(self.cx, &Loc::slot(slot));
            for (how, freed) in self.all_loose(st, (&v, None), Some(ending), true) {
                let is_one = match how {
                    How::Part | How::Behind => true,
                    How::Unseen => self.cx.loosened.get(),
                    How::Anything => false,
                };
                if is_one {
                    self.unless(st, freed.maybe, LOOSE_LEFT);
                }
            }
        }
    }
}

pub(crate) const GONE: &str = "a reference is used after what it pointed at was freed";
pub(crate) const MAYBE_GONE: &str = "whether what is used was freed";
const RETURNED: &str = "a reference is returned to what is not there any more";
const KEPT: &str = "whether code that came from elsewhere kept a reference to what is not there \
                    any more";
const LOOSE: &str = "whether what a reference leads to is there still";
const LOOSE_BEHIND: &str =
    "whether what is returned has a reference in it to what is not there any more";
const LOOSE_LEFT: &str =
    "whether what the function was given has a reference in it now to what is not there any more";
