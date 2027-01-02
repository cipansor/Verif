//! Where a `&mut` leads that a loop moves on, as in `at = &mut node.next`.
//!
//! After some rounds it leads to one of the places that such a one was made of, or to a part of
//! it. Which one is not known, so each of these places can hold anything by then, and what is
//! behind the `&mut` is anything too. That is all that is known: that the two are the same place
//! is forgotten, and nobody can tell. As long as the `&mut` is used nothing else leads there, and
//! what is read of one of the places after that is not known. For a raw pointer that leads there
//! too, which need not wait for that, a write through the `&mut` makes the places unknown again.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::loops::whole_elements;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::{Lost, Memory};
use crate::mir::exec::span::Keeps;
use crate::mir::exec::state::Frame;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Loc, Maker, Slot, Step, Value};
use crate::mir::parse::Ty;
use crate::smt;

/// A place that a `&mut` was made of, and the type of what is there. `None` where it leads to an
/// element, or into a variant, and this is the whole of it, and where it is a slice, whose elements
/// can be other ones and not its length.
pub(super) type Lender = (Loc, Option<Ty>);

impl Symbols<'_> {
    /// Begin with a loop, whose `&mut`s are made of no place yet.
    pub(super) fn begins_to_lend(&self) -> u32 {
        let mut all = self.lenders.borrow_mut();
        all.push(Vec::new());
        all.len() as u32 - 1
    }

    /// Note each place that a `&mut` in a value leads to, besides those that one of the loop led
    /// to. `None` where that is not known. Otherwise whether there was a new one.
    pub(super) fn lends(&self, n: u32, mem: &Memory, v: &Value, ty: &Ty) -> Option<bool> {
        let mut found = Vec::new();
        self.led_to(n, mem, (v, ty), &mut found)?;
        let mut all = self.lenders.borrow_mut();
        let known = &mut all[n as usize];
        let before = known.len();
        for one in found {
            if !known.contains(&one) {
                known.push(one);
            }
        }
        Some(known.len() > before)
    }

    fn led_to(
        &self,
        n: u32,
        mem: &Memory,
        (v, ty): (&Value, &Ty),
        out: &mut Vec<Lender>,
    ) -> Option<()> {
        if !self.layouts.holds_exclusive(ty) {
            return Some(());
        }
        match (mem.opened(self, self.force(v)), self.layouts.shape(ty)) {
            (Value::Ref(at), Shape::Pointer { to, mutable: true, raw: false }) => {
                let mut known = true;
                let is_slice = matches!(self.layouts.shape(&to), Shape::Slice(_) | Shape::Str);
                at.each(&mut |loc| {
                    match self.lent_at.borrow().get(&loc.slot) {
                        Some(from) if *from == n => return,
                        // It was made in a loop that is in this one, or in a function that is
                        // called there, and is gone when that is.
                        Some(from) if *from > n => {
                            out.extend(self.behind_lent(n, *from));
                            return;
                        }
                        _ => {}
                    }
                    let is_plain =
                        |s: &Step| !matches!(s, Step::Recast | Step::Seen(_) | Step::Cursor(_));
                    let is_there = matches!(loc.slot, Slot::Outside(_)) || mem.holds(&loc.slot);
                    known &= loc.path.iter().all(is_plain) && is_there;
                    let whole = whole_elements(loc.clone());
                    let is_cut = whole != *loc;
                    out.push((whole, (!is_slice && !is_cut).then(|| to.clone())));
                });
                known.then_some(())
            }
            // A tuple does not say itself what is in it.
            (Value::Record(_, vs), Shape::Record(def)) if vs.len() == def.fields.len() => {
                let mut each = vs.iter().zip(&def.fields);
                each.try_for_each(|(v, f)| self.led_to(n, mem, (v, &f.ty), out))
            }
            (Value::Enum(e), Shape::Enum(def)) if e.def.variants.len() == def.variants.len() => {
                let mut there = (0..def.variants.len() as u32).filter(|k| e.admits(*k));
                there.try_for_each(|k| {
                    let fields = &def.variants[k as usize].payload.fields;
                    let vs = e.payload.get(&k).map_or(&[][..], Vec::as_slice);
                    let is_all = vs.len() == fields.len();
                    let mut each = vs.iter().zip(fields);
                    each.try_for_each(|(v, f)| self.led_to(n, mem, (v, &f.ty), out))?;
                    is_all.then_some(())
                })
            }
            (Value::Boxed(v), Shape::Box(to)) => self.led_to(n, mem, (&v, &to), out),
            _ => None,
        }
    }

    /// The places that the `&mut`s of a loop inside of this one were made of, but for those that
    /// one of this one leads to.
    fn behind_lent(&self, n: u32, inner: u32) -> Vec<Lender> {
        let mut out = Vec::new();
        let mut all = self.lenders(inner);
        while let Some((loc, ty)) = all.pop() {
            match self.lent_at.borrow().get(&loc.slot) {
                Some(from) if *from == n => {}
                Some(from) if *from > n => all.extend(self.lenders(*from)),
                _ => out.push((loc, ty)),
            }
        }
        out
    }

    /// The places that the `&mut`s of a loop were made of.
    pub(super) fn lenders(&self, n: u32) -> Vec<Lender> {
        self.lenders.borrow()[n as usize].clone()
    }

    /// An arbitrary value whose `&mut`s were made of the places of a loop.
    pub(super) fn lent(&self, n: u32, ty: &Ty, label: &str) -> Value {
        self.any_at(ty, label, None, Maker { lent: Some(n), ..self.a_round() })
    }
}

impl<'a> Machine<'_, 'a> {
    /// The same of what is in a variable, or in a part of one. `Some(false)` where no `&mut` is.
    pub(super) fn lends(&self, frame: &Frame<'a>, n: u32, mem: &Memory, loc: &Loc) -> Option<bool> {
        let ty = self.type_at(frame, mem, loc)?;
        self.cx.lends(n, mem, &mem.held(self.cx, loc), &ty)
    }

    /// Those of some places that a `&mut` is in which can be followed, but for those that led
    /// somewhere that is not known.
    pub(super) fn lent_in(
        &self,
        frame: &Frame<'a>,
        (n, strayed): (u32, &[Loc]),
        mem: &Memory,
        of: &[Loc],
    ) -> Vec<Loc> {
        let is_one = |loc: &&Loc| {
            let ty = self.type_at(frame, mem, loc);
            ty.is_some_and(|ty| self.cx.layouts.holds_exclusive(&ty))
                && !strayed.contains(loc)
                && self.lends(frame, n, mem, loc).is_some()
        };
        of.iter().filter(is_one).cloned().collect()
    }

    /// The type of what is in a place that changes in a loop, where that is known.
    pub(super) fn type_of(&self, frame: &Frame<'a>, n: u32, mem: &Memory, loc: &Loc) -> Option<Ty> {
        let lender = self.cx.lenders(n).into_iter().find(|(of, _)| of == loc);
        lender.and_then(|(_, ty)| ty).or_else(|| self.type_at(frame, mem, loc))
    }
}

impl Memory {
    /// Something was written where a `&mut` of a loop leads.
    pub(super) fn written_as_lent(&mut self, cx: &Symbols<'_>, slot: Slot) -> Result<(), Lost> {
        let Some(n) = cx.lent_at.borrow().get(&slot).copied() else { return Ok(()) };
        let as_it_was = cx.as_it_was(self, slot);
        for (loc, ty) in cx.lenders(n) {
            // The variable of a call that is over is gone, and so is what was freed.
            if !matches!(loc.slot, Slot::Outside(_)) && !self.holds(&loc.slot) {
                continue;
            }
            let was = self.held(cx, &loc);
            self.free(cx, &was, ty.as_ref(), smt::truth(true), false);
            let was = self.whole(cx, &was);
            let any = match ty {
                Some(ty) => cx.havoc(&was, Some(&ty), "", Keeps::Nothing),
                None => cx.havoc(&was, None, "", Keeps::Shape(self)),
            };
            self.write(cx, &loc, any, || Value::Unknown)?;
        }
        as_it_was.into_iter().for_each(|of| self.is_from(slot, of));
        Ok(())
    }
}
