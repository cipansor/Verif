//! What a value owns: the places that its boxes and buffers lead to, and what those own.
//!
//! Where paths of a program come together, a place can be led to by several others. A walk that
//! goes down each way by itself takes twice as long for each time that they did, so that a list
//! whose end was looked for takes as long as there are ways to get there. Here each place is
//! looked at once, after all of those that lead to it, with what is so on any of these ways.

use crate::mir::exec::layout::Field;
use crate::mir::exec::memory::{Freed, Memory};
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Contents, Index, Loc, Rest, Seq, Slot, Value, constant};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// What a value leads to, as far as it says so itself.
#[derive(Default)]
struct Ways {
    /// Each place with the type of what is there and when the value leads to it, certainly or for
    /// all that is known.
    to: Vec<(Loc, Option<Ty>, Freed)>,
    /// When it owns something of which nothing is known.
    lost: Vec<Pred>,
}

/// A place whose ways are followed one after another.
struct Open {
    at: Option<Loc>,
    ways: Ways,
    next: usize,
}

/// How many histories the elements of one sequence are looked for in, each with all that it is made
/// of. What two are made of is in both.
const MAX_HISTORIES: usize = 24;

/// How many writes are told apart by where they are.
const MAX_WRITES: usize = 16;

/// The elements of a sequence that were written, each with when it is one of them still: not when
/// it is behind the end, and not when another one was written over it. Of one that is not sure
/// nobody can tell.
fn elements(s: &Seq) -> Vec<(Pred, Value, bool)> {
    if let Some(vs) = constant(s.len).and_then(|n| s.written(0..n)) {
        return vs.into_iter().map(|v| (smt::truth(true), v, true)).collect();
    }
    let mut out = Vec::new();
    let mut left = MAX_HISTORIES;
    if written(&s.contents, &|i| smt::ult(i, s.len), &mut left, &mut out).is_none() {
        out.clear();
        s.contents.map(&mut |v| {
            out.push((smt::truth(true), v.clone(), false));
            v.clone()
        });
    }
    out
}

/// The same of a history, where `is` says when the element at an index is one of the sequence.
/// `None` where it is too long.
fn written(
    c: &Contents,
    is: &dyn Fn(Var) -> Pred,
    left: &mut usize,
    out: &mut Vec<(Pred, Value, bool)>,
) -> Option<()> {
    *left = left.checked_sub(1)?;
    match c {
        Contents::Base { rest, writes } => {
            let tells = writes.len() <= MAX_WRITES;
            let hidden = |i: Var, by: &[(Index, Value)]| {
                let by: Vec<Pred> = by.iter().map(|(at, _)| smt::eq(at.word(), i)).collect();
                if tells { smt::any(&by) } else { smt::truth(false) }
            };
            for (k, (i, v)) in writes.iter().enumerate() {
                let i = i.word();
                let when = smt::and(is(i), smt::not(hidden(i, &writes[k + 1..])));
                if smt::truth_of(when) != Some(false) {
                    out.push((when, v.clone(), tells));
                }
            }
            match rest {
                Rest::Fill(v) => out.push((smt::truth(true), (**v).clone(), false)),
                Rest::Over(c) => {
                    let is = |i: Var| smt::and(is(i), smt::not(hidden(i, writes)));
                    let from = out.len();
                    written(c, &is, left, out)?;
                    out[from..].iter_mut().for_each(|(_, _, sure)| *sure &= tells);
                }
                Rest::Seen(_, c) => {
                    c.map(&mut |v| {
                        out.push((smt::truth(true), v.clone(), false));
                        v.clone()
                    });
                }
                Rest::Unknown | Rest::Nothing | Rest::Origin(_) | Rest::Each(_) => {}
            }
            Some(())
        }
        Contents::Either(c, a, b) => {
            written(a, &|i| smt::and(*c, is(i)), left, out)?;
            written(b, &|i| smt::and(smt::not(*c), is(i)), left, out)
        }
        // One in front of where it begins would be behind every end.
        Contents::From(by, c) => written(c, &|i| is(smt::sub(i, *by)), left, out),
        Contents::Back(last, c) => written(c, &|i| is(smt::sub(*last, i)), left, out),
        Contents::Splice { from, len, inner, outer } => {
            let of_inner = |i: Var| smt::and(smt::ult(i, *len), is(smt::add(i, *from)));
            written(inner, &of_inner, left, out)?;
            let is_there = |i: Var| smt::ult(smt::sub(i, *from), *len);
            written(outer, &|i| smt::and(smt::not(is_there(i)), is(i)), left, out)
        }
        Contents::Sure(c) => written(c, is, left, out),
    }
}

impl Memory {
    /// Free what a value of a type owns, where `when` holds. Nothing is known through a pointer
    /// that leads there. It is not `certain` where some of it may be left.
    pub(crate) fn free(
        &mut self,
        cx: &Symbols<'_>,
        v: &Value,
        ty: Option<&Ty>,
        when: Pred,
        certain: bool,
    ) {
        if cx.heaps.get() == 0 {
            return;
        }
        let surely = if certain { when } else { smt::truth(false) };
        let (all, lost) = self.owned_by(cx, (v, ty), Freed { surely, maybe: when }, true);
        for (loc, freed) in all {
            if cx.frozen.borrow().contains(&loc.slot) {
                cx.thawed.set(true);
            }
            if matches!(loc.slot, Slot::Heap(_)) && loc.path.is_empty() {
                self.ends(loc.slot, freed);
            }
        }
        if smt::truth_of(lost) != Some(false) {
            self.free_anything(cx, lost);
        }
    }

    /// When each of the places that a value owns has nothing in it any more.
    pub(crate) fn freed_in(&self, cx: &Symbols<'_>, v: &Value) -> Vec<Freed> {
        let always = Freed { surely: smt::truth(true), maybe: smt::truth(true) };
        let (all, _) = self.owned_by(cx, (v, None), always, false);
        all.into_iter().map(|(loc, when)| self.freed(loc.slot).and(when)).collect()
    }

    /// The places that a value leads to which is there `when` that says so, each with when it or
    /// another one of them does, and when it owns something of which nothing is known. What was
    /// freed on every path is one of them, and what it owned only where the walk goes `past` it.
    fn owned_by(
        &self,
        cx: &Symbols<'_>,
        (v, ty): (&Value, Option<&Ty>),
        when: Freed,
        past: bool,
    ) -> (Vec<(Loc, Freed)>, Pred) {
        let ways = self.ways(cx, v, ty);
        let below = |ways: &Ways, when: Freed| -> Vec<(Loc, Freed)> {
            ways.to.iter().map(|(loc, _, way)| (loc.clone(), way.and(when))).collect()
        };
        let mut lost: Vec<Pred> = ways.lost.iter().map(|w| smt::and(*w, when.maybe)).collect();
        let mut led = below(&ways, when);
        let mut all = Vec::new();
        // From the first one that others lead to, to the last.
        for (loc, ways) in self.down_from(cx, ways, past).into_iter().rev() {
            let mut when = Freed::never();
            led.retain(|(at, way)| {
                if *at == loc {
                    when = when.or(*way);
                }
                *at != loc
            });
            lost.extend(ways.lost.iter().map(|w| smt::and(*w, when.maybe)));
            led.extend(below(&ways, when));
            all.push((loc, when));
        }
        // One that something leads back to.
        all.extend(led.into_iter().map(|(at, way)| (at, way.at_most())));
        (all, smt::any(&lost))
    }

    /// All places that some ways lead to and what each of them leads to, the last ones first.
    fn down_from(&self, cx: &Symbols<'_>, ways: Ways, past: bool) -> Vec<(Loc, Ways)> {
        let mut found: Vec<Loc> = Vec::new();
        let mut done = Vec::new();
        let mut open = vec![Open { at: None, ways, next: 0 }];
        while let Some(last) = open.last_mut() {
            if let Some((loc, ty, _)) = last.ways.to.get(last.next).cloned() {
                last.next += 1;
                if !found.contains(&loc) {
                    let ways = match past || !self.freed(loc.slot).is_all() {
                        true => self.ways(cx, &self.held(cx, &loc), ty.as_ref()),
                        false => Ways::default(),
                    };
                    found.push(loc.clone());
                    open.push(Open { at: Some(loc), ways, next: 0 });
                }
                continue;
            }
            let Some(Open { at, ways, .. }) = open.pop() else { break };
            done.extend(at.map(|at| (at, ways)));
        }
        done
    }

    /// Where a value of a type leads to that owns something.
    fn ways(&self, cx: &Symbols<'_>, v: &Value, ty: Option<&Ty>) -> Ways {
        let mut out = Ways::default();
        let mut all = vec![(v.clone(), ty.cloned(), smt::truth(true), true)];
        while let Some((v, ty, when, certain)) = all.pop() {
            let inner = ty.as_ref().and_then(|ty| cx.layouts.leads_to(ty));
            let way = |case: Pred| {
                let maybe = smt::and(when, case);
                Freed { surely: if certain { maybe } else { smt::truth(false) }, maybe }
            };
            let mut parts = |vs: Vec<Value>, tys: &[Field], when, certain| {
                let ty = |i: usize| tys.get(i).map(|f| f.ty.clone());
                all.extend(vs.into_iter().enumerate().map(|(i, v)| (v, ty(i), when, certain)));
            };
            match v {
                // It can be anything that is there.
                Value::Unknown if ty.as_ref().is_none_or(|ty| cx.may_own(ty)) => {
                    out.lost.push(when);
                }
                Value::Owned(at, _) => {
                    let each = at.cases().into_iter();
                    out.to.extend(each.map(|(case, at)| (at.clone(), inner.clone(), way(case))));
                }
                Value::Boxed(v) => all.push((Rc::unwrap_or_clone(v), inner, when, certain)),
                Value::Cell(at) if self.is_any_stale(cx, &at) => {
                    let ty = at.cases().first().and_then(|(_, loc)| cx.type_in(loc.slot));
                    all.push((Value::Unknown, ty, when, false));
                }
                Value::Cell(at) => {
                    let each = at.cases().into_iter();
                    out.to.extend(
                        each.map(|(case, at)| (at.clone(), cx.type_in(at.slot), way(case))),
                    );
                }
                Value::Held(written, v) => {
                    let when = smt::and(when, smt::not(written.no));
                    let certain = certain && written.yes == smt::not(written.no);
                    all.push((*v, ty.and_then(|ty| cx.layouts.wrapped(&ty)), when, certain));
                }
                Value::Record(def, vs) => parts(vs, &def.fields, when, certain),
                Value::Closure(name, vs) => {
                    let tys = cx.captured.borrow().get(&*name).cloned().flatten();
                    let ty = |i: usize| tys.as_ref().and_then(|tys| tys.get(i).cloned());
                    let each = vs.into_iter().enumerate();
                    all.extend(each.map(|(i, v)| (v, ty(i), when, certain)));
                }
                // What another variant held is somewhere else by now.
                Value::Enum(e) => {
                    for k in (0..e.def.variants.len() as u32).filter(|k| e.admits(*k)) {
                        let tys = &e.def.variants[k as usize].payload.fields;
                        let lost = || vec![Value::Unknown; tys.len()];
                        let is = e.is(k);
                        let when = is.map_or(when, |is| smt::and(when, is));
                        let held = e.payload.get(&k).cloned().unwrap_or_else(lost);
                        parts(held, tys, when, certain && is.is_some());
                    }
                }
                Value::Seq(s) if s.owns() => {
                    all.extend(elements(&s).into_iter().map(|(is, v, sure)| {
                        (v, Some(s.elem.clone()), smt::and(when, is), certain && sure)
                    }));
                }
                Value::Iter(it) => {
                    let functions = it.functions().into_iter();
                    let functions = functions.filter_map(|f| self.of_its_own(cx, &f, certain));
                    all.extend(functions.map(|(f, certain)| (f, None, when, certain)));
                    let items = it.items_left(cx).into_iter();
                    all.extend(items.map(|(is, v, ty)| {
                        let when = is.map_or(when, |is| smt::and(when, is));
                        (v, ty, when, certain && is.is_some())
                    }));
                }
                _ => {}
            }
        }
        out
    }
}
