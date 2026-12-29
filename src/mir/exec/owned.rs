//! What a value owns: the places that its boxes and buffers lead to, and what those own.
//!
//! Where paths of a program come together, a place can be led to by several others. A walk that
//! goes down each way by itself takes twice as long for each time that they did, so that a list
//! whose end was looked for takes as long as there are ways to get there. Here each place is
//! looked at once, after all of those that lead to it, with what is so on any of these ways.

use crate::mir::exec::copies::Owning;
use crate::mir::exec::layout::{Field, Shape};
use crate::mir::exec::memory::{Freed, Memory};
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Contents, Index, Loc, Owner, Rest, Seq, Slot, Value, constant};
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
    /// What it has that is in no place of its own.
    bare: Vec<Bare>,
    /// The sequences in it.
    rows: Vec<(Seq, Freed)>,
    /// Where an `Rc` or an `Arc` in it has what it is of.
    shared: Vec<(Loc, Ty, Pred)>,
}

/// Something in a value that can own what is on the heap, and that nothing but the place where it
/// is says of which one it is.
#[derive(Clone)]
pub(super) struct Bare {
    pub(super) when: Pred,
    pub(super) ty: Option<Ty>,
    /// When nothing is known of it, though its type is.
    pub(super) is_lost: bool,
}

/// All that some values own.
pub(super) struct Owned {
    /// Each place, with when one of them or of the others leads to it. What was freed on every
    /// path is one of them, and what it owned only where that was asked for.
    pub(super) places: Vec<(Loc, Freed)>,
    /// When something is owned of which nothing is known.
    lost: Pred,
    /// Each way to a place on its own.
    pub(super) claims: Vec<(Loc, Freed)>,
    pub(super) bare: Vec<Bare>,
    pub(super) rows: Vec<(Seq, Freed)>,
    /// What it may be one of several owners of. Nothing in there is among the others.
    pub(super) shared: Vec<(Loc, Ty, Pred)>,
}

/// What is looked at of what a value owns.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Look {
    /// What a value owns that is not freed yet.
    There,
    /// The same without what is not dropped with it, as what is in a `MaybeUninit`.
    Dropped,
    /// What somebody can drop who is given the value. Everybody can take what is in a
    /// `ManuallyDrop` to be there.
    Given,
    /// Also what was owned by something that is freed on every path.
    Past,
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
pub(super) fn elements(s: &Seq) -> Vec<(Pred, Value, bool)> {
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

impl Seq {
    /// Whether each of its elements was written, and has a place of its own.
    pub(super) fn is_all_placed(&self) -> bool {
        let all = constant(self.len).and_then(|n| self.written(0..n));
        all.is_some_and(|vs| vs.iter().all(|v| matches!(v, Value::Owned(..))))
    }
}

impl Memory {
    /// Note that code which is not here has a value from now on. It can take out and drop what is
    /// in a `MaybeUninit` as well, if it was told that it is there.
    pub(crate) fn gives_away(&mut self, cx: &Symbols<'_>, v: &Value, ty: Option<&Ty>) {
        let maybe = Freed::always().at_most();
        self.frees_rows(cx, &[(v.clone(), ty.cloned(), maybe)], Look::There);
        self.free(cx, v, ty, smt::truth(true), false);
    }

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
        if !cx.minds_owners() {
            return;
        }
        let surely = if certain { when } else { smt::truth(false) };
        let roots = [(v.clone(), ty.cloned(), Freed { surely, maybe: when })];
        self.frees_rows(cx, &roots, Look::Dropped);
        let Owned { places, lost, .. } = self.owned_by(cx, &roots, Look::Past);
        for (loc, freed) in places {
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
    pub(super) fn freed_in(&self, cx: &Symbols<'_>, roots: &[Owning], look: Look) -> Vec<Freed> {
        let all = self.owned_by(cx, roots, look).places;
        all.into_iter().map(|(loc, when)| self.freed(loc.slot).and(when)).collect()
    }

    /// What some values own, each of which is there `when` that says so.
    pub(super) fn owned_by(&self, cx: &Symbols<'_>, roots: &[Owning], look: Look) -> Owned {
        let (mut claims, mut bare, mut rows) = (Vec::new(), Vec::new(), Vec::new());
        let mut shared = Vec::new();
        let mut ways = Ways::default();
        for (v, ty, when) in roots {
            let of_it = self.ways(cx, v, ty.as_ref(), look);
            ways.to.extend(of_it.to.into_iter().map(|(loc, ty, way)| (loc, ty, way.and(*when))));
            ways.lost.extend(of_it.lost.into_iter().map(|w| smt::and(w, when.maybe)));
            let bare = of_it.bare.into_iter();
            ways.bare.extend(bare.map(|b| Bare { when: smt::and(b.when, when.maybe), ..b }));
            ways.rows.extend(of_it.rows.into_iter().map(|(s, way)| (s, way.and(*when))));
            let of_it = of_it.shared.into_iter();
            ways.shared.extend(of_it.map(|(loc, ty, way)| (loc, ty, smt::and(way, when.maybe))));
        }
        let mut lost = Vec::new();
        let mut below = |ways: &Ways, when: Freed| -> Vec<(Loc, Freed)> {
            lost.extend(ways.lost.iter().map(|w| smt::and(*w, when.maybe)));
            let of_it = ways.bare.iter().cloned();
            bare.extend(of_it.map(|b| Bare { when: smt::and(b.when, when.maybe), ..b }));
            rows.extend(ways.rows.iter().map(|(s, way)| (s.clone(), way.and(when))));
            let of_it = ways.shared.iter().cloned();
            shared.extend(of_it.map(|(loc, ty, way)| (loc, ty, smt::and(way, when.maybe))));
            ways.to.iter().map(|(loc, _, way)| (loc.clone(), way.and(when))).collect()
        };
        let mut led = below(&ways, Freed::always());
        let mut all = Vec::new();
        // From the first one that others lead to, to the last.
        for (loc, ways) in self.down_from(cx, ways, look).into_iter().rev() {
            let mut when = Freed::never();
            led.retain(|(at, way)| {
                if *at == loc {
                    when = when.or(*way);
                    claims.push((loc.clone(), *way));
                }
                *at != loc
            });
            led.extend(below(&ways, when));
            all.push((loc, when));
        }
        // One that something leads back to.
        claims.extend(led.iter().cloned());
        all.extend(led.into_iter().map(|(at, way)| (at, way.at_most())));
        Owned { places: all, lost: smt::any(&lost), claims, bare, rows, shared }
    }

    /// All places that some ways lead to and what each of them leads to, the last ones first.
    fn down_from(&self, cx: &Symbols<'_>, ways: Ways, look: Look) -> Vec<(Loc, Ways)> {
        let mut found: Vec<Loc> = Vec::new();
        let mut done = Vec::new();
        let mut open = vec![Open { at: None, ways, next: 0 }];
        while let Some(last) = open.last_mut() {
            if let Some((loc, ty, _)) = last.ways.to.get(last.next).cloned() {
                last.next += 1;
                if !found.contains(&loc) {
                    let ways = match look == Look::Past || !self.freed(loc.slot).is_all() {
                        true => self.ways(cx, &self.held(cx, &loc), ty.as_ref(), look),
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
    fn ways(&self, cx: &Symbols<'_>, v: &Value, ty: Option<&Ty>, look: Look) -> Ways {
        let mut out = Ways::default();
        let mut all = vec![(v.clone(), ty.cloned(), smt::truth(true), true)];
        let minds = !self.copies.is_none();
        while let Some((v, ty, when, certain)) = all.pop() {
            let stays = |ty: &Ty| match look {
                Look::Dropped => cx.layouts.is_never_dropped(ty),
                Look::Given => cx.layouts.is_uninit(ty),
                Look::There | Look::Past => false,
            };
            if ty.as_ref().is_some_and(stays) {
                continue;
            }
            // Nobody has to drop it.
            let is_kept = ty.as_ref().is_some_and(|ty| cx.layouts.is_never_dropped(ty));
            let certain = certain && !(look == Look::Given && is_kept);
            // A tuple that was made here does not say of what types it is.
            let ty = ty.filter(|ty| !matches!(ty, Ty::Other(name) if name == "_"));
            let ty = ty.map(|ty| cx.layouts.bare(&ty));
            // The row itself can be known as one of what is in the wrappers.
            let elem = |s: &Seq| match ty.as_ref().map(|ty| cx.layouts.shape(ty)) {
                Some(Shape::Array(elem, _) | Shape::Slice(elem) | Shape::Vec(elem)) => elem,
                _ => s.elem.clone(),
            };
            if minds && ty.as_ref().is_none_or(|ty| cx.has_owners(ty)) {
                let is_lost = matches!(v, Value::Unknown);
                match &v {
                    Value::Unknown
                    | Value::Brought(_)
                    | Value::Boxed(_)
                    | Value::Iter(_)
                    | Value::Cell(_)
                    | Value::Guard(..) => {
                        out.bare.push(Bare { when, ty: ty.clone(), is_lost });
                    }
                    Value::Record(def, vs) if def.is_shared() => {
                        out.bare.push(Bare { when, ty: ty.clone(), is_lost });
                        let to = def.fields.first().map(|f| cx.layouts.bare(f.ty.referent()));
                        if let (Some(Value::Ref(at)), Some(to)) = (vs.first(), to) {
                            let each = at.cases().into_iter();
                            out.shared.extend(
                                each.map(|(is, at)| (at.clone(), to.clone(), smt::and(when, is))),
                            );
                        }
                    }
                    Value::Lazy(l) => {
                        out.bare.push(Bare { when, ty: Some(l.ty.clone()), is_lost });
                    }
                    Value::Seq(s) => {
                        if s.growable {
                            out.bare.push(Bare { when, ty: ty.clone(), is_lost });
                        }
                        let some = smt::and(when, smt::not(smt::eq_const(s.len, 0)));
                        if cx.has_owners(&s.elem) && !s.is_all_placed() && !stays(&elem(s)) {
                            let ty = Some(s.elem.clone());
                            out.bare.push(Bare { when: some, ty, is_lost });
                        }
                        if !stays(&elem(s)) {
                            let surely = if certain { some } else { smt::truth(false) };
                            out.rows.push((s.clone(), Freed { surely, maybe: some }));
                        }
                    }
                    _ => {}
                }
            }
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
                // It can be anything that is there. What a value of a parameter owns was given to
                // the code that made it.
                Value::Unknown
                    if ty.as_ref().is_none_or(|ty| cx.may_own(ty) && !cx.is_a_param(ty)) =>
                {
                    out.lost.push(when);
                }
                Value::Owned(at, owner) => {
                    // Of another type than a parameter nobody knows whether it owns anything.
                    let is_param = ty.as_ref().is_some_and(|ty| cx.is_a_param(ty));
                    let is_known = owner != Owner::Own || is_param;
                    let way = |case| if is_known { way(case) } else { way(case).at_most() };
                    let inner = if owner == Owner::Own { ty } else { inner };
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
                    all.push((*v, ty, when, certain));
                }
                Value::Record(def, vs) => match ty.map(|ty| cx.layouts.shape(&ty)) {
                    Some(Shape::Record(of)) if of.fields.len() == vs.len() => {
                        parts(vs, &of.fields, when, certain);
                    }
                    _ => parts(vs, &def.fields, when, certain),
                },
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
                    let elem = elem(&s);
                    all.extend(elements(&s).into_iter().map(|(is, v, sure)| {
                        (v, Some(elem.clone()), smt::and(when, is), certain && sure)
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
