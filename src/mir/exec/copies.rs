//! Who owns what where `unsafe` code makes copies of values.
//!
//! `ptr::read(&v[0])` is a value that owns the same as the element does, and one of the two may
//! not be dropped. A `Box` that was copied has a place on the heap, and so it is seen that this is
//! freed twice. Of a type parameter nothing is known, and it can stand for a `Box` as well. A value
//! of one gets such a place when it is copied, for no other reason than to tell which one it is.
//!
//! In a loop there are more of them than there are names. What a round copied can be anywhere in
//! the next one, so each round has to leave everything with one owner. Where it does not, nothing
//! that has to do with what was copied is known to be there from then on.

use crate::mir::exec::call::Call;
use crate::mir::exec::callee::Resolved;
use crate::mir::exec::destructor::is_function;
use crate::mir::exec::layout::{Field, Shape, ty_label};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::{Freed, Memory, update};
use crate::mir::exec::owned::{Bare, Look, Owned, elements};
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::symbols::{Kind, Symbols};
use crate::mir::exec::value::{
    Contents, Index, Loc, Owner, Rest, Seq, Slot, Target, Value, constant,
};
use crate::mir::parse::{Len, Place, Ty};
use crate::smt::{self, Pred, Var};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

/// What owns something in values of a type: each `Box` and `Vec` by what it is of, and each type of
/// which nothing is known by its name.
pub(super) type Owners = BTreeSet<Rc<str>>;
/// A value of a type, where that is known.
pub(crate) type Typed = (Value, Option<Ty>);
/// The same with when it is there, to be looked for what it owns in.
pub(super) type Owning = (Value, Option<Ty>, Freed);

const BOX: &str = "Box<";
const VEC: &str = "Vec<";

/// What `unsafe` code made copies of.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Copies {
    /// What the values owned that were copied, or dropped where they stay.
    copied: Owners,
    /// Those of them where one that looks like any other can be owned twice, or be freed.
    doubted: Owners,
    /// The places that a value was moved out of, with when.
    left: Vec<(Loc, Pred)>,
    /// The sequences whose elements were dropped, with when.
    gone: Vec<(Seq, Freed)>,
}

impl Copies {
    /// Whether nothing was copied.
    pub(super) fn is_none(&self) -> bool {
        self.copied.is_empty()
    }

    /// Whether nobody can tell that what has such an owner is there.
    pub(super) fn is_doubted(&self, owner: Owner) -> bool {
        self.doubted.iter().any(|name| match owner {
            Owner::Box => name.starts_with(BOX),
            Owner::Vec(_) => name.starts_with(VEC),
            Owner::Own => !name.starts_with(BOX) && !name.starts_with(VEC),
        })
    }

    /// What is so on whichever of two paths was taken.
    pub(super) fn select(c: Pred, a: &Rc<Copies>, b: &Rc<Copies>) -> Rc<Copies> {
        if Rc::ptr_eq(a, b) || a == b {
            return a.clone();
        }
        let left_in = |all: &Copies, loc: &Loc| {
            let of_it = all.left.iter().find(|(at, _)| at == loc);
            of_it.map_or(smt::truth(false), |(_, when)| *when)
        };
        let mut left: Vec<(Loc, Pred)> = Vec::new();
        for (loc, _) in a.left.iter().chain(&b.left) {
            if !left.iter().any(|(at, _)| at == loc) {
                left.push((loc.clone(), {
                    let (x, y) = (left_in(a, loc), left_in(b, loc));
                    smt::or(smt::and(c, x), smt::and(smt::not(c), y))
                }));
            }
        }
        let mut gone: Vec<(Seq, Freed)> = Vec::new();
        for (all, c) in [(a, c), (b, smt::not(c))] {
            for (s, when) in &all.gone {
                let when = when.within(c);
                match gone.iter_mut().find(|(of, _)| of == s) {
                    Some((_, had)) => *had = had.or(when),
                    None => gone.push((s.clone(), when)),
                }
            }
        }
        Rc::new(Copies {
            copied: a.copied.union(&b.copied).cloned().collect(),
            doubted: a.doubted.union(&b.doubted).cloned().collect(),
            left,
            gone,
        })
    }
}

/// Where a value came from: an element of an input, or a part of one.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Element {
    /// The number of the input. `None` is one that nothing tells from others.
    of: Option<u32>,
    at: Var,
    /// Which part of it, by the way there. All of it when that is empty.
    part: Vec<u32>,
}

impl Element {
    fn within(&self, k: usize) -> Element {
        let mut one = self.clone();
        one.part.push(k as u32);
        one
    }

    /// When two are the same, or one is a part of the other. `None` when they never are, and
    /// nobody can tell where it is not `certain`.
    fn is_also(&self, other: &Element) -> Option<(Pred, bool)> {
        let (Some(a), Some(b)) = (self.of, other.of) else {
            return Some((smt::truth(true), false));
        };
        let is_one = a == b && self.part.iter().zip(&other.part).all(|(x, y)| x == y);
        is_one.then(|| (smt::eq(self.at, other.at), true))
    }
}

/// How many times something is looked for among all others.
const MAX_PAIRS: usize = 256;

/// How many sequences that were dropped are told from each other.
const MAX_GONE: usize = 8;

/// How many values of an array get a place each.
const MAX_ELEMENTS: u64 = 64;

impl Symbols<'_> {
    /// What owns something in a value of this type.
    pub(super) fn owners_of(&self, ty: &Ty) -> Rc<Owners> {
        let label = ty_label(ty);
        if let Some(known) = self.owners.borrow().get(&label) {
            return known.clone();
        }
        let found = RefCell::new(Owners::new());
        // What is in a `MaybeUninit` owns something as well, though it is not dropped with it.
        let mut seen = BTreeSet::new();
        let wrapped = RefCell::new(vec![ty.clone()]);
        let of = |s: &Shape| {
            let owner = match s {
                Shape::Box(to) => match self.layouts.shape(to) {
                    Shape::Slice(of) => format!("{VEC}{}>", ty_label(&of)),
                    Shape::Str => format!("{VEC}u8>"),
                    _ => format!("{BOX}{}>", ty_label(to)),
                },
                Shape::Vec(of) => format!("{VEC}{}>", ty_label(of)),
                Shape::String => format!("{VEC}u8>"),
                // It has one of those that are counted.
                Shape::Record(def) if def.is_shared() => def.name.clone(),
                Shape::Opaque(name) if is_function(name) || self.copied.contains(name) => {
                    return true;
                }
                Shape::Opaque(name) => match self.layouts.wrapped(&Ty::Other(name.clone())) {
                    Some(ty) => {
                        wrapped.borrow_mut().push(ty);
                        return true;
                    }
                    None => name.clone(),
                },
                _ => return true,
            };
            found.borrow_mut().insert(owner.into());
            true
        };
        loop {
            let Some(ty) = wrapped.borrow_mut().pop() else { break };
            self.layouts.holds_only(&ty, &mut seen, &of);
        }
        let found = Rc::new(found.into_inner());
        self.owners.borrow_mut().insert(label, found.clone());
        found
    }

    /// Whether something in a value of a type may be owned by it, a share in an `Rc` too.
    pub(super) fn has_owners(&self, ty: &Ty) -> bool {
        self.may_own(ty) || !self.owners_of(ty).is_empty()
    }

    /// Whether a type is a parameter, or one that such a one has by name.
    pub(super) fn is_a_param(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Other(name) if name.starts_with('<') || self.type_params.contains(name))
    }

    /// What was found in an input, when nothing is known of it but that it is a value.
    pub(super) fn of_an_input(&self, input: &Value, found: Value) -> Value {
        match input {
            Value::Lazy(l) if found == Value::Unknown && self.is_one_of_a_param(&l.ty) => {
                Value::Brought(ty_label(&l.ty).into())
            }
            _ => found,
        }
    }

    /// Which of two values it is that somebody brought, each with what it was found in. That it is
    /// one of these is known where its type is, and that is what an input tells.
    pub(super) fn either_brought(&self, (a, x): (&Value, Value), (b, y): (&Value, Value)) -> Value {
        match (self.of_an_input(a, x.clone()), self.of_an_input(b, y.clone())) {
            (Value::Brought(p), Value::Brought(q)) if x == Value::Unknown => match y {
                Value::Unknown if p != q => Value::Unknown,
                _ => Value::Brought(p),
            },
            (Value::Brought(_), Value::Brought(q)) if y == Value::Unknown => Value::Brought(q),
            _ => Value::Unknown,
        }
    }

    /// Whether a value of this type is one of a parameter, and there for certain.
    fn is_one_of_a_param(&self, ty: &Ty) -> bool {
        self.is_a_param(ty) && !self.layouts.can_be_empty_in(ty)
    }

    /// Whether each element of an input gets a name when it is looked at, so that all of them can
    /// be told from each other before anybody did that.
    fn can_have_names(&self, ty: &Ty) -> bool {
        let owners = self.owners_of(ty);
        if owners.iter().any(|o| o.starts_with(BOX) || o.starts_with(VEC)) {
            return false;
        }
        let mut open = vec![ty.clone()];
        let mut seen = BTreeSet::new();
        while let Some(ty) = open.pop() {
            if self.owners_of(&ty).is_empty() || !seen.insert(ty_label(&ty)) {
                continue;
            }
            let fields = |all: &[Field]| all.iter().map(|f| f.ty.clone()).collect::<Vec<_>>();
            match self.layouts.shape(&self.layouts.bare(&ty)) {
                Shape::Record(def) if !def.is_shared() => open.extend(fields(&def.fields)),
                Shape::Enum(def) => {
                    open.extend(def.variants.iter().flat_map(|v| fields(&v.payload.fields)));
                }
                Shape::Array(of, Len::Is(n)) if n <= MAX_ELEMENTS => open.push(of),
                Shape::Opaque(_) if self.layouts.cell(&ty).is_none() => {
                    open.extend(self.layouts.wrapped(&ty));
                }
                _ => return false,
            }
        }
        true
    }

    /// An element of an input as it is seen once copies were made: with a name for all that it
    /// owns, by which it is known where it came from.
    pub(super) fn element_with_names(&self, v: &Value, ty: &Ty, of: u32, at: Var) -> Option<Value> {
        if self.owners_of(ty).is_empty() || !self.can_have_names(ty) {
            return None;
        }
        self.with_names(v, ty, Some(&Element { of: Some(of), at, part: Vec::new() }))
    }

    /// A place for something that owns, by which it is told from others.
    fn name(&self, held: Value, of: Option<&Element>) -> Value {
        let at = self.owned(held);
        self.came_from(&at, of);
        Value::Owned(at, Owner::Own)
    }

    fn came_from(&self, at: &Target, of: Option<&Element>) {
        let Some(of) = of else { return };
        at.each(&mut |loc| {
            let mut all = self.elements_named.borrow_mut();
            let had = all.entry(loc.slot).or_default();
            if !had.contains(of) {
                had.push(of.clone());
            }
        });
    }

    /// A value with a place of its own for each part of which nothing is known. `None` where such a
    /// part cannot be told from the others. `of` is where it came from.
    fn with_names(&self, v: &Value, ty: &Ty, of: Option<&Element>) -> Option<Value> {
        if self.owners_of(ty).iter().all(|o| o.starts_with(BOX) || o.starts_with(VEC)) {
            return Some(v.clone());
        }
        let v = self.of_an_input(v, self.force(v));
        let within = |k: usize| of.map(|of| of.within(k));
        let each = |of: Option<&Element>, vs: &[Value], tys: &[Field]| {
            let all =
                vs.iter().zip(tys).enumerate().map(|(k, (v, f))| {
                    self.with_names(v, &f.ty, of.map(|of| of.within(k)).as_ref())
                });
            all.collect::<Option<Vec<_>>>()
        };
        match (self.layouts.shape(&self.layouts.bare(ty)), v) {
            // What it owns has a place already.
            (_, Value::Owned(at, owner)) => {
                self.came_from(&at, of);
                Some(Value::Owned(at, owner))
            }
            // An `Rc` is told from another one of the same by nothing.
            (Shape::Record(def), _) if def.is_shared() => None,
            (Shape::Opaque(_), Value::Held(written, v))
                if matches!(*v, Value::Unknown | Value::Brought(_)) =>
            {
                Some(Value::Held(written, Box::new(self.name(Value::Held(written, v), of))))
            }
            (_, Value::Held(written, v)) => {
                Some(Value::Held(written, Box::new(self.with_names(&v, ty, of)?)))
            }
            // One that is not in a `MaybeUninit` is there, whatever it is.
            (Shape::Opaque(_), Value::Unknown) if self.is_one_of_a_param(ty) => {
                Some(self.name(Value::Brought(ty_label(ty).into()), of))
            }
            (Shape::Opaque(_), v @ (Value::Unknown | Value::Brought(_))) => Some(self.name(v, of)),
            (Shape::Record(def), Value::Record(as_, vs)) => {
                Some(Value::Record(as_, each(of, &vs, &def.fields)?))
            }
            (Shape::Enum(def), Value::Enum(mut e)) => {
                for (k, v) in def.variants.iter().enumerate() {
                    let k = k as u32;
                    if !e.admits(k) || v.payload.fields.is_empty() {
                        continue;
                    }
                    let of = within(k as usize);
                    let held = each(of.as_ref(), e.payload.get(&k)?, &v.payload.fields)?;
                    e.payload.insert(k, held);
                }
                Some(Value::Enum(e))
            }
            (Shape::Array(elem, _) | Shape::Slice(elem), Value::Seq(s)) => {
                let Some(n) = constant(self.settled(s.len)).filter(|n| *n <= MAX_ELEMENTS) else {
                    // Those that nobody wrote are known by where they came from.
                    let mut all = of.is_none() && self.can_have_names(&elem);
                    let contents = named(self, &s.contents, &elem, &mut all);
                    return all.then_some(Value::Seq(Seq { contents, ..s }));
                };
                let all = (0..n).map(|k| {
                    let v = self.element(&s, Index::At(k));
                    self.with_names(&v, &elem, within(k as usize).as_ref())
                });
                Some(Value::array(elem.clone(), all.collect::<Option<Vec<_>>>()?))
            }
            _ => None,
        }
    }

    /// The elements of an input that a sequence has at an index, each with when that is the one.
    fn sources(
        &self,
        c: &Contents,
        at: Var,
        when: Pred,
        left: &mut usize,
        out: &mut Vec<(Pred, Element)>,
    ) -> Option<()> {
        *left = left.checked_sub(1)?;
        match c {
            Contents::Base { rest, writes } => {
                let is_at = writes.iter().map(|(i, _)| smt::eq(i.word(), at));
                // One without a place of its own is not any that is somewhere else, as each that is
                // copied has one.
                let when = smt::and(when, smt::not(smt::any(&is_at.collect::<Vec<_>>())));
                let mut one = |of| out.push((when, Element { of, at, part: Vec::new() }));
                match rest {
                    Rest::Origin(n) => one(Some(*n)),
                    Rest::Over(c) => self.sources(c, at, when, left, out)?,
                    // What a value is filled into is a clone of it for each.
                    Rest::Nothing | Rest::Fill(_) => {}
                    Rest::Unknown | Rest::Each(_) | Rest::Seen(..) => one(None),
                }
            }
            Contents::Either(c, a, b) => {
                self.sources(a, at, smt::and(when, *c), left, out)?;
                self.sources(b, at, smt::and(when, smt::not(*c)), left, out)?;
            }
            Contents::From(by, c) => self.sources(c, smt::add(at, *by), when, left, out)?,
            Contents::Back(last, c) => self.sources(c, smt::sub(*last, at), when, left, out)?,
            Contents::Splice { from, len, inner, outer } => {
                let inside = smt::sub(at, *from);
                let is_inside = smt::ult(inside, *len);
                self.sources(inner, inside, smt::and(when, is_inside), left, out)?;
                self.sources(outer, at, smt::and(when, smt::not(is_inside)), left, out)?;
            }
            Contents::Sure(c) => self.sources(c, at, when, left, out)?,
        }
        Some(())
    }

    /// Something that a value has, as an element of a row or by a name.
    fn one_of(&self, one: &One<'_>, left: &mut usize) -> Option<(Var, Vec<(Pred, Element)>)> {
        let mut out = Vec::new();
        let at = match one {
            One::Of(s) => {
                let at = self.hidden(64);
                self.sources(&s.contents, at, smt::ult(at, s.len), left, &mut out)?;
                at
            }
            One::Named(slot) => {
                let all = self.elements_named.borrow();
                let all = all.get(slot).into_iter().flatten();
                out.extend(all.map(|of| (smt::truth(true), of.clone())));
                smt::word(0, 64)
            }
        };
        Some((at, out))
    }

    /// When two of these are the same thing. Two of the same row are two elements of it.
    fn have_one_in_common(&self, (a, p): (One<'_>, Freed), (b, q): (One<'_>, Freed)) -> Freed {
        let both = p.and(q);
        if smt::truth_of(both.maybe) == Some(false) {
            return Freed::never();
        }
        let mut left = MAX_PAIRS;
        let found = self.one_of(&a, &mut left).zip(self.one_of(&b, &mut left));
        let Some(((x, of_a), (y, of_b))) =
            found.filter(|((_, a), (_, b))| a.len() * b.len() <= MAX_PAIRS)
        else {
            return both.at_most();
        };
        let (mut out, mut sure) = (Vec::new(), Vec::new());
        for (when, one) in &of_a {
            for (also, other) in &of_b {
                let Some((same, certain)) = one.is_also(other) else { continue };
                let is_so = smt::and(smt::and(*when, *also), same);
                out.push(is_so);
                if certain {
                    sure.push(is_so);
                }
            }
        }
        let is_one = matches!((&a, &b), (One::Of(a), One::Of(b)) if std::ptr::eq(*a, *b));
        let apart = if is_one { smt::ult(x, y) } else { smt::truth(true) };
        both.within(apart).and(Freed { surely: smt::any(&sure), maybe: smt::any(&out) })
    }
}

/// What can be the same as something else.
#[derive(Clone, Copy)]
enum One<'s> {
    /// Any element of a sequence that has no name.
    Of(&'s Seq),
    /// What has a name.
    Named(Slot),
}

impl Memory {
    /// Note that a value was moved out of a place.
    pub(super) fn moves_out(&mut self, cx: &Symbols<'_>, loc: &Loc) {
        if let Some(Ok(to)) = self.owned_on_the_way(cx, loc) {
            if let Target::At(loc) = to {
                self.moves_out(cx, &loc);
            }
            return;
        }
        let copies = Rc::make_mut(&mut self.copies);
        copies.left.retain(|(at, _)| !overlaps(at, loc));
        copies.left.push((loc.clone(), smt::truth(true)));
    }

    /// Note that something is in a place again.
    pub(super) fn is_back(&mut self, loc: &Loc) {
        if self.copies.left.iter().any(|(at, _)| overlaps(at, loc)) {
            Rc::make_mut(&mut self.copies).left.retain(|(at, _)| !overlaps(at, loc));
        }
    }

    /// Note that something was copied that owns this.
    fn is_copied(&mut self, cx: &Symbols<'_>, owners: &Owners) {
        if !owners.is_subset(&self.copies.copied) {
            cx.has_copied.set(true);
            Rc::make_mut(&mut self.copies).copied.extend(owners.iter().cloned());
        }
    }

    /// Note that nobody can tell any more who has this.
    pub(super) fn doubt(&mut self, cx: &Symbols<'_>, owners: &Owners) {
        if !owners.is_empty() {
            cx.doubts.set(true);
            self.is_copied(cx, owners);
            Rc::make_mut(&mut self.copies).doubted.extend(owners.iter().cloned());
        }
    }

    /// Give each element of a type that was written to a sequence in a place a name, so that a
    /// copy of it has the same.
    fn name_elements(&mut self, cx: &Symbols<'_>, slot: Slot, ty: &Ty) -> Option<()> {
        let mut all = true;
        let now = named_in(cx, &self.root(cx, slot), ty, &mut all);
        if let Some(now) = now {
            self.set_cell(slot, now);
        }
        all.then_some(())
    }

    /// Where a place is that others see: in the buffer of a `Vec`, if it is in one. `None` where that
    /// is not known.
    fn where_it_is(&self, cx: &Symbols<'_>, loc: &Loc, out: &mut Vec<Loc>) -> Option<()> {
        if let Some(to) = self.owned_on_the_way(cx, loc) {
            let mut all = Some(());
            to.ok()?.each(&mut |loc| all = all.and_then(|()| self.where_it_is(cx, loc, out)));
            return all;
        }
        out.push(loc.clone());
        Some(())
    }

    /// Note that what is in a place is not what it was, for each part that owners of these types
    /// have. What it was may be gone. `None` where that cannot be told.
    fn is_changed_inside(&mut self, cx: &Symbols<'_>, loc: &Loc, owners: &Owners) -> Option<()> {
        let mut old = Vec::new();
        let Some(now) = changed(cx, self, &self.held(cx, loc), owners, &mut old) else {
            return Some(());
        };
        let mut whole = self.root(cx, loc.slot);
        update(cx, &mut whole, &loc.path, now).ok()?;
        self.set_cell(loc.slot, whole);
        let maybe = Freed::always().at_most();
        for v in old {
            match v {
                Value::Owned(at, _) => at.each(&mut |loc| self.ends(loc.slot, maybe)),
                v => self.frees_rows(cx, &[(v, None, maybe)], Look::There),
            }
        }
        Some(())
    }

    /// Note that the elements of what is dropped are gone, for those that have no name. They can be
    /// somewhere else too, when copies were made of their type.
    pub(super) fn frees_rows(&mut self, cx: &Symbols<'_>, roots: &[Owning], look: Look) {
        if self.copies.is_none() {
            return;
        }
        for (s, when) in self.owned_by(cx, roots, look).rows {
            if s.is_all_placed() || !self.is_row_copied(cx, &s) {
                continue;
            }
            match self.copies.gone.len() < MAX_GONE {
                true => Rc::make_mut(&mut self.copies).gone.push((s, when)),
                false => self.doubt(cx, &cx.owners_of(&s.elem)),
            }
        }
    }

    fn is_row_copied(&self, cx: &Symbols<'_>, s: &Seq) -> bool {
        !cx.owners_of(&s.elem).is_disjoint(&self.copies.copied)
    }

    /// What some values own that can be the same as what is known by another name: the elements of
    /// rows, and those that got a name when they were looked at.
    fn all_that_can_be_one<'o>(&self, cx: &Symbols<'_>, of: &'o Owned) -> Vec<(One<'o>, Freed)> {
        let rows = of.rows.iter().filter(|(s, _)| self.is_row_copied(cx, s));
        let named = cx.elements_named.borrow();
        let names = of.claims.iter().filter(|(loc, _)| named.contains_key(&loc.slot));
        let names = names.map(|(loc, when)| (One::Named(loc.slot), *when));
        rows.map(|(s, when)| (One::Of(s), *when)).chain(names).collect()
    }

    /// When something of this was dropped where another one had it.
    fn gone_in(&self, cx: &Symbols<'_>, of: &Owned) -> Freed {
        let mut gone: Vec<(One<'_>, Freed)> =
            self.copies.gone.iter().map(|(s, when)| (One::Of(s), *when)).collect();
        let named: Vec<Slot> = cx.elements_named.borrow().keys().copied().collect();
        let freed = named.into_iter().map(|slot| (One::Named(slot), self.freed(slot)));
        gone.extend(freed.filter(|(_, when)| smt::truth_of(when.maybe) != Some(false)));
        if gone.is_empty() {
            return Freed::never();
        }
        let mut all = Freed::never();
        for here in self.all_that_can_be_one(cx, of) {
            for gone in &gone {
                // That what has this name is gone is seen where it is.
                if !matches!((&here.0, &gone.0), (One::Named(a), One::Named(b)) if a == b) {
                    all = all.or(cx.have_one_in_common(here, *gone));
                }
            }
        }
        all
    }

    /// When what a value owns is in doubt: something that looks like others of its type, where one
    /// of them can have been freed, or have another owner.
    fn in_doubt(&self, cx: &Symbols<'_>, bare: &[Bare]) -> Pred {
        let is = |b: &&Bare| match &b.ty {
            None => b.is_lost || !self.copies.doubted.is_empty(),
            Some(ty) => {
                let owners = cx.owners_of(ty);
                // A value of a parameter is not known from the beginning.
                let is_lost = b.is_lost && !matches!(cx.layouts.shape(ty), Shape::Opaque(_));
                !owners.is_disjoint(&self.copies.doubted)
                    || is_lost && !owners.is_disjoint(&self.copies.copied)
            }
        };
        smt::any(&bare.iter().filter(is).map(|b| b.when).collect::<Vec<_>>())
    }

    /// What some values own, and what is in each `Rc` and `Arc` of them as well, which may be the
    /// last one.
    fn owned_or_shared_by(&self, cx: &Symbols<'_>, roots: &[Owning], look: Look) -> Owned {
        let mut found: Vec<(Loc, Ty, Pred)> = Vec::new();
        loop {
            let all = found.iter().map(|(loc, ty, when)| {
                let maybe = Freed { surely: smt::truth(false), maybe: *when };
                (self.held(cx, loc), Some(ty.clone()), maybe)
            });
            let all: Vec<Owning> = roots.iter().cloned().chain(all).collect();
            let all = self.owned_by(cx, &all, look);
            let mut now: Vec<(Loc, Ty, Pred)> = Vec::new();
            for (loc, ty, when) in &all.shared {
                match now.iter_mut().find(|(at, ..)| at == loc) {
                    Some((.., is)) => *is = smt::or(*is, *when),
                    None => now.push((loc.clone(), ty.clone(), *when)),
                }
            }
            // One that something in another leads to as well can be there whenever that is.
            for (loc, _, when) in &mut now {
                if found.iter().any(|(at, _, was)| at == loc && was != when) {
                    *when = smt::truth(true);
                }
            }
            if now == found {
                return all;
            }
            found = now;
        }
    }

    /// When something is owned twice by some values, each of which is there `when` that says so,
    /// and when what one of them owns may not be there.
    fn owned_twice(&self, cx: &Symbols<'_>, roots: &[Owning], look: Look) -> (Freed, Pred) {
        if self.copies.is_none() {
            return (Freed::never(), smt::truth(false));
        }
        let all = self.owned_or_shared_by(cx, roots, look);
        let mut twice = Freed::never();
        let shared = cx.shared_slots();
        for (i, (loc, a)) in all.claims.iter().enumerate() {
            if !matches!(loc.slot, Slot::Heap(_)) || shared.contains(&loc.slot) {
                continue;
            }
            for (_, b) in all.claims[..i].iter().filter(|(at, _)| at == loc) {
                twice = twice.or(a.and(*b));
            }
        }
        let ones = self.all_that_can_be_one(cx, &all);
        for (i, a) in ones.iter().enumerate() {
            for b in &ones[..=i] {
                // Two that have one name were seen above.
                if !matches!((&a.0, &b.0), (One::Named(a), One::Named(b)) if a == b) {
                    twice = twice.or(cx.have_one_in_common(*a, *b));
                }
            }
        }
        (twice, self.in_doubt(cx, &all.bare))
    }

    /// When something that is somewhere now has two owners or was freed, so that nobody can tell
    /// from what a loop leaves who has it.
    fn is_untidy(&self, cx: &Symbols<'_>) -> Pred {
        self.untidy(cx, &mut BTreeSet::new())
    }

    /// The same, but for what is behind the end of a `Vec` in one of some places. The others that
    /// have something there are added to them.
    fn untidy(&self, cx: &Symbols<'_>, ended: &mut BTreeSet<Slot>) -> Pred {
        let is_owned = |slot: &Slot| matches!(slot, Slot::Heap(_) | Slot::Cell(_));
        let here: Vec<Slot> =
            self.all_slots().filter(|slot| *slot != Slot::Steps && !is_owned(slot)).collect();
        let mut roots: Vec<Owning> =
            here.iter().flat_map(|slot| self.what_is_left(cx, *slot)).collect();
        // What nothing owns is there as well, as long as something points there, and so is what
        // nobody wrote to.
        let is_other = |slot: &Slot| {
            is_owned(slot) || matches!(slot, Slot::Outside(_)) && !here.contains(slot)
        };
        let mut done = BTreeSet::new();
        loop {
            let all = self.owned_by(cx, &roots, Look::There);
            let is_led_to = |slot: &Slot| all.places.iter().any(|(loc, _)| loc.slot == *slot);
            let values: Vec<_> = roots.iter().map(|(v, ty, _)| (v, ty.as_ref())).collect();
            let (seen, _) = cx.reach_those(self, &values, &is_other);
            let is_new = |slot: &Slot| !is_led_to(slot) && !done.contains(slot);
            let next = seen.into_iter().find(|slot| is_new(slot) && !self.freed(*slot).is_all());
            if let Some(next) = next {
                done.insert(next);
                roots.extend(self.what_is_left(cx, next));
                continue;
            }
            let led_to = all.places.iter().map(|(loc, _)| loc.slot);
            let behind: Vec<Owning> = led_to
                .filter(|slot| !self.spare(*slot).is_empty() && ended.insert(*slot))
                .flat_map(|slot| self.behind_the_end(cx, slot))
                .collect();
            if behind.is_empty() {
                let freed = all.places.iter().map(|(loc, when)| self.freed(loc.slot).and(*when));
                let gone = self.gone_in(cx, &all).maybe;
                let freed: Vec<Pred> = freed.map(|f| f.maybe).chain([gone]).collect();
                let (twice, _) = self.owned_twice(cx, &roots, Look::There);
                return smt::or(twice.maybe, smt::any(&freed));
            }
            roots.extend(behind);
        }
    }

    /// The elements behind the end of a `Vec` that were written there, or left there when the
    /// length was set. Nobody owns them, but a pointer still leads there, and they are its own
    /// again when the length is set back.
    fn behind_the_end(&self, cx: &Symbols<'_>, slot: Slot) -> Vec<Owning> {
        let Value::Seq(s) = self.root(cx, slot) else { return Vec::new() };
        let mut ranges: Vec<(Var, Var)> = Vec::new();
        for (from, n) in self.spare(slot) {
            let to = smt::add(*from, *n);
            let from = smt::ite(smt::ult(*from, s.len), s.len, *from);
            let n = smt::ite(smt::ult(from, to), smt::sub(to, from), smt::word(0, 64));
            if constant(n) != Some(0) && !ranges.contains(&(from, n)) {
                ranges.push((from, n));
            }
        }
        let row = |(from, len): (Var, Var)| {
            let contents = Rc::new(Contents::From(from, s.contents.clone()));
            let row = Seq { contents, len, growable: false, room: None, ..s.clone() };
            (Value::Seq(row), None, Freed::always())
        };
        ranges.into_iter().map(row).collect()
    }

    /// What is in a slot, but for what was moved out of it.
    fn what_is_left(&self, cx: &Symbols<'_>, slot: Slot) -> Vec<(Value, Option<Ty>, Freed)> {
        let mut whole = self.root(cx, slot);
        let mut out = Vec::new();
        for (loc, when) in self.copies.left.iter().filter(|(loc, _)| loc.slot == slot) {
            let part = self.held(cx, loc);
            if update(cx, &mut whole, &loc.path, Value::unit()).is_ok() {
                let there = smt::not(*when);
                out.push((part, None, Freed { surely: there, maybe: there }));
            }
        }
        out.push((whole, None, Freed::always()));
        out
    }
}

/// Whether one of two places is in the other one.
fn overlaps(a: &Loc, b: &Loc) -> bool {
    a.slot == b.slot && a.path.iter().zip(&*b.path).all(|(x, y)| x == y)
}

/// A value in which each element of a type that was written to a sequence has a name. `None` where
/// nothing is to do. `all` is false afterwards when one of them could not get one.
fn named_in(cx: &Symbols<'_>, v: &Value, ty: &Ty, all: &mut bool) -> Option<Value> {
    let mut each = |vs: &[Value]| {
        let new: Vec<Option<Value>> = vs.iter().map(|v| named_in(cx, v, ty, all)).collect();
        let is_new = new.iter().any(Option::is_some);
        is_new.then(|| vs.iter().zip(new).map(|(v, n)| n.unwrap_or_else(|| v.clone())).collect())
    };
    match v {
        Value::Record(def, vs) => Some(Value::Record(def.clone(), each(vs)?)),
        Value::Closure(name, vs) => Some(Value::Closure(name.clone(), each(vs)?)),
        Value::Boxed(v) => Some(Value::Boxed(Rc::new(named_in(cx, v, ty, all)?))),
        Value::Enum(e) => {
            let mut e = e.clone();
            let mut is_new = false;
            for vs in e.payload.values_mut() {
                if let Some(new) = each(vs) {
                    (*vs, is_new) = (new, true);
                }
            }
            is_new.then_some(Value::Enum(e))
        }
        Value::Seq(s) if cx.layouts.is_one(&s.elem, ty) => {
            let contents = named(cx, &s.contents, ty, all);
            Some(Value::Seq(Seq { contents, ..s.clone() }))
        }
        _ => None,
    }
}

/// A value with new names for all that has one, and other rows for those in it, where the owners
/// are among these. `old` is what they were. `None` where nothing is another one.
fn changed(
    cx: &Symbols<'_>,
    mem: &Memory,
    v: &Value,
    owners: &Owners,
    old: &mut Vec<Value>,
) -> Option<Value> {
    let mut each = |vs: &[Value]| -> Option<Vec<Value>> {
        let new: Vec<_> = vs.iter().map(|v| changed(cx, mem, v, owners, old)).collect();
        let is_new = new.iter().any(Option::is_some);
        is_new.then(|| vs.iter().zip(new).map(|(v, n)| n.unwrap_or_else(|| v.clone())).collect())
    };
    match v {
        Value::Owned(at, Owner::Own) => {
            old.push(v.clone());
            Some(Value::Owned(cx.owned(mem.held_target(cx, at)), Owner::Own))
        }
        Value::Record(def, vs) => Some(Value::Record(def.clone(), each(vs)?)),
        Value::Closure(name, vs) => Some(Value::Closure(name.clone(), each(vs)?)),
        Value::Boxed(v) => Some(Value::Boxed(Rc::new(changed(cx, mem, v, owners, old)?))),
        Value::Held(is, v) => Some(Value::Held(*is, Box::new(changed(cx, mem, v, owners, old)?))),
        Value::Enum(e) => {
            let mut e = e.clone();
            let mut is_new = false;
            for vs in e.payload.values_mut() {
                if let Some(new) = each(vs) {
                    (*vs, is_new) = (new, true);
                }
            }
            is_new.then_some(Value::Enum(e))
        }
        Value::Seq(s) if cx.owners_of(&s.elem).is_disjoint(owners) => None,
        Value::Seq(s) => {
            // Each that has no name is known by where it is in the row.
            let known = constant(s.len).and_then(|n| s.written(0..n));
            let new = known.and_then(|vs| {
                vs.iter().map(|v| changed(cx, mem, v, owners, old)).collect::<Option<Vec<_>>>()
            });
            if let Some(vs) = new {
                let writes = vs.into_iter().enumerate();
                let writes = writes.map(|(i, v)| (Index::At(i as u64), v)).collect();
                let contents = Rc::new(Contents::Base { rest: Rest::Nothing, writes });
                return Some(Value::Seq(Seq { contents, ..s.clone() }));
            }
            for (when, v, _) in elements(s) {
                if smt::truth_of(when) != Some(false) {
                    changed(cx, mem, &v, owners, old);
                }
            }
            old.push(v.clone());
            let label = "what others left of the elements";
            let any = cx.sequence(s.elem.clone(), s.len, Kind::Fixed, label, None, cx.anybody());
            let Value::Seq(any) = any else { return Some(Value::Unknown) };
            Some(Value::Seq(Seq { contents: any.contents, ..s.clone() }))
        }
        _ => None,
    }
}

/// What a sequence has in it, with a name for each element that was written.
fn named(cx: &Symbols<'_>, contents: &Rc<Contents>, ty: &Ty, all: &mut bool) -> Rc<Contents> {
    contents.map(&mut |v| match cx.with_names(v, ty, None) {
        Some(v) => v,
        None => {
            *all = false;
            v.clone()
        }
    })
}

impl<'a> Machine<'_, 'a> {
    /// What is at the end of a raw pointer, to be put elsewhere. Both own the same then.
    pub(crate) fn read_out(&mut self, st: &mut State, at: &Target, ty: &Ty) -> Value {
        self.is_copied(st, at, ty);
        self.taken_from(st, at, ty).unwrap_or_else(|| {
            st.mem.doubt(self.cx, &self.cx.owners_of(ty));
            Value::Unknown
        })
    }

    /// The same of what is moved, so that the place has it no more. What a raw pointer sees there
    /// is what it was.
    pub(crate) fn moved_from(&mut self, st: &mut State, at: &Target, ty: &Ty) -> Value {
        self.taken_from(st, at, ty).unwrap_or(Value::Unknown)
    }

    /// What is at a place, so that it is seen that it is that. `None` where it is not.
    fn taken_from(&mut self, st: &mut State, at: &Target, ty: &Ty) -> Option<Value> {
        if self.cx.owners_of(ty).is_empty() {
            return Some(st.mem.moved(self.cx, at));
        }
        match at {
            Target::At(loc) => {
                // A copy of an `Rc` leads to what it leads to, whoever has it.
                let is_shared = self.cx.layouts.counted(&self.cx.layouts.bare(ty)).is_some();
                let is_known = self.has_a_name(st, loc, ty) || is_shared;
                is_known.then(|| st.mem.handed_over(self.cx, loc))?
            }
            Target::Either(c, a, b) => {
                let (a, b) = (self.taken_from(st, a, ty)?, self.taken_from(st, b, ty)?);
                Some(self.cx.select(*c, &a, &b))
            }
        }
    }

    /// Note that nothing is in a place any more: it was moved out of it, or dropped.
    pub(crate) fn moves_out(&self, frame: &Frame<'a>, st: &mut State, p: &Place) {
        if !self.cx.lets_loose || self.place_ty(frame, p).is_none_or(|ty| !self.cx.has_owners(&ty))
        {
            return;
        }
        if let Some(Target::At(loc)) = self.locate(frame, st, p) {
            st.mem.moves_out(self.cx, &loc);
        }
    }

    /// Note that a copy is made of what is at a place, or that it is dropped and stays there.
    pub(crate) fn is_copied(&mut self, st: &mut State, at: &Target, ty: &Ty) {
        let owners = self.cx.owners_of(ty);
        if owners.is_empty() {
            return;
        }
        st.mem.is_copied(self.cx, &owners);
        at.each(&mut |loc| {
            if !self.has_a_name(st, loc, ty) {
                st.mem.doubt(self.cx, &owners);
            }
        });
    }

    /// Note that something of a type was made of a raw pointer to what one like it owned, and can
    /// own still.
    pub(crate) fn has_another_owner(&self, st: &mut State, ty: &Ty) {
        st.mem.is_copied(self.cx, &self.cx.owners_of(ty));
    }

    /// An `unsafe` function of which only the contract is known can make a copy of all that it is
    /// given, and drop what it was only lent. Of a safe one it was shown that it does not.
    pub(crate) fn may_be_copied(&self, st: &mut State, c: &Call) {
        if !self.cx.lets_loose {
            return;
        }
        let source = match self.env.resolve(&self.cx.layouts, &c.name) {
            Resolved::Body(i, _) => self.env.source(i),
            _ => self.env.declared(&self.cx.layouts, &c.name),
        };
        if source.is_some_and(|f| !f.is_unsafe) {
            return;
        }
        for (v, ty) in c.args.iter().zip(&c.tys) {
            let of = ty.referent();
            let owners = self.cx.owners_of(of);
            if owners.is_empty() {
                continue;
            }
            st.mem.doubt(self.cx, &owners);
            if let Value::Ref(at) | Value::Ptr(at) = self.cx.force(v) {
                let lent = st.mem.held_target(self.cx, &at);
                st.mem.free(self.cx, &lent, Some(of), smt::truth(true), false);
            }
        }
    }

    /// Give what a value in a place owns a place each, so that a copy of it is seen to own the
    /// same. False where that is not known.
    fn has_a_name(&self, st: &mut State, loc: &Loc, ty: &Ty) -> bool {
        let cx = self.cx;
        let all = st.mem.owned_by(
            cx,
            &[(st.mem.held(cx, loc), Some(ty.clone()), Freed::always())],
            Look::There,
        );
        let doubt = st.mem.in_doubt(cx, &all.bare);
        let first = cx.heaps.get();
        if st.mem.placed(cx, loc).is_none() {
            return false;
        }
        let held = st.mem.held(cx, loc);
        let Some(named) = cx.with_names(&held, ty, None) else { return false };
        // What two paths leave there gets its place when it is looked at, a new one each time.
        if st.mem.replace(cx, loc, named, || Value::Unknown).is_err() {
            return false;
        }
        if smt::truth_of(doubt) != Some(false) {
            (first + 1..=cx.heaps.get()).for_each(|n| st.mem.forget_heap(Slot::Heap(n)));
        }
        true
    }

    /// Note that many values are copied from one place on.
    pub(crate) fn are_copied(&mut self, st: &mut State, at: &Target, ty: &Ty) {
        let owners = self.cx.owners_of(ty);
        if owners.is_empty() {
            return;
        }
        st.mem.is_copied(self.cx, &owners);
        at.each(&mut |loc| {
            if !self.cx.can_have_names(ty) || st.mem.name_elements(self.cx, loc.slot, ty).is_none()
            {
                st.mem.doubt(self.cx, &owners);
            }
        });
    }

    /// Report a value that owns what was freed already, or the same twice. `unsafe` code can make a
    /// copy of what owns something, and drop both.
    pub(crate) fn not_freed(&mut self, st: &State, v: &Value, ty: Option<&Ty>, message: &str) {
        self.is_all_there(st, &(v.clone(), ty.cloned(), Freed::always()), Look::Dropped, message);
    }

    fn is_all_there(&mut self, st: &State, root: &Owning, look: Look, message: &str) {
        if !self.cx.minds_owners() {
            return;
        }
        let root = std::slice::from_ref(root);
        for freed in st.mem.freed_in(self.cx, root, look) {
            self.none_gone(st, freed, message, UNSURE);
        }
        if !st.mem.copies.is_none() {
            let all = st.mem.owned_or_shared_by(self.cx, root, look);
            self.none_gone(st, st.mem.gone_in(self.cx, &all), message, UNSURE);
        }
        let (twice, doubt) = st.mem.owned_twice(self.cx, root, look);
        self.none_gone(st, twice, TWICE, UNSURE);
        self.unless(st, doubt, UNSURE);
    }

    /// Show that whoever is given some values can do what they like with each: all of it is there,
    /// and nothing that one of them can drop is owned by another one, or by what is `lent` to them.
    pub(crate) fn hands_over(&mut self, st: &State, own: &[Typed], lent: &[Typed], to: &Given) {
        if !self.cx.minds_owners() {
            return;
        }
        let mut all = Vec::new();
        for (i, one) in own.iter().chain(lent).enumerate() {
            let gone = to.gone[i.min(1)];
            let mut roots = vec![(one.0.clone(), one.1.clone(), Freed::always())];
            self.is_all_there(st, &roots[0], Look::Given, gone);
            if !st.mem.copies.is_none() {
                for claim in self.claimed_in(st, one) {
                    self.is_all_there(st, &claim, Look::Given, gone);
                    roots.push(claim);
                }
            }
            all.push(roots);
        }
        let lent = all.split_off(own.len());
        let own = all.concat();
        let mut twice = st.mem.owned_twice(self.cx, &own, Look::Given).0.maybe;
        for one in lent {
            let both = [&own[..], &one].concat();
            twice = smt::or(twice, st.mem.owned_twice(self.cx, &both, Look::Given).0.maybe);
        }
        self.unless(st, twice, to.twice);
    }

    /// The same for what code is given that is not here.
    pub(crate) fn passes_all(&mut self, st: &State, args: &[Value], tys: &[Ty]) {
        if !self.cx.lets_loose || !self.cx.minds_owners() {
            return;
        }
        let (mut own, mut lent) = (Vec::new(), Vec::new());
        for (v, ty) in args.iter().zip(tys) {
            let is_shared = matches!(ty, Ty::Ref { mutable: false, .. });
            let v = match (self.cx.force(v), ty) {
                (Value::Ref(at), Ty::Ref { .. }) => st.mem.held_target(self.cx, &at),
                (v, _) => v,
            };
            let all = if is_shared { &mut lent } else { &mut own };
            all.push((v, Some(ty.referent().clone())));
        }
        self.hands_over(st, &own, &lent, &PASSED);
    }

    /// Code that is not here runs, and is given these values. There can be a cell in a value that
    /// it only sees, and through that it can change it. A copy that was made before is of what was
    /// there before. Without `given` nobody knows what it sees.
    pub(crate) fn changes_inside(&mut self, st: &mut State, given: Option<(&[Value], &[Ty])>) {
        if !self.cx.has_copied.get() {
            return;
        }
        let can = |owner: &&Rc<str>| !owner.starts_with(BOX) && !owner.starts_with(VEC);
        let owners: Owners = st.mem.copies.copied.iter().filter(can).cloned().collect();
        if owners.is_empty() || self.never(smt::and(st.path, st.mem.is_untidy(self.cx))) {
            return;
        }
        let seen = given.and_then(|(args, tys)| {
            let given: Vec<_> = args.iter().enumerate().map(|(i, v)| (v, tys.get(i))).collect();
            let (seen, is_all) = self.cx.seen_by_others(&st.mem, &given);
            let mut all = Vec::new();
            seen.iter().try_for_each(|loc| st.mem.where_it_is(self.cx, loc, &mut all))?;
            is_all.then_some(all)
        });
        let known = seen.and_then(|seen| {
            // A part of what is seen anyway is no other one.
            let is_in = |a: &Loc, b: &Loc| b.path.len() < a.path.len() && overlaps(a, b);
            let mut all: Vec<Loc> = Vec::new();
            for loc in &seen {
                if !all.contains(loc) && !seen.iter().any(|other| is_in(loc, other)) {
                    all.push(loc.clone());
                }
            }
            // What is seen in two places can be changed through one of them.
            let roots: Vec<Owning> =
                all.iter().map(|loc| (st.mem.held(self.cx, loc), None, Freed::always())).collect();
            let (twice, _) = st.mem.owned_twice(self.cx, &roots, Look::There);
            if !self.never(smt::and(st.path, twice.maybe)) {
                return None;
            }
            all.iter().try_for_each(|loc| st.mem.is_changed_inside(self.cx, loc, &owners))
        });
        if known.is_none() {
            st.mem.doubt(self.cx, &owners);
        }
    }

    /// Note that the elements of a row are put in an order that nobody knows. From then on they
    /// are others, so each of them may have one owner only.
    pub(crate) fn are_mixed(&self, st: &mut State, elem: &Ty) {
        let owners = self.cx.owners_of(elem);
        let was_copied = !owners.is_disjoint(&st.mem.copies.copied);
        if was_copied && !self.never(smt::and(st.path, st.mem.is_untidy(self.cx))) {
            st.mem.doubt(self.cx, &owners);
        }
    }

    /// Note at the head of a loop what was copied in a round before, and what of it nobody can tell
    /// the owners of.
    pub(super) fn copied_before(&self, head: &mut State, rounds: &(Owners, Owners)) {
        head.mem.is_copied(self.cx, &rounds.0);
        head.mem.doubt(self.cx, &rounds.1);
    }

    /// Take up what was copied in a round, or before the first one. True when there is something
    /// new. Where all that is in doubt is behind the end of some `Vec`s, it is `forgotten` in the
    /// next pass that anything was written there, if it was not in this one.
    pub(super) fn has_copied(
        &self,
        st: &State,
        rounds: &mut (Owners, Owners),
        (had_forgotten, forgotten): (&[Slot], &mut BTreeSet<Slot>),
    ) -> bool {
        if st.mem.copies.is_none() {
            return false;
        }
        let had = (rounds.0.len(), rounds.1.len());
        let Copies { copied, doubted, .. } = &*st.mem.copies;
        rounds.0.extend(copied.iter().cloned());
        rounds.1.extend(doubted.iter().cloned());
        let is_new = !copied.is_subset(&rounds.1);
        let is_so = |ended: &mut BTreeSet<Slot>| {
            !self.never(smt::and(st.path, st.mem.untidy(self.cx, ended)))
        };
        if is_new {
            let mut ended = BTreeSet::new();
            if is_so(&mut ended) {
                ended.retain(|slot| !had_forgotten.contains(slot));
                if ended.is_empty() || is_so(&mut ended) {
                    rounds.1.extend(copied.iter().cloned());
                } else {
                    forgotten.extend(ended);
                    return true;
                }
            }
        }
        had != (rounds.0.len(), rounds.1.len())
    }
}

const UNSURE: &str = "whether what is owned was freed already";
const TWICE: &str = "what is dropped owns the same twice";

/// What is said of values that somebody is given.
pub(crate) struct Given {
    /// Of the first of them, and of any other, when that is not there any more.
    gone: [&'static str; 2],
    /// Of two that own the same.
    twice: &'static str,
}

const PASSED: Given = Given {
    gone: ["what a function is given is not there any more"; 2],
    twice: "whether code that is not here is given the same twice",
};
/// What a function gives back, with what it leaves in what it was given.
pub(crate) const LEFT: Given = Given {
    gone: [
        "what is returned is not there any more",
        "what is left behind a reference is not there any more",
    ],
    twice: "whether whoever gets what is returned, and has what is left behind a reference, drops \
            the same twice",
};
