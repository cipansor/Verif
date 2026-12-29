//! Raw pointers: what one leads to, what number it is, and when it may be looked through.
//!
//! A pointer into a sequence is a position in it. Adding to it moves the position, and what
//! it reads there is an element, or an integer made of the bytes of some elements. Rust lets
//! `unsafe` code get this wrong, so whoever looks through a pointer has to show that there is
//! something: see [`Machine::reach`].

use crate::mir::exec::arith::compare;
use crate::mir::exec::cells::MOVES;
use crate::mir::exec::layout::{Aligned, Shape};
use crate::mir::exec::loose::MAYBE_GONE;
use crate::mir::exec::machine::{Machine, Stuck, UNDEFINED};
use crate::mir::exec::memory::{Freed, Memory, set_element};
use crate::mir::exec::obligation::ObligationKind;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::sight::Sight;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{
    Contents, Cursor, Grant, Index, Loc, Owner, Place, Rest, Seq, Slot, Step, Target, Value, View,
    constant,
};
use crate::mir::parse::{BinOp, Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Shift, Var};
use std::collections::BTreeSet;
use std::rc::Rc;

/// What is said of two places that can be one.
struct Alike<'k> {
    mem: &'k Memory,
    /// When they are.
    one: Pred,
    /// Whether that is all there is to be said.
    is_all: bool,
    /// The places behind references in them, of which it is not.
    open: &'k mut Vec<[Slot; 2]>,
}

/// Two places that can have something in common, of which it is not known what.
#[derive(Debug, PartialEq)]
pub(super) struct Near {
    /// The variables that their addresses are made of.
    vars: BTreeSet<u32>,
    slots: [Slot; 2],
    /// When they have nothing in common.
    apart: Option<Pred>,
}

impl Symbols<'_> {
    /// An address that nothing is at.
    pub(crate) fn nowhere(&self, address: Var) -> Target {
        let mut all = self.nowheres.borrow_mut();
        let n = all.iter().position(|a| *a == address).unwrap_or_else(|| {
            all.push(address);
            all.len() - 1
        });
        Target::At(Loc::slot(Slot::Nowhere(n as u32)))
    }

    /// The number of an address that nothing is at.
    pub(crate) fn number_of(&self, slot: Slot) -> Option<Var> {
        match slot {
            Slot::Nowhere(n) => Some(self.nowheres.borrow()[n as usize]),
            _ => None,
        }
    }

    /// Whether an address is that of a raw pointer from outside of which nothing says where it
    /// leads. What it would take to look through it is for a `valid(p, n)` to say, so that it
    /// may not is no counterexample.
    pub(crate) fn is_unsaid(&self, address: Var) -> bool {
        self.asks_unsaid(smt::eq_const(address, 0))
    }

    /// Whether a condition is about such an address.
    pub(crate) fn asks_unsaid(&self, p: Pred) -> bool {
        let unsaid = self.unsaid.borrow();
        !unsaid.is_empty() && smt::variables(&[p.0]).iter().any(|v| unsaid.contains(v))
    }

    /// Whether nothing is known of what a value is or leads to.
    pub(crate) fn is_unknown(&self, v: &Value) -> bool {
        match v {
            Value::Unknown => true,
            Value::Ptr(at) => at
                .cases()
                .iter()
                .all(|(_, loc)| self.number_of(loc.slot).is_some_and(|a| self.is_unsaid(a))),
            _ => false,
        }
    }

    /// How many elements fit into the buffer that those of a `Vec` are in.
    pub(crate) fn room_for(&self, s: &Seq) -> Var {
        self.room_from(s.len, &s.elem)
    }

    /// How many elements fit into a buffer that was made for some number of them.
    pub(crate) fn room_from(&self, n: Var, elem: &Ty) -> Var {
        // What takes no space always fits.
        if let Some((0, _)) = self.layouts.size(elem) {
            return usize_word(u64::MAX);
        }
        let room = self.hidden(USIZE_WIDTH);
        self.assume(smt::ule(n, room));
        self.assume(smt::ule(room, self.most_of(elem)));
        room
    }

    /// A sequence, or a number as a sequence of one.
    pub(crate) fn as_sequence(&self, v: &Value) -> Option<Seq> {
        match self.force(v) {
            Value::Seq(s) => Some(s),
            Value::Word(x, int) => match Value::array(int.ty(), vec![Value::Word(x, int)]) {
                Value::Seq(s) => Some(s),
                _ => None,
            },
            _ => None,
        }
    }

    /// The integer that the bytes at a place make, the first one the lowest.
    pub(crate) fn gathered_bytes(&self, s: &Seq, at: Var, view: View) -> Option<Value> {
        let (unit, wide) = (view.unit * 8, view.int.width());
        let mut out = smt::word(0, wide);
        for k in 0..view.units() {
            let (index, part) = place_of(at, k, view);
            let Value::Word(x, _) = self.force(&self.element(s, index)) else { return None };
            let shifted = smt::shift_var(Shift::LogicalRight, x, shift_by(part, unit));
            let piece = smt::truncate(smt::truncate(shifted, unit), wide);
            out = smt::bor(out, smt::shl(piece, u32::from(k * unit)));
        }
        Some(Value::Word(out, view.int))
    }

    /// The elements that change when an integer is written over their bytes.
    pub(crate) fn scattered(
        &self,
        s: &Seq,
        at: Var,
        view: View,
        new: Var,
    ) -> Option<Vec<(Index, Value)>> {
        let (unit, wide) = (view.unit * 8, view.elem * 8);
        let mut s = s.clone();
        let mut out = Vec::new();
        for k in 0..view.units() {
            let (index, part) = place_of(at, k, view);
            let shifted = smt::lshr(new, u32::from(k * unit));
            let piece = smt::truncate(smt::truncate(shifted, unit), wide);
            let int = Int::of(&s.elem)?;
            let whole = match view.per_elem() {
                1 => piece,
                _ => {
                    let old = self.force(&self.element(&s, index));
                    let Value::Word(old, _) = old else { return None };
                    let up = |x| smt::shift_var(Shift::Left, x, shift_by(part, unit));
                    let ones = smt::word((1 << unit) - 1, wide);
                    let kept = smt::band(old, smt::bxor(up(ones), smt::all_ones(wide)));
                    smt::bor(kept, up(piece))
                }
            };
            let whole = Value::Word(whole, int);
            // Two units can be in one element.
            set_element(Rc::make_mut(&mut s.contents), index, whole.clone());
            out.push((index, whole));
        }
        Some(out)
    }

    /// How many elements there are where a raw pointer leads, and of what type.
    fn elements_at(&self, mem: &Memory, of: &Loc, c: &Cursor) -> Option<(Var, Option<Ty>)> {
        match self.force(&mem.held(self, of)) {
            Value::Word(_, int) => Some((usize_word(1), Some(int.ty()))),
            Value::Unknown if !c.one => None,
            Value::Seq(s) if !c.one => Some((self.settled(s.len), Some(s.elem))),
            Value::Float(f) => Some((usize_word(1), Some(f.real.ty()))),
            Value::Bool(_) => Some((usize_word(1), Some(Ty::Bool))),
            Value::Record(def, _) => Some((usize_word(1), Some(def.ty()))),
            Value::Enum(e) => Some((usize_word(1), Some(e.def.ty()))),
            _ if c.one => Some((usize_word(1), None)),
            _ => None,
        }
    }

    /// The bytes between two neighbours that a pointer can be at.
    fn stride(&self, mem: &Memory, of: &Loc, c: &Cursor) -> Option<u64> {
        if let Some(view) = c.view {
            return Some(u64::from(view.unit));
        }
        let elem = self.elements_at(mem, of, c)?.1?;
        self.layouts.size(&elem).map(|(size, _)| size)
    }

    /// Whether two neighbours are certainly not at the same address.
    fn is_spaced(&self, mem: &Memory, of: &Loc, c: &Cursor) -> bool {
        let elem = || self.elements_at(mem, of, c).and_then(|e| e.1);
        c.view.is_some() || elem().is_some_and(|t| self.layouts.takes_space(&t))
    }

    /// Where a pointer behind the last value that there is would be. What a `Vec` has room
    /// for is there as well.
    fn end_of(&self, mem: &Memory, of: &Loc, c: &Cursor) -> Option<Var> {
        let room = mem.room(of.slot).filter(|_| of.path.is_empty() && !c.one);
        let n = room.or_else(|| Some(self.elements_at(mem, of, c)?.0))?;
        Some(smt::mul(n, usize_word(c.view.map_or(1, |v| u64::from(v.per_elem())))))
    }

    /// What is known of a value because the pointers in it were only moved in what they
    /// point into.
    pub(crate) fn bounded(&self, mem: &Memory, v: &Value) -> Pred {
        let all =
            |vs: &[Value]| smt::all(&vs.iter().map(|v| self.bounded(mem, v)).collect::<Vec<_>>());
        match v {
            Value::Ptr(Target::At(loc)) => match loc.path.last() {
                Some(Step::Cursor(c)) if c.strict => {
                    let (of, c) = loc.cursor().expect("it ends in one");
                    self.end_of(mem, &of, &c).map_or(smt::truth(true), |end| smt::ule(c.at, end))
                }
                _ => smt::truth(true),
            },
            Value::Ref(at) if at.is_window() => self.is_inside(mem, at).unwrap_or(smt::truth(true)),
            Value::Record(_, vs) => all(vs),
            _ => smt::truth(true),
        }
    }

    /// The number that a raw pointer is. It is only known of it what Rust promises: that
    /// nothing is at null, and that a value is where one of its type can be.
    pub(crate) fn address(&self, mem: &Memory, at: &Target) -> Var {
        match at {
            Target::At(loc) => self.address_of(mem, loc),
            Target::Either(c, a, b) => smt::ite(*c, self.address(mem, a), self.address(mem, b)),
        }
    }

    fn address_of(&self, mem: &Memory, loc: &Loc) -> Var {
        let mut loc = loc.plain();
        let casts = loc.path.iter().rev().take_while(|s| matches!(s, Step::Recast)).count();
        loc.path.truncate(loc.path.len() - casts);
        if let (Some(n), true) = (self.number_of(loc.slot), loc.path.is_empty()) {
            return n;
        }
        if let Some(Step::Window(from, ..)) = loc.path.last().copied() {
            loc.path.pop();
            loc.path.push(Step::Cursor(Cursor::to(from)));
        }
        let packing = self.packing(mem, &loc);
        let is_raised = self.is_raised(&loc);
        // rustc looks at an address through a `*const ()`, which is one cast more.
        let is_aligned = |v: Var, align: Option<Aligned>| {
            if casts > 1 || is_raised {
                return self.recast(v);
            }
            let there = packing.is_none_or(|n| align.is_some_and(|a| a.only && a.to <= n));
            if there && smt::is_var(v) {
                self.aligned.borrow_mut().insert(smt::index(v));
            }
            v
        };
        let least = |align: Option<Aligned>| {
            let align = align.filter(|_| !is_raised)?.within(packing);
            Some(Aligned { only: align.only && self.is_free(mem, &loc, align.to), ..align })
        };
        let Some((of, c)) = loc.cursor() else {
            let align = self.alignment_of(&mem.held(self, &loc));
            return is_aligned(self.base(mem, loc.clone(), least(align)), align);
        };
        let elem = self.elements_at(mem, &of, &c).and_then(|e| e.1);
        let align = elem.map(|t| self.layouts.alignment(&t));
        if constant(c.at) == Some(0) {
            let base = self.base(mem, of, least(align));
            return if c.view.is_none() { is_aligned(base, align) } else { self.recast(base) };
        }
        let Some(stride) = self.stride(mem, &of, &c) else {
            // The size of an element is not known, and so it is not known where one is.
            let v = match c.strict {
                true => self.base(mem, loc.clone(), least(align)),
                false => self.hidden(USIZE_WIDTH),
            };
            return is_aligned(v, align);
        };
        let end = self.end_of(mem, &of, &c);
        let align = least(align);
        let base = self.base(mem, of, align);
        let address = smt::add(base, smt::mul(c.at, usize_word(stride)));
        if let (Some(Aligned { to: to @ 2.., .. }), None) = (align, c.view) {
            self.assume(smt::eq_const(smt::band(address, usize_word(to - 1)), 0));
        }
        // What is in memory ends before the last address, so no place in it is null.
        if let Some(end) = end {
            let last = smt::add(base, smt::mul(end, usize_word(stride)));
            self.assume(smt::ule(base, last));
            let inside = smt::ule(c.at, end);
            self.assume(smt::implies(inside, smt::ule(base, address)));
        }
        address
    }

    /// What the address of a value is a multiple of by its type, where that is known.
    fn alignment_of(&self, v: &Value) -> Option<Aligned> {
        let number = |width: u8| Aligned { to: u64::from(width / 8), only: true };
        Some(match self.force(v) {
            Value::Record(def, _) => self.layouts.alignment(&def.ty()),
            Value::Enum(e) => self.layouts.alignment(&e.def.ty()),
            Value::Seq(s) if !s.growable => self.layouts.alignment(&s.elem),
            Value::Word(_, int) => number(int.width()),
            Value::Float(f) => number(f.real.width()),
            Value::Bool(_) => number(8),
            Value::Ref(_) | Value::Ptr(_) | Value::Owned(..) | Value::Boxed(_) => number(64),
            _ => return None,
        })
    }

    /// Whether nothing that a place is in is a multiple of more than `to`. In a struct that is,
    /// rustc can put a field where it is aligned to more than its type asks for.
    fn is_free(&self, mem: &Memory, loc: &Loc, to: u64) -> bool {
        // What a box owns has a place of its own.
        let from = loc.path.iter().rposition(|s| *s == Step::Unbox).map_or(0, |i| i + 1);
        let steps = from..loc.path.len();
        steps.filter(|i| matches!(loc.path[*i], Step::Field(_))).all(|i| {
            let of = self.alignment_of(&mem.held(self, &loc.before(i)));
            of.is_some_and(|of| of.only && of.to <= to)
        })
    }

    /// Whether a place is in elements that are looked at as those of a type that asks for more
    /// than theirs. Nothing says then that it is aligned as its type has to be.
    pub(crate) fn is_raised(&self, loc: &Loc) -> bool {
        let to = |ty: &Ty| self.layouts.alignment(ty).to;
        loc.path.iter().any(|step| match step {
            Step::Seen(n) => match &*self.sight(*n) {
                Sight::Row { of, .. } => to(&of.seen.of) > to(&of.had.of),
                Sight::Apart(_) | Sight::One(_) => false,
            },
            _ => false,
        })
    }

    /// An address as that of a pointer to another type than the one that is there. Nothing says
    /// that it is aligned as that one, also where it is known that it is for the type there.
    fn recast(&self, address: Var) -> Var {
        if !smt::is_var(address) {
            return address;
        }
        let known = self.recast.borrow().get(&smt::index(address)).copied();
        let same = known.unwrap_or_else(|| {
            let same = self.hidden(USIZE_WIDTH);
            self.recast.borrow_mut().insert(smt::index(address), same);
            same
        });
        self.assume(smt::eq(same, address));
        let mut unaligned = self.unaligned.borrow_mut();
        if unaligned.contains_key(&smt::index(address)) {
            unaligned.insert(smt::index(same), same);
        }
        same
    }

    /// What the address of a place is a multiple of at most because it is in a struct that is
    /// `#[repr(packed)]`, and `None` where it is in none.
    pub(crate) fn packing(&self, mem: &Memory, loc: &Loc) -> Option<u64> {
        let mut least = None;
        for (step, of) in loc.path.iter().zip(mem.on_the_way(self, loc)) {
            match step {
                // What a box owns has a place of its own.
                Step::Unbox => least = None,
                Step::Field(_) => {
                    let here = match of {
                        Value::Record(def, _) => self.layouts.packing(&def.name),
                        Value::Unknown => Some(1),
                        _ => None,
                    };
                    least = least.into_iter().chain(here).min();
                }
                _ => {}
            }
        }
        least
    }

    /// The address that a place has for as long as it is there, which is not null.
    fn base(&self, mem: &Memory, loc: Loc, align: Option<Aligned>) -> Var {
        if let Some(Step::Seen(n)) = loc.path.last() {
            let of = loc.before(loc.path.len() - 1);
            return match &*self.sight(*n) {
                Sight::Apart(_) | Sight::One(_) => self.address_of(mem, &of),
                Sight::Row { from, .. } => {
                    self.address_of(mem, &of.step(Step::Cursor(Cursor::to(*from))))
                }
            };
        }
        let life = mem.life(loc.slot);
        let known = self.bases.borrow().iter().find(|b| b.0 == loc && b.1 == life).map(|b| b.2);
        let inside = if known.is_some() { None } else { self.inside(mem, &loc) };
        let v = match known.or(inside) {
            Some(v) => v,
            None => {
                let v = self.hidden(USIZE_WIDTH);
                let v = self.place(v, self.spot_of(&loc));
                self.bases.borrow_mut().push((loc.clone(), life, v));
                if !loc.path.is_empty() {
                    self.adrift.borrow_mut().insert(smt::index(v));
                    self.keep_fields_apart(mem, &loc, life);
                }
                v
            }
        };
        self.assume(smt::not(smt::eq_const(v, 0)));
        if let Some(Aligned { to: to @ 2.., .. }) = align {
            self.assume(smt::eq_const(smt::band(v, usize_word(to - 1)), 0));
        }
        if inside.is_none() && !align.is_some_and(|a| a.only) {
            self.unaligned.borrow_mut().insert(smt::index(v), v);
        }
        v
    }

    /// Which part of an element an address is, where a reference in one leads to this place. The
    /// same one at another index leads there as well, if that is the same index.
    fn spot_of(&self, loc: &Loc) -> Option<Place> {
        let spots = self.spots.borrow();
        let spot = spots.get(&loc.slot)?.then("@");
        loc.path.iter().try_fold(spot, |spot, step| match step {
            Step::Field(i) => Some(spot.then(&format!(".{i}"))),
            _ => None,
        })
    }

    /// The address of an element, or of a field of a struct whose fields are where the source has
    /// them, by that of what it is in.
    fn inside(&self, mem: &Memory, loc: &Loc) -> Option<Var> {
        if let Some(Step::Elem(_)) = loc.path.last() {
            let (of, c) = loc.cursor()?;
            return self.stride(mem, &of, &c).map(|_| self.address_of(mem, loc));
        }
        let Some(Step::Field(i)) = loc.path.last() else { return None };
        let of = loc.before(loc.path.len() - 1);
        let Value::Record(def, _) = self.force(&mem.held(self, &of)) else { return None };
        let offset = self.layouts.offset(&def, *i)?;
        let start = self.address_of(mem, &of);
        let at = smt::add(start, usize_word(offset));
        self.assume(smt::ule(start, at));
        Some(at)
    }

    /// Two fields have no byte in common, wherever Rust puts them.
    fn keep_fields_apart(&self, mem: &Memory, loc: &Loc, life: u32) {
        let beside = |other: &Loc| {
            let differ = other.path.iter().zip(&loc.path).find(|(a, b)| a != b);
            other.slot == loc.slot && matches!(differ, Some((Step::Field(_), Step::Field(_))))
        };
        let others: Vec<Loc> = self
            .bases
            .borrow()
            .iter()
            .filter(|b| b.1 == life && beside(&b.0))
            .map(|b| b.0.clone())
            .collect();
        for other in others {
            self.keep_apart(mem, loc, &other);
        }
    }

    /// What is known of the addresses of two places that are there at once and have nothing in
    /// common.
    fn keep_apart(&self, mem: &Memory, x: &Loc, y: &Loc) {
        if let Some((whole, apart)) = self.when_places_are_apart(mem, x, y) {
            self.assume(whole);
            self.assume(apart);
        }
    }

    /// That two places each end behind where they begin, and when they have nothing in common.
    fn when_places_are_apart(&self, mem: &Memory, x: &Loc, y: &Loc) -> Option<(Pred, Pred)> {
        let ((a, n), (b, m)) = (self.extent(mem, x)?, self.extent(mem, y)?);
        let some = |n: Var| smt::ult(usize_word(0), n);
        let (a_end, b_end) = (smt::add(a, n), smt::add(b, m));
        let apart = smt::or(smt::ule(a_end, b), smt::ule(b_end, a));
        let whole = smt::and(smt::ule(a, a_end), smt::ule(b, b_end));
        Some((whole, smt::implies(smt::and(some(n), some(m)), apart)))
    }

    /// What is known of the addresses of two places that others made: whoever has two references
    /// can have been given one place twice, and then there is one value in it.
    ///
    /// Of what is only a part of something, or has parts, there is more that would have to be
    /// said, unless the program only asks `whether` they are one.
    fn may_be_one(&self, mem: &Memory, x: &Loc, y: &Loc, whether: bool) {
        let is_given = |l: &Loc| matches!(l.slot, Slot::Outside(_));
        let has_a_place =
            |l: &Loc| is_given(l) || matches!(l.slot, Slot::Local { .. } | Slot::Heap(_));
        if x.slot == y.slot || !(is_given(x) || is_given(y)) || !has_a_place(x) || !has_a_place(y) {
            return;
        }
        let is_whole = |l: &Loc| is_given(l) && self.is_frozen(l.slot) && l.path.is_empty();
        let mut is_known = is_whole(x) && is_whole(y);
        let mut open = Vec::new();
        if is_known {
            let is_scalar =
                || matches!(self.force(&mem.held(self, x)), Value::Word(..) | Value::Bool(_));
            is_known = (whether || is_scalar()) && self.are_one_place(mem, x, y, 0, &mut open);
        }
        if !is_known {
            open.push([x.slot, y.slot]);
        }
        if open.is_empty() {
            return;
        }
        let (at, there) = (self.address_of(mem, x), self.address_of(mem, y));
        let vars: BTreeSet<u32> = smt::variables(&[at.0, there.0]).into_iter().collect();
        let apart = self.when_places_are_apart(mem, x, y);
        let apart = apart.map(|(whole, apart)| smt::and(whole, apart));
        let mut all = self.near.borrow_mut();
        for slots in open {
            let near = Near { vars: vars.clone(), slots, apart };
            if !all.contains(&near) {
                all.push(near);
            }
        }
    }

    /// Say of two places that nobody writes in that there is one value where there is one address.
    /// `false` where there can be more in them than what that says. What there is behind
    /// references in them can be `open`.
    fn are_one_place(
        &self,
        mem: &Memory,
        x: &Loc,
        y: &Loc,
        depth: u32,
        open: &mut Vec<[Slot; 2]>,
    ) -> bool {
        let one = smt::eq(self.address_of(mem, x), self.address_of(mem, y));
        let mut known = Alike { mem, one, is_all: true, open };
        self.are_one_value(&mem.held(self, x), &mem.held(self, y), one, depth, &mut known);
        known.is_all
    }

    /// The same of two values of one type, bit by bit, that are one `when` that is so.
    fn are_one_value(&self, a: &Value, b: &Value, when: Pred, depth: u32, known: &mut Alike<'_>) {
        if depth > MAX_IN {
            known.is_all = false;
            return;
        }
        let same = |same| self.assume(smt::implies(when, same));
        match (self.force(a), self.force(b)) {
            (Value::Word(x, s), Value::Word(y, t)) if s == t => same(smt::eq(x, y)),
            (Value::Bool(x), Value::Bool(y)) => same(smt::iff(x, y)),
            (Value::Record(d, xs), Value::Record(e, ys)) if d == e && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(&ys) {
                    self.are_one_value(x, y, when, depth, known);
                }
            }
            (Value::Enum(x), Value::Enum(y)) if x.def == y.def => {
                let (Some(tag), Some(other)) = (x.tag, y.tag) else {
                    known.is_all = false;
                    return;
                };
                same(smt::eq(tag, other));
                for k in 0..x.def.variants.len() as u32 {
                    if x.def.payload_len(k) == 0 || !x.admits(k) || !y.admits(k) {
                        continue;
                    }
                    let (Some(is), Some(xs), Some(ys)) =
                        (x.is(k), x.payload.get(&k), y.payload.get(&k))
                    else {
                        known.is_all = false;
                        return;
                    };
                    let when = smt::and(when, is);
                    for (x, y) in xs.iter().zip(ys) {
                        self.are_one_value(x, y, when, depth, known);
                    }
                }
            }
            // A part is in the same place in both, and so is one the other just when all is.
            (Value::Cell(x), Value::Cell(y)) => match self.is_the_same_cell(&x, &y) {
                _ if self.is_atomic(&x) && self.is_atomic(&y) => {}
                Some(are_one) => {
                    same(are_one);
                    self.assume(smt::implies(are_one, known.one));
                }
                None => known.is_all = false,
            },
            (Value::Ref(Target::At(x)), Value::Ref(Target::At(y))) => {
                if (x.slot, &x.path) == (y.slot, &y.path) {
                    return;
                }
                same(smt::eq(self.address_of(known.mem, &x), self.address_of(known.mem, &y)));
                let is_whole = |l: &Loc| self.is_frozen(l.slot) && l.path.is_empty();
                let is_open = !is_whole(&x)
                    || !is_whole(&y)
                    || !self.are_one_place(known.mem, &x, &y, depth + 1, known.open);
                if is_open {
                    known.open.push([x.slot, y.slot]);
                }
            }
            _ => known.is_all = false,
        }
    }

    /// The same of what two `Rc`s lead to that can be one, where that has no references in it.
    /// Whether there is nothing in them that this does not say.
    pub(super) fn are_one_content(&self, a: &Value, b: &Value, one: Pred) -> bool {
        let (mem, mut open) = (Memory::default(), Vec::new());
        let mut known = Alike { mem: &mem, one, is_all: true, open: &mut open };
        self.are_one_value(a, b, one, 0, &mut known);
        known.is_all && open.is_empty()
    }

    fn is_atomic(&self, at: &Target) -> bool {
        let of = |loc: &Loc| {
            !self.is_count(loc.slot) && self.cell_in(loc.slot).is_some_and(|of| of.is_atomic())
        };
        at.cases().iter().all(|(_, loc)| of(loc))
    }

    /// When the places are apart whose addresses a condition is about, and what is in them, where
    /// they can have something in common that is not known. `None` where that cannot be said.
    pub(super) fn when_near_are_apart(&self, p: Pred) -> Option<Vec<Pred>> {
        let near = self.near.borrow();
        if near.is_empty() {
            return Some(Vec::new());
        }
        let vars: BTreeSet<u32> = smt::variables(&[p.0]).into_iter().collect();
        let is_read = |slot: &Slot| {
            let mut there = BTreeSet::new();
            let is_all = self.at_entry(*slot).is_some_and(|v| self.read_in(&v, &mut there, 0));
            !is_all || !there.is_disjoint(&vars)
        };
        let near = near.iter().filter(|n| n.vars.is_subset(&vars) && n.slots.iter().any(is_read));
        near.map(|n| n.apart).collect()
    }

    /// The variables of all that somebody looked at in a value. `false` where there can be more.
    fn read_in(&self, v: &Value, out: &mut BTreeSet<u32>, depth: u32) -> bool {
        if depth > MAX_READ {
            return false;
        }
        let mut each = |vs: &mut dyn Iterator<Item = &Value>| {
            vs.fold(true, |all, v| all & self.read_in(v, out, depth + 1))
        };
        match v {
            Value::Word(x, _) => out.extend(smt::variables(&[x.0])),
            Value::Bool(p) => out.extend(smt::variables(&[p.0])),
            Value::Lazy(l) => match l.cell.get() {
                Some((v, _)) => return each(&mut [v].into_iter()),
                None => return l.either.is_none(),
            },
            Value::Record(_, parts) => return each(&mut parts.iter()),
            Value::Ref(Target::At(loc)) if loc.path.is_empty() => {
                let Some(v) = self.at_entry(loc.slot) else { return false };
                return each(&mut [&v].into_iter());
            }
            Value::Enum(e) => {
                let parts = each(&mut e.payload.values().flatten());
                out.extend(e.tag.iter().flat_map(|tag| smt::variables(&[tag.0])));
                return parts;
            }
            Value::Seq(s) => match &*s.contents {
                Contents::Base { rest: Rest::Origin(n), writes } if writes.is_empty() => {
                    let read = self.read_of(*n);
                    return each(&mut read.iter());
                }
                _ => return false,
            },
            _ => return false,
        }
        true
    }

    /// The number that a raw pointer is, for a program that has it as one and can compare it
    /// with others.
    pub(crate) fn number(&self, mem: &Memory, at: &Target) -> Var {
        for (_, loc) in at.cases() {
            let new = (loc.plain(), mem.life(loc.slot));
            let known = self.shown.borrow().clone();
            if known.len() >= MAX_SHOWN || known.contains(&new) {
                continue;
            }
            // Nothing in memory ends behind the last address.
            if let Some((from, n)) = self.extent(mem, &new.0) {
                self.assume(smt::ule(from, smt::add(from, n)));
            }
            for (other, life) in &known {
                if mem.life(other.slot) != *life {
                    continue;
                }
                match mem.are_apart(self, other.slot, new.0.slot) {
                    true => self.keep_apart(mem, other, &new.0),
                    false => self.may_be_one(mem, other, &new.0, false),
                }
            }
            self.shown.borrow_mut().push(new);
        }
        self.tell(self.address(mem, at))
    }

    /// An address that the program does something with.
    fn tell(&self, address: Var) -> Var {
        self.told.borrow_mut().extend(smt::variables(&[address.0]));
        address
    }

    /// Whether a condition is about two addresses in one memory, and it is not known how far
    /// one of them is from the other.
    pub(super) fn compares_adrift(&self, p: Pred) -> bool {
        let adrift = self.adrift.borrow();
        if adrift.is_empty() {
            return false;
        }
        let (bases, recast, told) = (self.bases.borrow(), self.recast.borrow(), self.told.borrow());
        let vars: BTreeSet<u32> = smt::variables(&[p.0]).into_iter().collect();
        let is_told = |v: u32| vars.contains(&v) && told.contains(&v);
        let is_in = |v: u32| is_told(v) || recast.get(&v).is_some_and(|v| is_told(smt::index(*v)));
        let there: Vec<_> = bases.iter().filter(|b| is_in(smt::index(b.2))).collect();
        there
            .iter()
            .filter(|a| adrift.contains(&smt::index(a.2)))
            .any(|a| there.iter().any(|b| a.2 != b.2 && (a.0.slot, a.1) == (b.0.slot, b.1)))
    }

    /// Where a condition is about addresses that can be multiples of more than what is said of
    /// them, when they are not of a whole page. What is wrong for no other ones need not be.
    pub(crate) fn off_the_page(&self, p: Pred) -> Vec<Pred> {
        let unaligned = self.unaligned.borrow();
        if unaligned.is_empty() {
            return Vec::new();
        }
        let vars = smt::variables(&[p.0]);
        let there = vars.iter().filter_map(|v| unaligned.get(v));
        let low = |v: &Var| smt::band(*v, usize_word(PAGE - 1));
        there.map(|v| smt::not(smt::eq_const(low(v), 0))).collect()
    }

    /// Whether an address is one of a type whose alignment is not known here, so that it can
    /// be a multiple of more than what is said of it.
    pub(crate) fn may_be_aligned(&self, address: Var) -> bool {
        let unaligned = self.unaligned.borrow();
        smt::variables(&[address.0]).iter().any(|v| unaligned.contains_key(v))
    }

    /// Whether a raw pointer is null.
    pub(crate) fn is_null(&self, mem: &Memory, at: &Target) -> Pred {
        let null = |loc: &Loc| match loc.path.last() {
            _ if matches!(loc.slot, Slot::Nowhere(_)) => {
                smt::eq_const(self.address_of(mem, loc), 0)
            }
            Some(Step::Cursor(c)) if !c.strict => smt::eq_const(self.address_of(mem, loc), 0),
            _ => smt::truth(false),
        };
        let cases = at.cases();
        smt::any(&cases.iter().map(|(p, loc)| smt::and(*p, null(loc))).collect::<Vec<_>>())
    }

    /// Compare two raw pointers to values whose size is known when the program is compiled,
    /// which is to compare their addresses.
    pub(crate) fn compare_pointers(&self, mem: &Memory, op: BinOp, a: &Target, b: &Target) -> Pred {
        let mut any = Vec::new();
        for (p, x) in a.cases() {
            for (q, y) in b.cases() {
                let both = smt::and(p, q);
                if smt::truth_of(both) != Some(false) {
                    any.push(smt::and(both, self.compare_places(mem, op, x, y)));
                }
            }
        }
        smt::any(&any)
    }

    fn compare_places(&self, mem: &Memory, op: BinOp, x: &Loc, y: &Loc) -> Pred {
        let (x, y) = (&x.plain(), &y.plain());
        if x == y {
            return smt::truth(matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge));
        }
        if let (Some((of, i)), Some((same, j))) = (x.cursor(), y.cursor()) {
            let alike = of == same && i.view == j.view;
            if alike && i.strict && j.strict && self.is_spaced(mem, &of, &i) {
                return compare(op, i.at, j.at, false);
            }
        }
        if mem.are_apart(self, x.slot, y.slot) {
            self.keep_apart(mem, x, y);
        } else {
            self.may_be_one(mem, x, y, matches!(op, BinOp::Eq | BinOp::Ne));
        }
        let of = |loc| self.tell(self.address_of(mem, loc));
        compare(op, of(x), of(y), false)
    }

    /// Where the value begins that a pointer leads into, and how many bytes it has at least.
    fn extent(&self, mem: &Memory, loc: &Loc) -> Option<(Var, Var)> {
        if let Some((of, c)) = loc.cursor() {
            let first = Cursor { at: usize_word(0), ..c };
            let bytes =
                smt::mul(self.end_of(mem, &of, &c)?, usize_word(self.stride(mem, &of, &c)?));
            return Some((self.address_of(mem, &of.step(Step::Cursor(first))), bytes));
        }
        let size = match self.force(&mem.held(self, loc)) {
            Value::Word(_, int) => u64::from(int.width() / 8),
            Value::Float(f) => u64::from(f.real.width() / 8),
            Value::Bool(_) => 1,
            Value::Record(def, _) => self.layouts.least_size(&def.ty()),
            Value::Enum(e) => self.layouts.least_size(&e.def.ty()),
            Value::Ref(_) | Value::Ptr(_) | Value::Owned(..) | Value::Boxed(_) => 8,
            Value::Seq(s) if !s.growable => return self.extent(mem, &first_element(loc)),
            _ => return None,
        };
        Some((self.address_of(mem, loc), usize_word(size)))
    }

    /// Where the first element of a sequence is, as a clause reads it. `None` for a `Vec` that
    /// no raw pointer was made into so far.
    pub(crate) fn first_in(&self, mem: &Memory, v: &Value) -> Option<Target> {
        let first = |at: &Target| at.map(&mut |loc| Target::At(first_element(loc)));
        match self.force(v) {
            Value::Owned(to, Owner::Vec(_)) => Some(first(&to)),
            Value::Ref(at) => match mem.held_target(self, &at) {
                v @ (Value::Owned(_, Owner::Vec(_)) | Value::Ref(_)) => self.first_in(mem, &v),
                Value::Seq(s) if !s.growable => {
                    let mut plain = true;
                    at.each(&mut |loc| plain &= !loc.path.contains(&Step::Unbox));
                    plain.then(|| first(&at))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The pointer some values further on or further back, and whether that is still in what
    /// it points into, for a clause.
    pub(crate) fn further(
        &self,
        mem: &Memory,
        at: &Target,
        n: Var,
        back: bool,
    ) -> Option<(Target, Pred)> {
        let (mut out, mut stays): (Option<Target>, _) = (None, smt::truth(true));
        for (case, loc) in at.cases().into_iter().rev() {
            let (of, c) = loc.cursor()?;
            let end = self.end_of(mem, &of, &c)?;
            let n = smt::mul(n, usize_word(u64::from(c.view.map_or(1, View::units))));
            let (at, room) = match back {
                true => (smt::sub(c.at, n), c.at),
                false => (smt::add(c.at, n), smt::sub(end, c.at)),
            };
            let inside = smt::and(smt::ule(c.at, end), smt::ule(n, room));
            stays = smt::and(stays, smt::implies(case, inside));
            let next = Target::At(of.step(Step::Cursor(Cursor { at, ..c })));
            out = Some(match out {
                Some(rest) => Target::either(case, next, rest),
                None => next,
            });
        }
        Some((out?, stays))
    }

    /// How far a raw pointer is from another one, in values, where both are in one sequence.
    pub(crate) fn distance(&self, x: &Target, y: &Target) -> Option<Var> {
        let (Target::At(x), Target::At(y)) = (x, y) else { return None };
        let (x, y) = (x.plain(), y.plain());
        if x == y {
            return Some(usize_word(0));
        }
        let ((of, i), (same, j)) = (x.cursor()?, y.cursor()?);
        let units = i.view.map_or(1, |v| u64::from(v.units()));
        (of == same && i.view == j.view && units == 1).then(|| smt::sub(i.at, j.at))
    }
}

/// The element that a unit is in, and which unit of it that is.
fn place_of(at: Var, k: u8, view: View) -> (Index, Var) {
    let at = smt::add(at, usize_word(u64::from(k)));
    match view.per_elem() {
        1 => (Index::of(at), usize_word(0)),
        n => (
            Index::of(smt::lshr(at, n.trailing_zeros())),
            smt::band(at, usize_word(u64::from(n) - 1)),
        ),
    }
}

/// How far a unit of an element is from its lowest bit.
fn shift_by(part: Var, unit: u8) -> Var {
    smt::mul(part, usize_word(u64::from(unit)))
}

impl<'a> Machine<'_, 'a> {
    /// Report something that no program may do with memory, reachable under `when`.
    pub(crate) fn memory_if(&mut self, st: &State, when: Pred, message: impl Into<String>) {
        let reached = smt::and(st.path, when);
        if smt::truth_of(reached) == Some(false) {
            return;
        }
        if let Some(owed) = &mut self.owed {
            return owed.push((reached, format!("{UNDEFINED}{}", message.into())));
        }
        if self.mode.trusted {
            return;
        }
        let verdict =
            self.whatever_the_layout(st.path, when, |m, path| m.find(smt::and(path, when)));
        self.oblige(ObligationKind::Memory { message: message.into() }, verdict);
    }

    /// Go on where the program promised the compiler that something holds.
    pub(crate) fn takes_as_true(&mut self, st: &mut State, holds: Pred) {
        self.memory_if(st, smt::not(holds), "an assumption that does not hold");
        st.assume(holds);
    }

    /// Report a pointer to a `to` that is not there any more.
    pub(crate) fn still_there(&mut self, st: &State, at: &Target, to: &Ty, message: &str) {
        for (case, loc) in at.cases() {
            let freed = self.lost(st, loc.slot);
            if freed == Freed::never() {
                continue;
            }
            let (needs, is_sure) = self.cx.needs_bytes(&st.mem, loc, Some(to));
            let mut freed = freed.within(smt::and(case, needs));
            if !is_sure {
                freed.surely = smt::truth(false);
            }
            self.none_gone(st, freed, message, MAYBE_GONE);
        }
    }

    /// Show that a value which is read through a raw pointer was written, or say that this is
    /// not known. It is the same place, of which that is known.
    pub(crate) fn need_written(&mut self, st: &State, at: &Target, ty: &Ty) -> Target {
        let known =
            |v: &Value| matches!(v, Value::Lazy(l) if !self.cx.layouts.can_be_empty_in(&l.ty));
        let unread = st.mem.unread(self.cx, at).filter(known);
        let v = unread.unwrap_or_else(|| st.mem.held_target(self.cx, at));
        self.need_whole(st, &v, ty);
        let is_row = matches!(&v, Value::Seq(s) if self.cx.layouts.is_uninit(&s.elem));
        match !self.cx.layouts.can_be_empty(ty) && (is_row || self.cx.is_held(&v, ty)) {
            true => at.map(&mut |loc| Target::At(loc.as_written())),
            false => at.clone(),
        }
    }

    /// Show that every part of a value was written.
    pub(crate) fn need_whole(&mut self, st: &State, v: &Value, ty: &Ty) {
        let written = self.cx.whole_when(v, ty);
        if written.is_certain() {
            return;
        }
        self.memory_if(st, written.no, "a value is read where nothing was written");
        let unsure = smt::not(smt::or(written.yes, written.no));
        self.unless(st, unsure, "whether something was written that is read as a value");
    }

    /// Say that something is not known, unless it cannot happen.
    pub(crate) fn unless(&mut self, st: &State, when: Pred, why: &str) {
        let when = smt::and(st.path, when);
        if !self.never(when) {
            match &mut self.unclear {
                Some(all) => all.push((when, why.to_string())),
                None => self.unknown(why),
            }
        }
    }

    /// Show that `n` values from a place on may be written: no raw pointer that was made of a `&`
    /// led there.
    pub(crate) fn may_write(&mut self, st: &State, at: &Target, n: Var) {
        for (case, loc) in at.cases() {
            let when = smt::and(case, smt::not(smt::eq_const(n, 0)));
            match loc.grant {
                Grant::Write => {}
                Grant::Unsure => self.unless(st, when, MAYBE_SHARED),
                Grant::Read => self.memory_if(st, when, SHARED),
            }
        }
    }

    /// Show that a raw pointer leads to `n` values in a row that are still there, or say that
    /// this is not known. `put` is for a pointer that only writes.
    pub(crate) fn reach(&mut self, st: &State, at: &Target, n: Var, put: bool) {
        for (case, loc) in at.cases() {
            self.reach_one(st, loc, n, case, put);
        }
    }

    fn reach_one(&mut self, st: &State, loc: &Loc, n: Var, case: Pred, put: bool) {
        let (loc, n) = match loc.path.last() {
            // A pointer to a slice is one to each of its elements.
            Some(Step::Window(..)) => {
                let first = first_element(loc);
                let Some(Step::Window(_, len, _)) = loc.path.last() else { return };
                (first, *len)
            }
            _ => (loc.clone(), n),
        };
        let when = smt::and(case, smt::not(smt::eq_const(n, 0)));
        if smt::truth_of(when) == Some(false) {
            return;
        }
        if loc.path.last() == Some(&Step::Recast) {
            return self.unless(
                st,
                when,
                "a raw pointer is read as another type than what it points at",
            );
        }
        if let Some(address) = self.cx.number_of(loc.slot) {
            if self.cx.is_unsaid(address) {
                return self.unless(st, when, UNSAID);
            }
            let null = smt::eq_const(address, 0);
            self.memory_if(st, smt::and(when, null), "a null pointer is looked through");
            return self.unless(st, smt::and(when, smt::not(null)), NOWHERE);
        }
        let freed = self.gone(st, loc.slot);
        let (surely, maybe) = (
            "a raw pointer is used after what it pointed at was freed",
            "a raw pointer is used after what it points at was freed",
        );
        self.none_gone(st, freed.within(when), surely, maybe);
        let when = smt::and(when, smt::not(freed.maybe));
        if smt::truth_of(when) == Some(false) {
            return;
        }
        // The `Vec` can be shorter than it was when the pointer into an element was made.
        if let (Some(_), Some(Step::Elem(first)), true) =
            (st.mem.room(loc.slot), loc.path.first(), loc.path.len() > 1)
        {
            let of = Loc::slot(loc.slot);
            let there = self.cx.elements_at(&st.mem, &of, &Cursor::to(first.word()));
            let there = there.map_or(smt::truth(false), |(len, _)| smt::ult(first.word(), len));
            self.unless(st, smt::and(when, smt::not(there)), BEHIND);
        }
        // So can it be than when what is in it was looked at as something else.
        if let (Some(_), Some(Step::Seen(n))) = (st.mem.room(loc.slot), loc.path.first()) {
            if let Sight::Row { from, len, .. } = &*self.cx.sight(*n) {
                let of = Loc::slot(loc.slot);
                let there = self.cx.elements_at(&st.mem, &of, &Cursor::to(*from));
                let there = there.map_or(smt::truth(false), |(all, _)| {
                    smt::and(smt::ule(*len, all), smt::ule(*from, smt::sub(all, *len)))
                });
                self.unless(st, smt::and(when, smt::not(there)), BEHIND);
            }
        }
        let Some((of, c)) = loc.cursor() else {
            // One value.
            return self.leaves(st, &loc, smt::and(when, smt::ugt_const(n, 1)), OUTSIDE);
        };
        let units = |v: Var, by: u8| smt::mul(v, usize_word(u64::from(by)));
        let n = units(n, c.view.map_or(1, View::units));
        let per = c.view.map_or(1, View::per_elem);
        let Some((len, elem)) = self.cx.elements_at(&st.mem, &of, &c) else {
            return self.unless(st, when, NOWHERE);
        };
        if elem.is_some_and(|t| self.cx.layouts.size(&t).is_some_and(|s| s.0 == 0)) {
            return;
        }
        let fits = |len: Var| smt::and(smt::ule(n, len), smt::ule(c.at, smt::sub(len, n)));
        let outside = |end: Var| smt::and(when, smt::not(fits(end)));
        let end = self.cx.end_of(&st.mem, &of, &c).unwrap_or(usize_word(0));
        self.leaves_from(st, &of, &c, outside(end), OUTSIDE);
        // What is behind the last element of a `Vec` is its own as well, but nobody has
        // written it.
        if !put && st.mem.room(of.slot).is_some() && of.path.is_empty() {
            let written = units(len, per);
            let known = smt::and(outside(written), fits(end));
            if !self.never(smt::and(st.path, known))
                && (per > 1 || !self.is_filled(st, of.slot, c.at, smt::add(c.at, n)))
            {
                self.unknown(BEHIND);
            }
        }
        if let Some((from, len)) = c.within {
            let (from, len) = (units(from, per), units(len, per));
            let there =
                smt::and(smt::ule(n, len), smt::ule(smt::sub(c.at, from), smt::sub(len, n)));
            let there = smt::and(smt::ule(from, c.at), there);
            let why = "a raw pointer leaves the slice that it was made from";
            self.unless(st, smt::and(when, smt::not(there)), why);
        }
    }

    /// Note that a raw pointer put something where the elements of a `Vec` are.
    pub(crate) fn note_written(&self, st: &mut State, at: &Target, n: Var) {
        let Target::At(loc) = at else { return };
        if st.mem.room(loc.slot).is_none() || loc.path.len() != 1 {
            return;
        }
        // Parts of an element are not all of it.
        let whole = |c: &Cursor| c.view.is_none_or(|v| v.per_elem() == 1);
        if let Some((_, c)) = loc.cursor().filter(|(_, c)| whole(c)) {
            let units = c.view.map_or(1, |v| u64::from(v.units()));
            st.mem.note_spare(loc.slot, c.at, smt::mul(n, usize_word(units)));
        }
    }

    /// Whether raw pointers put something in each of the elements of a `Vec` from one on up to
    /// another one.
    pub(crate) fn is_filled(&self, st: &State, slot: Slot, from: Var, to: Var) -> bool {
        let put = st.mem.spare(slot);
        let inside = |x: Var, y: Var, (start, n): (Var, Var)| {
            smt::and(smt::ule(start, x), smt::ule(smt::sub(y, start), n))
        };
        let shown = |p: Pred| self.always(st.path, p);
        if put.iter().any(|r| shown(inside(from, to, *r))) {
            return true;
        }
        // One range after the other, as a loop that goes on where it was makes them.
        let mut next = from;
        let mut left: Vec<(Var, Var)> = put.iter().rev().take(MAX_JOINED).copied().collect();
        while let Some(k) = left.iter().position(|(start, n)| {
            let there = smt::sub(next, *start);
            shown(smt::and(smt::ule(*start, next), smt::ule(there, *n)))
        }) {
            let (start, n) = left.swap_remove(k);
            next = smt::add(start, n);
            if shown(smt::ule(to, next)) {
                return true;
            }
        }
        let few = constant(smt::sub(to, from)).filter(|n| *n <= MAX_LOOKED);
        few.is_some_and(|n| {
            (0..n).all(|k| {
                let at = smt::add(from, usize_word(k));
                let next = smt::add(at, usize_word(1));
                shown(smt::any(&put.iter().map(|r| inside(at, next, *r)).collect::<Vec<_>>()))
            })
        })
    }

    /// Report a pointer that leaves a sequence, or a value, that is all there is around it. A
    /// part of a larger one has something next to it, and whether that may be reached is not
    /// settled in Rust.
    fn leaves(&mut self, st: &State, of: &Loc, when: Pred, message: &str) {
        match self.is_all_there_is(st, of) {
            true => self.memory_if(st, when, message),
            false => self.unless(st, when, message),
        }
    }

    /// Whether a place is all there is around it: a variable, or what an argument points at,
    /// also where that is looked at as another type.
    fn is_all_there_is(&self, st: &State, of: &Loc) -> bool {
        let Some((last, rest)) = of.path.split_last() else { return true };
        let Step::Seen(n) = last else { return false };
        let of = of.before(rest.len());
        let all = match &*self.cx.sight(*n) {
            Sight::Apart(parts) => parts.whole,
            Sight::One(_) => true,
            // Too few elements are left for one of these where there are any.
            Sight::Row { from, len, .. } => {
                let there = self.cx.elements_at(&st.mem, &of, &Cursor::to(*from));
                constant(*from) == Some(0)
                    && st.mem.room(of.slot).is_none()
                    && there.is_some_and(|(all, _)| all == *len)
            }
        };
        all && self.is_all_there_is(st, &of)
    }

    fn leaves_from(&mut self, st: &State, of: &Loc, c: &Cursor, when: Pred, message: &str) {
        match self.cx.is_spaced(&st.mem, of, c) {
            true => self.leaves(st, of, when, message),
            false => self.unless(st, when, message),
        }
    }

    /// When what was in a place is not there any more.
    pub(crate) fn gone(&self, st: &State, slot: Slot) -> Freed {
        match slot {
            // The calls of a run that asked for this one are not known here.
            Slot::Local { call, .. } if !st.mem.holds(&slot) => {
                let surely = call >= self.first_call && !self.active.contains(&call);
                Freed { surely: smt::truth(surely), maybe: smt::truth(true) }
            }
            slot => st.mem.freed(slot),
        }
    }

    /// The pointer some values further on, or further back where `n` is negative.
    ///
    /// Unless it is `wrapping`, it may not leave what it points into, and it may be right
    /// behind the last value of it.
    pub(crate) fn moved_by(
        &mut self,
        st: &mut State,
        at: &Target,
        n: Var,
        by: Moved,
        size: Option<u64>,
    ) -> Result<Target, Stuck> {
        let n = self.cx.settled(n);
        if constant(n) == Some(0) {
            return Ok(at.clone());
        }
        match at {
            Target::At(loc) => self.moved_loc(st, loc, n, by, size, smt::truth(true)),
            Target::Either(..) => {
                let mut out: Option<Target> = None;
                for (case, loc) in at.cases().into_iter().rev() {
                    let next = self.moved_loc(st, loc, n, by, size, case)?;
                    out = Some(match out {
                        Some(rest) => Target::either(case, next, rest),
                        None => next,
                    });
                }
                out.ok_or_else(|| MOVED.to_string())
            }
        }
    }

    fn moved_loc(
        &mut self,
        st: &mut State,
        loc: &Loc,
        n: Var,
        by: Moved,
        size: Option<u64>,
        case: Pred,
    ) -> Result<Target, Stuck> {
        let unknown = || MOVED.to_string();
        if size == Some(0) {
            // It stays where it is.
            return Ok(Target::At(loc.clone()));
        }
        let shift = |x: Var, n: Var| if by.back { smt::sub(x, n) } else { smt::add(x, n) };
        if let Some(address) = self.cx.number_of(loc.slot) {
            if !by.wrapping {
                let some = smt::and(case, smt::not(smt::eq_const(n, 0)));
                match constant(address) {
                    Some(0) => self.memory_if(st, some, "a null pointer is moved"),
                    _ if !self.never(smt::and(st.path, some)) => {
                        return Err(unknown());
                    }
                    _ => {}
                }
            }
            let bytes = usize_word(size.ok_or_else(unknown)?);
            return Ok(self.cx.nowhere(shift(address, smt::mul(n, bytes))));
        }
        if loc.path.last() == Some(&Step::Recast)
            || smt::truth_of(self.gone(st, loc.slot).maybe) != Some(false)
        {
            return Err(unknown());
        }
        let (of, c) = match loc.cursor() {
            Some(found) => found,
            // One value, unless it is a pointer to a whole array.
            None => match self.cx.force(&st.mem.held(self.cx, loc)) {
                Value::Seq(_) => return Err(unknown()),
                _ => (loc.clone(), Cursor::single()),
            },
        };
        let end = self.cx.end_of(&st.mem, &of, &c).ok_or_else(unknown)?;
        let n = smt::mul(n, usize_word(u64::from(c.view.map_or(1, View::units))));
        let next = shift(c.at, n);
        let mut strict = c.strict;
        if by.wrapping || !strict {
            // It can be anywhere, and may come back.
            let leaves = smt::and(smt::and(st.path, case), smt::not(smt::ule(next, end)));
            strict = self.never(leaves);
        }
        if !by.wrapping {
            let ahead = smt::ule(n, smt::sub(end, c.at));
            let behind = smt::ule(n, c.at);
            let back_by = smt::ule(smt::sub(usize_word(0), n), c.at);
            let stays = match (by.signed, by.back) {
                (true, _) => {
                    let back = smt::slt(n, usize_word(0));
                    smt::or(smt::and(back, back_by), smt::and(smt::not(back), ahead))
                }
                (false, true) => behind,
                (false, false) => ahead,
            };
            let stays = smt::and(stays, smt::ule(c.at, end));
            let leaves = smt::and(case, smt::not(stays));
            self.leaves_from(
                st,
                &of,
                &c,
                leaves,
                "a raw pointer is moved out of what it points into",
            );
            st.assume(smt::implies(case, stays));
            strict = true;
        }
        Ok(Target::At(of.step(Step::Cursor(Cursor { at: next, strict, ..c }))))
    }

    /// The elements that a raw pointer to a sequence points at the first one of.
    pub(crate) fn first_of(&mut self, st: &mut State, at: &Target) -> Option<Target> {
        if self.cx.is_in_shared(at) {
            self.unknown(MOVES);
            return None;
        }
        let at = st.mem.pointed(self.cx, at, true);
        self.expose(&at).then(|| at.map(&mut |loc| Target::At(first_element(loc))))
    }

    /// Note that there is a raw pointer to a variable. `false` where nothing is known through it.
    pub(crate) fn expose(&mut self, at: &Target) -> bool {
        at.each(&mut |loc| {
            if matches!(loc.slot, Slot::Local { .. }) {
                self.cx.exposed.borrow_mut().insert(loc.slot);
            }
            self.cx.let_loose.borrow_mut().insert(loc.slot);
        });
        self.outlives(at)
    }

    /// Something leads to a place that the compiler does not see to it that it is still there.
    /// `false` where it need not be.
    pub(crate) fn outlives(&mut self, at: &Target) -> bool {
        let stays = !self.cx.is_in_shared(at)
            && at.cases().iter().all(|(_, loc)| self.cx.stays_in_a_cell(loc));
        if !stays {
            self.unknown(MOVES);
        }
        stays
    }

    /// The same for all that a value of this type leads to.
    pub(crate) fn all_outlive(&mut self, v: &Value, ty: Option<&Ty>) -> bool {
        if let Value::Ref(at) = v {
            return match ty.map(|ty| self.cx.layouts.bare(ty)) {
                Some(Ty::Ref { mutable: false, to }) => {
                    self.outlives(&at.granted(self.cx.layouts.behind_shared(&to)))
                }
                _ => self.outlives(at),
            };
        }
        let is_plain = |s: &Shape| {
            !matches!(s, Shape::Pointer { raw: false, .. } | Shape::Opaque(_) | Shape::Iter { .. })
        };
        let leads = |ty| !self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &is_plain);
        let stays = self.cx.how_many_cells() == 0 || !ty.is_none_or(leads);
        if !stays {
            self.unknown(MOVES);
        }
        stays
    }

    /// What is at the end of a raw pointer, to be put elsewhere. Both own the same then.
    pub(crate) fn read_out(&mut self, st: &mut State, at: &Target, ty: &Ty) -> Value {
        if !self.cx.layouts.owns_heap(ty) {
            return st.mem.moved(self.cx, at);
        }
        match at {
            Target::At(loc) => st.mem.handed_over(self.cx, loc).unwrap_or(Value::Unknown),
            Target::Either(c, a, b) => {
                let (a, b) = (self.read_out(st, a, ty), self.read_out(st, b, ty));
                self.cx.select(*c, &a, &b)
            }
        }
    }

    /// Report a value that owns what was freed already. `unsafe` code can make a copy of what
    /// owns something, and drop both.
    pub(crate) fn not_freed(&mut self, st: &State, v: &Value, message: &str) {
        if self.cx.heaps.get() == 0 {
            return;
        }
        for freed in st.mem.freed_in(self.cx, v) {
            self.none_gone(st, freed, message, "whether what is owned was freed already");
        }
    }

    /// Report that something is not there any more, or that this is not known.
    pub(crate) fn none_gone(&mut self, st: &State, freed: Freed, message: &str, open: &str) {
        self.memory_if(st, freed.surely, message);
        if smt::truth_of(freed.maybe) != Some(false) {
            self.unless(st, freed.unsure(), open);
        }
    }

    /// Whether what is at a place is a value of this type, as far as can be told from it.
    pub(crate) fn is_one(&self, v: &Value, ty: &Ty) -> bool {
        let layouts = &self.cx.layouts;
        match (v, layouts.shape(&layouts.bare(ty))) {
            (Value::Word(_, have), Shape::Int(want)) => *have == want,
            (Value::Float(have), Shape::Float(want)) => have.real == want,
            (Value::Bool(_), Shape::Bool) => true,
            (Value::Record(have, _), Shape::Record(want)) => **have == *want,
            (Value::Enum(have), Shape::Enum(want)) => have.def == want,
            (Value::Seq(s), Shape::Array(..)) => !s.growable,
            (Value::Seq(_), Shape::Slice(_) | Shape::Vec(_) | Shape::String) => true,
            (Value::Owned(..) | Value::Boxed(_), _) => true,
            (Value::Ptr(_), Shape::Pointer { raw: true, .. }) => true,
            (Value::Ref(_), Shape::Pointer { raw: false, .. }) => true,
            _ => false,
        }
    }

    /// `n` elements from a raw pointer on, as a slice. `None` where they are not elements.
    pub(crate) fn slice_from(&self, st: &State, at: &Target, n: Var, elem: &Ty) -> Option<Target> {
        let mut lost = false;
        let window = at.map(&mut |loc| {
            if matches!(loc.slot, Slot::Nowhere(_)) {
                // Only no elements at all can be there.
                let empty = Value::array(elem.clone(), Vec::new());
                return Target::At(Loc::slot(self.cx.outside(empty)));
            }
            match loc.cursor() {
                Some((of, c)) if c.view.is_none() => Target::At(match c.one {
                    true => self.cx.as_array(&of, elem).step(Step::window(c.at, n)),
                    false => of.step(Step::window(c.at, n)),
                }),
                None if self.is_one(&self.cx.force(&st.mem.held(self.cx, loc)), elem) => {
                    let one = self.cx.as_array(loc, elem);
                    Target::At(one.step(Step::window(usize_word(0), n)))
                }
                _ => {
                    lost = true;
                    Target::At(loc.clone())
                }
            }
        });
        (!lost).then_some(window)
    }
}

/// The longest sequence whose elements are looked at one by one.
const MAX_LOOKED: u64 = 64;
/// Through how many references two values are looked into that can be at one place.
const MAX_IN: u32 = 2;
/// How deep one is looked into for what was read of it.
const MAX_READ: u32 = 12;
/// How many ranges are put together when it is asked whether raw pointers filled a longer one.
const MAX_JOINED: usize = 8;
/// How many places are compared with each other whose addresses a program has as numbers.
const MAX_SHOWN: usize = 16;
/// More than rustc aligns anything to on its own.
const PAGE: u64 = 4096;

/// How a pointer is moved.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Moved {
    pub(crate) back: bool,
    pub(crate) signed: bool,
    pub(crate) wrapping: bool,
}

pub(crate) const NOWHERE: &str = "a raw pointer is used, and what it points at is not known";
/// The same of one that the function is given.
pub(crate) const UNSAID: &str = "where a raw pointer leads is not known: for one that the function \
                                 is given, `requires: valid(p, n)` says it";
const SHARED: &str = "something is written through a raw pointer that was made of a `&`, or of \
                      a variable that is not `mut`";
const MAYBE_SHARED: &str = "whether something may be written where a raw pointer leads";
const MOVED: &str = "a raw pointer is moved, and what it points at is not known";
const OUTSIDE: &str = "a raw pointer is used outside of what it points into";
const BEHIND: &str = "a raw pointer is used behind the last element of a `Vec`";

/// The first element of a sequence, and which of the others can be reached from there.
pub(crate) fn first_element(loc: &Loc) -> Loc {
    match loc.path.last() {
        Some(Step::Window(from, len, _)) => {
            let of = loc.before(loc.path.len() - 1);
            let within = Some((*from, *len));
            of.step(Step::Cursor(Cursor { within, ..Cursor::to(*from) }))
        }
        _ => loc.step(Step::Cursor(Cursor::to(usize_word(0)))),
    }
}
