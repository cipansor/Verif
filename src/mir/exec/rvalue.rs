//! Places, operands and the right-hand sides of assignments.

use crate::mir::exec::arith::{binary, overflow_pred};
use crate::mir::exec::cells::{MOVES, STANDS};
use crate::mir::exec::float::{self, Float};
use crate::mir::exec::layout::{EnumDef, RecordDef, Shape, ty_label};
use crate::mir::exec::loose::{GONE, MAYBE_GONE};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::shared::VALUE;
use crate::mir::exec::pointer::NOWHERE;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::{
    EnumValue, Grant, Index, Loc, Message, Owner, Seq, Slot, Step, Target, Value, constant,
};
use crate::mir::parse::captures::LEFT_OUT;
use crate::mir::parse::path::{tail, type_head};
use crate::mir::parse::{
    BinOp, Const, Int, MirFn, Operand, Place, Proj, Real, Rvalue, Ty, USIZE_WIDTH, UnOp,
};
use crate::smt::{self, Var};
use std::rc::Rc;

/// The longest `[value; n]` or byte literal kept element by element.
const MAX_LITERAL: u64 = 4096;

/// The longest array of cells that `[C; N]` makes here.
const MAX_CELLS: u64 = 64;

impl<'a> Machine<'_, 'a> {
    /// The type of a place, or `None` when a step goes into a type whose parts the
    /// source reader could not read.
    pub(crate) fn place_ty(&self, frame: &Frame<'a>, p: &Place) -> Option<Ty> {
        self.place_ty_in(frame.f, p)
    }

    /// The same for a function that is not run.
    fn place_ty_in(&self, f: &MirFn, p: &Place) -> Option<Ty> {
        let mut variant = None;
        let from = f.ty_of(p.local)?.clone();
        p.proj.iter().try_fold(from, |ty, step| self.cx.layouts.part_ty(&ty, step, &mut variant))
    }

    /// The type of an operand, where the dump says it.
    pub(crate) fn operand_ty(&self, frame: &Frame<'a>, o: &Operand) -> Option<Ty> {
        self.operand_ty_in(frame.f, o)
    }

    /// The same for a function that is not run.
    pub(crate) fn operand_ty_in(&self, f: &MirFn, o: &Operand) -> Option<Ty> {
        match o {
            Operand::Copy(p) | Operand::Move(p) => self.place_ty_in(f, p),
            Operand::Const(c) => match c {
                Const::UInt(_, ty) => ty.clone(),
                Const::Float(_, real) => Some(real.ty()),
                Const::Bool(_) => Some(Ty::Bool),
                Const::Unit => Some(Ty::Unit),
                Const::Str(_) => Some(Ty::parse("&str")),
                Const::Bytes(_) | Const::Other(_) => None,
            },
        }
    }

    /// Where a place is, or `None` when it goes through a pointer nothing is known
    /// about, or into the raw parts of a `Box`.
    pub(crate) fn locate(&self, frame: &Frame<'a>, st: &State, p: &Place) -> Option<Target> {
        let mut at = Target::At(frame.local(p.local));
        let mut ty = frame.f.ty_of(p.local).cloned();
        for (n, step) in p.proj.iter().enumerate() {
            let boxed =
                ty.as_ref().is_some_and(|t| matches!(self.cx.layouts.shape(t), Shape::Box(_)));
            let wrapper = ty.as_ref().is_some_and(|t| self.cx.layouts.unwrapped(t).is_some());
            at = match step {
                Proj::Field(_) if boxed => return None,
                Proj::Field(_) if wrapper => at,
                Proj::Field(i) => at.step(Step::Field(*i)),
                Proj::Downcast(name) => {
                    let Value::Enum(e) = st.mem.read_target(self.cx, &at) else { return None };
                    at.step(Step::Payload(e.def.position(name)?))
                }
                Proj::Index(l) => {
                    let i = st.mem.read(self.cx, &frame.local(*l)).word()?;
                    at.step(Step::Elem(Index::of(i)))
                }
                Proj::ConstIndex { offset, from_end: false } => {
                    at.step(Step::Elem(Index::At(*offset)))
                }
                Proj::ConstIndex { offset, from_end: true } => {
                    let len = self.length(st, &at)?;
                    at.step(Step::Elem(Index::of(smt::sub(len, usize_word(*offset)))))
                }
                Proj::Subslice { from, to, from_end } => {
                    let len = match from_end {
                        true => smt::sub(self.length(st, &at)?, usize_word(from + to)),
                        false => usize_word(to.checked_sub(*from)?),
                    };
                    at.step(Step::window(usize_word(*from), len))
                }
                Proj::Deref => match st.mem.read_target(self.cx, &at) {
                    Value::Ref(to) => to,
                    Value::Ptr(to) => to.landed(),
                    Value::Boxed(_) => at.step(Step::Unbox),
                    _ => return None,
                },
            };
            ty = self.place_ty(frame, &Place { local: p.local, proj: p.proj[..=n].to_vec() });
        }
        Some(at)
    }

    /// The length of the sequence at a place.
    pub(crate) fn length(&self, st: &State, at: &Target) -> Option<Var> {
        match at {
            Target::At(loc) => {
                if let Some(Step::Window(_, len, _)) = loc.path.last() {
                    return Some(*len);
                }
                match st.mem.read(self.cx, loc) {
                    Value::Seq(s) => Some(s.len),
                    _ => None,
                }
            }
            Target::Either(c, a, b) => Some(smt::ite(*c, self.length(st, a)?, self.length(st, b)?)),
        }
    }

    pub(crate) fn read_place(&self, frame: &Frame<'a>, st: &State, p: &Place) -> Value {
        if let Some(at) = self.locate(frame, st, p) {
            return st.mem.read_target(self.cx, &at);
        }
        self.box_pointer(frame, st, p).map_or(Value::Unknown, Value::Ptr)
    }

    /// The pointer inside a `Box`.
    ///
    /// rustc takes a box apart to reach what it owns: `((_2.0: Unique<u8>).0:
    /// NonNull<u8>)` names its raw pointer, through as many private wrappers as the
    /// release has. Whatever their number, a run of fields into a box is the address
    /// of the value it owns.
    fn box_pointer(&self, frame: &Frame<'a>, st: &State, p: &Place) -> Option<Target> {
        let fields = p.proj.iter().rev().take_while(|s| matches!(s, Proj::Field(_))).count();
        for n in p.proj.len() - fields..p.proj.len() {
            let head = Place { local: p.local, proj: p.proj[..n].to_vec() };
            let ty = self.place_ty(frame, &head);
            if ty.is_some_and(|t| matches!(self.cx.layouts.shape(&t), Shape::Box(_))) {
                let at = self.locate(frame, st, &head)?;
                return Some(match st.mem.held_target(self.cx, &at) {
                    Value::Owned(owned, _) => owned,
                    _ => at.step(Step::Unbox),
                });
            }
        }
        None
    }

    /// Write a value to the place an assignment or a call names.
    pub(crate) fn store(
        &mut self,
        frame: &Frame<'a>,
        st: &mut State,
        dest: &Place,
        value: Value,
    ) -> Result<(), Stuck> {
        let lost = || format!("a write to `{}` could not be followed", frame.f.name_of(dest.local));
        self.follow_raw(frame, st, dest, true);
        let at = self.locate(frame, st, dest).ok_or_else(lost)?;
        self.may_write(st, &at, usize_word(1));
        self.note_written(st, &at, usize_word(1));
        let ty = frame.f.ty_of(dest.local);
        if let (Some(ty), true) = (ty, dest.proj.is_empty()) {
            st.assume(self.cx.has_room(ty, true));
        }
        let written = match &at {
            Target::At(loc) => st
                .mem
                .write(self.cx, loc, value, || ty.map_or(Value::Unknown, |t| self.cx.unwritten(t))),
            _ => st.mem.put(self.cx, &at, value),
        };
        written.map_err(|_| lost())
    }

    /// What is passed on: to a call, or by a `move`.
    pub(crate) fn passed(&mut self, frame: &Frame<'a>, st: &mut State, o: &Operand) -> Value {
        if let (true, Operand::Move(p)) = (self.cx.lets_loose, o) {
            self.leaves_place(frame, st, p);
        }
        let watched = self.watched(frame, st, o);
        let is_seen = watched.is_some();
        let v = match watched {
            Some(at) => {
                let ty = o.place().and_then(|p| self.place_ty(frame, p));
                self.moved_from(st, &at, &ty.unwrap_or(Ty::Other("_".into())))
            }
            None => self.operand(frame, st, o),
        };
        if let Operand::Move(p) = o {
            self.moves_out(frame, st, p);
            if self.cx.lets_loose && !is_seen {
                self.is_left(frame, st, p);
            }
        }
        v
    }

    /// Where something is that is moved and owns something, when a raw pointer can lead there.
    /// What such a pointer sees after that is what was left.
    fn watched(&mut self, frame: &Frame<'a>, st: &State, o: &Operand) -> Option<Target> {
        let p = o.place().filter(|_| self.cx.minds_buffers)?;
        let lets_loose = self.cx.lets_loose;
        self.place_ty(frame, p).filter(|t| match lets_loose {
            true => !self.cx.owners_of(t).is_empty(),
            false => self.cx.layouts.owns_heap(t),
        })?;
        self.follow_raw(frame, st, p, false);
        let at = self.locate(frame, st, p)?;
        let mut seen = false;
        at.each(&mut |loc| {
            seen |= match loc.slot {
                Slot::Heap(_) => true,
                slot => self.cx.exposed.borrow().contains(&slot),
            };
        });
        seen.then(|| self.check_written(frame, st, p, at))
    }

    /// What an operand is, for a look at it.
    pub(crate) fn operand(&mut self, frame: &Frame<'a>, st: &State, o: &Operand) -> Value {
        match o {
            Operand::Copy(p) | Operand::Move(p) => {
                self.follow_raw(frame, st, p, false);
                let v = match self.locate(frame, st, p) {
                    Some(at) => {
                        let at = self.check_written(frame, st, p, at);
                        st.mem.moved(self.cx, &at)
                    }
                    None => self.read_place(frame, st, p),
                };
                if self.may_have_loose(st, &v) {
                    let ty = self.place_ty(frame, p);
                    self.none_loose(st, &v, ty.as_ref());
                }
                v
            }
            Operand::Const(c) => {
                let v = self.constant(c);
                self.cx.anew(v)
            }
        }
    }

    /// What an operation reads. A `Box` is not `Copy`, but once rustc has optimized a
    /// function it says `copy` where one is moved, and reaches what it owns through either
    /// of the two. So both own the same afterwards.
    fn copied(&mut self, frame: &Frame<'a>, st: &mut State, o: &Operand) -> Value {
        let (Operand::Copy(p), None) = (o, self.watched(frame, st, o)) else {
            return self.passed(frame, st, o);
        };
        let owns = self.place_ty(frame, p).is_none_or(|t| self.cx.layouts.owns_a_box(&t));
        if !owns {
            return self.operand(frame, st, o);
        }
        self.follow_raw(frame, st, p, false);
        let Some(at) = self.locate(frame, st, p) else { return self.read_place(frame, st, p) };
        let at = self.check_written(frame, st, p, at);
        let mut lost = false;
        at.each(&mut |loc| lost |= st.mem.shared(self.cx, loc).is_none());
        if lost { Value::Unknown } else { st.mem.moved(self.cx, &at) }
    }

    /// Show that each raw pointer that a place goes through leads to something. A compiler
    /// before 1.86 has no check that it is not null, and none has one that there is a value
    /// behind it, or that the value is still there. `put` is for a place that is written.
    fn follow_raw(&mut self, frame: &Frame<'a>, st: &State, p: &Place, put: bool) {
        let last = p.proj.iter().rposition(|s| *s == Proj::Deref);
        for n in (0..p.proj.len()).filter(|n| p.proj[*n] == Proj::Deref) {
            let head = Place { local: p.local, proj: p.proj[..n].to_vec() };
            let to = match self.place_ty(frame, &head) {
                Some(Ty::Ptr { to, .. }) => to,
                Some(Ty::Ref { to, .. }) => {
                    // One that was made of a raw pointer lives as long as `unsafe` code says.
                    match self.read_place(frame, st, &head) {
                        Value::Ref(at) => self.still_there(st, &at, &to, GONE),
                        Value::Unknown if self.cx.loosened.get() => self.unknown(MAYBE_GONE),
                        _ => {}
                    }
                    continue;
                }
                _ => continue,
            };
            if self.cx.layouts.size(&to).is_some_and(|(size, _)| size == 0) {
                continue;
            }
            match self.read_place(frame, st, &head) {
                Value::Ptr(at) | Value::Ref(at) => {
                    self.reach(st, &at, usize_word(1), put && Some(n) == last);
                }
                Value::Owned(at, Owner::Box) => {
                    self.still_there(st, &at, &to, "a box is used after what it owned was freed");
                }
                Value::Owned(..) | Value::Boxed(_) => {}
                _ => {
                    self.unknown(NOWHERE);
                    return;
                }
            }
        }
    }

    /// What a raw pointer that is made to a place allows, where that is not what the place does.
    ///
    /// Where the way there goes over a `&`, and not on through a raw pointer, nothing may be
    /// written, not even through a `&mut` or a box on the way. The same is true of a variable
    /// that is not `mut`.
    fn grant(&self, frame: &Frame<'a>, p: &Place, is_const: bool) -> Option<Grant> {
        let ty = self.place_ty(frame, p);
        let fixed = || ty.map_or(Grant::Unsure, |ty| self.cx.layouts.behind_shared(&ty));
        if is_const && !p.proj.contains(&Proj::Deref) {
            return match frame.f.arg_locals.contains(&p.local) {
                true => Some(Grant::Unsure),
                false => frame.f.fixed.contains(&p.local).then(fixed),
            };
        }
        let behind = (0..p.proj.len()).rev().filter(|n| p.proj[*n] == Proj::Deref);
        let owners = behind.map(|n| Place { local: p.local, proj: p.proj[..n].to_vec() });
        owners
            .map(|head| self.place_ty(frame, &head))
            .take_while(|ty| !matches!(ty, Some(Ty::Ptr { .. })))
            .any(|ty| matches!(ty, Some(Ty::Ref { mutable: false, .. })))
            .then(fixed)
    }

    /// Whether a place is reached through a raw pointer that rustc did not take out of a box.
    fn is_behind_raw(&self, frame: &Frame<'a>, st: &State, p: &Place) -> bool {
        (0..p.proj.len()).filter(|n| p.proj[*n] == Proj::Deref).any(|n| {
            let head = Place { local: p.local, proj: p.proj[..n].to_vec() };
            matches!(self.place_ty(frame, &head), Some(Ty::Ptr { .. }))
                && matches!(self.read_place(frame, st, &head), Value::Ptr(at) if !at.is_owned())
        })
    }

    /// Show that what is read through a raw pointer was written, or say that this is not
    /// known. The same is asked again where that was shown before: `unsafe` code can have taken
    /// away what a reference leads to.
    fn check_written(&mut self, frame: &Frame<'a>, st: &State, p: &Place, at: Target) -> Target {
        let mut known = false;
        at.each(&mut |loc| known |= loc.path.contains(&Step::Written));
        if known || self.is_behind_raw(frame, st, p) {
            let ty = self.place_ty(frame, p).unwrap_or(Ty::Other("_".into()));
            let at = if known { at.unsure() } else { at };
            return self.need_written(st, &at, &ty);
        }
        at
    }

    /// A pointer that rustc takes out of a box for a statement that comes right after has no
    /// need of a place on the heap. Any other one still points at what it did when the box is
    /// moved.
    fn out_of_box(
        &mut self,
        frame: &Frame<'a>,
        st: &mut State,
        dest: &Place,
        from: &Operand,
        v: Value,
    ) -> Value {
        let (Value::Ptr(at), Operand::Copy(p) | Operand::Move(p)) = (&v, from) else { return v };
        let passing = dest.proj.is_empty() && frame.f.fleeting.contains(&dest.local);
        if passing || self.box_pointer(frame, st, p).is_none() {
            return v;
        }
        self.raw(st, at, None)
    }

    /// A raw pointer to a place where a `to` is. `shared` is whether it is made of a `&`.
    pub(crate) fn pointer_of(
        &mut self,
        st: &mut State,
        at: &Target,
        shared: bool,
        to: &Ty,
    ) -> Value {
        match shared {
            true => self.raw(st, &at.clone().granted(self.cx.layouts.behind_shared(to)), Some(to)),
            false => self.raw(st, at, Some(to)),
        }
    }

    /// A raw pointer to a place, which allows what the place does. `to` is what it points at,
    /// where that is known.
    pub(crate) fn raw(&mut self, st: &mut State, at: &Target, to: Option<&Ty>) -> Value {
        if self.cx.is_in_shared(at) {
            self.unknown(MOVES);
            return Value::Unknown;
        }
        if self.cx.stands_for_others(at) {
            self.unknown(STANDS);
            return Value::Unknown;
        }
        let shape = to.map(|to| self.cx.layouts.shape(to));
        let at = match shape {
            // Those that a `Vec` has are gone when it gets others, and the `Vec` is still there.
            Some(Shape::Slice(_) | Shape::Str) => at.map(&mut |loc| self.elements_at(st, loc)),
            _ => at.clone(),
        };
        let at = st.mem.pointed(self.cx, &at, false);
        if self.expose(&at) { Value::Ptr(at) } else { Value::Unknown }
    }

    /// The elements that a `Vec` or a `String` has now, where one of these is at the place.
    pub(super) fn elements_at(&self, st: &State, loc: &Loc) -> Target {
        Target::At(match self.cx.force(&st.mem.held(self.cx, loc)) {
            Value::Seq(s) if s.growable => {
                loc.step(Step::Window(smt::word(0, USIZE_WIDTH), s.len, s.is_text()))
            }
            Value::Owned(_, Owner::Vec(_)) => {
                let Value::Seq(s) = st.mem.read(self.cx, loc) else {
                    return Target::At(loc.clone());
                };
                loc.step(Step::Window(smt::word(0, USIZE_WIDTH), s.len, s.is_text()))
            }
            _ => loc.clone(),
        })
    }

    fn is_box(&self, frame: &Frame<'a>, p: &Place) -> bool {
        let ty = self.place_ty(frame, p);
        ty.is_some_and(|t| matches!(self.cx.layouts.shape(&t), Shape::Box(_)))
    }

    pub(crate) fn constant(&mut self, c: &Const) -> Value {
        match c {
            Const::UInt(v, Some(ty)) => match Int::of(ty) {
                Some(int) => Value::int(*v & smt::mask(int.width()), int),
                None => Value::Unknown,
            },
            // rustc prints a type on every integer it emits.
            Const::UInt(_, None) => Value::Unknown,
            Const::Float(bits, real) => Value::Float(Float::constant(*bits, *real)),
            Const::Bool(b) => Value::Bool(smt::truth(*b)),
            Const::Unit => Value::unit(),
            Const::Str(s) => self.literal(Value::bytes(s.as_bytes(), Some(s))),
            Const::Bytes(b) if b.len() as u64 <= MAX_LITERAL => self.literal(Value::bytes(b, None)),
            Const::Bytes(_) => Value::Unknown,
            Const::Other(name) => self.named_constant(name),
        }
    }

    /// A reference to a value that outlives every call.
    pub(crate) fn literal(&self, value: Value) -> Value {
        let slot = self.cx.fixed(value);
        Value::Ref(Target::At(Loc::slot(slot)))
    }

    /// The operands of an aggregate, each read before any part of it is written.
    fn operands(&mut self, frame: &Frame<'a>, st: &mut State, ops: &[Operand]) -> Vec<Value> {
        ops.iter().map(|o| self.copied(frame, st, o)).collect()
    }

    pub(crate) fn rvalue(
        &mut self,
        frame: &Frame<'a>,
        st: &mut State,
        dest: &Place,
        rv: &Rvalue,
    ) -> Result<Value, Stuck> {
        let passing = |to: &Place| to.proj.is_empty() && frame.f.fleeting.contains(&to.local);
        Ok(match rv {
            // The address of what a box owns, for a statement that comes right after.
            Rvalue::Use(Operand::Copy(p)) if self.is_box(frame, p) && passing(dest) => {
                self.follow_raw(frame, st, p, false);
                match self.locate(frame, st, p) {
                    Some(at) => match st.mem.held_target(self.cx, &at) {
                        v @ Value::Owned(..) => v,
                        _ => Value::Owned(at.step(Step::Unbox), Owner::Box),
                    },
                    None => Value::Unknown,
                }
            }
            Rvalue::Use(o) => {
                let v = self.copied(frame, st, o);
                self.out_of_box(frame, st, dest, o, v)
            }
            Rvalue::Binary(op, a, b) if self.is_raw(frame, a) => {
                let thin = self.is_thin(frame, a);
                match (self.operand(frame, st, a), self.operand(frame, st, b)) {
                    (Value::Ptr(x), Value::Ptr(y)) if op.is_comparison() && (thin || x == y) => {
                        Value::Bool(self.cx.compare_pointers(&st.mem, *op, &x, &y))
                    }
                    _ => Value::Unknown,
                }
            }
            Rvalue::Binary(op, a, b) => {
                let (a, b) = (self.operand(frame, st, a), self.operand(frame, st, b));
                // Both sides of an operator have one type, so a number beside a tag says
                // which integer the tag is read as.
                let beside = |v: &Value| match v {
                    Value::Word(_, int) => Some(*int),
                    _ => None,
                };
                let (of_a, of_b) = (beside(&b), beside(&a));
                // One false side is enough, whatever the other is.
                if let (
                    BinOp::BitAnd,
                    (Value::Bool(p), Value::Unknown) | (Value::Unknown, Value::Bool(p)),
                ) = (op, (&a, &b))
                {
                    let never = self.never(smt::and(st.path, *p));
                    return Ok(if never { Value::Bool(smt::truth(false)) } else { Value::Unknown });
                }
                let (a, b) = (self.untagged(a, of_a), self.untagged(b, of_b));
                self.cx.operate(*op, &a, &b, self.chooses())
            }
            Rvalue::CheckedBinary(op, a, b) => {
                let (a, b) = (self.operand(frame, st, a), self.operand(frame, st, b));
                let overflow = match (&a, &b) {
                    (Value::Word(x, t), Value::Word(y, u)) if t == u => {
                        overflow_pred(*op, *x, *y, t.is_signed())
                            .map_or(Value::Unknown, Value::Bool)
                    }
                    _ => Value::Unknown,
                };
                Value::tuple(vec![binary(*op, &a, &b), overflow])
            }
            Rvalue::Unary(op, a) => match (op, self.operand(frame, st, a)) {
                (UnOp::Not, Value::Bool(p)) => Value::Bool(smt::not(p)),
                (UnOp::Not, Value::Word(v, int)) => {
                    Value::Word(smt::bxor(v, smt::all_ones(int.width())), int)
                }
                (UnOp::Neg, Value::Word(v, int)) => {
                    Value::Word(smt::sub(smt::word(0, int.width()), v), int)
                }
                (UnOp::Neg, Value::Float(x)) => Value::Float(x.negated()),
                _ => Value::Unknown,
            },
            Rvalue::Cast(o, ty, kind) => {
                let from = o.place().and_then(|p| self.place_ty(frame, p));
                let through_box =
                    o.place().is_some_and(|p| self.box_pointer(frame, st, p).is_some());
                let v = self.copied(frame, st, o);
                let v = self.cast(st, v, from.as_ref(), ty, kind, through_box);
                self.out_of_box(frame, st, dest, o, v)
            }
            Rvalue::Array(ops) => {
                let elem = match self.place_ty(frame, dest).map(|t| self.cx.layouts.shape(&t)) {
                    Some(Shape::Array(elem, _)) => elem,
                    _ => Ty::Other("_".into()),
                };
                Value::array(elem, self.operands(frame, st, ops))
            }
            Rvalue::Repeat(o, n) => {
                let elem = match self.place_ty(frame, dest).map(|t| self.cx.layouts.shape(&t)) {
                    Some(Shape::Array(elem, _)) => elem,
                    _ => Ty::Other("_".into()),
                };
                let n = self.cx.array_len(n).ok_or("an array of an unknown length")?;
                let v = self.operand(frame, st, o);
                if self.cx.layouts.has_a_cell(&elem) {
                    // Each of them is another one.
                    let Some(few) = constant(n).filter(|n| *n <= MAX_CELLS) else {
                        return Ok(Value::Seq(Seq::filled(elem, n, Value::Unknown)));
                    };
                    let all = (0..few).map(|_| st.mem.whole(self.cx, &v));
                    return Ok(Value::array(elem, all.collect()));
                }
                Value::Seq(Seq::filled(elem, n, v))
            }
            Rvalue::Tuple(ops) => Value::tuple(self.operands(frame, st, ops)),
            // An older compiler's `vec![..]`: a box around memory that is not written yet.
            Rvalue::Adt(name, _) if name == "ShallowInitBox" => {
                Value::Boxed(Rc::new(Value::Unknown))
            }
            Rvalue::Adt(name, ops) => {
                let parts = self.operands(frame, st, ops);
                let ty = self.place_ty(frame, dest);
                self.takes_with_it(name, || {
                    ops.iter().map(|o| self.operand_ty(frame, o)).collect()
                });
                // `let f = double;`. That a function is meant is only said by the type, which
                // is `fn(u8) -> u8 {double}`: a unit struct stands there in the same way.
                if ops.is_empty() && ty.as_ref().is_some_and(Ty::is_function_item) {
                    return Ok(Value::Fn(name.as_str().into()));
                }
                self.construct(name, parts, ty.as_ref())
                    .ok_or_else(|| format!("unmodelled operation `{name}`"))?
            }
            Rvalue::Ref(p) => {
                let raw = matches!(self.place_ty(frame, dest), Some(Ty::Ptr { .. }));
                if let (true, Some((Proj::Deref, before))) = (raw, p.proj.split_last()) {
                    let head = Place { local: p.local, proj: before.to_vec() };
                    if matches!(self.place_ty(frame, &head), Some(Ty::Ptr { .. })) {
                        let v = self.read_place(frame, st, &head);
                        if matches!(&v, Value::Ptr(at) if !at.is_owned()) {
                            // The same pointer again. Nothing is looked at.
                            self.follow_raw(frame, st, &head, false);
                            return Ok(v);
                        }
                    }
                }
                self.follow_raw(frame, st, p, raw);
                match self.locate(frame, st, p) {
                    Some(at) if raw => {
                        let to = self.place_ty(frame, dest);
                        let is_const = matches!(to, Some(Ty::Ptr { mutable: false, .. }));
                        let at = match self.grant(frame, p, is_const) {
                            Some(grant) => at.granted(grant),
                            None => at,
                        };
                        self.raw(st, &at, to.as_ref().and_then(pointee))
                    }
                    Some(at) => {
                        if self.cx.lets_loose {
                            let mut all = self.cx.borrowed.borrow_mut();
                            at.each(&mut |loc| all.extend([loc.slot]));
                        }
                        if matches!(self.place_ty(frame, dest), Some(Ty::Ref { mutable: true, .. }))
                        {
                            let n = self.length(st, &at).unwrap_or(usize_word(1));
                            self.may_write(st, &at, n);
                        }
                        Value::Ref(self.check_written(frame, st, p, at))
                    }
                    None => Value::Unknown,
                }
            }
            Rvalue::Len(p) => match self.locate(frame, st, p).and_then(|at| self.length(st, &at)) {
                Some(len) => Value::usize(len),
                None => Value::Unknown,
            },
            Rvalue::Discriminant(p) => {
                self.follow_raw(frame, st, p, false);
                match self.read_place(frame, st, p) {
                    Value::Enum(EnumValue { def, tag: Some(tag), .. }) => Value::Tag(def, tag),
                    Value::Unknown => self.any_variant(frame, p, dest),
                    _ => Value::Unknown,
                }
            }
            Rvalue::Unknown(text) if text.contains(LEFT_OUT) => {
                let why = "a closure takes two parts of one variable by value, and this `rustc` \
                           prints only one of them: 1.100 and later prints all, and so does any \
                           when each has a name of its own";
                return Err(why.into());
            }
            Rvalue::Unknown(text) => return Err(format!("unmodelled operation: {text}")),
        })
    }

    /// Which variant a value is of an enum of another crate that is not modelled: any there is.
    fn any_variant(&self, frame: &Frame<'a>, p: &Place, dest: &Place) -> Value {
        let ty = self.place_ty(frame, p);
        let int = self.place_ty(frame, dest).and_then(|ty| Int::of(&ty));
        let (Some(ty), Some(int)) = (ty.filter(|ty| self.is_from_outside(ty)), int) else {
            return Value::Unknown;
        };
        let what = format!("which variant of `{}` there is", ty_label(&ty));
        let tag = self.cx.left_open(int.width(), what);
        self.cx.tags.borrow_mut().insert(smt::index(tag));
        Value::Word(tag, int)
    }

    /// Whether a type is one of another crate, of which nothing is known here.
    pub(crate) fn is_from_outside(&self, ty: &Ty) -> bool {
        matches!(self.cx.layouts.shape(ty), Shape::Opaque(name) if self.is_loose(&name, true, 0)
            && !self.is_brought(&Ty::Other(name.clone())))
    }

    /// Build a struct, a variant or a closure from its printed path and its fields.
    ///
    /// `ty` is the type of the place it is assigned to. A path nothing declares is
    /// accepted only when it is that type's own name; anything else may be an
    /// operation a newer compiler prints, whose result is not its operands.
    pub(crate) fn construct(
        &self,
        name: &str,
        parts: Vec<Value>,
        ty: Option<&Ty>,
    ) -> Option<Value> {
        if name.starts_with("{closure@") {
            return Some(Value::Closure(name.into(), parts));
        }
        // Where the place it goes to says which enum it is, an older rustc prints a variant
        // by its name alone.
        if let (false, Some(Shape::Enum(def))) =
            (name.contains("::"), ty.map(|t| self.cx.layouts.shape(t)))
        {
            if let Some(k) = def.position(name) {
                let fits = def.variants[k as usize].payload.fields.len() == parts.len();
                return fits.then(|| Value::Enum(EnumValue::new(def, k, parts)));
            }
        }
        if let Shape::Record(def) = self.cx.layouts.shape(&Ty::Other(name.replace("::<", "<"))) {
            return (def.fields.len() == parts.len()).then_some(Value::Record(def, parts));
        }
        if let Some((owner, variant)) = name.rsplit_once("::") {
            // The value's own type knows its arguments; the path may leave them out.
            let owner = owner.replace("::<", "<");
            let shape = match ty.map(|t| (t, self.cx.layouts.shape(t))) {
                Some((Ty::Other(n), Shape::Enum(def)))
                    if self.cx.layouts.same_head(type_head(n), type_head(&owner)) =>
                {
                    Shape::Enum(def)
                }
                _ => self.cx.layouts.shape(&Ty::Other(owner)),
            };
            if let Shape::Enum(def) = shape {
                let k = def.position(variant)?;
                let fits = def.variants[k as usize].payload.fields.len() == parts.len();
                return fits.then(|| Value::Enum(EnumValue::new(def, k, parts)));
            }
        }
        let same = |n: &str| self.cx.layouts.same_head(type_head(n), type_head(name));
        let Some(Ty::Other(of)) = ty else { return None };
        if same(of) {
            let def = RecordDef::tuple(vec![Ty::Other("_".into()); parts.len()]);
            return Some(Value::Record(
                Rc::new(RecordDef { name: name.to_string(), ..def }),
                parts,
            ));
        }
        // What `assert_eq!` and `assert_ne!` ask, for their message.
        if let ("AssertKind", Some((_, kind))) = (tail(type_head(of)), name.rsplit_once("::")) {
            let says = match kind {
                "Eq" => "left == right",
                "Ne" => "left != right",
                _ => return Some(Value::Unknown),
            };
            return Some(Message::text(format!("assertion `{says}` failed")));
        }
        // A variant with nothing in it, of an enum that is not known here, such as an
        // `io::ErrorKind`.
        let foreign = matches!(self.cx.layouts.shape(&Ty::Other(of.clone())), Shape::Opaque(_))
            && !self.cx.layouts.declares(type_head(of))
            && !self.cx.layouts.is_open(&Ty::Other(of.clone()));
        (parts.is_empty() && foreign).then_some(Value::Unknown)
    }

    /// An enum's tag as the integer it is read as, for an operation that takes one.
    pub(crate) fn untagged(&self, v: Value, int: Option<Int>) -> Value {
        let Value::Tag(def, tag) = v else { return v };
        let int = int.unwrap_or(Int::Isize);
        Value::Word(discriminant(&def, tag, int), int)
    }

    /// Whether an operand is a raw pointer.
    fn is_raw(&self, frame: &Frame<'a>, o: &Operand) -> bool {
        let ty = o.place().and_then(|p| self.place_ty(frame, p));
        matches!(ty, Some(Ty::Ptr { .. }))
    }

    /// Whether a raw pointer is certainly nothing but an address.
    fn is_thin(&self, frame: &Frame<'a>, o: &Operand) -> bool {
        let ty = o.place().and_then(|p| self.place_ty(frame, p));
        matches!(ty, Some(Ty::Ptr { to, .. }) if self.cx.layouts.is_sized(&to))
    }

    /// `value as ty`, of a value of the type `was`.
    fn cast(
        &mut self,
        st: &mut State,
        v: Value,
        was: Option<&Ty>,
        ty: &Ty,
        kind: &str,
        through_box: bool,
    ) -> Value {
        if let (Some(from), Some(to), Value::Ref(at) | Value::Ptr(at)) =
            (was.and_then(pointee), pointee(ty), &v)
        {
            if matches!(to, Ty::Other(name) if name.starts_with("dyn ")) {
                self.cx.stands_behind(&at.uncast(), from);
            }
        }
        // The address of a function, as a pointer to anything and back again.
        if let Value::Fn(name) = &v {
            let to_raw = matches!(ty, Ty::Ptr { .. });
            match kind {
                "FnPtrToPtr" | "PtrToPtr" if to_raw => return v,
                "Transmute" if self.env.is_held_as(name, ty) => return v,
                "Transmute" => return Value::Unknown,
                _ => {}
            }
        }
        let is_address =
            matches!(v, Value::Ref(_) | Value::Ptr(_)) && Int::of(ty) == Some(Int::Usize);
        let to_raw = matches!(self.cx.layouts.shape(ty), Shape::Pointer { raw: true, .. });
        if kind == "Transmute" && !is_address && !to_raw {
            if !self.all_outlive(&v, was) {
                return Value::Unknown;
            }
            self.cx.lets_go(&st.mem, (&v, was));
            return self.transmuted(st, v, was, ty);
        }
        if let Some(int) = Int::of(ty) {
            return match self.untagged(v, Some(int)) {
                Value::Word(x, from) => Value::Word(convert(x, from, int), int),
                Value::Float(x) if kind == "FloatToInt" => float::to_int(&x, int),
                Value::Bool(p) => {
                    let w = int.width();
                    Value::Word(smt::ite(p, smt::word(1, w), smt::word(0, w)), int)
                }
                Value::Ref(at) | Value::Ptr(at) if int == Int::Usize => {
                    // rustc looks at the address of a pointer before it is used.
                    Value::usize(match kind {
                        "Transmute" => self.cx.address(&st.mem, &at),
                        _ => {
                            st.mem.goes_abroad(self.cx, &at);
                            self.cx.number(&st.mem, &at)
                        }
                    })
                }
                _ => Value::Unknown,
            };
        }
        if let Some(real) = Real::of(ty) {
            return match v {
                Value::Word(n, int) if kind == "IntToFloat" => float::from_int(n, int, real),
                Value::Float(x) if kind == "FloatToFloat" || x.real == real => {
                    Value::Float(self.cx.resized(&x, real, self.chooses()))
                }
                _ => Value::Unknown,
            };
        }
        // `NonNull` is a raw pointer as well.
        if let Shape::Pointer { to, raw: true, .. } = self.cx.layouts.shape(ty) {
            let at = match v {
                Value::Ptr(at) => at,
                Value::Ref(at) => {
                    let shared = !matches!(was, Some(Ty::Ref { mutable: true, .. }));
                    match self.pointer_of(st, &at, shared, &to) {
                        Value::Ptr(at) => at,
                        _ => return Value::Unknown,
                    }
                }
                Value::Word(x, Int::Usize) => return Value::Ptr(self.cx.nowhere(x)),
                _ => return Value::Unknown,
            };
            if through_box || kind.contains("Unsize") {
                return Value::Ptr(at.uncast());
            }
            let from = was.and_then(|t| match self.cx.layouts.shape(t) {
                Shape::Pointer { to, .. } => Some(to),
                _ => None,
            });
            return Value::Ptr(self.cast_pointer(st, &at, from.as_ref(), &to));
        }
        match (v, ty) {
            (Value::Bool(p), Ty::Bool) => Value::Bool(p),
            (Value::Ref(at), Ty::Ref { to, .. }) => {
                // A reference cast to another pointee would read one type's bits as
                // another's. Dropping an array's length is the one such cast that
                // reads the same elements.
                let at = at.uncast();
                let sound = through_box || kind.contains("Unsize") || {
                    match (st.mem.read_target(self.cx, &at), self.cx.layouts.shape(to)) {
                        (Value::Word(_, have), Shape::Int(want)) => have == want,
                        (Value::Float(have), Shape::Float(want)) => have.real == want,
                        (Value::Bool(_), Shape::Bool) => true,
                        (Value::Record(have, _), Shape::Record(want)) => have.name == want.name,
                        (Value::Seq(_), Shape::Slice(_) | Shape::Array(..) | Shape::Str) => true,
                        _ => false,
                    }
                };
                Value::Ref(if sound { at } else { at.step(Step::Recast) })
            }
            (Value::Owned(at, Owner::Box), Ty::Other(_)) if kind.contains("Unsize") => {
                match self.cx.layouts.shape(ty) {
                    Shape::Box(to) if matches!(self.cx.layouts.shape(&to), Shape::Slice(_)) => {
                        Value::Owned(at, Owner::Box)
                    }
                    _ => Value::Unknown,
                }
            }
            (v @ (Value::Fn(_) | Value::Closure(..)), _) if kind.contains("FnPointer") => v,
            // `Rc<T>` to `Rc<dyn Tr>`.
            (Value::Record(have, parts), ty) if have.is_shared() && kind.contains("Unsize") => {
                let Shape::Record(want) = self.cx.layouts.shape(ty) else { return Value::Unknown };
                if have.name != want.name {
                    return Value::Unknown;
                }
                if let (Value::Ref(at), true) =
                    (self.cx.force(&parts[0]), ty_label(&want.args[0]).starts_with("dyn "))
                {
                    self.cx.stands_behind(&at.step(VALUE), &have.args[0]);
                }
                Value::Record(want, parts)
            }
            // `Box<[T; N]>` to `Box<[T]>`, and to `Box<dyn Tr>`, which says less of the same value.
            (v @ Value::Boxed(_), ty) if kind.contains("Unsize") => match self.cx.layouts.shape(ty)
            {
                Shape::Box(to) => match self.cx.layouts.shape(&to) {
                    Shape::Slice(_) => v,
                    Shape::Opaque(name) if name.starts_with("dyn ") => v,
                    _ => Value::Unknown,
                },
                _ => Value::Unknown,
            },
            _ => Value::Unknown,
        }
    }
}

/// What a reference or a raw pointer points at.
fn pointee(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Ref { to, .. } | Ty::Ptr { to, .. } => Some(to),
        _ => None,
    }
}

/// The discriminant of the variant that has this tag, as an integer of a type.
pub(crate) fn discriminant(def: &EnumDef, tag: Var, int: Int) -> Var {
    let w = int.width();
    if def.variants.iter().enumerate().all(|(i, v)| v.discriminant == i as i128) {
        return smt::truncate(tag, w);
    }
    let mut all = def.variants.iter().enumerate().rev();
    let last = all.next().map_or(0, |(_, v)| v.discriminant);
    all.fold(smt::word(int.bits(last), w), |rest, (i, v)| {
        let is = smt::eq_const(tag, i as u128);
        smt::ite(is, smt::word(int.bits(v.discriminant), w), rest)
    })
}

/// `x as int`: the source's sign decides what fills the new bits.
pub(crate) fn convert(x: Var, from: Int, to: Int) -> Var {
    if from.is_signed() { smt::sign_extend(x, to.width()) } else { smt::truncate(x, to.width()) }
}

pub(crate) fn usize_word(k: u64) -> Var {
    smt::word(k.into(), USIZE_WIDTH)
}
