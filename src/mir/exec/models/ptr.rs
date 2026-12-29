//! Raw pointers, `NonNull`, `MaybeUninit`, `ManuallyDrop` and what goes to them and back.
//!
//! Each function asks for what its documentation calls its safety. Where the program does not
//! keep to it, that is reported; where it cannot be told whether it does, the call is refused
//! or the run is incomplete.

use crate::mir::exec::destructor::FREED;
use crate::mir::exec::float::Float;
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::pointer::{Moved, UNSAID};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{GUESSED, Show};
use crate::mir::exec::value::{Index, Loc, Owner, Seq, Slot, Step, Target, Text, Value, constant};
use crate::mir::parse::path::std_path;
use crate::mir::parse::{BinOp, Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// The most values that are copied one by one.
const MAX_COPIED: u64 = 64;

impl<'a> Machine<'_, 'a> {
    /// The raw pointer that an argument is, or that a reference in it leads to.
    fn pointer(&self, st: &State, v: &Value) -> Option<Target> {
        match self.cx.force(v) {
            Value::Ptr(at) => Some(at),
            Value::Ref(at) => match st.mem.read_target(self.cx, &at) {
                Value::Ptr(at) => Some(at),
                _ => None,
            },
            _ => None,
        }
    }

    /// The raw pointer that an argument of a `*const T` is, where a reference was given.
    pub(super) fn as_pointer(&mut self, st: &mut State, v: &Value) -> Option<Target> {
        match self.cx.force(v) {
            Value::Ptr(at) => Some(at),
            Value::Ref(at) => match self.raw(st, &at, None) {
                Value::Ptr(at) => Some(at),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn word_of(&self, v: &Value) -> Option<Var> {
        Some(self.cx.settled(self.cx.force(v).word()?))
    }

    /// Show that a pointer to a type is aligned as one of that type has to be.
    pub(crate) fn aligned(&mut self, st: &mut State, at: &Target, ty: &Ty) {
        let Some((size, align)) = self.cx.layouts.size(&self.cx.layouts.bare(ty)) else { return };
        if align <= 1 || size == 0 {
            return;
        }
        for (case, loc) in at.cases() {
            // One that was not cast is where such a value is.
            let cast = match loc.path.last() {
                Some(Step::Cursor(c)) => c.view.is_some(),
                Some(Step::Recast) => true,
                _ => matches!(loc.slot, Slot::Nowhere(_)),
            };
            let cast = cast || self.cx.is_raised(loc);
            let packed = self.cx.packing(&st.mem, loc).is_some_and(|n| n < align);
            if !cast && !packed {
                continue;
            }
            let address = self.cx.address(&st.mem, &Target::At(loc.clone()));
            st.absorb(self.cx);
            let off = smt::not(smt::eq_const(smt::band(address, usize_word(align - 1)), 0));
            let when = smt::and(case, off);
            let what = "a raw pointer is used that is not aligned";
            match self.cx.may_be_aligned(address) {
                _ if self.cx.is_unsaid(address) => self.unless(st, when, UNSAID),
                true => self.unless(st, when, what),
                false => self.memory_if(st, when, what),
            }
        }
    }

    /// Read a value through a raw pointer.
    pub(super) fn read_through(&mut self, st: &mut State, at: &Target, ty: &Ty) -> Value {
        if self.is_empty_type(ty) {
            return self.cx.given(ty, "");
        }
        self.reach(st, at, usize_word(1), false);
        let at = self.need_written(st, &at.landed(), ty);
        self.read_out_whole(st, &at, ty)
    }

    fn read_out_whole(&mut self, st: &mut State, at: &Target, ty: &Ty) -> Value {
        // There would be two, each with a content of its own.
        if self.cx.layouts.has_a_cell(ty) {
            self.is_copied(st, at, ty);
            return Value::Unknown;
        }
        self.read_out(st, at, ty)
    }

    /// Write a value through a raw pointer. What was there is not dropped.
    pub(super) fn write_through(
        &mut self,
        st: &mut State,
        at: &Target,
        ty: &Ty,
        v: Value,
    ) -> Result<(), Stuck> {
        if self.is_empty_type(ty) {
            return Ok(());
        }
        self.reach(st, at, usize_word(1), true);
        self.may_write(st, at, usize_word(1));
        let at = at.landed();
        self.note_written(st, &at, usize_word(1));
        let v = if self.cx.layouts.has_uninit() { self.cx.as_written(v) } else { v };
        st.mem.put(self.cx, &at, v).map_err(|_| lost())
    }

    fn is_empty_type(&self, ty: &Ty) -> bool {
        self.cx.layouts.size(&self.cx.layouts.bare(ty)).is_some_and(|(size, _)| size == 0)
    }

    /// `n` values from a raw pointer on, as what a copy of them puts elsewhere.
    fn read_many(&mut self, st: &State, at: &Target, n: Var, ty: &Ty) -> Option<Many> {
        self.reach(st, at, n, false);
        if let Some(few) = constant(n).filter(|n| *n <= MAX_COPIED) {
            // What nobody wrote is copied as well.
            let each = (0..few).map(|k| st.mem.moved(self.cx, &at.nth(k).landed()));
            return Some(Many::Few(each.collect()));
        }
        let slice = self.slice_from(st, at, n, ty)?;
        match st.mem.moved(self.cx, &slice) {
            Value::Seq(s) => Some(Many::All(s)),
            _ => None,
        }
    }

    fn write_many(
        &mut self,
        st: &mut State,
        at: &Target,
        n: Var,
        ty: &Ty,
        new: Many,
    ) -> Result<(), Stuck> {
        self.reach(st, at, n, true);
        self.may_write(st, at, n);
        self.note_written(st, at, n);
        match new {
            Many::Few(each) => {
                for (k, v) in (0..).zip(each) {
                    st.mem.put(self.cx, &at.nth(k).landed(), v).map_err(|_| lost())?;
                }
                Ok(())
            }
            Many::All(s) => {
                let slice = self.slice_from(st, at, n, ty).ok_or_else(lost)?;
                st.mem.put(self.cx, &slice, Value::Seq(s)).map_err(|_| lost())
            }
        }
    }

    /// `ptr::copy` and `ptr::copy_nonoverlapping`.
    fn copy(
        &mut self,
        st: &mut State,
        (from, to): (&Target, &Target),
        n: Var,
        ty: &Ty,
        apart: bool,
    ) -> Result<Value, Stuck> {
        if self.is_empty_type(ty) || constant(n) == Some(0) {
            return Ok(Value::unit());
        }
        if self.cx.layouts.has_a_cell(ty) {
            return Err("a copy of the bytes of a cell is not modelled".into());
        }
        // Both would own what was copied.
        if self.cx.layouts.owns_heap(ty) && constant(n) != Some(1) {
            return Err("a copy of many values that own something is not modelled".into());
        }
        if self.cx.layouts.owns_a_box(ty) {
            let mut lost_one = false;
            from.landed().each(&mut |loc| lost_one |= st.mem.shared(self.cx, loc).is_none());
            if lost_one {
                return Err(lost());
            }
        }
        if apart {
            self.apart(st, from, to, n);
        }
        match constant(n).filter(|n| *n <= MAX_COPIED) {
            Some(few) => (0..few).for_each(|k| self.is_copied(st, &from.nth(k).landed(), ty)),
            None => self.are_copied(st, &from.landed(), ty),
        }
        let what = self.read_many(st, from, n, ty).ok_or("a copy of what is not known")?;
        match &what {
            Many::Few(each) => each.iter().for_each(|v| self.copies_values(st, to, v, ty)),
            Many::All(s) => {
                let row = Value::Seq(self.narrowed(st, s));
                self.copies_values(st, to, &row, &Ty::Slice(Box::new(ty.clone())));
            }
        }
        self.write_many(st, to, n, ty, what)?;
        Ok(Value::unit())
    }

    /// Show that `n` values from each of two pointers on have none in common.
    fn apart(&mut self, st: &mut State, a: &Target, b: &Target, n: Var) {
        for (p, x) in a.cases() {
            for (q, y) in b.cases() {
                if x.slot != y.slot {
                    continue;
                }
                let both = smt::and(smt::and(p, q), smt::not(smt::eq_const(n, 0)));
                let (x, y) = (Target::At(x.plain()), Target::At(y.plain()));
                let overlap = match self.cx.distance(&x, &y) {
                    Some(far) => {
                        let back = smt::sub(usize_word(0), far);
                        smt::or(smt::ult(far, n), smt::ult(back, n))
                    }
                    None if x == y => smt::truth(true),
                    None => {
                        self.unknown("whether two raw pointers lead to parts of one value");
                        return;
                    }
                };
                self.memory_if(
                    st,
                    smt::and(both, overlap),
                    "values are copied to where some of them are, as if they were not",
                );
            }
        }
    }

    /// A method of a raw pointer or of a `NonNull`.
    pub(crate) fn pointer_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let own = c.path.self_ty.as_ref()?;
        let non_null = !matches!(own, Ty::Ptr { .. });
        let Shape::Pointer { to: ty, .. } = self.cx.layouts.shape(own) else { return None };
        let size = self.cx.layouts.size(&self.cx.layouts.bare(&ty)).map(|s| s.0);
        // What is made of something else.
        match c.method() {
            "dangling" if non_null => {
                let align = self.cx.layouts.size(&self.cx.layouts.bare(&ty))?.1;
                return Some(one(st, Value::Ptr(self.cx.nowhere(usize_word(align)))));
            }
            "from_ref" | "from_mut" => {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let v = self.pointer_of(&mut st, &at, c.method() == "from_ref", &ty);
                return Some(one(st, v));
            }
            _ => {}
        }
        let Some(at) = self.pointer(&st, &c.arg(0)) else {
            // What is only made of it is not known either.
            let m = c.method();
            if m.starts_with("wrapping_") || matches!(m, "cast" | "cast_mut" | "cast_const") {
                return Some(one(st, Value::Unknown));
            }
            if non_null && m == "new" {
                let def = enum_def(self, &c.call.ret)?;
                let some = self.cx.left_open(1, "whether a pointer is null".into()).eq_val(1);
                return Some(one(st, Value::some(&def, some, Value::Unknown)));
            }
            return Some(Err(c.refuse("on a pointer that is not known")));
        };
        let done = |st: State, v: Value| Some(one(st, v));
        let finish = |st: State, v: Result<Value, Stuck>| Some(v.map(|v| vec![(st, v)]));
        let refuse = |why: &str| Some(Err(c.refuse(why)));
        match c.method() {
            "new" if non_null => {
                let def = enum_def(self, &c.call.ret)?;
                let null = self.cx.is_null(&st.mem, &at);
                done(st, Value::some(&def, smt::not(null), Value::Ptr(at)))
            }
            "new_unchecked" if non_null => {
                let null = self.cx.is_null(&st.mem, &at);
                self.memory_if(&st, null, "a `NonNull` is made of a null pointer");
                done(st, Value::Ptr(at))
            }
            m
            @ ("add" | "sub" | "offset" | "wrapping_add" | "wrapping_sub" | "wrapping_offset") => {
                let n = self.word_of(&c.arg(1))?;
                let by = Moved {
                    back: m.ends_with("sub"),
                    signed: m.ends_with("offset"),
                    wrapping: m.starts_with("wrapping"),
                };
                let moved = self.moved_by(&mut st, &at, n, by, size);
                finish(st, moved.map(Value::Ptr))
            }
            m @ ("byte_add"
            | "byte_sub"
            | "byte_offset"
            | "wrapping_byte_add"
            | "wrapping_byte_sub"
            | "wrapping_byte_offset") => {
                let n = self.word_of(&c.arg(1))?;
                let by = Moved {
                    back: m.ends_with("sub"),
                    signed: m.ends_with("offset"),
                    wrapping: m.starts_with("wrapping"),
                };
                let bytes = self.cast_pointer(&st, &at, Some(&ty), &Ty::U8);
                let moved = self.moved_by(&mut st, &bytes, n, by, Some(1));
                let back = moved.map(|at| self.cast_pointer(&st, &at, Some(&Ty::U8), &ty));
                finish(st, back.map(Value::Ptr))
            }
            m @ ("offset_from" | "sub_ptr" | "offset_from_unsigned") => {
                let other = self.pointer(&st, &c.arg(1))?;
                if size == Some(0) {
                    return refuse("on values that take no space");
                }
                let Some(far) = self.distance(&st, &at, &other) else {
                    return refuse("of pointers that are not known to be into one sequence");
                };
                if m == "offset_from" {
                    return done(st, Value::Word(far, Int::Isize));
                }
                let back = smt::slt(far, usize_word(0));
                self.memory_if(&st, back, "the distance to a pointer further on is not negative");
                st.assume(smt::not(back));
                done(st, Value::usize(far))
            }
            "is_null" => {
                let null = self.cx.is_null(&st.mem, &at);
                done(st, Value::Bool(null))
            }
            "is_aligned" => {
                let align = self.cx.layouts.size(&self.cx.layouts.bare(&ty))?.1;
                let address = self.cx.address(&st.mem, &at);
                let low = smt::band(address, usize_word(align - 1));
                done(st, Value::Bool(smt::eq_const(low, 0)))
            }
            m @ ("addr" | "expose_provenance") => {
                if m != "addr" {
                    st.mem.goes_abroad(self.cx, &at);
                }
                let address = self.cx.number(&st.mem, &at);
                done(st, Value::usize(address))
            }
            "as_ptr" | "cast_mut" | "cast_const" if !matches!(ty, Ty::Slice(_)) || non_null => {
                done(st, Value::Ptr(at))
            }
            // The first element of a slice.
            "as_ptr" | "as_mut_ptr" | "as_non_null_ptr" => {
                let Ty::Slice(elem) = &ty else { return None };
                let first = self.cast_pointer(&st, &at, Some(&ty), elem);
                done(st, Value::Ptr(first))
            }
            "cast" => {
                let to = match self.cx.layouts.shape(&c.call.ret) {
                    Shape::Pointer { to, .. } => to,
                    _ => return None,
                };
                let cast = self.cast_pointer(&st, &at, Some(&ty), &to);
                done(st, Value::Ptr(cast))
            }
            "len" => done(st.clone(), Value::usize(self.length(&st, &at)?)),
            "is_empty" => {
                let len = self.length(&st, &at)?;
                done(st, Value::Bool(smt::eq_const(len, 0)))
            }
            m @ ("read" | "read_volatile" | "read_unaligned") => {
                if m != "read_unaligned" {
                    self.aligned(&mut st, &at, &ty);
                }
                let v = self.read_through(&mut st, &at, &ty);
                done(st, v)
            }
            m @ ("write" | "write_volatile" | "write_unaligned") => {
                if m != "write_unaligned" {
                    self.aligned(&mut st, &at, &ty);
                }
                let written = self.write_through(&mut st, &at, &ty, c.arg(1));
                finish(st, written.map(|()| Value::unit()))
            }
            "replace" => {
                self.aligned(&mut st, &at, &ty);
                let old = self.read_through(&mut st, &at, &ty);
                let written = self.write_through(&mut st, &at, &ty, c.arg(1));
                finish(st, written.map(|()| old))
            }
            "swap" => {
                let other = self.pointer(&st, &c.arg(1))?;
                let swapped = self.swap(&mut st, &at, &other, &ty);
                finish(st, swapped)
            }
            "write_bytes" => {
                let filled = self.write_bytes(&mut st, &at, &c.arg(1), &c.arg(2), &ty);
                finish(st, filled)
            }
            m @ ("copy_to"
            | "copy_from"
            | "copy_to_nonoverlapping"
            | "copy_from_nonoverlapping") => {
                let other = self.as_pointer(&mut st, &c.arg(1))?;
                let n = self.word_of(&c.arg(2))?;
                let (from, to) = if m.starts_with("copy_to") { (at, other) } else { (other, at) };
                for one in [&from, &to] {
                    self.aligned(&mut st, one, &ty);
                }
                let v = self.copy(&mut st, (&from, &to), n, &ty, m.ends_with("overlapping"));
                finish(st, v)
            }
            "drop_in_place" => self.drop_behind(st, c, &at, &ty),
            "as_ref" | "as_mut" => {
                let null = self.cx.is_null(&st.mem, &at);
                if c.method() == "as_mut" {
                    self.may_write(&st, &at, usize_word(1));
                }
                if non_null {
                    self.aligned(&mut st, &at, &ty);
                    let v = self.reference(&mut st, &at, &ty);
                    return done(st, v);
                }
                let def = enum_def(self, &c.call.ret)?;
                let mut there = st.clone();
                there.assume(smt::not(null));
                let v = self.reference(&mut there, &at, &ty);
                done(st, Value::some(&def, smt::not(null), v))
            }
            _ => None,
        }
    }

    /// A reference to what a raw pointer points at.
    pub(crate) fn reference(&mut self, st: &mut State, at: &Target, ty: &Ty) -> Value {
        if !self.is_empty_type(ty) {
            self.reach(st, at, usize_word(1), false);
        }
        Value::Ref(self.need_written(st, &at.landed(), ty))
    }

    /// How far one raw pointer is from another one, in values.
    fn distance(&self, st: &State, a: &Target, b: &Target) -> Option<Var> {
        let mut out: Option<Var> = None;
        for (p, x) in a.cases() {
            for (q, y) in b.cases() {
                let both = smt::and(p, q);
                if smt::truth_of(both) == Some(false) || self.is_dead(smt::and(st.path, both)) {
                    continue;
                }
                let far = self.cx.distance(&Target::At(x.clone()), &Target::At(y.clone()))?;
                out = Some(out.map_or(far, |rest| smt::ite(both, far, rest)));
            }
        }
        out
    }

    fn swap(&mut self, st: &mut State, a: &Target, b: &Target, ty: &Ty) -> Result<Value, Stuck> {
        for at in [a, b] {
            self.aligned(st, at, ty);
        }
        let (x, y) = (self.read_through(st, a, ty), self.read_through(st, b, ty));
        self.write_through(st, a, ty, y)?;
        self.write_through(st, b, ty, x)?;
        Ok(Value::unit())
    }

    /// Each byte of `n` values set to one. That is a value for numbers only.
    fn write_bytes(
        &mut self,
        st: &mut State,
        at: &Target,
        byte: &Value,
        n: &Value,
        ty: &Ty,
    ) -> Result<Value, Stuck> {
        let known = || "bytes that are not known are written".to_string();
        let int =
            Int::of(&self.cx.layouts.bare(ty)).filter(|i| *i != Int::Char).ok_or_else(known)?;
        let (byte, n) = (self.word_of(byte), self.word_of(n));
        let (byte, n) = byte.zip(n).ok_or_else(known)?;
        let wide = smt::truncate(byte, int.width());
        let mut all = wide;
        for k in 1..int.width() / 8 {
            all = smt::bor(all, smt::shl(wide, u32::from(k * 8)));
        }
        if constant(n) == Some(0) {
            return Ok(Value::unit());
        }
        self.aligned(st, at, ty);
        let filled = Seq::filled(ty.clone(), n, Value::Word(all, int));
        let what = match constant(n) {
            Some(few @ ..=MAX_COPIED) => Many::Few(vec![Value::Word(all, int); few as usize]),
            _ => Many::All(filled),
        };
        self.write_many(st, at, n, ty, what)?;
        Ok(Value::unit())
    }

    /// Run the destructor of what is behind a raw pointer, and leave it as it is after that.
    fn drop_behind(&mut self, st: State, c: &StdCall<'_>, at: &Target, ty: &Ty) -> Model {
        self.reach(&st, at, usize_word(1), false);
        let at = match self.cx.may_own(ty) || c.method() == "assume_init_drop" {
            true => self.need_written(&st, &at.landed(), ty),
            false => at.landed(),
        };
        let mut st = st;
        // It can be looked at after that, so it has to be known that it was freed.
        let mut lost = false;
        at.each(&mut |loc| lost |= st.mem.placed(self.cx, loc).is_none());
        if lost {
            return Some(Err(c.refuse("of what owns more than can be followed")));
        }
        self.is_copied(&mut st, &at, ty);
        self.not_freed(&st, &st.mem.held_target(self.cx, &at), Some(ty), FREED);
        let done = match self.needs_drop(ty) {
            Ok(false) => vec![st],
            Ok(true) => match self.drop_value(st, &at, ty, c.call.depth) {
                Ok(done) => done,
                Err(why) => return Some(Err(why)),
            },
            Err(why) => return Some(Err(why)),
        };
        let gone = |mut st: State| {
            let v = st.mem.held_target(self.cx, &at);
            let certain = !self.cx.layouts.keeps_some(ty);
            st.mem.free(self.cx, &v, Some(ty), smt::truth(true), certain);
            (st, Value::unit())
        };
        Some(Ok(done.into_iter().map(gone).collect()))
    }

    /// The functions of `std::ptr`, and those of `std::slice` and `std::mem` that take a raw
    /// pointer or what may not have been written.
    pub(crate) fn pointer_function(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let module = std_path(&c.path.qualifier).unwrap_or(&c.path.qualifier);
        if !matches!(module, "ptr" | "slice" | "str" | "intrinsics" | "mem" | "") {
            return None;
        }
        let ty = c.path.generics.first().cloned();
        let finish = |st: State, v: Result<Value, Stuck>| Some(v.map(|v| vec![(st, v)]));
        let known = |v: Option<Target>| v.ok_or_else(|| c.refuse("of a pointer that is not known"));
        macro_rules! pointer {
            ($i:expr) => {
                match known(self.as_pointer(&mut st, &c.arg($i))) {
                    Ok(at) => at,
                    Err(why) => return Some(Err(why)),
                }
            };
        }
        match (module, c.method()) {
            ("ptr" | "", "null" | "null_mut") => {
                Some(one(st, Value::Ptr(self.cx.nowhere(usize_word(0)))))
            }
            ("ptr" | "", "dangling" | "dangling_mut") => {
                let align = self.cx.layouts.size(&self.cx.layouts.bare(&ty?))?.1;
                Some(one(st, Value::Ptr(self.cx.nowhere(usize_word(align)))))
            }
            ("ptr" | "", "without_provenance" | "without_provenance_mut")
            | ("ptr" | "", "with_exposed_provenance" | "with_exposed_provenance_mut") => {
                let n = self.word_of(&c.arg(0))?;
                Some(one(st, Value::Ptr(self.cx.nowhere(n))))
            }
            ("ptr", "from_ref" | "from_mut") => {
                let at = pointer!(0);
                Some(one(st, Value::Ptr(at)))
            }
            // It is read as if it were of the other type, wherever that may be.
            ("mem" | "", "transmute_copy") => {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let (from, to) = (ty?, c.path.generics.get(1)?.clone());
                let at = self.cast_pointer(&st, &at, Some(&from), &to);
                let v = self.read_through(&mut st, &at, &to);
                self.cx.lets_go(&st.mem, (&v, Some(&to)));
                Some(one(st, v))
            }
            ("ptr" | "", "eq" | "addr_eq") => {
                let of = self.cx.layouts.cell(ty.as_ref()?);
                if let Some(of) = of.filter(|of| !of.is_atomic()) {
                    let (a, b) = (self.cell_of(&st, &c.arg(0))?, self.cell_of(&st, &c.arg(1))?);
                    // What takes no space can be where another one is.
                    self.cx.layouts.takes_space(&of.content()).then_some(())?;
                    let same = self.cx.is_the_same_cell(&a, &b)?;
                    return Some(one(st, Value::Bool(same)));
                }
                let (a, b) = (pointer!(0), pointer!(1));
                if c.method() == "eq" && a != b && !self.cx.layouts.is_sized(&ty?) {
                    return None;
                }
                let same = self.cx.compare_pointers(&st.mem, BinOp::Eq, &a, &b);
                Some(one(st, Value::Bool(same)))
            }
            ("ptr", m @ ("read" | "read_volatile" | "read_unaligned")) => {
                let (at, ty) = (pointer!(0), ty?);
                if m != "read_unaligned" {
                    self.aligned(&mut st, &at, &ty);
                }
                let v = self.read_through(&mut st, &at, &ty);
                Some(one(st, v))
            }
            ("ptr", m @ ("write" | "write_volatile" | "write_unaligned")) => {
                let (at, ty) = (pointer!(0), ty?);
                if m != "write_unaligned" {
                    self.aligned(&mut st, &at, &ty);
                }
                let written = self.write_through(&mut st, &at, &ty, c.arg(1));
                finish(st, written.map(|()| Value::unit()))
            }
            ("ptr", "replace") => {
                let (at, ty) = (pointer!(0), ty?);
                self.aligned(&mut st, &at, &ty);
                let old = self.read_through(&mut st, &at, &ty);
                let written = self.write_through(&mut st, &at, &ty, c.arg(1));
                finish(st, written.map(|()| old))
            }
            ("ptr", "swap") => {
                let (a, b) = (pointer!(0), pointer!(1));
                let swapped = self.swap(&mut st, &a, &b, &ty?);
                finish(st, swapped)
            }
            ("ptr" | "intrinsics" | "", m @ ("copy" | "copy_nonoverlapping"))
                if !module.is_empty() || m != "copy" =>
            {
                let (from, to, ty) = (pointer!(0), pointer!(1), ty?);
                let n = self.word_of(&c.arg(2))?;
                for at in [&from, &to] {
                    self.aligned(&mut st, at, &ty);
                }
                let v = self.copy(&mut st, (&from, &to), n, &ty, m != "copy");
                finish(st, v)
            }
            ("ptr" | "intrinsics" | "", "write_bytes") => {
                let at = pointer!(0);
                let v = self.write_bytes(&mut st, &at, &c.arg(1), &c.arg(2), &ty?);
                finish(st, v)
            }
            ("ptr" | "", "slice_from_raw_parts" | "slice_from_raw_parts_mut") => {
                let at = pointer!(0);
                let n = self.word_of(&c.arg(1))?;
                // Whether that many are there is for whoever looks.
                let slice = self.slice_from(&st, &at, n, &ty?)?;
                Some(one(st, Value::Ptr(slice)))
            }
            ("slice", "from_raw_parts" | "from_raw_parts_mut") => {
                let (at, ty) = (pointer!(0), ty?);
                let n = self.word_of(&c.arg(1))?;
                self.aligned(&mut st, &at, &ty);
                let null = self.cx.is_null(&st.mem, &at);
                match self.cx.asks_unsaid(null) {
                    true => self.unless(&st, null, UNSAID),
                    false => self.memory_if(&st, null, "a slice is made of a null pointer"),
                }
                self.reach(&st, &at, n, false);
                if c.method() == "from_raw_parts_mut" {
                    self.may_write(&st, &at, n);
                }
                let Some(slice) = self.slice_from(&st, &at, n, &ty) else {
                    return Some(Err(c.refuse("of what is not a sequence of these")));
                };
                let slice = self.need_written(&st, &slice, &Ty::Slice(Box::new(ty)));
                Some(one(st, Value::Ref(slice)))
            }
            ("slice", "from_ref" | "from_mut") => {
                let (Value::Ref(at), ty) = (self.cx.force(&c.arg(0)), ty?) else { return None };
                let row = at.map(&mut |loc| {
                    let (of, from) = match loc.path.last() {
                        Some(Step::Elem(i)) => (loc.before(loc.path.len() - 1), i.word()),
                        _ => (self.cx.as_array(loc, &ty), usize_word(0)),
                    };
                    Target::At(of.step(Step::window(from, usize_word(1))))
                });
                Some(one(st, Value::Ref(row)))
            }
            ("ptr" | "", "drop_in_place") => {
                let at = pointer!(0);
                self.drop_behind(st, c, &at, &ty?)
            }
            _ => None,
        }
    }

    /// A method of `MaybeUninit` or of `ManuallyDrop`, which are what is in them.
    pub(crate) fn wrapper_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let own = c.path.self_ty.as_ref()?;
        let held = self.cx.layouts.wrapped(own)?;
        let refuse = |why: &str| Some(Err(c.refuse(why)));
        if !self.cx.layouts.is_uninit(own) {
            return match c.method() {
                "new" | "into_inner" => Some(one(st, c.arg(0))),
                "take" => {
                    let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                    let v = self.read_out(&mut st, &at, &held);
                    Some(one(st, v))
                }
                "drop" => {
                    let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                    self.drop_behind(st, c, &at, &held)
                }
                _ => None,
            };
        }
        match c.method() {
            "new" => {
                let v = self.cx.as_written(c.arg(0));
                return Some(one(st, v));
            }
            "uninit" => {
                let v = self.cx.empty(&held);
                return Some(one(st, v));
            }
            "zeroed" => {
                let v = self.zeroed(&held)?;
                return Some(one(st, v));
            }
            "assume_init" => {
                let v = self.cx.force(&c.arg(0));
                self.need_whole(&st, &v, &held);
                let v = self.cx.sure(&v);
                return Some(one(st, v));
            }
            _ => {}
        }
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else {
            return refuse("on a receiver that is not known");
        };
        match c.method() {
            "as_ptr" | "as_mut_ptr" => {
                let v = self.pointer_of(&mut st, &at, c.method() == "as_ptr", &held);
                Some(one(st, v))
            }
            "write" => {
                let v = self.cx.as_written(c.arg(1));
                match st.mem.put(self.cx, &at, v) {
                    Ok(()) => {
                        let at = self.need_written(&st, &at, &held);
                        Some(one(st, Value::Ref(at)))
                    }
                    Err(_) => refuse("of a place that could not be followed"),
                }
            }
            m @ ("assume_init_ref" | "assume_init_mut" | "assume_init_read") => {
                let at = self.need_written(&st, &at, &held);
                let v = match m {
                    "assume_init_read" => self.read_out_whole(&mut st, &at, &held),
                    _ => Value::Ref(at),
                };
                Some(one(st, v))
            }
            "assume_init_drop" => self.drop_behind(st, c, &at, &held),
            _ => None,
        }
    }

    /// A value whose bytes are all zero, for a type of which that is one.
    pub(crate) fn zeroed(&self, ty: &Ty) -> Option<Value> {
        Some(match self.cx.layouts.shape(&self.cx.layouts.bare(ty)) {
            Shape::Int(int) => Value::int(0, int),
            Shape::Float(real) => Value::Float(Float::constant(0, real)),
            Shape::Bool => Value::Bool(smt::truth(false)),
            Shape::Pointer { raw: true, .. } if matches!(ty, Ty::Ptr { .. }) => {
                Value::Ptr(self.cx.nowhere(usize_word(0)))
            }
            Shape::Record(def) if !def.is_non_zero() => {
                let parts = def.fields.iter().map(|f| self.zeroed(&f.ty));
                Value::Record(def.clone(), parts.collect::<Option<_>>()?)
            }
            Shape::Array(elem, n) => {
                let one = self.zeroed(&elem)?;
                Value::Seq(Seq::filled(elem, self.cx.array_len(&n)?, one))
            }
            _ => return None,
        })
    }

    /// `Box::into_raw` and what brings it back.
    pub(crate) fn box_and_raw(&mut self, mut st: State, c: &StdCall<'_>, held: &Ty) -> Model {
        match c.method() {
            "into_raw" | "leak" | "into_non_null" => {
                let at = match self.cx.force(&c.arg(0)) {
                    Value::Owned(at, Owner::Box) => at,
                    Value::Boxed(v) => {
                        let held = Rc::unwrap_or_clone(v);
                        Target::At(Loc::slot(st.mem.allocate(self.cx, held)))
                    }
                    _ => return Some(Err(c.refuse("of a box that is not known"))),
                };
                let v = if c.method() == "leak" { Value::Ref(at) } else { Value::Ptr(at) };
                Some(one(st, v))
            }
            "as_ptr" | "as_mut_ptr" => {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let at = at.step(Step::Unbox);
                let v = self.pointer_of(&mut st, &at, c.method() == "as_ptr", held);
                Some(one(st, v))
            }
            "from_raw" | "from_non_null" => {
                let Some(at) = self.pointer(&st, &c.arg(0)) else {
                    return Some(Err(c.refuse("of a pointer that is not known")));
                };
                if self.is_empty_type(held) {
                    return None;
                }
                for (case, loc) in at.cases() {
                    self.comes_from_box(&st, loc, case, held);
                }
                self.keeps_unwritten(&st, &st.mem.held_target(self.cx, &at), held);
                self.has_another_owner(&mut st, c.path.self_ty.as_ref()?);
                Some(one(st, Value::Owned(at.uncast(), Owner::Box)))
            }
            _ => None,
        }
    }

    /// Say that a row is not known to be written where it was one of `MaybeUninit`, and is to be
    /// one of values.
    fn keeps_unwritten(&mut self, st: &State, v: &Value, ty: &Ty) {
        let (Value::Seq(s), layouts) = (v, &self.cx.layouts) else { return };
        let (Shape::Vec(elem) | Shape::Slice(elem) | Shape::Array(elem, _)) = layouts.shape(ty)
        else {
            return;
        };
        if layouts.drops_uninit(&s.elem, &elem) {
            self.need_whole(st, v, ty);
        }
    }

    /// Show that a pointer is to what a box owned, and to all of it.
    fn comes_from_box(&mut self, st: &State, loc: &Loc, case: Pred, held: &Ty) {
        let whole = loc.path.is_empty() && matches!(loc.slot, Slot::Heap(_));
        if whole
            && st.mem.is_there(loc.slot)
            && st.mem.room(loc.slot).is_none()
            && self.is_one(&st.mem.held(self.cx, loc), held)
        {
            return;
        }
        let gone = smt::and(case, st.mem.freed(loc.slot).surely);
        self.memory_if(st, gone, "a box is made of what was freed");
        let there = smt::and(case, smt::not(gone));
        match loc.slot {
            Slot::Local { .. } => self.memory_if(st, there, "a box is made of a variable"),
            _ => self.unless(st, there, "whether a raw pointer is one that a box gave away"),
        }
    }

    /// The methods of slices and of a `Vec` that go to raw pointers or trust an index.
    pub(crate) fn raw_seq_method(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        at: &Target,
        s: &Seq,
    ) -> Option<Result<Value, Stuck>> {
        let len = self.cx.settled(s.len);
        match c.method() {
            // Nothing may be written through what `as_ptr` gives, not even for a `&mut`.
            m @ ("as_ptr" | "as_mut_ptr" | "as_ptr_range" | "as_mut_ptr_range") => {
                let at = match m {
                    "as_ptr" | "as_ptr_range" => {
                        &at.clone().granted(self.cx.layouts.behind_shared(&s.elem))
                    }
                    _ => at,
                };
                let Some(first) = self.first_of(st, at) else { return Some(Ok(Value::Unknown)) };
                if !m.ends_with("_range") {
                    return Some(Ok(Value::Ptr(first)));
                }
                let by = Moved { back: false, signed: false, wrapping: false };
                let size = self.cx.layouts.size(&self.cx.layouts.bare(&s.elem)).map(|s| s.0);
                let end = match self.moved_by(st, &first, len, by, size) {
                    Ok(end) => end,
                    Err(why) => return Some(Err(why)),
                };
                let Shape::Record(def) = self.cx.layouts.shape(&c.call.ret) else { return None };
                Some(Ok(Value::Record(def, vec![Value::Ptr(first), Value::Ptr(end)])))
            }
            "get_unchecked" | "get_unchecked_mut" => match self.cx.force(&c.arg(1)) {
                Value::Word(i, Int::Usize) => {
                    let i = self.cx.settled(i);
                    let outside = smt::not(smt::ult(i, len));
                    self.memory_if(st, outside, "`get_unchecked` of an index out of bounds");
                    st.assume(smt::not(outside));
                    Some(Ok(Value::Ref(at.step(Step::Elem(Index::of(i))))))
                }
                Value::Record(def, ends) if def.is_std() => {
                    let (from, to) = self.ends(&def, &ends, len)?;
                    if def.name.ends_with("Inclusive") {
                        return None;
                    }
                    let text = self.is_text_type(c);
                    let inside = match text {
                        true if !s.is_text() => return None,
                        true => self.goes_between(s, false, (from, to))?,
                        false => smt::and(smt::ule(from, to), smt::ule(to, len)),
                    };
                    let outside = smt::not(inside);
                    self.memory_if(st, outside, "`get_unchecked` of a range out of bounds");
                    st.assume(inside);
                    let part = Step::Window(from, smt::sub(to, from), text);
                    Some(Ok(Value::Ref(at.step(part))))
                }
                _ => None,
            },
            "capacity" if s.growable => {
                // Where nothing points into it, it says so itself.
                let is_owned = matches!(st.mem.held_target(self.cx, at), Value::Owned(..));
                if let Some(room) = s.room.filter(|_| !is_owned) {
                    return Some(Ok(Value::usize(room)));
                }
                if !self.cx.minds_buffers {
                    // No function of the crate asks, so that nobody noted it.
                    let of = &format!("{GUESSED}v.capacity()");
                    let room = self.cx.var(USIZE_WIDTH, of, Show::Int(Int::Usize));
                    st.assume(smt::ule(len, room));
                    st.assume(smt::ule(room, self.cx.most_of(&s.elem)));
                    return Some(Ok(Value::usize(room)));
                }
                let first = self.first_of(st, at)?;
                let Target::At(loc) = &first else { return None };
                let room = st.mem.room(loc.slot)?;
                Some(Ok(Value::usize(room)))
            }
            "set_len" if s.growable => {
                let new = self.word_of(&c.arg(1))?;
                let first = self.first_of(st, at)?;
                let Target::At(Loc { slot, .. }) = &first else { return None };
                let room = st.mem.room(*slot)?;
                let past = smt::ult(room, new);
                self.memory_if(st, past, "a length is set that is more than the capacity");
                st.assume(smt::not(past));
                let more = smt::ult(len, new);
                if !self.never(smt::and(st.path, more)) {
                    let mut longer = st.clone();
                    longer.assume(more);
                    if !self.is_filled(&longer, *slot, len, new) {
                        self.unknown(
                            "whether every element up to a length that is set was written",
                        );
                    }
                }
                // Those that it had are there still.
                st.mem.note_spare(*slot, usize_word(0), len);
                let Value::Seq(now) = st.mem.held(self.cx, &Loc::slot(*slot)) else { return None };
                let now = Value::Seq(Seq { len: new, text: Text::No, ..now });
                match st.mem.put(self.cx, &Target::At(Loc::slot(*slot)), now) {
                    Ok(()) => Some(Ok(Value::unit())),
                    Err(_) => Some(Err(lost())),
                }
            }
            _ => None,
        }
    }

    /// `Vec::from_raw_parts`, of the parts that a `Vec` had.
    pub(crate) fn vec_of_parts(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let refuse = |why: &str| Some(Err(c.refuse(why)));
        let Some(Target::At(loc)) = self.pointer(&st, &c.arg(0)) else {
            return refuse("of a pointer that is not known");
        };
        let (len, room) = (self.word_of(&c.arg(1))?, self.word_of(&c.arg(2))?);
        let Some((of, cursor)) = loc.cursor() else {
            return refuse("of a pointer that is not to an element");
        };
        let known = of.path.is_empty() && st.mem.is_there(of.slot);
        let (true, None, Some(had)) = (known, cursor.view, st.mem.room(of.slot)) else {
            return refuse("of a pointer that no `Vec` is known to have had");
        };
        let Value::Seq(s) = st.mem.held(self.cx, &of) else {
            return refuse("of elements that are not known");
        };
        let right = smt::and(smt::eq_const(cursor.at, 0), smt::eq(room, had));
        let right = smt::and(right, smt::ule(len, s.len));
        if !self.always(st.path, right) {
            return refuse("where the parts are not known to be those that the `Vec` had");
        }
        st.mem.note_spare(of.slot, usize_word(0), s.len);
        let now = Value::Seq(Seq { len, text: Text::No, ..s });
        self.keeps_unwritten(&st, &now, c.path.self_ty.as_ref()?);
        if st.mem.put(self.cx, &Target::At(of.clone()), now).is_err() {
            return refuse("of a place that could not be followed");
        }
        // Another one that was made of the same is left with a length that is not known.
        let of = Target::At(of);
        let owner = st.mem.another_owner(&of);
        self.has_another_owner(&mut st, c.path.self_ty.as_ref()?);
        Some(one(st, Value::Owned(of, owner)))
    }
}

/// What a copy carries.
enum Many {
    Few(Vec<Value>),
    All(Seq),
}

fn lost() -> Stuck {
    "a write through a raw pointer could not be followed".into()
}
