//! The same bytes as a value of another type.

use crate::mir::exec::float::Float;
use crate::mir::exec::layout::{EnumDef, Layouts, Shape, ty_label};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::rvalue::discriminant;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::text::is_char;
use crate::mir::exec::value::{EnumValue, Step, Target, Value};
use crate::mir::parse::{Int, Place, Proj, Ty};
use crate::mir::spec::krate::{Repr, Rules};
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

impl Layouts<'_> {
    /// The integer that a value of an enum without fields is, where its type says which.
    fn tag_of(&self, def: &EnumDef) -> Option<Int> {
        match self.repr(&def.name)? {
            Repr { rules: Rules::Tag(int), align: None, .. } if def.is_fieldless() => Some(int),
            _ => None,
        }
    }
}

impl<'a> Machine<'_, 'a> {
    /// Say that it is not known what is read where a statement reads a field of a `union`:
    /// there may be bytes that are no value of its type, or none at all. Writing to one is
    /// no more than that.
    pub(crate) fn reads_no_union(&mut self, frame: &Frame<'a>, writes: bool, all: &[&Place]) {
        let layouts = &self.cx.layouts;
        if !layouts.has_unions() {
            return;
        }
        let read = |(n, p): (usize, &&Place)| {
            let only_written = writes && n == 0;
            (0..p.proj.len()).any(|k| {
                matches!(p.proj[k], Proj::Field(_))
                    && (!only_written || p.proj[k..].contains(&Proj::Deref))
                    && self
                        .place_ty(frame, &Place { local: p.local, proj: p.proj[..k].to_vec() })
                        .is_some_and(|ty| layouts.is_union(&ty))
            })
        };
        if all.iter().enumerate().any(read) {
            self.unknown("a field of a `union` is read, and what was written there is not known");
        }
    }

    /// `transmute`, to what is no raw pointer. Bytes that are no value of the type may not be
    /// made one, and of what is not known to be one it is said that it is not.
    pub(crate) fn transmuted(
        &mut self,
        st: &mut State,
        v: Value,
        was: Option<&Ty>,
        ty: &Ty,
    ) -> Value {
        let layouts = &self.cx.layouts;
        let shared = was.is_some_and(|t| matches!(layouts.bare(t), Ty::Ref { mutable: false, .. }));
        if shared && matches!(layouts.bare(ty), Ty::Ref { mutable: true, .. }) {
            self.memory_if(st, smt::truth(true), "a `&` is made a `&mut`");
        }
        let layouts = &self.cx.layouts;
        if let Some(was) = was.filter(|was| layouts.alike(was, ty)) {
            if self.cx.layouts.drops_uninit(was, ty) {
                match (&v, self.cx.layouts.bare(ty)) {
                    (Value::Ref(at), Ty::Ref { to, .. }) => self.need_written(st, at, &to),
                    _ if self.is_whole(&v, ty) => {}
                    _ => self.unknown("a value is made where nothing may have been written"),
                }
            } else if self.cx.layouts.drops_uninit(ty, was) {
                match (&v, self.cx.layouts.bare(ty)) {
                    (Value::Ref(at), Ty::Ref { to, .. }) => self.lends_open(&st.mem, at, &to),
                    _ if !self.cx.layouts.can_write_through(ty) => {}
                    _ => self.unknown("a `&mut` to what need not have been written is made"),
                }
            }
            return v;
        }
        let bits = match &v {
            Value::Word(x, int) => Some((*x, int.width())),
            Value::Float(x) => self.cx.exact_bits(x).map(|bits| (bits, x.real.width())),
            Value::Bool(p) => Some((smt::ite(*p, smt::word(1, 8), smt::word(0, 8)), 8)),
            Value::Enum(e) => layouts.tag_of(&e.def).zip(e.tag).map(|(int, tag)| {
                let bits = discriminant(&e.def, tag, int);
                (bits, int.width())
            }),
            _ => None,
        };
        let is = |width: u8| bits.filter(|(_, have)| *have == width).map(|(x, _)| x);
        let made: Option<(Value, Pred)> = match layouts.shape(ty) {
            Shape::Int(int) => is(int.width()).map(|x| {
                let holds = if int == Int::Char { is_char(x) } else { smt::truth(true) };
                (Value::Word(x, int), holds)
            }),
            Shape::Float(real) => {
                is(real.width()).map(|x| (Value::Float(Float::of(x, real)), smt::truth(true)))
            }
            Shape::Bool => is(8).map(|x| (Value::Bool(smt::eq_const(x, 1)), smt::ule_const(x, 1))),
            Shape::Enum(def) => layouts
                .tag_of(&def)
                .and_then(|int| Some(with_discriminant(&def, is(int.width())?, int))),
            _ => None,
        };
        if let Some((made, holds)) = made {
            let what = "bytes are made a value that its type does not have";
            self.memory_if(st, smt::not(holds), what);
            st.assume(holds);
            return made;
        }
        if let (Value::Ref(at), Some(Ty::Ref { to: from, .. }), Ty::Ref { to, .. }) = (&v, was, ty)
        {
            if let Some(v) = self.reference_as(st, at, from, to) {
                return v;
            }
        }
        if let Some(v) = was.and_then(|was| self.cx.regrouped_value(&v, was, ty)) {
            return v;
        }
        let from = was.map_or("what it is".to_string(), |t| format!("`{}`", ty_label(t)));
        self.unknown(format!("a `transmute` of {from} to `{}`", ty_label(ty)));
        Value::Unknown
    }

    /// A reference as one to another type with the same bytes. `None` where there is no such
    /// promise.
    fn reference_as(&mut self, st: &mut State, at: &Target, from: &Ty, to: &Ty) -> Option<Value> {
        let layouts = &self.cx.layouts;
        match (layouts.shape(from), layouts.shape(to)) {
            (Shape::Str, Shape::Slice(Ty::U8)) => {
                return Some(Value::Ref(at.clone()));
            }
            // Whether bytes are a text is not looked at here.
            (Shape::Str, _) | (_, Shape::Str) => return None,
            _ => {}
        }
        let there = self.cast_pointer(st, at, Some(from), to);
        let mut found = true;
        there.each(&mut |loc| found &= !loc.path.contains(&Step::Recast));
        found.then(|| {
            self.aligned(st, &there, to);
            self.reference(st, &there, to)
        })
    }
}

/// The variant with a discriminant, and when there is one.
fn with_discriminant(def: &Rc<EnumDef>, x: Var, int: Int) -> (Value, Pred) {
    let width = def.tag_width();
    let is = |d: i128| smt::eq_const(x, int.bits(d));
    let all: Vec<Pred> = def.variants.iter().map(|v| is(v.discriminant)).collect();
    let tag = all.iter().enumerate().rev().fold(smt::word(0, width), |rest, (k, is)| {
        smt::ite(*is, smt::word(k as u128, width), rest)
    });
    let payload = (0..all.len() as u32).map(|k| (k, Vec::new())).collect::<BTreeMap<_, _>>();
    let value = Value::Enum(EnumValue { def: def.clone(), tag: Some(tag), payload });
    (value, smt::any(&all))
}
