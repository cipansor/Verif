//! What the standard library's functions do, for the ones modelled here.
//!
//! Their bodies are not in the dump. Each model is the function's documented
//! behaviour, its panics included, and a call without one is refused. A model
//! answers by what the call names, never by the last word of its path alone: a
//! crate's own `Vec` or `max` has a body, and that is what runs.

mod atomic;
mod cell;
mod convert;
mod convey;
mod enums;
mod fmt;
mod iter;
mod limits;
mod numeric;
mod open;
mod ops;
mod pieces;
mod ptr;
mod range;
mod search;
mod seq;
pub(crate) mod shared;
mod sink;
mod slices;
mod sort;
mod text;
pub(crate) mod vector;
mod write;

use crate::mir::exec::call::{Call, Passed, Returns};
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::destructor::FREED;
use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::Memory;
pub(crate) use crate::mir::exec::models::cell::CHANGES;
use crate::mir::exec::models::numeric::enum_def;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::text::is_char;
use crate::mir::exec::value::{Seq, Value};
use crate::mir::parse::path::std_path;
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred, Var};

/// `None` for a call no model answers.
pub(crate) type Model = Option<Result<Returns, Stuck>>;

/// A call's name, taken apart, and what it is called with.
pub(crate) struct StdCall<'c> {
    pub(crate) call: &'c Call,
    pub(crate) path: CalleeName,
}

impl StdCall<'_> {
    pub(crate) fn method(&self) -> &str {
        &self.path.method
    }

    pub(crate) fn name(&self) -> &str {
        &self.call.name
    }

    pub(crate) fn arg(&self, i: usize) -> Value {
        self.call.args.get(i).cloned().unwrap_or(Value::Unknown)
    }

    /// The type whose function it is, for a message.
    pub(crate) fn of(&self) -> String {
        self.path.self_ty.as_ref().map_or(String::new(), |ty| ty_label(ty.referent()))
    }

    /// What the model does not cover, said of this call.
    pub(crate) fn refuse(&self, why: &str) -> Stuck {
        format!("`{}` {why}", self.call.name)
    }
}

impl<'a> Machine<'_, 'a> {
    /// Answer a call to the standard library.
    pub(crate) fn model(&mut self, mut st: State, call: &Call) -> Model {
        let c = StdCall { call, path: CalleeName::parse(&call.name) };
        if c.path.trait_path.is_some() {
            return self.trait_call(st, &c);
        }
        if let Some(done) = self.cell_function(st.clone(), &c) {
            return Some(done);
        }
        if let Some(done) = self.shared_function(st.clone(), &c) {
            return Some(done);
        }
        if let Some(done) = self.formatter(st.clone(), &c) {
            return Some(done);
        }
        if let Some(done) = self.format_call(&mut st, &c) {
            return Some(done.map(|v| vec![(st, v)]));
        }
        if let Some(v) = self.made_iterator(&st, &c) {
            return Some(Ok(vec![(st, v)]));
        }
        if let Some(v) = self.hidden_function(&mut st, &c) {
            return Some(Ok(vec![(st, v)]));
        }
        if let Some(done) = self.text_function(st.clone(), &c) {
            return Some(done);
        }
        if let Some(done) = self.pointer_function(st.clone(), &c) {
            return Some(done);
        }
        if let Some(done) = self.vector_function(st.clone(), &c) {
            return Some(done);
        }
        let ty = c.path.self_ty.as_ref()?;
        if self.cx.layouts.wrapped(ty).is_some() {
            return self.wrapper_method(st, &c);
        }
        if self.cx.layouts.atomic(ty).is_some() {
            return self.atomic_method(st, &c);
        }
        match self.cx.layouts.shape(ty) {
            Shape::Pointer { raw: true, .. } => self.pointer_method(st, &c),
            Shape::Int(_) | Shape::Bool => {
                // An inherent method of a primitive can only be `core`'s, and the dump
                // says it is one by printing the `impl` it stands in.
                c.path.impl_in.as_deref()?;
                self.numeric_method(st, &c)
            }
            Shape::Float(real) => {
                c.path.impl_in.as_deref()?;
                self.float_method(st, &c, real)
            }
            Shape::Slice(_) | Shape::Str | Shape::Vec(_) | Shape::String | Shape::Array(..) => {
                self.seq_method(st, &c)
            }
            Shape::Box(_) => self.box_method(st, &c),
            Shape::Enum(def) if def.is_std() => self.enum_method(st, &c),
            Shape::Record(def) if def.is_non_zero() || def.is_duration() || def.is_layout() => {
                self.limited_method(st, &c, &def)
            }
            Shape::Record(def) if def.is_std() => self.range_method(st, &c),
            Shape::Opaque(name) if std_path(&name) == Some("io::Error") => self.io_error(st, &c),
            _ => self.iterator_method(&st, &c).or_else(|| self.free_function(st, &c)),
        }
    }

    /// The size of a type, and the functions that `vec![..]` calls, which are hidden. An
    /// older compiler prints these without a module; a crate's own function has been run
    /// by now.
    fn hidden_function(&mut self, st: &mut State, c: &StdCall<'_>) -> Option<Value> {
        let module = std_path(&c.path.qualifier).unwrap_or(&c.path.qualifier);
        match (module, c.method()) {
            ("vec" | "", "from_elem" | "from_elem_global") => {
                let elem = c.path.generics.first()?.clone();
                let Value::Word(len, Int::Usize) = self.cx.force(&c.arg(1)) else { return None };
                let copies = self.clones_with(st, &elem);
                self.has_to_fit(st, len, &elem);
                if self.fixed(len) == Some(0) {
                    self.is_gone(st, c.arg(0), &elem, c.call.depth)?;
                } else if !copies {
                    self.so_many_of(st, &c.arg(0), &elem, len)?;
                }
                Some(self.cx.vec(Seq::filled(elem, len, c.arg(0))))
            }
            ("mem" | "", m @ ("size_of" | "align_of")) => {
                let (size, align) = self.cx.size_of(c.path.generics.first()?)?;
                Some(Value::usize(if m == "size_of" { size } else { align }))
            }
            ("mem" | "", "needs_drop") => self.has_to_be_dropped(c.path.generics.first()?),
            ("char" | "", "from_digit") => self.digit(st, c),
            ("char" | "", "from_u32") => {
                let Value::Word(v, Int::U32) = self.cx.force(&c.arg(0)) else { return None };
                let def = enum_def(self, &c.call.ret)?;
                let there = is_char(v);
                // Where there is none, nothing is said of it.
                let made = smt::ite(there, v, smt::word(0, 32));
                Some(Value::some(&def, there, Value::Word(made, Int::Char)))
            }
            ("hint" | "", "spin_loop") => Some(Value::unit()),
            ("hint" | "", "assert_unchecked") => {
                let Value::Bool(holds) = self.cx.force(&c.arg(0)) else { return None };
                self.takes_as_true(st, holds);
                Some(Value::unit())
            }
            // Which instructions there are is for the machine that it runs on to say.
            (m, _) if m.starts_with("std_detect::") && m.ends_with("::__is_feature_detected") => {
                Some(self.is_detected(c.method()))
            }
            ("iter", "once") => {
                let elem = c.path.generics.first()?.clone();
                let Value::Seq(s) = Value::array(elem, vec![c.arg(0)]) else { return None };
                Some(Self::from_iter(Self::items_of(s, usize_word(1))))
            }
            ("iter" | "", "repeat_n") => {
                let elem = c.path.generics.first()?.clone();
                let Value::Word(n, Int::Usize) = self.cx.force(&c.arg(1)) else { return None };
                let all = Seq::filled(elem.clone(), n, c.arg(0));
                self.copies(&elem).then(|| Self::from_iter(Self::items_of(all, n)))
            }
            ("mem" | "", "zeroed") => self.zeroed(c.path.generics.first()?),
            ("boxed", "box_assume_init_into_vec_unsafe") => {
                let boxed = match self.follow(st, &c.arg(0)) {
                    Value::Boxed(array) => self.cx.force(&array),
                    array => array,
                };
                let Value::Seq(s) = boxed else { return None };
                Some(self.cx.vec(s))
            }
            // The address of memory that nothing is written to but through the box.
            ("alloc", "exchange_malloc") => Some(Value::Unknown),
            _ => None,
        }
    }

    /// `std::mem::swap` and the like. Their module parses as a type.
    fn free_function(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let module = std_path(&c.path.qualifier)?;
        let one = |st: State, v: Value| Some(Ok(vec![(st, v)]));
        match (module, c.method()) {
            ("mem", "drop") => {
                let ty = c.path.generics.first()?.clone();
                self.not_freed(&st, &c.arg(0), Some(&ty), FREED);
                let done = self.drop_loose(st, c.arg(0), &ty, c.call.depth);
                Some(done.map(|sts| {
                    let gone = |mut st: State| {
                        let certain = !self.cx.layouts.keeps_some(&ty);
                        st.mem.free(self.cx, &c.arg(0), Some(&ty), smt::truth(true), certain);
                        (st, Value::unit())
                    };
                    sts.into_iter().map(gone).collect()
                }))
            }
            ("mem", "forget") => one(st, Value::unit()),
            ("mem", "replace") => {
                let Value::Ref(at) = c.arg(0) else {
                    return Some(Err(c.refuse("of an unknown place")));
                };
                let old = st.mem.moved(self.cx, &at);
                if st.mem.put(self.cx, &at, c.arg(1)).is_err() {
                    return Some(Err(c.refuse("of a place that could not be followed")));
                }
                one(st, old)
            }
            ("mem", "take") => {
                let Value::Ref(at) = c.arg(0) else {
                    return Some(Err(c.refuse("of an unknown place")));
                };
                let ways = match self.default_by(st, &c.call.ret, c.call.depth)? {
                    Ok(ways) => ways,
                    Err(why) => return Some(Err(why)),
                };
                let taken = ways.into_iter().map(|(mut st, empty)| {
                    let old = st.mem.moved(self.cx, &at);
                    match st.mem.put(self.cx, &at, empty) {
                        Ok(()) => Ok((st, old)),
                        Err(_) => Err(c.refuse("of a place that could not be followed")),
                    }
                });
                Some(taken.collect())
            }
            ("mem", "swap") => {
                let (Value::Ref(a), Value::Ref(b)) = (c.arg(0), c.arg(1)) else {
                    return Some(Err(c.refuse("of an unknown place")));
                };
                let x = st.mem.moved(self.cx, &a);
                let y = st.mem.moved(self.cx, &b);
                if st.mem.put(self.cx, &a, y).is_err() || st.mem.put(self.cx, &b, x).is_err() {
                    return Some(Err(c.refuse("of a place that could not be followed")));
                }
                one(st, Value::unit())
            }
            ("convert", "identity") | ("hint", "black_box") => one(st, c.arg(0)),
            ("array", "from_fn") => self.made_array(st, c),
            ("cmp", m @ ("min" | "max")) => {
                let v = self.extreme(&st, &c.arg(0), &c.arg(1), m == "max");
                Some(
                    v.ok_or_else(|| c.refuse("of values with no known order"))
                        .map(|v| vec![(st, v)]),
                )
            }
            _ => None,
        }
    }

    /// The functions of an `io::Error`, of which it is not known here what is in it.
    fn io_error(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let is_text =
            |ty: &Ty| matches!(self.cx.layouts.shape(ty.referent()), Shape::Str | Shape::String);
        let made = match c.method() {
            "kind" | "raw_os_error" => true,
            // Making it out of anything else can call code that does that.
            "new" => c.call.tys.get(1).is_some_and(is_text),
            "other" => c.call.tys.first().is_some_and(is_text),
            _ => false,
        };
        if !made {
            return None;
        }
        self.cx.begins_to_guess();
        let v = self.cx.given(&c.call.ret, &format!("{GUESSED}{}(..)", c.method()));
        Some(Ok(vec![(st, v)]))
    }

    /// The value behind any number of references.
    pub(crate) fn follow(&self, st: &State, v: &Value) -> Value {
        self.cx.follow(&st.mem, v)
    }

    /// Do something only where `cond` holds, and come back with one state for both
    /// ways: the value is meaningful where `cond` holds, and the state is unchanged
    /// where it does not.
    pub(crate) fn guarded(
        &mut self,
        st: &mut State,
        cond: Pred,
        run: impl FnOnce(&mut Self, State) -> Result<Returns, Stuck>,
    ) -> Result<Value, Stuck> {
        let always = smt::truth_of(cond);
        if always == Some(false) {
            return Ok(Value::Unknown);
        }
        let mut inside = st.clone();
        inside.assume(cond);
        if always.is_none() && self.is_dead(inside.path) {
            st.assume(smt::not(cond));
            return Ok(Value::Unknown);
        }
        let before = inside.path;
        let mut done = run(self, inside)?.into_iter();
        let Some((mut one, mut value)) = done.next() else {
            // Every way through panicked, which is reported already.
            st.assume(smt::not(cond));
            return Ok(Value::Unknown);
        };
        for (other, v) in done {
            value = self.cx.select(other.path, &v, &value);
            let mem = Memory::select(self.cx, other.path, &other.mem, &one.mem);
            one = State::either(other, one, mem);
        }
        if always == Some(true) {
            *st = one;
            return Ok(value);
        }
        let is_same = one.path == before && !one.mem.freed_since(&st.mem);
        let is_same = is_same && one.mem.is_shaken_like(&st.mem);
        if is_same && one.mem.changes_since(self.cx, &st.mem, None).is_empty() {
            return Ok(value);
        }
        let mut outside = st.clone();
        outside.assume(smt::not(cond));
        // Whether something is freed for certain can hang on that.
        if one.mem.freed_since(&st.mem) && self.is_dead(outside.path) {
            *st = one;
            return Ok(value);
        }
        let mem = Memory::select(self.cx, cond, &one.mem, &outside.mem);
        *st = State::either(one, outside, mem);
        Ok(value)
    }

    /// One value where `cond` holds and another where it does not. A function that was never
    /// called because it cannot come to that gives none, and then it is the other one.
    pub(super) fn either_way(&self, st: &State, cond: Pred, a: &Value, b: &Value) -> Value {
        let cannot_be = |cond: Pred| self.never(smt::and(st.path, cond));
        match (a, b) {
            (Value::Unknown, Value::Unknown) => Value::Unknown,
            (Value::Unknown, b) if cannot_be(cond) => b.clone(),
            (a, Value::Unknown) if cannot_be(smt::not(cond)) => a.clone(),
            _ => self.cx.select(cond, a, b),
        }
    }

    /// Call a function value where `cond` holds.
    pub(crate) fn apply(
        &mut self,
        st: &mut State,
        cond: Pred,
        f: &Value,
        args: Passed,
        ret: &Ty,
        depth: u32,
    ) -> Result<Value, Stuck> {
        self.spends(st, f, cond);
        let f = f.clone();
        let ret = ret.clone();
        self.guarded(st, cond, move |m, st| m.invoke(st, f, args, ret, depth))
    }

    /// Call a predicate where `cond` holds: where it returned `true`.
    pub(crate) fn test(
        &mut self,
        st: &mut State,
        cond: Pred,
        f: &Value,
        args: Passed,
        depth: u32,
    ) -> Result<Pred, Stuck> {
        if smt::truth_of(cond) == Some(false) {
            self.spends(st, f, cond);
            return Ok(cond);
        }
        match self.apply(st, cond, f, args, &Ty::Bool, depth)? {
            Value::Bool(p) => Ok(smt::and(cond, p)),
            // The call was found to be unreachable, or never to return.
            Value::Unknown if self.never(smt::and(st.path, cond)) => Ok(smt::truth(false)),
            _ => Err("a closure's result is not known".into()),
        }
    }

    /// The constant a word is on every input of this run.
    pub(crate) fn fixed(&self, v: Var) -> Option<u64> {
        crate::mir::exec::value::constant(self.cx.settled(v))
    }
}
