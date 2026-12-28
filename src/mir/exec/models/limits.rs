//! The methods and operators of `NonZero` and of `Duration`, and the methods of `Layout`.

use crate::mir::exec::call::Call;
use crate::mir::exec::layout::{RecordDef, Shape};
use crate::mir::exec::limits::{Block, NANOS, Time};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{EnumValue, Value};
use crate::mir::parse::{Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

/// What the library says when it panics.
const ADDED: &str = "overflow when adding durations";
const SUBTRACTED: &str = "overflow when subtracting durations";
const MULTIPLIED: &str = "overflow when multiplying duration by scalar";
const DIVIDED: &str = "divide by zero error when dividing duration by scalar";

fn wide(x: Var) -> Var {
    smt::truncate(x, 64)
}

fn billion(width: u8) -> Var {
    smt::word(NANOS, width)
}

/// So many nanoseconds, of which there can be more than a second has.
fn carried(secs: Var, nanos: Var) -> (Time, Pred) {
    let more = smt::udiv(wide(nanos), billion(64));
    let left = smt::truncate(smt::urem(wide(nanos), billion(64)), 32);
    let all = smt::add(secs, more);
    (Time { secs: all, nanos: left }, smt::ult(all, secs))
}

/// The sum, and whether it is too large.
fn plus(a: Time, b: Time) -> (Time, Pred) {
    let secs = smt::add(a.secs, b.secs);
    let nanos = smt::add(a.nanos, b.nanos);
    let carry = smt::uge_const(nanos, NANOS);
    let nanos = smt::ite(carry, smt::sub(nanos, billion(32)), nanos);
    let last = smt::and(carry, smt::eq_const(secs, u64::MAX.into()));
    let over = smt::or(smt::ult(secs, a.secs), last);
    let secs = smt::ite(carry, smt::add(secs, smt::word(1, 64)), secs);
    (Time { secs, nanos }, over)
}

/// The difference, and whether there is none.
fn minus(a: Time, b: Time) -> (Time, Pred) {
    let borrow = smt::ult(a.nanos, b.nanos);
    let same = smt::and(smt::eq(a.secs, b.secs), borrow);
    let nanos = smt::sub(a.nanos, b.nanos);
    let nanos = smt::ite(borrow, smt::add(nanos, billion(32)), nanos);
    let secs = smt::sub(a.secs, b.secs);
    let secs = smt::ite(borrow, smt::sub(secs, smt::word(1, 64)), secs);
    (Time { secs, nanos }, smt::or(smt::ult(a.secs, b.secs), same))
}

/// So many times it, and whether that is too large.
fn times(a: Time, k: Var) -> (Time, Pred) {
    let nanos = smt::mul(wide(a.nanos), wide(k));
    let more = smt::udiv(nanos, billion(64));
    let left = smt::truncate(smt::urem(nanos, billion(64)), 32);
    let long = |x| smt::truncate(x, 128);
    let all = smt::add(smt::mul(long(a.secs), long(k)), long(more));
    let over = smt::not(smt::ule_const(all, u64::MAX.into()));
    (Time { secs: smt::truncate(all, 64), nanos: left }, over)
}

/// The part of it that a number of them has together, for one that is not 0.
fn over(a: Time, k: Var) -> Time {
    let k64 = wide(k);
    let left = smt::mul(smt::urem(a.secs, k64), billion(64));
    let left = smt::add(left, wide(smt::urem(a.nanos, k)));
    let more = smt::truncate(smt::udiv(left, k64), 32);
    Time { secs: smt::udiv(a.secs, k64), nanos: smt::add(smt::udiv(a.nanos, k), more) }
}

fn either(cond: Pred, a: Time, b: Time) -> Time {
    Time { secs: smt::ite(cond, a.secs, b.secs), nanos: smt::ite(cond, a.nanos, b.nanos) }
}

impl Machine<'_, '_> {
    /// A method of one of them.
    pub(super) fn limited_method(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        def: &Rc<RecordDef>,
    ) -> Model {
        if let Some(v) = self.cx.of_limited(&self.follow(&st, &c.arg(0)), c.method()) {
            return Some(one(st, v));
        }
        match def.number_in() {
            Some(int) => self.non_zero_method(st, c, def, int),
            None if def.is_layout() => self.layout_method(st, c),
            None => self.duration_method(st, c),
        }
    }

    fn non_zero_method(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        def: &Rc<RecordDef>,
        int: Int,
    ) -> Model {
        let is = |x: Var| Value::Record(def.clone(), vec![Value::Word(x, int)]);
        // What the method of the number itself is given.
        let plain = |m: &Self, v: &Value| match m.follow(&st, v) {
            v @ Value::Record(..) => m.cx.of_limited(&v, "get"),
            v => Some(v),
        };
        let x = self.word_of(&plain(self, &c.arg(0))?)?;
        match c.method() {
            "new" => {
                let made = enum_def(self, &c.call.ret)?;
                let v = Value::some(&made, smt::not(smt::eq_const(x, 0)), is(x));
                return Some(one(st, v));
            }
            "new_unchecked" => {
                self.memory_if(&st, smt::eq_const(x, 0), "a `NonZero` is made of 0");
                return Some(one(st, is(x)));
            }
            _ => {}
        }
        // Each gives another number that is not 0, or one of another type.
        let ret = match c.method() {
            "leading_zeros" | "trailing_zeros" | "ilog2" | "ilog10" => Ty::U32,
            "is_power_of_two" | "is_positive" | "is_negative" => Ty::Bool,
            "saturating_add" | "saturating_mul" => Ty::Other(int.name().into()),
            "checked_add" | "checked_mul" => {
                Ty::Other(format!("std::option::Option<{}>", int.name()))
            }
            _ => return None,
        };
        let args = c.call.args.iter().map(|v| plain(self, v)).collect::<Option<Vec<_>>>()?;
        let ty = int.name();
        let name = format!("core::num::<impl {ty}>::{}", c.method());
        let call = Call { name, args, ret, tys: Vec::new(), depth: c.call.depth };
        let done = match self.model(st, &call)? {
            Ok(done) => done,
            Err(why) => return Some(Err(why)),
        };
        let made = enum_def(self, &c.call.ret);
        let ways = done.into_iter().map(|(st, v)| {
            let v = match (c.method(), v) {
                ("saturating_add" | "saturating_mul", v) => is(v.word()?),
                ("checked_add" | "checked_mul", Value::Enum(e)) => {
                    Value::some(made.as_ref()?, e.is(1)?, is(e.payload.get(&1)?.first()?.word()?))
                }
                (_, v) => v,
            };
            Some((st, v))
        });
        ways.collect::<Option<Vec<_>>>().map(Ok)
    }

    fn layout_method(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let number = |k: usize| self.cx.force(&c.arg(k)).word().map(|x| self.cx.settled(x));
        let of = || self.cx.size_of(c.path.generics.first()?);
        let (block, is_one) = match c.method() {
            "new" => {
                let (size, align) = of()?;
                (Block { size, align }, smt::truth(true))
            }
            "array" => {
                let ((size, align), n) = (of()?, number(0)?);
                let wide = |x| smt::truncate(x, 128);
                let all = smt::mul(wide(size), wide(n));
                let fits = smt::ule_const(all, u64::MAX.into());
                let block = Block { size: smt::truncate(all, USIZE_WIDTH), align };
                (block, smt::and(fits, block.is_one()))
            }
            "from_size_align" | "from_size_align_unchecked" => {
                let block = Block { size: number(0)?, align: number(1)? };
                (block, block.is_one())
            }
            _ => return None,
        };
        if c.method().ends_with("_unchecked") {
            self.memory_if(&st, smt::not(is_one), "there is no such `Layout`");
        }
        let Shape::Enum(def) = self.cx.layouts.shape(&c.call.ret) else {
            return Some(one(st, block.value()));
        };
        let tag = Some(smt::ite(is_one, smt::word(0, 1), smt::word(1, 1)));
        let payload = BTreeMap::from([(0, vec![block.value()]), (1, vec![Value::Unknown])]);
        Some(one(st, Value::Enum(EnumValue { def, tag, payload })))
    }

    fn duration_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let number = |k: usize| self.cx.force(&c.arg(k)).word().map(|x| self.cx.settled(x));
        let made = |st: State, t: Time| Some(one(st, t.value()));
        // So many of what a second has so many of.
        let parts = |x: Var, a_second: u128| {
            let k = smt::word(a_second, 64);
            let each = smt::word(NANOS / a_second, 32);
            let nanos = smt::mul(smt::truncate(smt::urem(x, k), 32), each);
            Time { secs: smt::udiv(x, k), nanos }
        };
        match c.method() {
            "new" => {
                let (t, over) = carried(number(0)?, number(1)?);
                self.panic_if(&mut st, over, "overflow in Duration::new");
                return made(st, t);
            }
            "from_secs" => return made(st, Time { secs: number(0)?, nanos: smt::word(0, 32) }),
            "from_millis" => return made(st, parts(number(0)?, 1_000)),
            "from_micros" => return made(st, parts(number(0)?, 1_000_000)),
            "from_nanos" => return made(st, parts(number(0)?, NANOS)),
            _ => {}
        }
        let a = self.cx.time_of(&self.follow(&st, &c.arg(0)))?;
        let other = self.follow(&st, &c.arg(1));
        let (t, fails) = match c.method() {
            "checked_add" | "saturating_add" => plus(a, self.cx.time_of(&other)?),
            "checked_sub" | "saturating_sub" => minus(a, self.cx.time_of(&other)?),
            "checked_mul" | "saturating_mul" => times(a, other.word()?),
            "checked_div" => {
                let k = other.word()?;
                (over(a, k), smt::eq_const(k, 0))
            }
            "abs_diff" => {
                let b = self.cx.time_of(&other)?;
                let ((there, less), (back, _)) = (minus(a, b), minus(b, a));
                return made(st, either(less, back, there));
            }
            _ => return None,
        };
        if c.method().starts_with("checked") {
            let def = enum_def(self, &c.call.ret)?;
            return Some(one(st, Value::some(&def, smt::not(fails), t.value())));
        }
        let end = match c.method() {
            "saturating_sub" => Time::is(0, 0),
            _ => Time::is(u64::MAX.into(), NANOS - 1),
        };
        made(st, either(fails, end, t))
    }

    /// `a + b` and the others that take a `Duration`, and `a += b`.
    pub(super) fn duration_operator(&mut self, st: &State, c: &StdCall<'_>, name: &str) -> Model {
        let a = self.cx.time_of(&self.follow(st, &c.arg(0)))?;
        let other = self.follow(st, &c.arg(1));
        let mut st = st.clone();
        let (t, fails, why) = match (name.trim_end_matches("Assign"), self.cx.time_of(&other)) {
            ("Add", Some(b)) => {
                let (t, fails) = plus(a, b);
                (t, fails, ADDED)
            }
            ("Sub", Some(b)) => {
                let (t, fails) = minus(a, b);
                (t, fails, SUBTRACTED)
            }
            ("Mul", None) => {
                let (t, fails) = times(a, other.word()?);
                (t, fails, MULTIPLIED)
            }
            ("Div", None) => (over(a, other.word()?), smt::eq_const(other.word()?, 0), DIVIDED),
            _ => return None,
        };
        self.panic_if(&mut st, fails, why);
        if !name.ends_with("Assign") {
            return Some(one(st, t.value()));
        }
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        st.mem.write_target(self.cx, &at, t.value()).ok()?;
        Some(one(st, Value::unit()))
    }
}
