//! Methods of the integers, `char` and `bool`.

use crate::mir::exec::arith::overflow_pred;
use crate::mir::exec::call::Returns;
use crate::mir::exec::float::{self, Float};
use crate::mir::exec::layout::{EnumDef, Shape};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::order::Trust;
use crate::mir::exec::rvalue::convert;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{EnumValue, Index, Value, constant};
use crate::mir::intrinsics::{self, Intrinsic, Outcome};
use crate::mir::parse::{BinOp, Int, Num, Real, Ty};
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

impl<'a> Machine<'_, 'a> {
    /// The integer behind any references.
    pub(super) fn number(&self, st: &State, v: &Value) -> Option<(Var, Int)> {
        match self.follow(st, v) {
            Value::Word(v, int) => Some((v, int)),
            _ => None,
        }
    }

    /// `u8::checked_add` and the other inherent methods of the primitives.
    pub(crate) fn numeric_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        if let ("then" | "then_some", Some(Ty::Bool)) = (c.method(), &c.path.self_ty) {
            let Value::Bool(when) = self.cx.force(&c.arg(0)) else { return None };
            let def = enum_def(self, &c.call.ret)?;
            let held = def.variants.get(1)?.payload.fields.first()?.ty.clone();
            let item = match c.method() {
                "then" => {
                    match self.apply(
                        &mut st,
                        when,
                        &c.arg(1),
                        Vec::new().into(),
                        &held,
                        c.call.depth,
                    ) {
                        Ok(v) => v,
                        Err(why) => return Some(Err(why)),
                    }
                }
                // The value is dropped where it is not used.
                _ if !self.throws_away(&mut st, &held) => return None,
                _ => c.arg(1),
            };
            return Some(Ok(vec![(st, Value::some(&def, when, item))]));
        }
        if c.method() == "from_str_radix" {
            return self.read_in_radix(st, c);
        }
        if c.method().ends_with("e_bytes") {
            let done = self.bytes_of(&st, c)?;
            return Some(Ok(vec![(st, done)]));
        }
        if c.method().ends_with("_digit") && !c.method().starts_with("is_ascii") {
            let done = self.digit(&st, c)?;
            return Some(one(st, done));
        }
        if let Some(done) = self.char_method(&mut st, c) {
            return Some(done.map(|v| vec![(st, v)]));
        }
        let op = intrinsics::classify(c.method())?;
        let done = self.numeric(&mut st, c, op);
        Some(done.map(|v| vec![(st, v)]))
    }

    /// `c.to_digit(radix)`, `c.is_digit(radix)` and `char::from_digit(n, radix)`, where the
    /// radix is a number that they do not panic for.
    pub(super) fn digit(&self, st: &State, c: &StdCall<'_>) -> Option<Value> {
        let (x, _) = self.number(st, &c.arg(0))?;
        let radix = constant(self.number(st, &c.arg(1))?.0).filter(|r| (2..=36).contains(r))?;
        let word = |k: u128| smt::word(k, 32);
        let below = |v, k: u128| smt::ult(v, word(k));
        if c.method() == "from_digit" {
            let letter = smt::add(x, word(u128::from(b'a') - 10));
            let made = smt::ite(below(x, 10), smt::add(x, word(b'0'.into())), letter);
            let there = below(x, radix.into());
            let def = enum_def(self, &c.call.ret)?;
            // Where there is none, nothing is said of it.
            let made = smt::ite(there, made, word(b'0'.into()));
            return Some(Value::some(&def, there, Value::Word(made, Int::Char)));
        }
        let of_nine = smt::sub(x, word(b'0'.into()));
        // The two cases of a letter differ in one bit, and nothing else becomes one by it.
        let of_letter = smt::sub(smt::bor(x, word(0x20)), word(b'a'.into()));
        let is_nine = below(of_nine, 10);
        let digit = smt::ite(is_nine, of_nine, smt::add(of_letter, word(10)));
        let there = smt::and(smt::or(is_nine, below(of_letter, 26)), below(digit, radix.into()));
        match c.method() {
            "is_digit" => Some(Value::Bool(there)),
            "to_digit" => {
                let def = enum_def(self, &c.call.ret)?;
                Some(Value::some(&def, there, Value::Word(digit, Int::U32)))
            }
            _ => None,
        }
    }

    /// `u32::from_le_bytes(b)`, `x.to_be_bytes()` and the like.
    fn bytes_of(&mut self, st: &State, c: &StdCall<'_>) -> Option<Value> {
        let (from, order) = match c.method().strip_suffix("_bytes")?.split_once('_')? {
            ("from", order) => (true, order),
            ("to", order) => (false, order),
            _ => return None,
        };
        // A crate is checked only on a host whose byte order the target has.
        let big = order == "be" || order == "ne" && cfg!(target_endian = "big");
        // Those of a floating point number are those of `to_bits`.
        let ty = Num::of(c.path.self_ty.as_ref()?)?;
        let int = match ty {
            Num::Int(int) => int,
            Num::Real(real) => real.bits(),
        };
        let w = int.width();
        let n = u64::from(w / 8);
        // The place of a byte in memory, by how much it counts.
        let place = |k: u64| if big { n - 1 - k } else { k };
        if from {
            let Value::Seq(s) = self.follow(st, &c.arg(0)) else { return None };
            let mut word = smt::word(0, w);
            for k in 0..n {
                let byte = self.cx.force(&self.cx.element(&s, Index::At(place(k)))).word()?;
                word = smt::bor(word, smt::shl(smt::truncate(byte, w), 8 * k as u32));
            }
            return Some(match ty {
                Num::Int(_) => Value::Word(word, int),
                Num::Real(real) => Value::Float(Float::of(word, real)),
            });
        }
        let x = match self.follow(st, &c.arg(0)) {
            Value::Word(x, _) => x,
            Value::Float(x) => self.cx.exact_bits(&x)?,
            _ => return None,
        };
        let byte = |k: u64| smt::truncate(smt::lshr(x, 8 * place(k) as u32), 8);
        Some(Value::array(Ty::U8, (0..n).map(|k| Value::Word(byte(k), Int::U8)).collect()))
    }

    /// `f32::sqrt` and the other inherent methods of floating point numbers.
    pub(crate) fn float_method(&mut self, mut st: State, c: &StdCall<'_>, real: Real) -> Model {
        if c.method().ends_with("e_bytes") {
            let done = self.bytes_of(&st, c)?;
            return Some(one(st, done));
        }
        let unknown = || Some(Err(c.refuse("of a value that is not known")));
        let args: Vec<Value> = c.call.args.iter().map(|v| self.follow(&st, v)).collect();
        let x = match (&args[..], c.method()) {
            ([Value::Word(bits, _)], "from_bits") => {
                return Some(one(st, Value::Float(Float::of(*bits, real))));
            }
            ([Value::Float(x), ..], _) => x,
            _ => return unknown(),
        };
        if args[1..].contains(&Value::Unknown) {
            return unknown();
        }
        let made = match self.cx.float_method(c.method(), x, &args[1..], self.chooses())? {
            Ok(made) => made,
            Err(why) => return Some(Err(why)),
        };
        if let Some(panics) = made.panics {
            let what = format!("`{}::{}` with ends out of order", real.name(), c.method());
            self.panic_if(&mut st, panics, what);
        }
        Some(one(st, made.value))
    }

    fn numeric(&mut self, st: &mut State, c: &StdCall<'_>, op: Intrinsic) -> Result<Value, Stuck> {
        let unknown = || c.refuse("of a value that is not known");
        let (x, int) = self.number(st, &c.arg(0)).ok_or_else(unknown)?;
        let y = match c.call.args.get(1) {
            Some(v) => self.number(st, v).ok_or_else(unknown)?.0,
            None => x,
        };
        let w = int.width();
        let past = || c.refuse(&format!("is past what the model covers at {w} bits"));
        if matches!(op, Intrinsic::Pow(_) | Intrinsic::PowPanic)
            && !intrinsics::pow_exponent_fits(smt::bits(y))
        {
            return Err(past());
        }
        let result = self.result_int(&c.call.ret).unwrap_or(int);
        let outcome =
            intrinsics::eval(op, x, y, w, int.is_signed(), result.width()).ok_or_else(past)?;
        let ret = self.cx.layouts.shape(&c.call.ret);
        Ok(match (outcome, ret) {
            (Outcome::Value(v), _) => Value::Word(v, result),
            (Outcome::Bool(p), _) => Value::Bool(p),
            (Outcome::Tuple { value, overflowed }, _) => {
                Value::tuple(vec![Value::Word(value, result), Value::Bool(overflowed)])
            }
            (Outcome::Option { tag, payload }, Shape::Enum(def)) => {
                Value::some(&def, smt::eq_const(tag, 1), Value::Word(payload, result))
            }
            (Outcome::Option { .. }, _) => return Err(past()),
            (Outcome::ValueOrPanic { value, fails }, _) => {
                self.numeric_panic(st, c, op, y, fails);
                Value::Word(value, result)
            }
        })
    }

    /// The panic a method owes. A build without overflow checks wraps instead, so only
    /// what is not an overflow is left to report there.
    fn numeric_panic(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        op: Intrinsic,
        y: Var,
        fails: Pred,
    ) {
        let name = c.name();
        match op {
            Intrinsic::Ilog(_) => {
                self.panic_if(st, fails, format!("`{name}` of a non-positive value"));
            }
            Intrinsic::Binary(..)
            | Intrinsic::DivEuclid
            | Intrinsic::RemEuclid
            | Intrinsic::DivCeil => {
                // The overflow of `MIN / -1` panics in every build, like the division.
                self.panic_if(st, fails, format!("`{name}` divides by zero or overflows"));
            }
            Intrinsic::NextMultipleOf => {
                let zero = smt::eq_const(y, 0);
                self.panic_if(st, zero, format!("`{name}` overflows or divides by zero"));
                self.overflow_if(st, fails, format!("`{name}` overflows or divides by zero"));
            }
            _ => {
                self.overflow_if(st, fails, format!("`{name}` overflows"));
            }
        }
    }

    /// The integer type a result carries: itself, or what an `Option` or an
    /// `(int, bool)` holds.
    fn result_int(&self, ty: &Ty) -> Option<Int> {
        match self.cx.layouts.shape(ty) {
            Shape::Int(int) => Some(int),
            Shape::Record(def) => Int::of(&def.fields.first()?.ty),
            Shape::Enum(def) => Int::of(&def.variants.get(1)?.payload.fields.first()?.ty),
            _ => None,
        }
    }

    /// The order of two values.
    pub(crate) fn order(&self, st: &State, a: &Value, b: &Value, op: BinOp) -> Option<Pred> {
        self.cx.order(&st.mem, a, b, op)
    }

    /// `max(a, b)` or `min(a, b)`. On a tie `max` gives the second and `min` the first.
    pub(crate) fn extreme(&self, st: &State, a: &Value, b: &Value, max: bool) -> Option<Value> {
        let second = match max {
            true => self.order(st, a, b, BinOp::Le)?,
            false => self.order(st, a, b, BinOp::Gt)?,
        };
        Some(self.cx.select(second, b, a))
    }

    /// `a.cmp(&b)`.
    pub(crate) fn ordering(&self, st: &State, a: &Value, b: &Value) -> Option<Value> {
        let (less, equal) = self.cx.level_by(&st.mem, a, b, Trust::Any)?;
        Some(Value::ordering(less, equal))
    }

    /// `Ord`, `PartialOrd` and `PartialEq`.
    pub(crate) fn comparison(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let (a, b) = (c.arg(0), c.arg(1));
        let op = match c.method() {
            "eq" => BinOp::Eq,
            "ne" => BinOp::Ne,
            "lt" => BinOp::Lt,
            "le" => BinOp::Le,
            "gt" => BinOp::Gt,
            "ge" => BinOp::Ge,
            m @ ("min" | "max") => {
                let v = self.extreme(&st, &a, &b, m == "max")?;
                return Some(Ok(vec![(st, v)]));
            }
            "cmp" => {
                let v = self.ordering(&st, &a, &b)?;
                return Some(Ok(vec![(st, v)]));
            }
            "partial_cmp" => {
                if let (Value::Float(x), y) = (self.follow(&st, &a), self.follow(&st, &b)) {
                    let made = self.cx.float_method("partial_cmp", &x, &[y], self.chooses())?;
                    return Some(made.and_then(|m| one(st, m.value)));
                }
                let v = self.ordering(&st, &a, &b)?;
                let Shape::Enum(def) = self.cx.layouts.shape(&c.call.ret) else { return None };
                return Some(Ok(vec![(st, Value::some(&def, smt::truth(true), v))]));
            }
            "clamp" => {
                let backwards = self.order(&st, &b, &c.arg(2), BinOp::Gt)?;
                self.panic_if(&mut st, backwards, format!("`{}` out of range", c.name()));
                let low = self.order(&st, &a, &b, BinOp::Lt)?;
                let high = self.order(&st, &a, &c.arg(2), BinOp::Gt)?;
                let v = self.cx.select(high, &c.arg(2), &a);
                return Some(Ok(vec![(st, self.cx.select(low, &b, &v))]));
            }
            _ => return None,
        };
        let p = self.cx.order_by(&st.mem, &a, &b, op, Trust::Any)?;
        Some(Ok(vec![(st, Value::Bool(p))]))
    }

    /// `u16::from(x)`, `x.into()` and the conversions that can fail.
    pub(crate) fn number_conversion(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let to = Real::of(&c.call.ret).filter(|_| matches!(c.method(), "from" | "into"));
        let (x, from) = match self.cx.force(&c.arg(0)) {
            Value::Float(x) => {
                let v = self.cx.resized(&x, to?, self.chooses());
                return Some(one(st, Value::Float(v)));
            }
            Value::Word(v, int) => (v, int),
            Value::Bool(p) => (smt::ite(p, smt::word(1, 8), smt::word(0, 8)), Int::U8),
            _ => return None,
        };
        let one = |st: State, v: Value| Some(Ok(vec![(st, v)]));
        if let Some(to) = to {
            return one(st, float::from_int(x, from, to));
        }
        match c.method() {
            "from" | "into" => {
                let to = Int::of(&c.call.ret)?;
                // `core` converts only where every value fits.
                let widens = to.width() > from.width() && (to.is_signed() || !from.is_signed());
                if to != from && !widens {
                    return None;
                }
                one(st, Value::Word(convert(x, from, to), to))
            }
            "try_from" | "try_into" => {
                let Shape::Enum(def) = self.cx.layouts.shape(&c.call.ret) else { return None };
                let to = Int::of(&def.variants.first()?.payload.fields.first()?.ty)?;
                if to == Int::Char || from == Int::Char {
                    return None;
                }
                let there = convert(x, from, to);
                let back = smt::eq(convert(there, to, from), x);
                // The bits survive the trip whenever they fit, but between a signed and
                // an unsigned type they can also survive it as another number.
                let negative = |v: Var, int: Int| {
                    if int.is_signed() { smt::negative(v) } else { smt::truth(false) }
                };
                let sign = smt::iff(negative(x, from), negative(there, to));
                let fits = smt::and(back, sign);
                let tag = Some(smt::ite(fits, smt::word(0, 1), smt::word(1, 1)));
                let ok = vec![Value::Word(there, to)];
                let payload = BTreeMap::from([(0, ok), (1, vec![Value::Unknown])]);
                one(st, Value::Enum(EnumValue { def, tag, payload }))
            }
            _ => None,
        }
    }

    /// `Add::add` and the other operator traits, on numbers or references to them.
    pub(crate) fn operator(&mut self, mut st: State, c: &StdCall<'_>, name: &str) -> Model {
        let (name, assign) = match name.strip_suffix("Assign") {
            Some(n) => (n, true),
            None => (name, false),
        };
        let op = match name {
            "Add" => BinOp::Add,
            "Sub" => BinOp::Sub,
            "Mul" => BinOp::Mul,
            "Div" => BinOp::Div,
            "Rem" => BinOp::Rem,
            "BitAnd" => BinOp::BitAnd,
            "BitOr" => BinOp::BitOr,
            "BitXor" => BinOp::BitXor,
            "Shl" => BinOp::Shl,
            "Shr" => BinOp::Shr,
            _ => return None,
        };
        let (a, b) = (self.follow(&st, &c.arg(0)), self.follow(&st, &c.arg(1)));
        if let (Value::Word(x, t), Value::Word(y, u)) = (&a, &b) {
            match op {
                BinOp::Shl | BinOp::Shr => {
                    // One that is negative is as large as a number without a sign.
                    let most = smt::word(t.width().into(), u.width());
                    let way = if op == BinOp::Shl { "left" } else { "right" };
                    let message = format!("attempt to shift {way} with overflow");
                    self.overflow_if(&mut st, smt::ule(most, *y), message);
                }
                _ if t != u => return None,
                _ => self.arithmetic_panics(&mut st, op, *x, *y, *t),
            }
        }
        let v = self.cx.operate(op, &a, &b, self.chooses());
        if v == Value::Unknown {
            return None;
        }
        if !assign {
            return Some(Ok(vec![(st, v)]));
        }
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        st.mem.write_target(self.cx, &at, v).ok()?;
        Some(Ok(vec![(st, Value::unit())]))
    }

    /// The panics `x op y` owes when no `assert` stands in front of it.
    pub(crate) fn arithmetic_panics(
        &mut self,
        st: &mut State,
        op: BinOp,
        x: Var,
        y: Var,
        int: Int,
    ) {
        let what = match op {
            BinOp::Add => "add",
            BinOp::Sub => "subtract",
            BinOp::Mul => "multiply",
            BinOp::Div | BinOp::Rem => {
                let verb = if op == BinOp::Div { "divide" } else { "calculate the remainder" };
                self.panic_if(st, smt::eq_const(y, 0), format!("attempt to {verb} by zero"));
                if int.is_signed() {
                    let w = int.width();
                    let min = smt::eq_const(x, 1 << (w - 1));
                    let minus_one = smt::eq(y, smt::all_ones(w));
                    let message = format!("attempt to {verb} with overflow");
                    self.panic_if(st, smt::and(min, minus_one), message);
                }
                return;
            }
            _ => return,
        };
        if let Some(over) = overflow_pred(op, x, y, int.is_signed()) {
            self.overflow_if(st, over, format!("attempt to {what} with overflow"));
        }
    }
}

/// The single return of a model that takes one way through.
pub(crate) fn one(st: State, v: Value) -> Result<Returns, Stuck> {
    Ok(vec![(st, v)])
}

/// The definition behind an enum type, for a model that builds one.
pub(crate) fn enum_def(m: &Machine<'_, '_>, ty: &Ty) -> Option<Rc<EnumDef>> {
    match m.cx.layouts.shape(ty) {
        Shape::Enum(def) => Some(def),
        _ => None,
    }
}
