//! Methods a clause can call: those of the numbers, `Option`, `Result`, and of sequences.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::number::{same_int, same_type};
use crate::mir::contract::eval::range::iterates;
use crate::mir::contract::eval::{Eval, Known, Term, Truth, USIZE, show, single};
use crate::mir::exec::float::Float;
use crate::mir::exec::{
    CHANGES, EnumDef, EnumValue, Index, Seq, Shape, Target, Text, Trust, Value, compare, constant,
};
use crate::mir::intrinsics::{self, BoolKind, Intrinsic, Outcome};
use crate::mir::parse::path::tail;
use crate::mir::parse::{BinOp, Int, Num, Ty};
use crate::smt;
use std::collections::BTreeMap;

/// The methods whose answer is a [`Truth`]: they ask something of what a value holds.
pub(super) fn is_question(m: &str) -> bool {
    is_of_a_payload(m)
        || matches!(m, "all" | "any" | "contains" | "is_sorted" | "starts_with" | "ends_with")
}

fn is_of_a_payload(m: &str) -> bool {
    matches!(m, "is_some_and" | "is_none_or" | "is_ok_and" | "is_err_and")
}

fn is_range(args: &[Expr]) -> bool {
    matches!(args, [Expr::Range(..)])
}

/// The variant that a method of `Option` or `Result` is about.
fn variant_of(m: &str) -> Option<&'static str> {
    Some(match m {
        "is_some" | "is_some_and" => "Some",
        "is_none" => "None",
        "is_ok" | "is_ok_and" | "ok" => "Ok",
        "is_err" | "is_err_and" | "err" | "unwrap_err" | "expect_err" | "map_err" => "Err",
        _ => return None,
    })
}

impl Eval<'_, '_> {
    pub(super) fn question(&self, of: &Expr, m: &str, args: &[Expr]) -> Result<Truth, String> {
        if !iterates(of) && !matches!(of, Expr::Range(..)) {
            if let Some(k) = self.own_method(of, m, args)? {
                return match self.settled(&k) {
                    Value::Bool(p) => Ok(Truth::is(p).given(k.given)),
                    _ => Err(format!("`{m}` does not return a `bool`")),
                };
            }
        }
        if !is_of_a_payload(m) {
            return self.whole(of, m, args);
        }
        let [Expr::Closure(params, body)] = args else {
            return Err(format!("a contract cannot call the method `{m}` like this"));
        };
        let k = self.known(of, None)?;
        let x = self.choice_of(of, &k)?;
        let i = variant_of(m).unwrap_or("Some");
        let i = x.def.position(i).ok_or_else(|| self.no_method(of, m))?;
        let is = x.is(i).ok_or_else(|| self.unclear(of))?;
        let held = k.part(self.payload(&x, i).remove(0));
        let names = self.parameter(single(params)?, &held)?;
        let holds = self.bound(names, || self.under(is, || self.truth(body)))?;
        let is = Truth::is(is);
        let t = if m == "is_none_or" { is.not().or(holds) } else { is.and(holds) };
        Ok(t.given(k.given))
    }

    pub(super) fn no_method(&self, _: &Expr, m: &str) -> String {
        format!("a contract cannot call the method `{m}`")
    }

    fn unclear(&self, e: &Expr) -> String {
        format!("which variant `{}` is is not known here", show(e))
    }

    /// The `Option` or the `Result` that an expression is.
    fn choice_of(&self, e: &Expr, k: &Known) -> Result<EnumValue, String> {
        match self.settled(k) {
            Value::Enum(x) if x.def.is_std() => Ok(x),
            v => Err(self.not_a(e, &v, "an `Option` or a `Result`")),
        }
    }

    pub(super) fn method(&self, e: &Expr, m: &str, args: &[Expr]) -> Result<Known, String> {
        let refuse = || self.no_method(e, m);
        if iterates(e) {
            return match m {
                "sum" | "count" | "max" | "min" | "position" => self.folded(e, m, args),
                "len" if args.is_empty() => self.folded(e, "count", args),
                _ => Err(refuse()),
            };
        }
        match self.own_method(e, m, args)? {
            Some(k) => Ok(k),
            None => self.of_library(e, m, args),
        }
    }

    /// A method that a type of the library has.
    pub(super) fn of_library(&self, e: &Expr, m: &str, args: &[Expr]) -> Result<Known, String> {
        let refuse = || self.no_method(e, m);
        let outer = self.computed.replace(false);
        let k = match self.term(e, None)? {
            Term::Is(k) => k,
            Term::Free(_) => {
                return Err(format!("`{m}` needs a receiver whose type is written out"));
            }
        };
        let out = match self.settled(&k) {
            Value::Unknown => Err(self.not_a(e, &Value::Unknown, "")),
            // What a reference or a copy of a value stands for is the value.
            v if args.is_empty()
                && !matches!(v, Value::Cell(_))
                && matches!(
                    m,
                    "clone" | "to_owned" | "borrow" | "as_ref" | "as_deref" | "copied" | "cloned"
                ) =>
            {
                match m {
                    "clone" | "to_owned" | "cloned" => self.is_its_clone(&v, m)?,
                    "as_deref" if !self.leads_to_its_own(&v) => return Err(refuse()),
                    _ => {}
                }
                Ok(k.part(v))
            }
            // `f32` has a `partial_cmp` of its own, and no `cmp`.
            v if matches!(m, "cmp" | "partial_cmp") && !matches!(v, Value::Float(_)) => {
                let [other] = args else { return Err(refuse()) };
                self.ordered(&k, &v, other, m)
            }
            Value::Word(..) | Value::Bool(_) if m == "to_string" && args.is_empty() => {
                let v = self.settled(&k);
                self.to_text(e, &k, v)
            }
            c @ Value::Word(_, Int::Char) if m == "len_utf8" && args.is_empty() => {
                let name = "char::methods::<impl char>::len_utf8";
                let out = self.library(e, m, args, name, vec![(c, Ty::Char)], "usize")?;
                Ok(k.part(out.value))
            }
            Value::Word(x, int) => self.of_number(e, m, args, &k, (x, int)),
            Value::Float(x) => self.of_float(e, m, args, &k, &x),
            Value::Ptr(at) => self.of_pointer(e, m, args, &k, &at),
            Value::Cell(at) if args.is_empty() || m == "load" => {
                self.of_cell(m, args, &k, &at)?.ok_or_else(refuse)
            }
            Value::Seq(_) if m == "as_ptr" || m == "as_mut_ptr" => {
                match self.s.cx.first_in(self.memory(), &k.value) {
                    Some(at) => Ok(k.part(Value::Ptr(at))),
                    None => Err(format!("where the elements of `{}` are is not known", show(e))),
                }
            }
            Value::Seq(s) => match self.of_sequence(m, args, &k, s.clone()) {
                Some(done) => done,
                None if s.is_text() => self.of_text(e, m, args, &k),
                None if m == "is_ascii" && args.is_empty() && Int::of(&s.elem) == Some(Int::U8) => {
                    let name = "core::slice::ascii::<impl [u8]>::is_ascii";
                    let bytes = (k.value.clone(), Ty::parse("&[u8]"));
                    let out = self.library(e, m, args, name, vec![bytes], "bool")?;
                    Ok(k.part(out.value))
                }
                None => Err(refuse()),
            },
            Value::Enum(x) if x.def.is_std() => {
                self.of_choice(e, m, args, &k, &x).unwrap_or_else(|| Err(refuse()))
            }
            v @ (Value::Iter(_) | Value::Record(..)) if args.is_empty() && m == "size_hint" => {
                self.s.cx.size_hint_of(self.memory(), &v).map(|v| k.part(v)).ok_or_else(refuse)
            }
            v @ (Value::Iter(_) | Value::Record(..)) if args.is_empty() && m == "len" => {
                self.s.cx.len_of(self.memory(), &v).map(|n| k.part(n)).ok_or_else(refuse)
            }
            Value::Iter(it) if args.is_empty() && m != "into_remainder" => {
                self.s.cx.shown_by(&it, m).map(|v| k.part(v)).ok_or_else(refuse)
            }
            v @ Value::Record(..) if args.is_empty() => {
                self.s.cx.of_limited(&v, m).map(|v| k.part(v)).ok_or_else(refuse)
            }
            _ => Err(refuse()),
        };
        self.computed.set(outer || self.computed.get());
        out
    }

    /// Whether what an `Option` or a `Result` has leads to what it holds, as a `Box` does. For a
    /// type of the crate its `Deref` says to what.
    fn leads_to_its_own(&self, v: &Value) -> bool {
        let Value::Enum(x) = v else { return false };
        let good = x.def.position("Some").or(x.def.position("Ok"));
        let held = good.and_then(|k| x.def.variants[k as usize].payload.fields.first());
        held.is_some_and(|f| {
            let shape = self.s.cx.layouts.shape(&f.ty);
            matches!(shape, Shape::Box(_) | Shape::Vec(_) | Shape::String | Shape::Pointer { .. })
        })
    }

    /// `x.cmp(&y)` of what orders as the library does.
    fn ordered(&self, k: &Known, x: &Value, y: &Expr, m: &str) -> Result<Known, String> {
        let y = self.like(y, x)?;
        let (cx, other) = (self.s.cx, self.settled(&y));
        let Some((less, equal)) = cx.level_by(self.memory(), x, &other, Trust::Any) else {
            return Err("values that have no order, or one of their own, cannot be ordered".into());
        };
        let order = Value::ordering(less, equal);
        let value = match m {
            "cmp" => order,
            _ => {
                let def = EnumDef::option(Ty::Other(EnumDef::ordering().name.clone()));
                Value::some(&def, smt::truth(true), order)
            }
        };
        Ok(Known { given: smt::and(k.given, y.given), ..Known::plain(value) })
    }

    /// What is in a cell. A method that changes that has no place in a contract.
    fn of_cell(
        &self,
        m: &str,
        args: &[Expr],
        k: &Known,
        at: &Target,
    ) -> Result<Option<Known>, String> {
        let (cx, mem) = (self.s.cx, self.memory());
        if cx.stays.get() {
            return Err(format!("`{m}` {CHANGES}"));
        }
        let Some(first) = at.cases().first().map(|(_, loc)| loc.slot) else { return Ok(None) };
        let Some(of) = cx.cell_in(first) else { return Ok(None) };
        if of.is_atomic() {
            let is_one = match (m, args) {
                ("into_inner", []) => true,
                ("load", [by]) => {
                    matches!(by, Expr::Name(p) if ["Relaxed", "Acquire", "SeqCst"].contains(&tail(p)))
                }
                _ => false,
            };
            if is_one && !at.cases().iter().all(|(_, loc)| cx.is_ours(loc.slot)) {
                return Err("another thread can write in an atomic that it has a `&` to".into());
            }
            return Ok(is_one.then(|| k.part(cx.force(&mem.held_target(cx, at)))));
        }
        if !args.is_empty() {
            return Ok(None);
        }
        let has = match mem.is_any_stale(cx, at) {
            true => cx.any_in(mem, first).ok_or("what is in a cell is not known")?,
            false => mem.held_target(cx, at),
        };
        let has = cx.force(&has);
        if !of.counts() {
            let is_one = m == "into_inner" || m == "get" && of.gives_copies() && cx.is_copy(&of.of);
            return Ok(is_one.then(|| k.part(has)));
        }
        let Value::Record(_, parts) = &has else { return Ok(None) };
        let mutable = matches!(m, "borrow_mut" | "try_borrow_mut");
        let Some(can) = cx.can_borrow(&has, mutable) else { return Ok(None) };
        Ok(match m {
            "into_inner" => Some(k.part(parts[1].clone())),
            "borrow" => {
                Some(Known { given: smt::and(k.given, can), ..Known::plain(parts[1].clone()) })
            }
            // What it gives is of no use here, but for whether it does.
            "try_borrow" | "try_borrow_mut" => {
                let guard = format!("std::cell::{}<'_, _>", if mutable { "RefMut" } else { "Ref" });
                let def = EnumDef::result(Ty::Other(guard), Ty::Other("_".into()));
                let tag = Some(smt::ite(can, smt::word(0, 1), smt::word(1, 1)));
                let lost = vec![Value::Unknown];
                let payload = BTreeMap::from([(0, lost.clone()), (1, lost)]);
                Some(k.part(Value::Enum(EnumValue { def, tag, payload })))
            }
            _ => None,
        })
    }

    fn of_pointer(
        &self,
        e: &Expr,
        m: &str,
        args: &[Expr],
        k: &Known,
        at: &Target,
    ) -> Result<Known, String> {
        let cx = self.s.cx;
        match (m, args) {
            ("is_null", []) => Ok(k.part(Value::Bool(cx.is_null(self.memory(), at)))),
            ("cast_const" | "cast_mut" | "as_ptr", []) => Ok(k.part(Value::Ptr(at.clone()))),
            ("add" | "sub", [n]) => {
                let by = self.known(n, USIZE)?;
                let Value::Word(n, Int::Usize) = self.settled(&by) else {
                    return Err(self.no_method(e, m));
                };
                let next = cx.further(self.memory(), at, n, m == "sub");
                let (next, stays) =
                    next.ok_or_else(|| format!("what `{}` points into is not known", show(e)))?;
                let what = format!("`{}` to stay in what it points into", show_call(e, m, args));
                self.need(stays, what, !self.computed.get());
                let given = smt::and(k.given, by.given);
                Ok(Known { given, ..Known::plain(Value::Ptr(next)) })
            }
            ("offset_from", [other]) => {
                let other = self.known(other, None)?;
                let far = match self.settled(&other) {
                    Value::Ptr(from) => cx.distance(at, &from),
                    _ => None,
                };
                let far = far.ok_or_else(|| {
                    format!("the pointers in `{}` are not into one sequence", show_call(e, m, args))
                })?;
                let given = smt::and(k.given, other.given);
                Ok(Known { given, ..Known::plain(Value::Word(far, Int::Isize)) })
            }
            _ => Err(self.no_method(e, m)),
        }
    }

    fn of_float(
        &self,
        e: &Expr,
        m: &str,
        args: &[Expr],
        k: &Known,
        x: &Float,
    ) -> Result<Known, String> {
        let mut given = k.given;
        let mut values = Vec::new();
        for a in args {
            let a = self.like(a, &Value::Float(x.clone()))?;
            given = smt::and(given, a.given);
            values.push(self.settled(&a));
        }
        let made = self.s.cx.float_method(m, x, &values, false);
        let made = made.ok_or_else(|| self.no_method(e, m))??;
        if let Some(panics) = made.panics {
            let what = format!("`{}` not to panic", show_call(e, m, args));
            self.need(smt::not(panics), what, !self.computed.get());
        }
        Ok(Known { given, ..Known::plain(made.value) })
    }

    fn of_number(
        &self,
        e: &Expr,
        m: &str,
        args: &[Expr],
        k: &Known,
        (x, int): (smt::Var, Int),
    ) -> Result<Known, String> {
        let refuse = || self.no_method(e, m);
        let number = |e: &Expr, int: Int| {
            let k = self.known(e, Some(Num::Int(int)))?;
            match self.settled(&k) {
                Value::Word(v, other) => same_int(int, other).map(|_| (k, v)),
                v => Err(self.not_a(e, &v, "a number")),
            }
        };
        let signed = int.is_signed();
        if let ("min" | "max" | "clamp", [first, rest @ ..]) = (m, args) {
            let (a, lo) = number(first, int)?;
            let given = smt::and(k.given, a.given);
            let least = |a, b| smt::ite(compare(BinOp::Lt, b, a, signed), b, a);
            let most = |a, b| smt::ite(compare(BinOp::Lt, a, b, signed), b, a);
            let (v, given) = match (m, rest) {
                ("min", []) => (least(x, lo), given),
                ("max", []) => (most(x, lo), given),
                ("clamp", [last]) => {
                    let (b, hi) = number(last, int)?;
                    let what = format!("`{} <= {}`", show(first), show(last));
                    self.need(compare(BinOp::Le, lo, hi, signed), what, !self.computed.get());
                    (least(most(x, lo), hi), smt::and(given, b.given))
                }
                _ => return Err(refuse()),
            };
            return Ok(Known { given, ..Known::plain(Value::Word(v, int)) });
        }
        let op = intrinsics::classify(m).ok_or_else(refuse)?;
        let of_char = matches!(op, Intrinsic::Bool(BoolKind::Ascii(_)) | Intrinsic::AsciiCase(_));
        if of_char != matches!(int, Int::Char) && !(of_char && int == Int::U8) {
            return Err(refuse());
        }
        // One operation, and a name for each of the signs it can be asked of.
        let named = [("_signed", false), ("_unsigned", true)];
        if m.starts_with("from_") || named.iter().any(|(n, on)| m.ends_with(n) && signed != *on) {
            return Err(refuse());
        }
        let (y, given) = match (op.argument(int), args) {
            (None, []) => (x, k.given),
            (Some(ty), [e]) => {
                let (a, v) = number(e, ty)?;
                (v, smt::and(k.given, a.given))
            }
            _ => return Err(refuse()),
        };
        let past = || {
            let w = int.width();
            format!(
                "a contract cannot call `{m}` on this value: it is past what is modelled at \
                     {w} bits"
            )
        };
        if matches!(op, Intrinsic::Pow(_) | Intrinsic::PowPanic)
            && !intrinsics::pow_exponent_fits(smt::bits(y))
        {
            return Err(past());
        }
        let result = op.result(int);
        let word = |v| Value::Word(v, result);
        let made = intrinsics::eval(op, x, y, int.width(), signed, result.width());
        let value = match made.ok_or_else(past)? {
            Outcome::Value(v) => word(v),
            Outcome::Bool(p) => Value::Bool(p),
            Outcome::Tuple { value, overflowed } => {
                Value::tuple(vec![word(value), Value::Bool(overflowed)])
            }
            Outcome::Option { tag, payload } => {
                let def = EnumDef::option(result.ty());
                Value::some(&def, smt::eq_const(tag, 1), word(payload))
            }
            Outcome::ValueOrPanic { value, fails } => {
                let what = format!("`{}` not to panic", show_call(e, m, args));
                self.need(smt::not(fails), what, !self.computed.get());
                word(value)
            }
        };
        Ok(Known { given, ..Known::plain(value) })
    }

    fn of_sequence(
        &self,
        m: &str,
        args: &[Expr],
        k: &Known,
        s: Seq,
    ) -> Option<Result<Known, String>> {
        let cx = self.s.cx;
        let len = cx.settled(s.len);
        let empty = smt::eq_const(len, 0);
        let option = |some, v: Value| {
            let def = EnumDef::option(s.elem.clone());
            Ok(k.part(Value::some(&def, some, v)))
        };
        Some(match (m, args) {
            ("len", []) => Ok(k.part(Value::usize(len))),
            ("is_empty", []) => Ok(k.part(Value::Bool(empty))),
            ("capacity", []) if s.growable => match s.room {
                Some(room) => Ok(k.part(Value::usize(room))),
                None => Err("the capacity is not known here".into()),
            },
            ("to_vec", []) => {
                let v = Value::Seq(s);
                self.is_its_clone(&v, m).map(|()| k.part(v))
            }
            ("as_bytes" | "into_bytes", []) if s.is_text() => {
                Ok(k.part(Value::Seq(Seq { text: Text::No, ..s })))
            }
            ("as_slice" | "as_bytes" | "as_str" | "as_mut_slice", []) => Ok(k.part(Value::Seq(s))),
            ("to_string", []) if s.is_text() => Ok(k.part(Value::Seq(s))),
            // There is no such thing as an element of a text.
            ("first" | "last", []) | ("get", [_]) if s.is_text() && !is_range(args) => return None,
            ("first", []) => option(smt::not(empty), cx.element(&s, Index::At(0))),
            ("last", []) => {
                let last = Index::of(smt::sub(len, smt::word(1, 64)));
                option(smt::not(empty), cx.element(&s, last))
            }
            ("get", [Expr::Range(from, to, closed)]) => {
                let part = |(from, to, given)| {
                    let fits = smt::and(smt::ule(from, to), smt::ule(to, len));
                    let fits = smt::and(fits, self.between_characters(&s, from, to)?);
                    let ty = match s.is_text() {
                        true => Ty::parse("str"),
                        false => Ty::Slice(Box::new(s.elem.clone())),
                    };
                    let def = EnumDef::option(ty);
                    let value = Value::some(&def, fits, self.between(&s, from, to));
                    Ok(Known { given: smt::and(k.given, given), ..Known::plain(value) })
                };
                self.ends(from.as_deref(), to.as_deref(), *closed, len).and_then(part)
            }
            ("get", [i]) => {
                let at = match self.known(i, USIZE) {
                    Ok(at) => at,
                    Err(e) => return Some(Err(e)),
                };
                match self.settled(&at) {
                    Value::Word(i, Int::Usize) => option(smt::ult(i, len), {
                        match (constant(i), constant(len)) {
                            (Some(i), Some(n)) if i >= n => cx.any(&s.elem, ""),
                            _ => cx.element(&s, Index::of(i)),
                        }
                    })
                    .map(|out: Known| Known { given: smt::and(out.given, at.given), ..out }),
                    v => Err(self.not_a(i, &v, "a `usize`")),
                }
            }
            _ => return None,
        })
    }

    fn of_choice(
        &self,
        e: &Expr,
        m: &str,
        args: &[Expr],
        k: &Known,
        x: &EnumValue,
    ) -> Option<Result<Known, String>> {
        let ty = |v: &Value| match v {
            Value::Word(_, int) => int.ty(),
            Value::Float(x) => x.real.ty(),
            Value::Bool(_) => Ty::Bool,
            _ => Ty::Other("_".into()),
        };
        if x.def.name == EnumDef::ordering().name {
            let asked = args.is_empty().then(|| x.asked_as_order(m))?;
            return asked.map(|v| Ok(k.part(v)));
        }
        // `Some` or `Ok`, unless the method says which.
        let i = match variant_of(m) {
            Some(v) => x.def.position(v)?,
            None => x.def.position("Some").or(x.def.position("Ok"))?,
        };
        let Some(is) = x.is(i) else { return Some(Err(self.unclear(e))) };
        let held = || k.part(self.payload(x, i).remove(0));
        let mapped = |params: &[_], body: &Expr| {
            let names = self.parameter(single(params)?, &held())?;
            let out = self.bound(names, || self.under(is, || self.known(body, None)))?;
            Ok::<_, String>(Known { value: self.settled(&out), fields: false, ..out })
        };
        let either = |a: Known, b: Known| {
            let (v, w) = (self.settled(&a), self.settled(&b));
            let num = |v: &Value| self.num_of(&Term::Is(Known::plain(v.clone())));
            if let Some((t, u)) = num(&v).zip(num(&w)) {
                same_type(t, u)?;
            }
            match self.s.cx.select(is, &v, &w) {
                Value::Unknown => Err("the two values do not have one type".to_string()),
                value => {
                    let given = smt::or(
                        smt::and(is, a.given),
                        smt::and(smt::not(is), smt::and(k.given, b.given)),
                    );
                    Ok(Known { given, ..Known::plain(value) })
                }
            }
        };
        Some(match (m, args) {
            ("is_some" | "is_none" | "is_ok" | "is_err", []) => Ok(k.part(Value::Bool(is))),
            // Where there is nothing to unwrap the clause is not true, like one that names
            // the payload.
            ("unwrap" | "unwrap_err", []) | ("expect" | "expect_err", [Expr::Str(_)]) => {
                Ok(Known { given: smt::and(k.given, is), ..held() })
            }
            ("ok" | "err", []) => {
                let v = self.settled(&held());
                Ok(k.part(Value::some(&EnumDef::option(ty(&v)), is, v)))
            }
            ("unwrap_or", [other]) => {
                let held = held();
                let other = self.under(smt::not(is), || self.like(other, &self.settled(&held)));
                other.and_then(|b| either(held, b))
            }
            ("map_or", [other, Expr::Closure(params, body)]) => {
                mapped(params, body).and_then(|a| {
                    let b = self.under(smt::not(is), || self.like(other, &self.settled(&a)))?;
                    either(a, b)
                })
            }
            ("map", [Expr::Closure(params, body)]) => mapped(params, body).map(|out| {
                let def = match x.def.position("Some") {
                    Some(_) => EnumDef::option(ty(&out.value)),
                    None => {
                        let err = &x.def.variants[1].payload.fields[0].ty;
                        EnumDef::result(ty(&out.value), err.clone())
                    }
                };
                let mut to = EnumValue { def, tag: x.tag, payload: x.payload.clone() };
                to.payload.insert(i, vec![out.value]);
                let given = smt::and(k.given, smt::implies(is, out.given));
                Known { given, ..Known::plain(Value::Enum(to)) }
            }),
            _ => return None,
        })
    }

    /// The numbers of a range of indices: from where, and to where without it.
    pub(super) fn ends(
        &self,
        from: Option<&Expr>,
        to: Option<&Expr>,
        closed: bool,
        len: smt::Var,
    ) -> Result<(smt::Var, smt::Var, smt::Pred), String> {
        let end = |e: Option<&Expr>, none: smt::Var| {
            let Some(e) = e else { return Ok((none, smt::truth(true))) };
            let k = self.known(e, USIZE)?;
            match self.settled(&k) {
                Value::Word(v, Int::Usize) => Ok((v, k.given)),
                v => Err(self.not_a(e, &v, "a `usize`")),
            }
        };
        let (from, a) = end(from, smt::word(0, 64))?;
        let (to, b) = end(to, len)?;
        let to = if closed { smt::add(to, smt::word(1, 64)) } else { to };
        Ok((from, to, smt::and(a, b)))
    }
}

pub(super) fn show_call(e: &Expr, m: &str, args: &[Expr]) -> String {
    let args: Vec<String> = args.iter().map(show).collect();
    format!("{}.{m}({})", show(e), args.join(", "))
}
