//! Text made of values, and values read out of a text.

use crate::mir::exec::call::Call;
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::layout::{EnumDef, Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{NOT_SHOWN, Symbols};
use crate::mir::exec::text::encoded;
use crate::mir::exec::value::{
    Contents, EnumValue, Iter, Printed, Seq, Step, Target, Value, constant,
};
use crate::mir::parse::path::std_path;
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

/// `Ok(v)` where the condition holds. Of an error nothing is known but that it is one.
fn ok_if(def: Rc<EnumDef>, is: Pred, v: Value) -> Value {
    let tag = Some(smt::ite(is, smt::word(0, 1), smt::word(1, 1)));
    let payload = BTreeMap::from([(0, vec![v]), (1, vec![Value::Unknown])]);
    Value::Enum(EnumValue { def, tag, payload })
}

/// Why a text is any text.
const NOT_SAID: &str = "gives a text that is not described here";

impl Machine<'_, '_> {
    /// Any text there can be, for a function that is documented to give one and not to panic,
    /// where which one it is is not described here.
    pub(super) fn some_text(&mut self, c: &StdCall<'_>) -> Result<Value, Stuck> {
        self.any_of(c, &c.call.ret, NOT_SAID)
    }

    fn any_of(&mut self, c: &StdCall<'_>, ty: &Ty, why: &str) -> Result<Value, Stuck> {
        if !self.chooses() {
            return Err(c.refuse(why));
        }
        // What is wrong whatever it is is wrong.
        self.cx.begins_to_guess();
        self.unsaid.push((smt::truth(false), c.refuse(why)));
        Ok(self.cx.given(ty, &format!("{NOT_SHOWN}{}(..)", c.method())))
    }

    /// The functions that are about text and are in no type: `format`, which `format!` calls,
    /// and `from_utf8`. They are printed without a module.
    pub(super) fn text_function(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let module = std_path(&c.path.qualifier).unwrap_or(&c.path.qualifier);
        let gives = |m: &Self| m.cx.layouts.shape(&c.call.ret);
        match (module, c.method()) {
            ("fmt" | "", "format") if gives(self) == Shape::String => self.written_as_text(st, c),
            ("io" | "", "_print" | "_eprint") if c.call.ret == Ty::Unit => self.printed_out(st, c),
            // What `format!` gives goes through this.
            (_, "must_use") if c.call.args.len() == 1 && gives(self) == Shape::String => {
                Some(one(st, c.arg(0)))
            }
            ("str" | "", "from_utf8" | "from_utf8_mut")
                if ty_label(&c.call.ret).contains("Utf8Error") =>
            {
                self.read_utf8(st, c)
            }
            ("str" | "", "from_utf8_unchecked" | "from_utf8_unchecked_mut")
                if gives(self) != Shape::String =>
            {
                self.read_utf8(st, c)
            }
            _ => None,
        }
    }

    /// `std::str::from_utf8` and its like, for a slice or for a `Vec`.
    pub(super) fn read_utf8(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let (at, s) = match self.cx.force(&c.arg(0)) {
            Value::Ref(at) => match st.mem.read_target(self.cx, &at) {
                Value::Seq(s) => (Some(at), s),
                _ => return None,
            },
            Value::Seq(s) => (None, s),
            _ => return None,
        };
        // Each has to be known below, also where it is one that need not have been written.
        if self.cx.layouts.bare(&s.elem) != Ty::U8 {
            return None;
        }
        let is = match s.is_text() {
            true => smt::truth(true),
            false => match self.cx.is_utf8(&s) {
                Ok(is) => is,
                Err(why) => return Some(Err(c.refuse(&format!("of {why}")))),
            },
        };
        let whole = Step::cut(usize_word(0), self.cx.settled(s.len));
        let text = match at {
            Some(at) => Value::Ref(at.step(whole)),
            None => Value::Seq(s.into_text()),
        };
        let v = match c.method() {
            "from_utf8" | "from_utf8_mut" => ok_if(enum_def(self, &c.call.ret)?, is, text),
            m => {
                st.absorb(self.cx);
                self.memory_if(&st, smt::not(is), format!("`{m}` of bytes that are not UTF-8"));
                st.assume(is);
                text
            }
        };
        Some(one(st, v))
    }

    /// `s.parse::<T>()`, which is `T::from_str(s)`.
    pub(super) fn parse(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.generics.first()?;
        let name = format!("<{} as std::str::FromStr>::from_str", ty_label(ty));
        Some(self.dispatch(st, &Call { name, ..c.call.clone() }))
    }

    /// `T::from_str(s)` for a type of the library.
    pub(super) fn read_text(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let Value::Seq(s) = self.follow(&st, &c.arg(0)) else { return None };
        if !s.is_text() {
            return Some(Err(c.refuse("of bytes that may not be UTF-8")));
        }
        let def = enum_def(self, &c.call.ret)?;
        let ty = c.path.self_ty.as_ref()?;
        let len = self.cx.settled(s.len);
        st.absorb(self.cx);
        let is = |m: &Self, word: &str| {
            let same = word.bytes().enumerate().map(|(k, b)| {
                Some(smt::eq_const(m.cx.byte_in(&s, usize_word(k as u64))?, b.into()))
            });
            let same = same.collect::<Option<Vec<Pred>>>()?;
            Some(smt::and(smt::eq_const(len, word.len() as u128), smt::all(&same)))
        };
        let v = match self.cx.layouts.shape(ty) {
            Shape::Bool => {
                let (yes, no) = (is(self, "true")?, is(self, "false")?);
                ok_if(def, smt::or(yes, no), Value::Bool(yes))
            }
            Shape::Int(Int::Char) => {
                let c = self.cx.char_at(&s, usize_word(0))?;
                let some = smt::not(smt::eq_const(len, 0));
                let single = smt::and(some, smt::eq(c.width, len));
                ok_if(def, single, Value::Word(c.value, Int::Char))
            }
            Shape::Int(int) => return self.read_number(st, c, &s, int, 10),
            Shape::String => {
                let same = self.cx.vec(s.into_text());
                ok_if(def, smt::truth(true), same)
            }
            Shape::Float(_) => {
                let any = self.any_of(c, &c.call.ret, "gives a number that is not known");
                match any {
                    Ok(v) => v,
                    Err(why) => return Some(Err(why)),
                }
            }
            _ => return None,
        };
        Some(one(st, v))
    }

    /// `u32::from_str_radix(s, radix)`
    pub(super) fn read_in_radix(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let Shape::Int(int) = self.cx.layouts.shape(c.path.self_ty.as_ref()?) else { return None };
        let Value::Seq(s) = self.follow(&st, &c.arg(0)) else { return None };
        let radix = self.word_of(&c.arg(1))?;
        let outside = smt::or(smt::ult_const(radix, 2), smt::uge_const(radix, 37));
        self.panic_if(&mut st, outside, "from_ascii_radix: radix must lie in the range `[2, 36]`");
        let Some(radix) = constant(radix) else {
            return Some(Err(c.refuse("in a radix that is not a constant")));
        };
        match (2..=36).contains(&radix) {
            true => self.read_number(st, c, &s, int, radix),
            // It panicked.
            false => Some(Ok(Vec::new())),
        }
    }

    fn read_number(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        s: &Seq,
        int: Int,
        radix: u64,
    ) -> Model {
        let def = enum_def(self, &c.call.ret)?;
        if s.elem != Ty::U8 {
            return None;
        }
        // The steps are taken in more bits than the type has, and there are none for these.
        if int.width() > 64 {
            let any = self.any_of(c, &c.call.ret, "gives a number that is not known");
            return Some(any.map(|v| vec![(st, v)]));
        }
        let (ok, value) = match self.read_digits(s, int, radix) {
            Ok(read) => read,
            Err(why) => return Some(Err(c.refuse(&format!("of {why}")))),
        };
        st.absorb(self.cx);
        Some(one(st, ok_if(def, ok, Value::Word(value, int))))
    }

    /// Whether a text is a number of a type, and which: the last digits say it, as many as the
    /// largest one has, and all in front of them have to be zeros.
    fn read_digits(&self, s: &Seq, int: Int, radix: u64) -> Result<(Pred, Var), String> {
        const WIDE: u8 = 72;
        let byte = |cx: &Symbols<'_>, s: &Seq, at: Var| {
            cx.byte_in(s, at).ok_or_else(|| "a text that is not known".to_string())
        };
        let number = |k: u128| smt::word(k, WIDE);
        let len = self.cx.settled(s.len);
        let (mut most, mut digits) = (u128::from(u64::MAX) >> (64 - int.width()), 0u64);
        while most > 0 {
            (most, digits) = (most / u128::from(radix), digits + 1);
        }
        let first = byte(self.cx, s, usize_word(0))?;
        let some = smt::not(smt::eq_const(len, 0));
        let minus = match int.is_signed() {
            true => smt::and(some, smt::eq_const(first, b'-'.into())),
            false => smt::truth(false),
        };
        let signed = smt::or(minus, smt::and(some, smt::eq_const(first, b'+'.into())));
        let begin = smt::ite(signed, usize_word(1), usize_word(0));
        let limit = match int.is_signed() {
            true => {
                let half = 1u128 << (int.width() - 1);
                smt::ite(minus, number(half), number(half - 1))
            }
            false => number((1u128 << int.width()) - 1),
        };
        // A sign alone is no number, and neither is nothing.
        let (mut ok, mut value) = (smt::ult(begin, len), number(0));
        // The last one is that of 1.
        for k in (0..digits.min(constant(len).unwrap_or(digits))).rev() {
            let there = smt::ult(smt::add(begin, usize_word(k)), len);
            let b = byte(self.cx, s, smt::sub(len, usize_word(k + 1)))?;
            let (is_digit, digit) = digit_of(b, radix);
            let digit = smt::truncate(digit, WIDE);
            let next = smt::add(smt::mul(value, number(radix.into())), digit);
            let fits = smt::ule(next, limit);
            ok = smt::and(ok, smt::implies(there, smt::and(is_digit, fits)));
            // What does not fit is not gone on with.
            value = smt::ite(smt::all(&[there, is_digit, fits]), next, value);
        }
        if constant(len).is_none_or(|n| n > digits) {
            let of = s.clone();
            let is_zero =
                move |cx: &Symbols<'_>, at: Var| Ok(smt::eq_const(byte(cx, &of, at)?, b'0'.into()));
            let to = smt::sub(len, usize_word(digits));
            let zeros = self.cx.all_in(begin, to, Rc::new(is_zero))?;
            ok = smt::and(ok, smt::or(smt::ule_const(len, digits.into()), zeros));
        }
        let small = smt::truncate(value, int.width());
        let negative = smt::sub(smt::word(0, int.width()), small);
        Ok((ok, smt::ite(minus, negative, small)))
    }

    /// `x.to_string()` and `format!(..)`.
    pub(super) fn written_as_text(&mut self, st: State, c: &StdCall<'_>) -> Model {
        Some(self.text_of(st, c, 0).and_then(|all| {
            let mut out = Vec::new();
            for (st, failed, text) in all {
                if failed {
                    let what = match c.method() {
                        "to_string" => "a Display implementation returned an error unexpectedly",
                        _ => "a formatting trait implementation returned an error when the underlying \
                              stream did not",
                    };
                    self.not_printed(st, what);
                    continue;
                }
                let Some(text) = text else {
                    let v = self.some_text(c)?;
                    out.push((st, v));
                    continue;
                };
                let Value::Seq(none) = self.empty_text() else { unreachable!("a sequence") };
                let written = Seq { room: none.room, growable: none.growable, ..text };
                out.push((st, self.cx.vec(written)));
            }
            Ok(out)
        }))
    }

    /// `println!` and `eprintln!`. They panic where nothing can be written to the standard output,
    /// which the proof says, and where a `fmt` gives an error of its own.
    fn printed_out(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let (stream, short) = match c.method() {
            "_print" => ("the standard output", "stdout"),
            _ => ("the standard error", "stderr"),
        };
        self.report.brought.insert(format!("writing to {stream}"));
        Some(self.text_of(st, c, 0).map(|all| {
            let mut out = Vec::new();
            for (st, failed, _) in all {
                if failed {
                    let what = format!("failed printing to {short}: formatter error");
                    self.not_printed(st, &what);
                } else {
                    out.push((st, Value::unit()));
                }
            }
            out
        }))
    }

    /// What an argument is as text in each way that its printing can end, with whether that was
    /// an error. The text is `None` where it is not described here.
    fn text_of(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        i: usize,
    ) -> Result<Vec<(State, bool, Option<Seq>)>, Stuck> {
        let v = self.follow(&st, &c.arg(i));
        let text = match &v {
            Value::Word(..) | Value::Bool(_) | Value::Float(_) => self.written(&v),
            Value::Message(m) if m.is_plain() && (m.pieces.is_none() || m.parts().is_some()) => {
                self.written(&v)
            }
            // Nobody asks what it was.
            Value::Message(m) if m.is_plain() && c.call.ret == Ty::Unit => None,
            Value::Brought(label) => {
                self.prints_brought(&mut st, label);
                None
            }
            v => {
                let to = self.new_sink();
                let ends = match (v, &c.path.self_ty, c.method()) {
                    (Value::Message(m), ..) => self.message_to(st, m, &to, c.call)?,
                    (_, Some(ty), "to_string") => {
                        let one = Printed {
                            with: "Display".into(),
                            ty: ty.clone(),
                            at: c.arg(i),
                            after_text: false,
                        };
                        self.value_to(st, &one, &to, c.call)?
                    }
                    _ => return Err(c.refuse("of values whose `fmt` would have to be run")),
                };
                let done = |(mut st, failed): (State, bool)| {
                    st.absorb(self.cx);
                    let text = self.wrote(&st, &to)?;
                    Ok((st, failed, text))
                };
                return ends.into_iter().map(done).collect();
            }
        };
        st.absorb(self.cx);
        Ok(vec![(st, false, text)])
    }

    /// `write!(s, ..)` of a `String`, which always has room.
    pub(super) fn written_behind(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        let all = match self.text_of(st, c, 1) {
            Ok(all) => all,
            Err(why) => return Some(Err(why)),
        };
        let mut out = Vec::new();
        for (st, failed, text) in all {
            let Value::Seq(s) = st.mem.read_target(self.cx, &at) else { return None };
            let more = match text.map_or_else(|| self.any_text(c), Ok) {
                Ok(text) => text,
                Err(why) => return Some(Err(why)),
            };
            let done = match self.ended(c, vec![(st.clone(), failed)]) {
                Ok(done) => done.into_iter().map(|(_, v)| v).next()?,
                Err(why) => return Some(Err(why)),
            };
            match self.pushed_text(st, c, at.clone(), s, more)? {
                Ok(all) => out.extend(all.into_iter().map(|(st, _)| (st, done.clone()))),
                Err(why) => return Some(Err(why)),
            }
        }
        Some(Ok(out))
    }

    /// `write_str` and `write_char` of a `String`, which always has room.
    pub(super) fn written_at_once(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        let Value::Seq(s) = st.mem.read_target(self.cx, &at) else { return None };
        let more = match self.follow(&st, &c.arg(1)) {
            Value::Word(v, Int::Char) => encoded(v),
            Value::Seq(more) if more.is_text() => more,
            _ => return Some(Err(c.refuse("of what is not known"))),
        };
        let done = self.pushed_text(st, c, at, s, more)?;
        Some(
            done.and_then(|all| {
                self.ended(c, all.into_iter().map(|(st, _)| (st, false)).collect())
            }),
        )
    }

    fn any_text(&mut self, c: &StdCall<'_>) -> Result<Seq, Stuck> {
        let v = self.any_of(c, &Ty::Other("std::string::String".into()), NOT_SAID)?;
        match self.cx.force(&v) {
            Value::Seq(text) => Ok(text),
            _ => Err(c.refuse(NOT_SAID)),
        }
    }

    /// `s + t` and `s += t` of a `String` and a `&str`.
    pub(super) fn added_text(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let Value::Seq(more) = self.follow(&st, &c.arg(1)) else { return None };
        match self.cx.force(&c.arg(0)) {
            Value::Ref(at) => {
                let Value::Seq(s) = st.mem.read_target(self.cx, &at) else { return None };
                self.pushed_text(st, c, at, s, more)
            }
            Value::Seq(s) => {
                let all = self.cx.vec(behind(s, more, self.cx));
                Some(one(st, all))
            }
            _ => None,
        }
    }

    /// `s.push_str(more)`, whatever the call was.
    pub(super) fn pushed_text(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        at: Target,
        s: Seq,
        more: Seq,
    ) -> Model {
        let path = CalleeName { method: "push_str".into(), ..c.path.clone() };
        self.put_behind(st, &StdCall { call: c.call, path }, at, s, more)
    }

    /// The `String` of an iterator over characters or over texts.
    pub(super) fn gathered_text(
        &mut self,
        st: &mut State,
        it: Iter,
        c: &StdCall<'_>,
    ) -> Result<Value, Stuck> {
        let name = c.name();
        let (mut after, mut left) = (st.clone(), it.clone());
        let one_by_one = self.attempt(|m| {
            let Value::Seq(mut out) = m.empty_text() else { unreachable!("a sequence") };
            m.each(&mut after, &mut left, c.call.depth, name, |m, st, p| {
                let more = match m.follow(st, &p.item) {
                    _ if p.settled() == Some(false) => return Ok(smt::truth(false)),
                    Value::Word(v, Int::Char) => encoded(v),
                    Value::Seq(s) if s.is_text() => s,
                    _ => return Err(format!("`{name}` of what is not known to be text")),
                };
                let before = out.len;
                out = behind(out.clone(), more, m.cx);
                out.len = smt::ite(p.some, out.len, before);
                Ok(smt::truth(false))
            })?;
            Ok(m.cx.vec(out))
        });
        let (why, found) = match one_by_one {
            Ok(v) => {
                *st = after;
                return Ok(v);
            }
            Err(failed) => failed,
        };
        let all = self.attempt(|m| {
            let mut after = st.clone();
            let it = m.taken(&mut after, &it, true)?;
            m.goes_over(&mut after, &it, name)?;
            Ok(after)
        });
        match all {
            Ok(after) => {
                *st = after;
                self.some_text(c)
            }
            Err(_) => {
                self.report.obligations.extend(found);
                Err(why)
            }
        }
    }
}

/// A text with another one behind it.
pub(super) fn behind(s: Seq, more: Seq, cx: &Symbols<'_>) -> Seq {
    let (from, len) = (cx.settled(s.len), cx.settled(more.len));
    let contents = Contents::Splice { from, len, inner: more.contents, outer: s.contents.clone() };
    Seq { len: smt::add(from, len), contents: Rc::new(contents), ..s }
}

/// Whether a byte is a digit in a radix, and which.
fn digit_of(b: Var, radix: u64) -> (Pred, Var) {
    let word = |k: u8| smt::word(k.into(), 8);
    let of_nine = smt::sub(b, word(b'0'));
    let is_nine = smt::ult_const(of_nine, 10);
    // The two cases of a letter differ in one bit, and nothing else becomes one by it.
    let of_letter = smt::sub(smt::bor(b, word(0x20)), word(b'a'));
    let digit = smt::ite(is_nine, of_nine, smt::add(of_letter, word(10)));
    let known = smt::or(is_nine, smt::ult_const(of_letter, 26));
    (smt::and(known, smt::ult_const(digit, radix.into())), digit)
}
