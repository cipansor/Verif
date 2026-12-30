//! The message a `panic!` carries, read back from the `core::fmt` calls that build it.

use crate::mir::exec::destructor::Runs;
use crate::mir::exec::layout::{ty_label, type_name};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::StdCall;
use crate::mir::exec::models::convey::behind;
use crate::mir::exec::models::write::PRINTS;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::text::encoded;
use crate::mir::exec::value::{
    Contents, Index, Message, Piece, Printed, Seq, Text, Value, constant,
};
use crate::mir::parse::path::type_args;
use crate::mir::parse::{Int, Operand, Template, Ty, decode_format_template, join_format_pieces};
use crate::smt::{self, Var};
use std::rc::Rc;

/// A literal as a text.
pub(super) fn written_out(literal: &str) -> Seq {
    let Value::Seq(s) = Value::bytes(literal.as_bytes(), Some(literal)) else {
        unreachable!("a sequence")
    };
    s
}

impl<'a> Machine<'_, 'a> {
    /// `core::fmt::rt::Argument::new_display(..)` and `fmt::Arguments::new(..)`.
    ///
    /// The builders are printed without their module, so the type they return is what
    /// tells them from another crate item called `Arguments`.
    pub(crate) fn format_call(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
    ) -> Option<Result<Value, Stuck>> {
        if let (Ty::Array(elem, 0), "none") = (&c.call.ret, c.method()) {
            // No arguments, which older compilers make with a call.
            let of_the_library = ty_label(elem).contains("fmt::rt::Argument");
            return of_the_library.then(|| Ok(Value::array((**elem).clone(), Vec::new())));
        }
        let ret = type_name(&c.call.ret)?;
        if ret.contains("fmt::rt::Argument") {
            if c.method() == "from_usize" {
                let Some(n) = self.follow(st, &c.arg(0)).word() else {
                    return Some(Err(c.refuse("of a number that is not known")));
                };
                if let Err(why) = self.width_is_asked(st, n) {
                    return Some(Err(why));
                }
            }
            // The message keeps a `{}` where the argument goes. All that is kept of the
            // argument is what it is, and what has to be run to write it.
            let with = PRINTS.iter().find(|(method, _)| *method == c.method()).map(|(_, tr)| *tr);
            let run = c.path.generics.first().zip(with).map(|(ty, with)| {
                let is_known = self.parts_run(ty, (with, "fmt"), 0) == Runs::Nothing;
                let (with, ty, at) = (with.into(), ty.clone(), c.arg(0));
                (is_known, Printed { with, ty, at, after_text: false })
            });
            let plain = run.as_ref().is_some_and(|(is_known, _)| *is_known);
            let v = self.follow(st, &c.arg(0));
            // A text is written with its quotes and escapes for `{:?}`.
            let has_quotes = matches!(v, Value::Seq(_) | Value::Word(_, Int::Char));
            let is_itself = match c.method() {
                "new_display" => plain,
                "new_debug" => plain && !has_quotes,
                _ => false,
            };
            let pieces = match &run {
                // What `#[derive]` made can only say what it writes.
                Some((is_known, run))
                    if !is_known || self.prints_by_a_body(run.ty.referent(), &run.with) =>
                {
                    Some(vec![Piece::Run(run.clone())])
                }
                _ => is_itself.then(|| vec![Piece::Text(v)]),
            };
            let split = run.map(|(is_known, run)| match is_known {
                true => (Vec::new(), vec![run]),
                false => (vec![run], Vec::new()),
            });
            let (runs, by_library) = split.unzip();
            let one = Message { text: String::new(), runs, by_library, pieces };
            return Some(Ok(Value::Message(Rc::new(one))));
        }
        if ret.contains("fmt::rt::Placeholder") && c.method() == "new" && c.call.args.len() == 6 {
            // A position, a filler, an alignment, flags, a precision and a width.
            let is = |i: usize, name: &str| match self.cx.force(&c.arg(i)) {
                Value::Enum(e) => e.def.position(name).and_then(|k| e.is(k)),
                _ => None,
            };
            let no_flags = c.arg(3).word().and_then(constant) == Some(0);
            let none = [is(2, "Unknown"), is(4, "Implied"), is(5, "Implied")];
            let is_plain = no_flags && none.iter().all(|p| *p == Some(smt::truth(true)));
            let asked = vec![c.arg(0), Value::Bool(smt::truth(is_plain))];
            return Some(Ok(Value::tuple(asked)));
        }
        if ret.contains("fmt::rt::UnsafeArg") {
            return Some(Ok(Value::unit()));
        }
        if !ret.contains("fmt::Arguments") {
            return None;
        }
        // `new_v1::<P, A>`: `A` counts the arguments, and so the placeholders.
        let count = |i: usize| -> Option<usize> {
            let list = type_args(c.name().rsplit("::").next()?);
            match list.get(i)? {
                Ty::Other(n) => n.parse().ok(),
                _ => None,
            }
        };
        let as_it_is = |pieces: Vec<String>, n: usize| Template {
            pieces,
            order: (0..n).collect(),
            is_plain: true,
        };
        let pieces = || self.pieces(st, &c.arg(0));
        let template = match c.method() {
            "from_str" | "from_str_nonconst" => {
                self.text(st, &c.arg(0)).map(|t| as_it_is(vec![t], 0))
            }
            "new_const" => pieces().map(|p| as_it_is(p, 0)),
            "new_v1" => pieces().zip(count(1)).map(|(p, n)| as_it_is(p, n)),
            "new_v1_formatted" => {
                let asked = pieces().zip(self.placeholders(st, &c.arg(2)));
                asked.map(|(pieces, (order, is_plain))| Template { pieces, order, is_plain })
            }
            "new" => self.bytes(st, &c.arg(0)).and_then(|b| decode_format_template(&b)),
            _ => return None,
        };
        // The last argument is the list of what is written.
        let written: Vec<Option<Rc<Message>>> = match self.follow(st, &c.arg(1)) {
            Value::Seq(s) if c.call.args.len() > 1 => match constant(s.len) {
                Some(n) => (0..n)
                    .map(|k| match self.cx.force(&self.cx.element(&s, Index::At(k))) {
                        Value::Message(m) => Some(m),
                        _ => None,
                    })
                    .collect(),
                None => vec![None],
            },
            _ if c.call.args.len() > 1 => vec![None],
            _ => Vec::new(),
        };
        let Some(Template { pieces, order, is_plain }) = template else {
            return Some(Ok(Value::Unknown));
        };
        // One that says how wide another one is has no value of its own.
        let own = |m: &Option<Rc<Message>>| m.as_ref()?.by_library.clone();
        let by_library =
            written.iter().map(own).collect::<Option<Vec<_>>>().map(|all| all.concat());
        let count = order.len();
        let fits = (count..=count + 1).contains(&pieces.len());
        let written = order.iter().map(|&k| written.get(k)?.clone());
        let written: Option<Vec<Rc<Message>>> = written.collect();
        // Which has to be printed when, for those that are more than text.
        let runs = written.as_ref().and_then(|all| {
            let all = all.iter().map(|m| m.runs.clone()).collect::<Option<Vec<_>>>()?;
            let mut out: Vec<Printed> = Vec::new();
            let mut after_text = false;
            for (k, runs) in all.into_iter().enumerate() {
                after_text |= runs.is_empty() || pieces.get(k).is_none_or(|p| !p.is_empty());
                for one in runs {
                    out.push(Printed { after_text, ..one });
                    after_text = false;
                }
            }
            Some(out).filter(|out| fits || out.is_empty())
        });
        // A literal and an argument, one after the other.
        let all = written.filter(|_| fits && is_plain).and_then(|written| {
            let mut all = Vec::new();
            let mut arguments = written.iter();
            for literal in &pieces {
                all.push(Piece::Text(Value::Seq(written_out(literal))));
                if let Some(m) = arguments.next() {
                    all.extend(m.pieces.clone()?);
                }
            }
            Some(all)
        });
        let text = join_format_pieces(&pieces, count);
        Some(Ok(Value::Message(Rc::new(Message { text, runs, by_library, pieces: all }))))
    }

    /// What a value is as a text, or all that a message is made of.
    pub(super) fn written(&self, v: &Value) -> Option<Seq> {
        let Value::Message(m) = v else { return self.as_text(v) };
        let mut all = written_out("");
        for part in m.parts()? {
            let part = self.as_text(part)?;
            if constant(part.len) != Some(0) {
                all = if constant(all.len) == Some(0) { part } else { behind(all, part, self.cx) };
            }
        }
        Some(all)
    }

    /// What `Display` of the library writes for a value, where that is described.
    pub(super) fn as_text(&self, v: &Value) -> Option<Seq> {
        match self.cx.force(v) {
            Value::Seq(s) if s.is_text() => Some(s),
            Value::Word(c, Int::Char) => Some(encoded(c)),
            Value::Word(n, int) => self.number_as_text(n, int),
            Value::Bool(p) => {
                let either = |yes: Value, no: Value| match self.cx.select(p, &yes, &no) {
                    Value::Seq(s) => Some(s),
                    _ => None,
                };
                either(Value::Seq(written_out("true")), Value::Seq(written_out("false")))
            }
            _ => None,
        }
    }

    /// The digits of a number, without a zero in front, and behind a `-` if it is below zero.
    fn number_as_text(&self, n: Var, int: Int) -> Option<Seq> {
        const WIDE: u8 = 72;
        if int.width() > 64 {
            return None;
        }
        let n = self.cx.settled(n);
        let wide = |k: u128| smt::word(k, WIDE);
        let minus = match int.is_signed() {
            true => smt::slt(n, smt::word(0, int.width())),
            false => smt::truth(false),
        };
        // Of the least one this is the number that it is without the sign.
        let size = smt::ite(minus, smt::sub(smt::word(0, int.width()), n), n);
        let size = smt::truncate(size, WIDE);
        let most = u128::from(u64::MAX) >> (64 - int.width());
        let places = most.ilog10() + 1;
        // From the first digit to the last one, and all of them add up to the number.
        let digits: Vec<Var> = match smt::const_of(size) {
            Some(k) => {
                let digit = |p| smt::word(k / 10u128.pow(p) % 10, 8);
                (0..places).rev().map(digit).collect()
            }
            None => {
                let digits: Vec<Var> = (0..places).map(|_| self.cx.hidden(8)).collect();
                let mut sum = wide(0);
                for (d, p) in digits.iter().zip((0..places).rev()) {
                    self.cx.assume(smt::ult_const(*d, 10));
                    let digit = smt::truncate(*d, WIDE);
                    sum = smt::add(sum, smt::mul(digit, wide(10u128.pow(p))));
                }
                self.cx.assume(smt::eq(sum, size));
                digits
            }
        };
        let mut count = usize_word(1);
        for p in 1..places {
            let more = smt::uge_const(size, 10u128.pow(p));
            count = smt::ite(more, usize_word(u64::from(p) + 1), count);
        }
        let digit = |d: &Var| Value::Word(smt::add(*d, smt::word(b'0'.into(), 8)), Int::U8);
        let Value::Seq(all) = Value::array(Ty::U8, digits.iter().map(digit).collect()) else {
            return None;
        };
        let of = smt::sub(all.len, count);
        let digits = Seq {
            len: count,
            text: Text::Utf8,
            contents: Rc::new(Contents::From(of, all.contents.clone())),
            ..all
        };
        let below = behind(written_out("-"), digits.clone(), self.cx);
        match self.cx.select(minus, &Value::Seq(below), &Value::Seq(digits)) {
            Value::Seq(s) => Some(s),
            _ => None,
        }
    }

    /// The text of a string literal.
    fn text(&self, st: &State, v: &Value) -> Option<String> {
        match self.follow(st, v) {
            Value::Seq(Seq { text: Text::Is(literal), .. }) => Some(literal.to_string()),
            _ => None,
        }
    }

    /// The literals in a `&[&str; N]`.
    fn pieces(&self, st: &State, v: &Value) -> Option<Vec<String>> {
        let Value::Seq(s) = self.follow(st, v) else { return None };
        let n = constant(s.len)?;
        (0..n).map(|k| self.text(st, &self.cx.element(&s, Index::At(k)))).collect()
    }

    /// Which argument each `fmt::rt::Placeholder` is for, and whether none asks for more.
    fn placeholders(&self, st: &State, v: &Value) -> Option<(Vec<usize>, bool)> {
        let Value::Seq(s) = self.follow(st, v) else { return None };
        let (mut order, mut is_plain) = (Vec::new(), true);
        for k in 0..constant(s.len)? {
            let one = self.cx.element(&s, Index::At(k));
            let Value::Record(_, parts) = self.follow(st, &one) else { return None };
            order.push(constant(parts.first()?.word()?)?.try_into().ok()?);
            is_plain &= matches!(parts.get(1), Some(Value::Bool(p)) if *p == smt::truth(true));
        }
        Some((order, is_plain))
    }

    fn bytes(&self, st: &State, v: &Value) -> Option<Vec<u8>> {
        let Value::Seq(s) = self.follow(st, v) else { return None };
        let n = constant(s.len)?;
        let byte = |k| constant(self.cx.element(&s, Index::At(k)).word()?);
        (0..n).map(|k| byte(k).map(|b| b as u8)).collect()
    }

    /// `{:1$}` and `{:.*}` are given how wide or how precise.
    fn width_is_asked(&mut self, st: &mut State, n: Var) -> Result<(), Stuck> {
        let is_too_much = smt::not(smt::ult_const(n, 1 << 16));
        if self.env.widths_are_u16() {
            self.panic_if(st, is_too_much, "Formatting argument out of range");
        } else if !self.never(smt::and(st.path, is_too_much)) {
            return Err("whether a width or a precision of more than 65535 panics hangs on the \
                        version of Rust"
                .into());
        }
        Ok(())
    }

    /// What to call a call that never returns: its message, or its own name when it
    /// was given none.
    pub(crate) fn panic_message(
        &mut self,
        frame: &Frame<'a>,
        st: &State,
        name: &str,
        args: &[Operand],
    ) -> String {
        let short = Self::short_name(name);
        if let ("assert_failed", [kind, .., own]) = (short, args) {
            let Value::Message(asked) = self.operand(frame, st, kind) else {
                return "assertion failed".into();
            };
            let own = match self.operand(frame, st, own) {
                Value::Enum(e) => e.payload.get(&1).and_then(|p| p.first().cloned()),
                _ => None,
            };
            return match own {
                Some(Value::Message(own)) => format!("{}: {}", asked.text, own.text),
                _ => asked.text.clone(),
            };
        }
        for a in args {
            match self.operand(frame, st, a) {
                Value::Message(m) => return m.text.clone(),
                v @ Value::Ref(_) => {
                    if let Some(t) = self.text(st, &v) {
                        return t;
                    }
                }
                _ => {}
            }
        }
        // Newer compilers give the default messages functions of their own.
        match short {
            "panic_default_msg" => "explicit panic",
            "unreachable_default_msg" => "internal error: entered unreachable code",
            "todo_default_msg" => "not yet implemented",
            "unimplemented_default_msg" => "not implemented",
            short => short,
        }
        .to_string()
    }
}
