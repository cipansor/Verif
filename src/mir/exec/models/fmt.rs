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
use crate::mir::exec::value::{Contents, Index, Message, Printed, Seq, Text, Value, constant};
use crate::mir::parse::path::type_args;
use crate::mir::parse::{Int, Operand, Template, Ty, decode_format_template, join_format_pieces};
use crate::smt::{self, Var};
use std::rc::Rc;

/// A literal as a text.
fn written_out(literal: &str) -> Seq {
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
            let runs = c.path.generics.first().zip(with).map(|(ty, with)| {
                let is_known = self.parts_run(ty, (with, "fmt"), 0) == Runs::Nothing;
                let (with, ty, at) = (with.into(), ty.clone(), c.arg(0));
                let one = || Printed { with, ty, at, after_text: false };
                (!is_known).then(one).into_iter().collect::<Vec<_>>()
            });
            let plain = runs.as_ref().is_some_and(Vec::is_empty);
            let v = self.follow(st, &c.arg(0));
            // A text is written with its quotes and escapes for `{:?}`.
            let has_quotes = matches!(v, Value::Seq(_) | Value::Word(_, Int::Char));
            let is_itself = match c.method() {
                "new_display" => plain,
                "new_debug" => plain && !has_quotes,
                _ => false,
            };
            let parts = is_itself.then(|| vec![v]);
            let one = Message { text: String::new(), runs, parts };
            return Some(Ok(Value::Message(Rc::new(one))));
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
        let as_it_is = |pieces: Vec<String>| Template { pieces, in_order: true, is_plain: true };
        let (template, count) = match c.method() {
            "from_str" | "from_str_nonconst" => {
                (self.text(st, &c.arg(0)).map(|t| as_it_is(vec![t])), Some(0))
            }
            "new_const" => (self.pieces(st, &c.arg(0)).map(as_it_is), Some(0)),
            "new_v1" => (self.pieces(st, &c.arg(0)).map(as_it_is), count(1)),
            "new" => (self.bytes(st, &c.arg(0)).and_then(|b| decode_format_template(&b)), count(1)),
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
        let Some((template, count)) = template.zip(count) else {
            return Some(Ok(Value::Unknown));
        };
        let Template { pieces, in_order, is_plain } = template;
        let one_by_one =
            in_order && written.len() == count && (count..=count + 1).contains(&pieces.len());
        let is_whole = one_by_one
            && is_plain
            && written.iter().all(|m| m.as_ref().is_some_and(|m| m.parts.is_some()));
        // Which has to be printed when, for those that are more than text.
        let runs = written.iter().map(|m| m.as_ref()?.runs.clone());
        let runs = runs.collect::<Option<Vec<_>>>().and_then(|all| {
            let mut out: Vec<Printed> = Vec::new();
            let mut after_text = false;
            for (k, runs) in all.into_iter().enumerate() {
                after_text |= runs.is_empty() || pieces.get(k).is_none_or(|p| !p.is_empty());
                for one in runs {
                    out.push(Printed { after_text, ..one });
                    after_text = false;
                }
            }
            Some(out).filter(|out| one_by_one || out.is_empty())
        });
        // A literal and an argument, one after the other.
        let parts = is_whole.then(|| {
            let mut parts = Vec::new();
            let mut arguments = written.iter().filter_map(|m| m.as_ref()?.parts.as_ref());
            for literal in &pieces {
                parts.push(Value::Seq(written_out(literal)));
                parts.extend(arguments.next().into_iter().flatten().cloned());
            }
            parts
        });
        let text = join_format_pieces(&pieces, count);
        Some(Ok(Value::Message(Rc::new(Message { text, runs, parts }))))
    }

    /// What a value is as a text, or all that a message is made of.
    pub(super) fn written(&self, v: &Value) -> Option<Seq> {
        let Value::Message(m) = v else { return self.as_text(v) };
        let mut all = written_out("");
        for part in m.parts.as_ref().filter(|_| m.is_plain())? {
            let part = self.as_text(part)?;
            if constant(part.len) != Some(0) {
                all = if constant(all.len) == Some(0) { part } else { behind(all, part, self.cx) };
            }
        }
        Some(all)
    }

    /// What `Display` of the library writes for a value, where that is described.
    fn as_text(&self, v: &Value) -> Option<Seq> {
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
