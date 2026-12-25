//! The message a `panic!` carries, read back from the `core::fmt` calls that build it.

use crate::mir::exec::layout::{Shape, type_name};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::StdCall;
use crate::mir::exec::models::convey::behind;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::text::encoded;
use crate::mir::exec::value::{Contents, Index, Seq, Text, Value, constant};
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Int, Operand, Ty, decode_format_template, join_format_pieces};
use crate::smt::{self, Var};
use std::collections::BTreeSet;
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
        st: &State,
        c: &StdCall<'_>,
    ) -> Option<Result<Value, Stuck>> {
        if let Some(done) = self.write_to(st, c) {
            return Some(done);
        }
        let ret = type_name(&c.call.ret)?;
        if ret.contains("fmt::rt::Argument") {
            // The message keeps a `{}` where the argument goes. All that is kept of the
            // argument is what it is, and whether writing it runs only the library.
            let plain = c.path.generics.first().is_some_and(|t| self.is_printed_by_std(t));
            let v = self.follow(st, &c.arg(0));
            // A text is written with its quotes and escapes for `{:?}`.
            let has_quotes = matches!(v, Value::Seq(_) | Value::Word(_, Int::Char));
            let is_itself = match c.method() {
                "new_display" => plain,
                "new_debug" => plain && !has_quotes,
                _ => false,
            };
            return Some(Ok(Value::Message("".into(), plain, is_itself.then(|| [v].into()))));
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
        // The literals, how many arguments there are, and whether each is written once, in
        // order and with nothing asked for but the thing itself.
        let (pieces, count, in_order) = match c.method() {
            "from_str" | "from_str_nonconst" => {
                (self.text(st, &c.arg(0)).map(|t| vec![t]), Some(0), true)
            }
            "new_const" => (self.pieces(st, &c.arg(0)), Some(0), true),
            "new_v1" => (self.pieces(st, &c.arg(0)), count(1), true),
            "new" => match self.bytes(st, &c.arg(0)).and_then(|b| decode_format_template(&b)) {
                Some((pieces, in_order)) => (Some(pieces), count(1), in_order),
                None => (None, None, false),
            },
            _ => return None,
        };
        // The last argument is the list of what is written.
        let written: Vec<(bool, Option<Rc<[Value]>>)> = match self.follow(st, &c.arg(1)) {
            Value::Seq(s) if c.call.args.len() > 1 => (0..constant(s.len).unwrap_or(0))
                .map(|k| match self.cx.force(&self.cx.element(&s, Index::At(k))) {
                    Value::Message(_, plain, what) => (plain, what),
                    _ => (false, None),
                })
                .collect(),
            _ if c.call.args.len() > 1 => vec![(false, None)],
            _ => Vec::new(),
        };
        let plain = written.iter().all(|(plain, _)| *plain);
        let Some((pieces, count)) = pieces.zip(count) else { return Some(Ok(Value::Unknown)) };
        let is_whole = in_order
            && written.len() == count
            && (count..=count + 1).contains(&pieces.len())
            && written.iter().all(|(_, what)| what.is_some());
        // A literal and an argument, one after the other.
        let parts = is_whole.then(|| {
            let mut parts = Vec::new();
            let mut arguments = written.iter().filter_map(|(_, what)| what.as_deref());
            for literal in &pieces {
                parts.push(Value::Seq(written_out(literal)));
                parts.extend(arguments.next().into_iter().flatten().cloned());
            }
            parts.into()
        });
        Some(Ok(Value::Message(join_format_pieces(&pieces, count).into(), plain, parts)))
    }

    /// What a value is as a text, or all that a message is made of.
    pub(super) fn written(&self, v: &Value) -> Option<Seq> {
        let Value::Message(_, true, parts) = v else { return self.as_text(v) };
        let mut all = written_out("");
        for part in parts.as_deref()? {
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

    fn is_printed_by_std(&self, ty: &Ty) -> bool {
        let library = |s: &Shape| match s {
            Shape::Record(def) => def.name.is_empty() || def.is_std(),
            Shape::Enum(def) => def.is_std(),
            Shape::Pointer { .. } | Shape::Opaque(_) => false,
            _ => true,
        };
        match ty {
            Ty::Ref { to, .. } => self.is_printed_by_std(to),
            _ => self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &library),
        }
    }

    /// `f.write_str(..)` on a `Formatter`: it changes nothing that a function can look at,
    /// and whether it worked is up to what is written to.
    fn write_to(&self, st: &State, c: &StdCall<'_>) -> Option<Result<Value, Stuck>> {
        let name = type_head(type_name(c.path.self_ty.as_ref()?)?);
        if !matches!(std_path(name).unwrap_or(name), "fmt::Formatter" | "Formatter") {
            return None;
        }
        match c.method() {
            "write_str" | "write_char" | "pad" => {}
            "write_fmt" => {
                // An argument is written by its type's own `fmt`.
                if !matches!(self.follow(st, &c.arg(1)), Value::Message(_, true, _)) {
                    return Some(Err(c.refuse("of values whose `fmt` would have to be run")));
                }
            }
            _ => return None,
        }
        Some(Ok(self.cx.given(&c.call.ret, &format!("{}(..)", c.method()))))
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
            let Value::Message(asked, ..) = self.operand(frame, st, kind) else {
                return "assertion failed".into();
            };
            let own = match self.operand(frame, st, own) {
                Value::Enum(e) => e.payload.get(&1).and_then(|p| p.first().cloned()),
                _ => None,
            };
            return match own {
                Some(Value::Message(own, ..)) => format!("{asked}: {own}"),
                _ => asked.to_string(),
            };
        }
        for a in args {
            match self.operand(frame, st, a) {
                Value::Message(m, ..) => return m.to_string(),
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
