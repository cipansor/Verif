//! The message a `panic!` carries, read back from the `core::fmt` calls that build it.

use crate::mir::exec::layout::{Shape, type_name};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::StdCall;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::{Index, Seq, Text, Value, constant};
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Operand, Ty, decode_format_template, join_format_pieces};
use crate::smt;
use std::collections::BTreeSet;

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
            // argument is whether writing it runs only the library.
            let plain = c.path.generics.first().is_some_and(|t| self.is_printed_by_std(t));
            return Some(Ok(Value::Bool(smt::truth(plain))));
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
        let message = match c.method() {
            "from_str" | "from_str_nonconst" => self.text(st, &c.arg(0)),
            "new_const" => self.pieces(st, &c.arg(0)).map(|p| join_format_pieces(&p, 0)),
            "new_v1" => {
                self.pieces(st, &c.arg(0)).zip(count(1)).map(|(p, n)| join_format_pieces(&p, n))
            }
            "new" => self
                .bytes(st, &c.arg(0))
                .and_then(|b| decode_format_template(&b))
                .zip(count(1))
                .map(|(p, n)| join_format_pieces(&p, n)),
            _ => return None,
        };
        // The last argument is the list of what is written.
        let plain = match self.follow(st, &c.arg(1)) {
            Value::Seq(s) if c.call.args.len() > 1 => (0..constant(s.len).unwrap_or(0))
                .map(|k| self.cx.force(&self.cx.element(&s, Index::At(k))))
                .all(|v| matches!(v, Value::Bool(p) if smt::truth_of(p) == Some(true))),
            _ => c.call.args.len() < 2,
        };
        Some(Ok(message.map_or(Value::Unknown, |m| Value::Message(m.into(), plain))))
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
                if !matches!(self.follow(st, &c.arg(1)), Value::Message(_, true)) {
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
            let Value::Message(asked, _) = self.operand(frame, st, kind) else {
                return "assertion failed".into();
            };
            let own = match self.operand(frame, st, own) {
                Value::Enum(e) => e.payload.get(&1).and_then(|p| p.first().cloned()),
                _ => None,
            };
            return match own {
                Some(Value::Message(own, _)) => format!("{asked}: {own}"),
                _ => asked.to_string(),
            };
        }
        for a in args {
            match self.operand(frame, st, a) {
                Value::Message(m, _) => return m.to_string(),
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
