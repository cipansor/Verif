//! The message a `panic!` carries, read back from the `core::fmt` calls that build it.

use crate::mir::exec::layout::type_name;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::StdCall;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::{Index, Value, constant};
use crate::mir::parse::path::type_args;
use crate::mir::parse::{Operand, Ty, decode_format_template, join_format_pieces};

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
        let ret = type_name(&c.call.ret)?;
        if ret.contains("fmt::rt::Argument") {
            // The message keeps a `{}` where the argument goes.
            return Some(Ok(Value::Unknown));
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
        Some(Ok(message.map_or(Value::Unknown, |m| Value::Message(m.into()))))
    }

    /// The text of a string literal.
    fn text(&self, st: &State, v: &Value) -> Option<String> {
        match self.follow(st, v) {
            Value::Seq(s) => s.text.map(|t| t.to_string()),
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
        for a in args {
            match self.operand(frame, st, a) {
                Value::Message(m) => return m.to_string(),
                v @ Value::Ref(_) => {
                    if let Some(t) = self.text(st, &v) {
                        return t;
                    }
                }
                _ => {}
            }
        }
        // Newer compilers give the default messages functions of their own.
        match Self::short_name(name) {
            "panic_default_msg" => "explicit panic",
            "unreachable_default_msg" => "internal error: entered unreachable code",
            "todo_default_msg" => "not yet implemented",
            "unimplemented_default_msg" => "not implemented",
            short => short,
        }
        .to_string()
    }
}
