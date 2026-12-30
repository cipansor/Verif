//! What a clause can ask of a text.
//!
//! These are the library's functions, so what they give is not said here a second time: the
//! model that a body gets is run, as a function of the crate is that a clause calls.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::method::show_call;
use crate::mir::contract::eval::{Eval, Known, USIZE};
use crate::mir::exec::Value;
use crate::mir::parse::{Int, Ty};
use crate::smt;

/// What a method takes besides the text.
#[derive(Clone, Copy, PartialEq)]
enum Takes {
    Nothing,
    /// A character or a text to look for.
    Pattern,
    Text,
    Number,
}

/// The type of what a method gives, and what it takes.
fn method_of_text(m: &str) -> Option<(&'static str, Takes)> {
    use Takes::{Nothing, Number, Pattern, Text};
    Some(match m {
        "is_ascii" => ("bool", Nothing),
        "is_char_boundary" => ("bool", Number),
        "contains" | "starts_with" | "ends_with" => ("bool", Pattern),
        "eq_ignore_ascii_case" => ("bool", Text),
        "find" | "rfind" => ("std::option::Option<usize>", Pattern),
        "strip_prefix" | "strip_suffix" => ("std::option::Option<&str>", Pattern),
        "split_once" | "rsplit_once" => ("std::option::Option<(&str, &str)>", Pattern),
        "split_at" => ("(&str, &str)", Number),
        "trim" | "trim_start" | "trim_end" => ("&str", Nothing),
        "trim_matches" | "trim_start_matches" | "trim_end_matches" => ("&str", Pattern),
        "to_ascii_lowercase" | "to_ascii_uppercase" => ("std::string::String", Nothing),
        _ => return None,
    })
}

impl Eval<'_, '_> {
    /// `s.m(..)` of a text.
    pub(super) fn of_text(
        &self,
        e: &Expr,
        m: &str,
        args: &[Expr],
        k: &Known,
    ) -> Result<Known, String> {
        let refuse = || self.no_method(e, m);
        let (ret, takes) = method_of_text(m).ok_or_else(refuse)?;
        let mut given = k.given;
        let mut values = vec![(k.value.clone(), Ty::parse("&str"))];
        match (takes, args) {
            (Takes::Nothing, []) => {}
            (Takes::Number, [n]) => {
                let n = self.known(n, USIZE)?;
                let Value::Word(at, Int::Usize) = self.settled(&n) else { return Err(refuse()) };
                given = smt::and(given, n.given);
                values.push((Value::usize(at), Int::Usize.ty()));
            }
            (Takes::Pattern | Takes::Text, [p]) => {
                let p = self.known(p, None)?;
                values.push(match self.settled(&p) {
                    c @ Value::Word(_, Int::Char) if takes == Takes::Pattern => (c, Ty::Char),
                    Value::Seq(t) if t.is_text() => (p.value.clone(), Ty::parse("&str")),
                    _ => {
                        return Err(format!(
                            "`{m}` of a text takes a `char` or a text in a contract"
                        ));
                    }
                });
                given = smt::and(given, p.given);
            }
            _ => return Err(refuse()),
        }
        let module = if ret.ends_with("String") { "str" } else { "core::str" };
        let name = format!("{module}::<impl str>::{m}");
        self.library(e, m, args, &name, values, ret).map(|out| Known { given, ..out })
    }

    /// `x.to_string()` of a number, a `bool` or a `char`.
    pub(super) fn to_text(&self, e: &Expr, k: &Known, v: Value) -> Result<Known, String> {
        let ty = match &v {
            Value::Word(_, int) => int.ty(),
            Value::Bool(_) => Ty::Bool,
            _ => return Err(self.no_method(e, "to_string")),
        };
        let name = format!("<{} as std::string::ToString>::to_string", ty.label());
        let taken = Ty::Ref { to: Box::new(ty), mutable: false };
        let out =
            self.library(e, "to_string", &[], &name, vec![(v, taken)], "std::string::String")?;
        Ok(Known { given: k.given, ..out })
    }

    pub(super) fn library(
        &self,
        e: &Expr,
        m: &str,
        args: &[Expr],
        name: &str,
        values: Vec<(Value, Ty)>,
        ret: &str,
    ) -> Result<Known, String> {
        let answer = self.s.cx.run_library(name, values, Ty::parse(ret), self.memory())?;
        for (panics, _) in answer.panics {
            let what = format!("`{}` not to panic", show_call(e, m, args));
            self.need(smt::not(panics), what, !self.computed.get());
        }
        Ok(Known::plain(answer.value))
    }
}
