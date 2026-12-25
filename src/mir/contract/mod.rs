//! What a contract clause says, and whether it holds in a given state.
//!
//! A clause is a Rust expression of type `bool` over the arguments, the return value
//! and the crate's constants. It is read the way rustc would read it: the same
//! precedence, the same integer inference, the same refusal of a mismatched type or
//! an out-of-range literal. A clause that Rust would reject is refused, because a
//! verdict on it would be about some other clause.
//!
//! Three things are not Rust's:
//!
//! * a reference stands for what it points at, so `c` and `*c` are one thing;
//! * `ret.Ok` names the payload of a variant, and an atom that names the payload of
//!   a variant the value is not is neither true nor false (see [`Truth`]);
//! * a clause that would panic, or a part of it that has no value, does not hold.

mod ast;
mod eval;
mod lex;
mod parse;
#[cfg(test)]
mod tests;

pub(crate) use ast::Expr;
pub(crate) use eval::{ByBound, Measure, Need, Scope, Truth, Words, show};
pub(crate) use parse::parse;

/// A contract clause and what it was read as.
#[derive(Clone, Debug)]
pub(crate) struct Clause {
    pub(crate) text: String,
    pub(crate) expr: Expr,
}

impl Clause {
    pub(crate) fn read(text: &str) -> Result<Clause, String> {
        let expr = parse(text).map_err(|e| format!("cannot read contract `{text}`: {e}"))?;
        Ok(Clause { text: text.to_string(), expr })
    }

    pub(crate) fn read_all(texts: &[String]) -> Result<Vec<Clause>, String> {
        texts.iter().map(|t| Clause::read(t)).collect()
    }

    /// Put the clause in front of what is wrong with it.
    pub(crate) fn blame(&self, why: String) -> String {
        format!("cannot read contract `{}`: {why}", self.text)
    }
}
