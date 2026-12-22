//! Parse the textual MIR dump that `rustc --emit=mir` prints.
//!
//! This is deliberately a parser for the *printed* form rather than a compiler
//! plugin. Reaching into `rustc`'s internals would mean pinning a nightly and
//! linking `rustc_driver`, which makes the tool unusable for most people; the
//! printed form is stable enough in practice and needs only a `rustc` on `PATH`.
//! The trade is explicit: when `rustc` changes the dump format, this parser has
//! to change with it, and an unrecognized line becomes [`Stmt::Unknown`] or
//! [`Term::Unknown`] — which the executor turns into `Unknown`, never into a
//! proof. A parse failure is a gap in coverage, not a silent assumption.

mod const_eval;
mod const_items;
mod constant;
mod ir;
mod place;
mod program;
mod statement;
#[cfg(test)]
mod tests;
mod text;

pub use constant::{decode_format_template, join_format_pieces};
pub use ir::{
    BinOp, Block, Callee, Const, EnumLayout, LocalIdx, MirFn, MirProgram, Operand, Place, Proj,
    Rvalue, Stmt, Term, Ty, USIZE_WIDTH, UnOp,
};
pub use place::variant_index;
pub use program::{parse_program, parse_program_scoped};
pub use text::split_top_level;
pub(crate) use text::{skip_literal_or_comment, strip_generics};
