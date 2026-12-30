//! Parse the MIR that `rustc` prints.
//!
//! This is deliberately a parser for the *printed* form rather than a compiler
//! plugin. Reaching into `rustc`'s internals would mean pinning a nightly and
//! linking `rustc_driver`, which makes the tool unusable for most people; the
//! printed form is stable enough in practice and needs only a `rustc` on `PATH`.
//! The trade is explicit: when `rustc` changes the dump format, this parser has
//! to change with it, and an unrecognized line becomes [`Stmt::Unknown`] or
//! [`Term::Unknown`] — which the executor turns into `Unknown`, never into a
//! proof. A parse failure is a gap in coverage, not a silent assumption.

pub(crate) mod captures;
mod closures;
mod constant;
mod ir;
pub(crate) mod path;
mod place;
mod program;
mod statement;
#[cfg(test)]
mod tests;
mod text;
mod ty;

pub use constant::{Template, decode_format_template, join_format_pieces};
pub(crate) use constant::{parse_const, type_bound};
pub use ir::{
    At, BinOp, Block, Callee, Const, ConstItem, LocalIdx, MirFn, MirProgram, Operand, Place, Proj,
    Rvalue, Stmt, Term, UnOp,
};
pub use program::parse_program;
pub(crate) use statement::parse_rvalue;
pub(crate) use text::{literal_end, matching_paren, split_top_level};
pub(crate) use ty::Num;
pub use ty::{Int, Len, Real, Ty, USIZE_WIDTH};
