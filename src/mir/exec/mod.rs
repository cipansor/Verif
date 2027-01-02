//! Symbolic execution of MIR.
//!
//! [`verify_fn`] runs every path of a function, from arguments that stand for every
//! value of their types. Each place holds a [`Value`], a tree with the shape of its
//! type, and each path carries the conditions it took. At every `assert`, `unwrap`
//! and other panic the engine is asked whether the path can get there, and at every
//! return whether the postcondition follows. What cannot be modelled is reported, and
//! a report that names anything is not a proof.
//!
//! Three limits keep a run finite, and reaching one is reported too: how often a loop
//! without an invariant is unwound ([`DEFAULT_UNWIND`]), how deep calls are followed
//! ([`DEFAULT_INLINE_DEPTH`]), and how many blocks are run.

mod adapted;
mod agree;
mod arith;
mod arranged;
mod attempts;
mod below;
mod blocks;
mod brought;
mod budget;
mod bytes;
mod call;
mod callee;
mod casts;
mod cells;
mod cfg;
mod closed;
mod closures;
mod constants;
mod copies;
mod cost;
mod destructor;
mod features;
mod few;
mod filled;
pub(crate) mod float;
mod given;
mod held;
mod induction;
mod infer;
pub(crate) mod invariant;
mod joint;
mod later;
pub(crate) mod layout;
mod lent;
mod library;
mod limits;
mod loops;
mod loose;
mod machine;
mod memory;
mod models;
mod numbered;
mod obligation;
mod order;
mod over;
mod owned;
mod panics;
mod parted;
pub(crate) mod pointer;
mod printing;
mod probe;
mod promised;
mod pure;
mod quantifier;
mod root;
mod rvalue;
mod said;
pub(crate) mod sight;
pub(crate) mod sizes;
mod span;
mod state;
mod steps;
mod sums;
mod symbols;
mod tables;
#[cfg(test)]
mod tests;
mod text;
mod thrown;
mod tied;
mod times;
mod transmute;
mod trees;
mod unfollowed;
mod unranked;
mod untouched;
mod unwritten;
mod value;
mod walkers;
mod within;

pub(crate) use attempts::{Kept, find_kept, verify_fn};
pub(crate) use below::{Below, is_large};
pub use budget::{DEFAULT_TIME_BUDGET, TimeBudget, time_budget_from_env};
pub(crate) use callee::{CalleeName, Resolved};
pub(crate) use closed::Subject;
pub(crate) use held::find_held;
pub(crate) use induction::{Facts, find as find_measure, is_open};
pub(crate) use root::RunOptions;

pub(crate) use arith::{binary, compare, overflow_pred};
pub(crate) use layout::{EnumDef, Layouts, RecordDef, Shape};
pub(crate) use memory::Memory;
pub(crate) use models::CHANGES;
pub(crate) use models::shared::VALUE;
pub(crate) use obligation::MirReport;
pub(crate) use order::Trust;
pub(crate) use panics::without_a_name;
pub(crate) use pure::{Answer, Meant};
pub(crate) use quantifier::{Property, Range};
pub(crate) use rvalue::{convert, discriminant};
pub(crate) use sums::Term as Number;
pub(crate) use symbols::Symbols;
pub(crate) use times::{Times, takes_at_most};
pub(crate) use value::{EnumValue, Index, Seq, Step, Target, Text, Value, constant};
