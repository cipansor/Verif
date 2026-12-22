//! Read contracts out of the *source*, because MIR does not carry attributes.
//!
//! # Why a macro block, and not an attribute
//!
//! The obvious syntax would be `#[requires(x < 10)]`, and it is what SPARK's
//! `Pre` looks like. It cannot be used here, for a reason worth stating: an
//! attribute that is not a built-in has to be expanded by a proc macro, and a
//! proc macro is a *crate dependency*. This crate's central claim is that it
//! has none — `cargo tree` must print exactly one line — and giving that up to
//! get nicer syntax would trade the property that makes the tool usable in a
//! bare-metal build for a cosmetic one.
//!
//! So the contract is a declarative macro block, which is real Rust syntax,
//! always compiles, expands to nothing, and needs no dependency:
//!
//! ```
//! # use verif::spec;
//! spec! {
//!     requires: b != 0,
//!     ensures: ret * b <= a,
//! }
//! fn div(a: u32, b: u32) -> u32 { a / b }
//! ```
//!
//! The scanner finds the block by its `spec!` head and reads each
//! `clause: body,` out of the source text. The `/// requires:` / `/// ensures:`
//! doc-comment spelling is still accepted — it feeds the same clause parser, so
//! the two cannot disagree about what a clause means — and it is what a source
//! that must not import `verif` uses. `//!` inner docs are skipped, so the
//! contract parser does not mistake its own documentation for a contract — a bug
//! this file had until the scanner was made to ignore `//!`.
//!
//! This is the one place the frontend looks at source text rather than at the
//! compiler's own IR, and the split is deliberate. Attributes are erased long
//! before MIR is printed, so a contract cannot ride along with the body. Reading
//! it from source instead keeps the two halves independent: the *body* comes
//! from `rustc`, and the *claim* comes from the file you wrote. Neither can
//! quietly rewrite the other, and a contract that names a function the MIR dump
//! does not contain is reported rather than ignored.
//!
//! What a clause may say, and what it means, is in `contract`. This module only finds the
//! clauses and the item each belongs to.

mod args;
mod attrs;
mod clause;
mod const_scope;
mod contract;
mod crate_files;
mod extract;
mod imports;
mod layout;
mod lexer;
mod scopes;
mod signature;
mod specs;
#[cfg(test)]
mod tests;

pub use args::{ArgRename, arg_name};
pub use attrs::CfgSet;
pub use const_scope::{const_generic_params, crate_level_consts};
pub use contract::{FnContract, ParamSlot};
pub use crate_files::{extract_crate, extract_crate_with_cfgs};
pub use extract::{extract, extract_with_cfgs};
pub use layout::{EnumDef, StructDef};
pub(crate) use scopes::{angle_inner, impl_file, impl_location};
pub use signature::function_params;
pub use specs::{ImplBlock, Specs};
pub(crate) use specs::{is_path_suffix, same_file};
