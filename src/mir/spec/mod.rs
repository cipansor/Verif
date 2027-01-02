//! Reading the crate's source.
//!
//! A MIR dump says what each function does and nothing else. The contracts are erased long
//! before it is printed, and it has no word on how a type is laid out, what an `impl` is of
//! or which discriminant a variant has. All of that is read here, from the same files and
//! under the same `cfg` options `rustc` compiles.
//!
//! # Contracts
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
//! `spec!` expands to nothing. An attribute would look nicer, and would need a procedural
//! macro, which is a crate to depend on. `/// requires:` and `/// ensures:` say the same
//! in a crate that must not name `verif`. What a clause can say, and what it means, is in
//! `contract`; this module finds the clauses and the function each belongs to.
//!
//! # From text to declarations
//!
//! * `token` is Rust's lexer, so a brace in a string or a comment is never code.
//! * `cfg` decides which items the build has.
//! * `read` walks the items of every file and records them in `krate`.
//! * `macros` says which items a `macro_rules!` macro of the crate makes.
//! * `names` finds the declaration a path means, the way Rust does.
//! * `bounds` says who can write an `impl` of a trait.
//! * `index` finds an item by its name.
//! * `joined` makes one crate of several.
//! * `clause` reads what a contract says.
//!
//! What cannot be read is never passed over in silence. A clause that is not one makes its
//! function refused, a contract that belongs to no function is reported, and a type whose
//! fields are not certain is one nothing is known about.

pub(crate) mod bounds;
mod cfg;
mod clause;
mod contract;
mod fragment;
pub(crate) mod index;
pub(crate) mod joined;
pub(crate) mod krate;
mod macros;
pub(crate) mod names;
mod read;
pub(crate) mod specs;
mod token;

#[cfg(test)]
mod tests;

pub use cfg::CfgSet;
pub use contract::FnContract;
pub(crate) use read::read_crate;
pub use specs::{Build, Specs, extract, extract_crate};
