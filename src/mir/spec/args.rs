//! The names a contract gives a function's parameters.

use crate::mir::parse::{LocalIdx, MirFn};
use std::collections::BTreeMap;

/// A contract's parameter names, by *position*, when the contract comes from a
/// signature other than the body's.
///
/// An implementation inherits its trait's declaration contract, and the two
/// signatures may name their parameters differently:
///
/// ```text
/// trait T { /// ensures: ret == a
///            fn f(&self, a: u8, b: u8) -> u8; }
/// impl T for S { fn f(&self, b: u8, a: u8) -> u8 { a } }   // `a` is the 2nd arg
/// ```
///
/// Binding the declaration's `a` to whatever the implementation happens to call
/// `a` would check the *second* argument where the trait means the first -- a
/// proof about the wrong value, which is the failure this crate exists to avoid.
/// The two are the same method, so their parameters correspond by position; this
/// map says which source name each argument local must answer to.
#[derive(Clone, Debug)]
pub struct ArgRename(pub(super) BTreeMap<LocalIdx, String>);

/// The name a contract uses for an argument.
pub fn arg_name(f: &MirFn, rename: Option<&ArgRename>, local: LocalIdx) -> String {
    rename.and_then(|r| r.0.get(&local).cloned()).unwrap_or_else(|| f.name_of(local))
}
