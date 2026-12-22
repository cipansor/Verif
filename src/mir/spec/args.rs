//! Argument names, their variables and their signedness.

use crate::mir::parse::Ty;
use crate::smt;
use crate::smt::Var;
use std::collections::{BTreeMap, BTreeSet};

/// The argument names whose declared type is signed, for comparison signedness.
///
/// Alias names are included for the same reason they are in [`arg_vars`]: `k` in
/// `let k = i;` stands for `i`, so a signed `i` makes `k` signed too. Omitting
/// them would make `k < 0` an unsigned comparison — the exact class of bug the
/// `Sign` type was introduced to prevent.
pub fn signed_args(f: &crate::mir::parse::MirFn) -> BTreeSet<String> {
    signed_args_named(f, None)
}

/// [`signed_args`], with the contract's own names for the arguments.
///
/// The sign has to follow the *contract's* name, not the body's: an inherited
/// contract's `a < 0` is a signed comparison exactly when the argument the
/// declaration calls `a` is signed, which is a property of the position.
pub fn signed_args_named(
    f: &crate::mir::parse::MirFn,
    rename: Option<&ArgRename>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for &l in &f.arg_locals {
        // The *referent's* sign: a `&i16` argument is named in a contract as the
        // `i16` it addresses, so `c < 0` on `c: &mut i16` is a signed comparison.
        // Reading the reference's own sign (`Ty::Ref` is neither signed nor
        // unsigned) would make it an unsigned one -- the exact class of bug the
        // `Sign` type exists to prevent.
        if f.ty_of(l).map(|t| t.referent().is_signed()).unwrap_or(false) {
            let name = rename
                .and_then(|r| r.name_of(l))
                .map(|s| s.to_string())
                .unwrap_or_else(|| f.name_of(l));
            out.insert(name);
        }
    }
    if rename.is_some() {
        return out;
    }
    for (name, local) in f.alias_locals() {
        if f.ty_of(local).map(|t| t.is_signed()).unwrap_or(false) {
            out.insert(name);
        }
    }
    out
}

/// `MIN` / `MAX` for an integer type name, as a bit pattern at that type's width.
///
/// A contract says `a != i16::MIN`, and the parser has no way to look the value
/// up except here. Returning `None` for an unknown type keeps an unrecognized
/// name a refusal rather than a zero.
pub(super) fn type_bound(ty: &str, assoc: &str) -> Option<(u64, u8)> {
    let signed = ty.starts_with('i');
    let unsigned = ty.starts_with('u');
    if !signed && !unsigned {
        return None;
    }
    let bits: u32 = match ty {
        "i8" | "u8" => 8,
        "i16" | "u16" => 16,
        "i32" | "u32" => 32,
        "i64" | "u64" => 64,
        "isize" | "usize" => 64,
        _ => return None,
    };
    // The value is the bit pattern at the named type's own width, which is what
    // lets `i8::MIN` be `0x80` rather than an out-of-range 64-bit `128`.
    let v = match assoc {
        "MAX" if signed => (1u64 << (bits - 1)) - 1,
        "MAX" => {
            if bits == 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            }
        }
        // `MIN` for a signed type is the most negative value, which as a bit
        // pattern is the top bit alone.
        "MIN" if signed => 1u64 << (bits - 1),
        "MIN" => 0,
        _ => return None,
    };
    Some((v, bits as u8))
}

/// The argument names and widths of a function, in declaration order, as they
/// appear in the MIR dump, plus any source name that is a direct alias of an
/// argument.
///
/// The alias names are added here rather than only to the index binder because
/// they are ordinary contract names: `let k = i;` makes `k` usable wherever `i`
/// is, so a `requires: k < 4` has to resolve too. `MirFn::alias_locals` decides
/// which names qualify, and it only ever names an argument that the body never
/// writes, so every entry here stands for the very value the body uses.
pub fn arg_vars(f: &crate::mir::parse::MirFn) -> BTreeMap<String, Var> {
    arg_vars_named(f, None)
}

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
pub struct ArgRename(pub(super) BTreeMap<crate::mir::parse::LocalIdx, String>);

impl ArgRename {
    /// The name the contract uses for this argument local, or `None` when the
    /// body's own name is already the right one.
    pub(super) fn name_of(&self, l: crate::mir::parse::LocalIdx) -> Option<&str> {
        self.0.get(&l).map(|s| s.as_str())
    }
}

/// [`arg_vars`], with the contract's own names for the arguments.
///
/// The aliases are deliberately *not* included when a rename is in force: they
/// are names the implementation's body introduced (`let k = i;`), and a trait
/// declaration has no body, so its contract cannot mean them. Including them
/// could also collide with a declaration parameter name and shadow the very
/// binding the rename just made.
pub fn arg_vars_named(
    f: &crate::mir::parse::MirFn,
    rename: Option<&ArgRename>,
) -> BTreeMap<String, Var> {
    let mut out: BTreeMap<String, Var> =
        arg_bindings(f, rename).into_iter().map(|(_, n, v)| (n, v)).collect();
    if rename.is_some() {
        return out;
    }
    for (name, local) in f.alias_locals() {
        let ty = f.ty_of(local).cloned().unwrap_or(Ty::Other("?".into()));
        if let Some(w) = ty.width() {
            out.insert(name, smt::var_named(local, w));
        }
    }
    out
}

/// The argument bindings, as `(local, name, variable)`, in argument order.
///
/// The one place the contract's name for an argument is decided, so `arg_vars_named`
/// and [`arg_name_of`] cannot disagree about it. `Ty::Ref` is modelled as its
/// referent, so a `&u16` argument's value *is* the `u16` it addresses, at the
/// referent's width: a contract names it by the argument's own name
/// (`bump(c: &mut u16)` with `ensures: c == 0`), and the body's `*c` and the
/// contract's `c` are the same word. A reference to an aggregate has no single
/// word (`&Config` is bound field by field instead), so only a scalar referent is
/// bound here.
fn arg_bindings(
    f: &crate::mir::parse::MirFn,
    rename: Option<&ArgRename>,
) -> Vec<(crate::mir::parse::LocalIdx, String, Var)> {
    let mut out = Vec::new();
    for &l in &f.arg_locals {
        let ty = f.ty_of(l).cloned().unwrap_or(Ty::Other("?".into()));
        if let Some(w) = ty.referent().width() {
            let name = rename
                .and_then(|r| r.name_of(l))
                .map(|s| s.to_string())
                .unwrap_or_else(|| f.name_of(l));
            out.push((l, name, smt::var_named(l, w)));
        }
    }
    out
}

/// The contract name of one argument local, or `None` when it has no binding.
///
/// The inverse of the argument-binding list, used to key a reference argument's
/// *final* value back onto the name the postcondition will use for it.
pub fn arg_name_of(
    f: &crate::mir::parse::MirFn,
    rename: Option<&ArgRename>,
    local: crate::mir::parse::LocalIdx,
) -> Option<String> {
    arg_bindings(f, rename).into_iter().find(|(l, _, _)| *l == local).map(|(_, name, _)| name)
}

/// The source name of *any* argument local, width-bearing or not.
///
/// `arg_name_of` omits a widthless argument (a `Vec`/slice has no single word), but a
/// `Vec`'s *length* still needs a name: the postcondition's `v.len()` must be rebound
/// to the post-state length, and the key is `{name}__len`.
pub fn arg_name_any(
    f: &crate::mir::parse::MirFn,
    rename: Option<&ArgRename>,
    local: crate::mir::parse::LocalIdx,
) -> Option<String> {
    if !f.arg_locals.contains(&local) {
        return None;
    }
    Some(
        rename
            .and_then(|r| r.name_of(local))
            .map(|s| s.to_string())
            .unwrap_or_else(|| f.name_of(local)),
    )
}
