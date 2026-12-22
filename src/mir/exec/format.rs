//! Recovering a `panic!` message from the `core::fmt` chain that builds it.

use crate::mir::exec::callee::{call_trait_path, generic_arg, path_tail};
use crate::mir::exec::env::Env;
use crate::mir::exec::value::Val;
use crate::mir::parse::{Const, Operand, Place, Ty};
use std::collections::BTreeMap;

/// What a diverging call's report should say it was.
///
/// The dump passes the panic message as a string literal
/// (`core::panicking::panic(const "assertion failed: x <= 200")`), so a report can
/// name the failed assertion instead of the mangled path. When there is no message
/// at all -- `panic!("{}", x)` prints `panic_display::<u8>`, `unwrap` on a `None`
/// prints `unwrap_failed` -- the callee's own name is the honest fallback, read
/// through its generics so the report says `panic_display`, not `<u8>`.
pub(super) fn panic_message(name: &str, args: &[Operand], env: &Env) -> String {
    for a in args {
        // A literal message, as edition 2015/2021 prints it.
        if let Operand::Const(Const::Str(s)) = a {
            return s.clone();
        }
        // Edition 2024: the message is a local the `core::fmt` chain built, so it
        // is read from the string store rather than from an operand.
        if let Operand::Move(p) | Operand::Copy(p) = a {
            if p.proj.is_empty() {
                if let Some(s) = env.strs.get(&p.local) {
                    return s.clone();
                }
            }
        }
    }
    // A recent nightly lowers `unreachable!()`/`todo!()`/`unimplemented!()`/
    // `panic!()` with no message to a dedicated `*_default_msg` callee that takes
    // no literal, where stable passes the text as `panic(const "…")`. The text is
    // the same on both toolchains, so it is spelled here rather than read: a
    // report whose message depended on the compiler version would be a claim the
    // toolchain half-decides. An unrecognised name still falls back to the callee.
    let tail = path_tail(name);
    match tail {
        "panic_default_msg" => "explicit panic",
        "unreachable_default_msg" => "internal error: entered unreachable code",
        "todo_default_msg" => "not yet implemented",
        "unimplemented_default_msg" => "not implemented",
        _ => tail,
    }
    .to_string()
}

/// The string pieces of the promoted constant a `const <…>::promoted[N]` operand
/// names, reconciling the use-site spelling with the definition's.
///
/// rustc prints a promoted constant's *definition* and its *use* with different
/// paths on the MSRV (1.85): a `panic!` inside a trait default body defines
/// `const a::Custom::into_iter::promoted[0]` but uses
/// `const <Self as range_shim::a::Custom>::into_iter::promoted[0]`. An exact
/// lookup misses, so the `Arguments::new_const` call is reported unmodelled and a
/// function that only panics comes back `incomplete` instead of refuted -- an
/// MSRV-only failure that current stable hides (it prints a plain `from_str`).
///
/// The two names share the `::promoted[N]` tail, and the owner before it is the
/// same trait or item. A suffix match on the whole name is not enough
/// (`a::Custom::into_iter::promoted[0]` is not a suffix of the use), so the tail
/// is stripped and the *owner* paths compared: the use's owner is its `<T as
/// Trait>` projection when it has one (`range_shim::a::Custom`), else the whole
/// qualifier, and a definition whose owner is a `::`-aligned suffix of it
/// (`a::Custom`) is the one the use names. Comparing owners rather than the last
/// segment is what keeps two sibling traits of the same method (`a::Custom` and
/// `b::Custom`, each with its own `into_iter`) from answering for one another.
/// Only `promoted[…]` names are reconciled -- an ordinary `const NAME` keeps the
/// exact-match rule, because a name that does not resolve exactly is a name this
/// model does not hold.
pub(super) fn lookup_promoted(
    promoted: &BTreeMap<String, Vec<String>>,
    use_name: &str,
) -> Option<Vec<String>> {
    if let Some(v) = promoted.get(use_name) {
        return Some(v.clone());
    }
    // `qualifier::promoted[N]` -> `(qualifier, "promoted[N]")`.
    let (use_qual, use_tail) = use_name.rsplit_once("::")?;
    if !use_tail.starts_with("promoted[") {
        return None;
    }
    let use_owner = call_trait_path(use_name).unwrap_or_else(|| use_qual.to_string());
    // The *method* segment the use names: the last `::` component of its
    // qualifier. A trait default's promoted constant is spelled
    // `<Self as Trait>::method::promoted[N]`, so the method is the piece that
    // distinguishes two defaults on the same trait.
    let use_method = use_qual.rsplit_once("::").map(|(_, m)| m).unwrap_or(use_qual);
    let mut found: Option<Vec<String>> = None;
    for (def, pieces) in promoted {
        let Some((def_qual, def_tail)) = def.rsplit_once("::") else { continue };
        if def_tail != use_tail {
            continue;
        }
        // The definition's owner is its qualifier minus the method/item segment.
        let (def_owner, def_method) = match def_qual.rsplit_once("::") {
            Some((o, m)) => (o, m),
            None => (def_qual, def_qual),
        };
        // The *method* must match too. `Custom::aaa::promoted[0]` and
        // `Custom::zzz::promoted[0]` share an owner and a promotion index, so a
        // lookup that compared only those returned the first method's message for
        // the second method's panic -- a report naming a line the caller never ran.
        if def_method != use_method {
            continue;
        }
        if use_owner == def_owner || crate::mir::spec::is_path_suffix(&use_owner, def_owner) {
            // Two definitions still match: refuse rather than pick one, because
            // either could be the one the use names.
            if found.is_some() {
                return None;
            }
            found = Some(pieces.clone());
        }
    }
    found
}

/// Whether `name` is a call the `core::fmt` model answers, and the model's
/// `Result` for it.
///
/// Edition 2024 builds a `panic!`/`assert!` message out of `core::fmt` calls
/// rather than a single literal, so a panic's message has to be *recovered* from
/// the chain rather than read off one operand. The chain is small and fixed:
///
/// * `core::fmt::rt::Argument::<'_>::new_display::<T>(&v)` -- wraps one argument
///   for display. Its payload is the argument's *value*, which this model does
///   not need (the message keeps the `{}` placeholder), so it is a no-op.
/// * `Arguments::<'_>::from_str(const "…")` -- the whole message is one literal.
/// * `Arguments::<'_>::new_const::<N>(&PIECES)` -- `N` literal pieces and no
///   arguments.
/// * `Arguments::<'_>::new_v1::<P, A>(&PIECES, &ARGS)` -- `P` pieces and `A`
///   arguments, which render as the pieces joined by `{}`.
/// * `Arguments::<'_>::new::<LEN, A>(const b"…", &ARGS)` -- the newer spelling
///   with the template in one byte string.
/// * `std::rt::panic_fmt(args)` -- the diverging consumer; its message is
///   whatever the `Arguments` local holds.
///
/// Anything not on this list returns `None`, so a `core::fmt` call this model
/// does not know stays "unmodelled" rather than becoming a wrong message.
///
/// The placeholder count is the *argument* count, which is why the pieces are
/// joined by the consuming call and not by the builder: see
/// [`crate::mir::parse::join_format_pieces`].
pub(super) fn try_fmt_call(
    name: &str,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
    dest_ty: Option<&Ty>,
) -> Option<Result<(), String>> {
    use crate::mir::parse::{decode_format_template, join_format_pieces};
    // The `Arguments`-building calls are printed *unqualified*
    // (`Arguments::<'_>::new_const::<1>`), so a name cannot tell them from a local
    // item of the same name. The destination's *type* can: `new_const`/`new_v1`/
    // `new`/`from_str` all return `core::fmt::Arguments<'_>`, and no other call
    // does. That is what this guard keys on -- a local function named `new` whose
    // destination is not an `Arguments` is left to its own body, and a call this
    // model does not know stays "unmodelled" rather than becoming a wrong message.
    let makes_args = dest_ty.is_some_and(|t| match t {
        Ty::Other(s) => s.contains("fmt::Arguments"),
        _ => false,
    });
    // The `rt::Argument` wrappers are printed qualified (`core::fmt::rt::Argument`),
    // so their own guard is on the name. A user item cannot be spelled in someone
    // else's crate, so a name with one of these prefixes is `core`'s -- and a local
    // `Argument` is answered by its body in the same dump first.
    let qualified = ["std::fmt::", "core::fmt::"]
        .iter()
        .any(|p| name.starts_with(p) || name.contains(&format!("::{p}")));
    if !makes_args && !qualified {
        return None;
    }
    // The pieces an operand names: either a promoted `const NAME::promoted[0]`
    // (recorded on the local it was assigned to) or a local that already carries
    // them.
    let pieces_of = |env: &Env, o: &Operand| -> Option<Vec<String>> {
        match o {
            Operand::Const(Const::Other(n)) => lookup_promoted(&env.promoted, n),
            Operand::Copy(p) | Operand::Move(p) if p.proj.is_empty() => {
                env.piece_sets.get(&p.local).cloned()
            }
            _ => None,
        }
    };
    let tail = path_tail(name);
    // There is deliberately no arm for `panic_fmt` / `panic_nounwind_fmt` here.
    // Those are the *consumers* of the `Arguments` chain, and they return `!`, so
    // the executor reaches them as a diverging call (see `Divergence`) before this
    // function is ever consulted -- `try_fmt_call` is called only on the
    // non-diverging path. The message is recovered from the `Arguments` local's
    // string store by `panic_message` instead. A branch that recorded the message
    // here would be dead code; it was, and the review caught it.
    if tail == "from_str" {
        // `Arguments::from_str("literal")`: the message is the literal itself.
        let lit = args.iter().find_map(|a| match a {
            Operand::Const(Const::Str(s)) => Some(s.clone()),
            _ => None,
        })?;
        env.strs.insert(dest.local, lit);
        return Some(Ok(()));
    }
    if tail == "new_const" {
        // `new_const::<P>(&PIECES)`: `P` literal pieces and no arguments, so the
        // pieces are the message as they stand.
        let pieces = args.iter().find_map(|a| pieces_of(env, a))?;
        env.strs.insert(dest.local, join_format_pieces(&pieces, 0));
        return Some(Ok(()));
    }
    if tail == "new_v1" {
        // `new_v1::<P, A>(&PIECES, &ARGS)`: `P` pieces and `A` arguments. The
        // argument count is what says how many placeholders the message has, so it
        // is read from the generic list rather than guessed from the pieces.
        let pieces = args.iter().find_map(|a| pieces_of(env, a))?;
        let n = generic_arg(name, 1)?;
        env.strs.insert(dest.local, join_format_pieces(&pieces, n));
        return Some(Ok(()));
    }
    if tail == "new" {
        // `Arguments::new::<LEN, A>(const b"…", &ARGS)`: the template is one byte
        // string, decoded to pieces. It can be a direct operand or -- as stable
        // prints it -- a local it was assigned to first.
        let bytes = args.iter().find_map(|a| match a {
            Operand::Const(Const::Bytes(b)) => Some(b.clone()),
            Operand::Copy(p) | Operand::Move(p) if p.proj.is_empty() => {
                env.tmpl_bytes.get(&p.local).cloned()
            }
            _ => None,
        })?;
        let pieces = decode_format_template(&bytes)?;
        let n = generic_arg(name, 1)?;
        env.strs.insert(dest.local, join_format_pieces(&pieces, n));
        return Some(Ok(()));
    }
    // `rt::Argument::<'_>::new_display::<T>(&v)` and its siblings wrap one
    // argument; the message keeps the placeholder, so the wrapper is a no-op. The
    // destination stays a non-string local, which is what it is.
    if name.contains("core::fmt::rt::Argument") && tail.starts_with("new_") {
        env.set(dest, Val::Unknown);
        return Some(Ok(()));
    }
    None
}
