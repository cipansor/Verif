//! `Option`, `Result`, `ControlFlow` and `Ordering`: calls answered from a tag and its payloads.

use crate::mir::exec::callee::{CalleeEnv, call_type};
use crate::mir::exec::drop_glue::has_drop_glue;
use crate::mir::exec::element::ElemId;
use crate::mir::exec::env::Env;
use crate::mir::exec::obligation::{Obligation, ObligationKind, find_obligation};
use crate::mir::exec::rvalue::operand;
use crate::mir::exec::types::operand_ty;
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{MirFn, MirProgram, Operand, Place, Ty};
use crate::mir::{intrinsics, spec};
use crate::smt;
use crate::smt::{Pred, Var};

/// Answer a modelled `Option`/`Result` method from the receiver's tag and payload.
///
/// These are the first modelled calls that read an *enum* rather than a bit-vector
/// operand. `unwrap`/`unwrap_or` return the payload (or a default), the two
/// predicates return a `bool` about the tag. The receiver is `self` for the value
/// methods and `&self` for the predicates, so it is followed through a reference
/// exactly as the ASCII tests are -- `_2 = &_1; is_some(move _2)` must read `_1`'s
/// tag, and the `&Option` local has no bit-vector meaning of its own.
///
/// # The two families are one shape
///
/// `Option` and `Result` differ only in *which* variant carries the payload and in
/// the tag the predicates test: `Option` puts the payload on `Some` (tag
/// [`intrinsics::SOME_TAG`]) and `is_some` tests that tag, `Result` puts it on `Ok`
/// (tag [`intrinsics::OK_TAG`]) and `is_ok` tests *that* tag. The method name says
/// which, so one arm answers both: the payload variant is `Some` for an `Option`
/// method and `Ok` for a `Result` one, read off `name`.
///
/// # What is read, and what is refused
///
/// The tag and payload come from the environment's `discriminants`/`payloads`
/// stores, which the model's own `checked_*` family writes (`checked_add` on a
/// `u8` writes the tag and payload of an `Option<u8>`) and which a `Option`/
/// `Result` argument a contract bound also fills. A receiver whose enum state is
/// *not* in those stores -- a `Vec::pop` result, an enum a body built by hand -- is
/// refused rather than guessed: reading a fresh variable would be a wrong value,
/// not a weaker proof.
///
/// # The tag's width
///
/// A `checked_*` tag is a term at the *operand's* width (`ite(fails, 0, 1)` at
/// `w`), and a contract-bound enum argument's tag is seeded at its discriminants'
/// width. Both are recorded, so the comparison against the variant constants is
/// made at the width the tag was actually built at; reading it at the dump's
/// `isize` would widen a two-bit tag to 64 and the `switchInt` would compare the
/// wrong word. This is the same width rule `Rvalue::Discriminant` uses, and it is
/// deliberately read the same way so the two cannot disagree.
#[allow(clippy::too_many_arguments)]
pub(crate) fn enum_method(
    name: &str,
    kind: intrinsics::OptionMethod,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
    path: Pred,
    pins: &[(u32, u64)],
    cur: &MirFn,
    prog: &MirProgram,
    callees: &CalleeEnv<'_>,
) -> Result<Vec<Obligation>, String> {
    use intrinsics::OptionMethod;
    let receiver = args.first().ok_or_else(|| format!("`{name}` has no receiver"))?;
    let p = match receiver {
        Operand::Copy(p) | Operand::Move(p) => p,
        Operand::Const(_) => return Err(format!("unmodelled argument to `{name}`")),
    };
    // `&self` for the predicates, `self` for the rest; `pointee` follows the
    // reference either way and is a no-op for a by-value receiver.
    let opt = env.pointee(p);
    let Some(tag) = env.discriminants.get(&opt.local).copied() else {
        return Err(format!("`{name}` on a receiver whose enum state is not modelled"));
    };
    let Val::Sym(tag, _) = tag else {
        return Err(format!("`{name}` on a receiver whose tag is not a value"));
    };
    // `Result`'s payload is on `Ok` (tag 0), `Option`'s on `Some` (tag 1).
    let payload_variant =
        if intrinsics::names_result_impl(name) { intrinsics::OK_TAG } else { intrinsics::SOME_TAG };
    // `unwrap_or` on a `Result` is *total* only if destroying the error value on
    // the `Err` branch cannot be observed. The model checks only that the payload
    // and the default are scalar values, and Rust destroys `E` inside `unwrap_or`,
    // so an error type with a panicking destructor would make the call panic while
    // the model reports no obligation -- a false proof. The error type is read from
    // the receiver's own type (`Result<T, E>`), and a type whose glue this tool
    // cannot establish is refused rather than assumed harmless.
    //
    // `unwrap_or_default` consumes the same receiver and destroys the same error on
    // the `Err` branch, so it is guarded identically -- excluding it was a false
    // proof for a `Result<u8, Boom>` whose `Boom` destructor panics.
    if let OptionMethod::UnwrapOr | OptionMethod::UnwrapOrDefault = kind {
        if intrinsics::names_result_impl(name) {
            if let Some(err) = receiver_error_type(cur, &opt) {
                match has_drop_glue(prog, callees.structs(), &err) {
                    Ok(false) => {}
                    Ok(true) => {
                        return Err(format!(
                            "`{name}` destroys an error value whose destructor is not modelled"
                        ));
                    }
                    Err(e) => return Err(format!("`{name}`: {e}")),
                }
            }
        }
    }
    // The `Option`↔`Result` conversions move one payload into the result and
    // *drop* the other, so a type whose destructor this tool cannot establish is
    // refused rather than assumed harmless -- the same reasoning as `unwrap_or`'s
    // error check. Each reads the type that gets dropped: `ok_or`'s argument, the
    // `Err` payload of `ok()`, the `Ok` payload of `err()`.
    let dropped_ty = match kind {
        OptionMethod::OkOr => args.get(1).and_then(|a| operand_ty(cur, a)),
        OptionMethod::Ok => receiver_error_type(cur, &opt),
        OptionMethod::Err => receiver_ok_type(cur, &opt),
        OptionMethod::And => receiver_some_type(cur, &opt),
        OptionMethod::Or => receiver_some_type(cur, &opt),
        _ => None,
    };
    if matches!(
        kind,
        OptionMethod::OkOr
            | OptionMethod::Ok
            | OptionMethod::Err
            | OptionMethod::And
            | OptionMethod::Or
    ) {
        if let Some(ty) = dropped_ty {
            match has_drop_glue(prog, callees.structs(), &ty) {
                Ok(false) => {}
                Ok(true) => {
                    return Err(format!(
                        "`{name}` destroys a value whose destructor is not modelled"
                    ));
                }
                Err(e) => return Err(format!("`{name}`: {e}")),
            }
        }
    }
    // The tag's width: the seeded/enum width where there is one, else the
    // payload's, exactly as `Rvalue::Discriminant` reads it.
    let tag_w = env.tag_width(opt.local).or_else(|| env.option_width(opt.local)).unwrap_or(64);
    let tag = smt::truncate(tag, tag_w);
    Ok(match kind {
        // `is_some`/`is_ok` is `tag == success`, `is_none`/`is_err` is
        // `tag == failure`. The destination is a `bool`, so the result is a
        // predicate and not a one-bit word -- the `if` that consumes it reads a
        // predicate.
        OptionMethod::IsSuccess => {
            env.set(dest, Val::Bool(smt::eq_const(tag, payload_variant)));
            Vec::new()
        }
        OptionMethod::IsFailure => {
            env.set(dest, Val::Bool(smt::eq_const(tag, 1 - payload_variant)));
            Vec::new()
        }
        // `Option::ok_or(err)` and `Result::ok()`/`err()` convert between the two
        // enums. `ok_or`/`ok` reinterpret the receiver's tag (`Ok` and `Some` are
        // discriminants 0 and 1, so `1 - tag`); `err` keeps it, because `Err` is
        // already the payload-carrying variant of a `Result` and `Some` of an
        // `Option`. The payload a variant *carries* is recorded under the
        // discriminant rustc's `switchInt` selects, and the other variant's is
        // left unset -- the consuming `switchInt` only reads the payload in the
        // arm whose tag matched, so a read of the unset one never happens.
        OptionMethod::OkOr => {
            // The error argument is always present and always needed: it becomes
            // the result's `Err` payload (discriminant 1). `Some`'s payload
            // becomes the result's `Ok` payload (discriminant 0).
            let (err, err_sign) = match args.get(1).map(|d| operand(env, d)) {
                Some(Val::Sym(v, s)) => (v, s),
                Some(_) => return Err(format!("unmodelled argument to `{name}`")),
                None => return Err(format!("`{name}` has no error argument")),
            };
            let err_w = smt::bits(err);
            // The `Ok` payload exists only on the `Some` path. A receiver whose
            // tag is a *known* non-`Some` discriminant (`None::<u8>.ok_or(e)`)
            // cannot reach the `Ok` result on this path, so the payload is left
            // *unbound* rather than refused -- exactly as a `None` construction
            // leaves it. A symbolic or `Some` tag still requires the payload:
            // binding a fabricated value there would be a value the receiver never
            // holds.
            let ok_payload = match env.payloads.get(&(opt.local, intrinsics::SOME_TAG)).copied() {
                Some((Val::Sym(ok, ok_sign), ok_w)) => Some((ok, ok_sign, ok_w)),
                Some(_) => {
                    return Err(format!("`{name}` on a receiver whose payload is not modelled"));
                }
                None => match smt::evaluate(tag, |_| None) {
                    Some(v) if v != intrinsics::SOME_TAG => None,
                    _ => {
                        return Err(format!(
                            "`{name}` on a receiver whose payload is not modelled"
                        ));
                    }
                },
            };
            let result_tag = smt::truncate(smt::sub(smt::word(1, tag_w), tag), tag_w);
            env.set_discriminant(dest.local, Val::Sym(result_tag, Sign::Unsigned));
            if let Some((ok, ok_sign, ok_w)) = ok_payload {
                env.set_payload(dest.local, intrinsics::OK_TAG, Val::Sym(ok, ok_sign), ok_w);
            }
            env.set_payload(dest.local, 1, Val::Sym(err, err_sign), err_w);
            Vec::new()
        }
        OptionMethod::Ok | OptionMethod::Err => {
            // `ok()` moves the `Ok` payload onto `Some`; `err()` moves the `Err`
            // payload onto `Some`. Both results are `Option`s, whose payload
            // variant is `Some`.
            let src = match kind {
                OptionMethod::Ok => intrinsics::OK_TAG,
                _ => 1 - intrinsics::OK_TAG,
            };
            // The source variant has no payload on this path (`Err::<u8,u8>(e).ok()`
            // reaches the `Ok` result on no path). Sound to leave unbound only when
            // the tag is a *known* other discriminant; a symbolic tag still requires
            // the payload.
            let payload = match env.payloads.get(&(opt.local, src)).copied() {
                Some((Val::Sym(payload, sign), pw)) => Some((payload, sign, pw)),
                Some(_) => {
                    return Err(format!("`{name}` on a receiver whose payload is not modelled"));
                }
                None => match smt::evaluate(tag, |_| None) {
                    Some(v) if v != src => None,
                    _ => {
                        return Err(format!(
                            "`{name}` on a receiver whose payload is not modelled"
                        ));
                    }
                },
            };
            let result_tag = match kind {
                // `Ok`(0) -> `Some`(1), `Err`(1) -> `None`(0): `1 - tag`.
                OptionMethod::Ok => smt::truncate(smt::sub(smt::word(1, tag_w), tag), tag_w),
                // `err()` keeps the tag: `Err` is the `Option::Some` result.
                _ => tag,
            };
            env.set_discriminant(dest.local, Val::Sym(result_tag, Sign::Unsigned));
            if let Some((payload, sign, pw)) = payload {
                env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(payload, sign), pw);
            }
            Vec::new()
        }
        OptionMethod::Or | OptionMethod::And => {
            // `or`/`and` take a second `Option` of the same type and return one of
            // the two by the receiver's tag:
            //   `or`:  `Some` -> the receiver, `None` -> `other`
            //   `and`: `Some` -> `other`,    `None` -> the receiver (`None`)
            // The result's tag is an `ite` on the receiver's tag, and *both*
            // payloads are carried unconditionally -- each is read only on the path
            // whose tag selects it, so a path that does not select a payload never
            // reads it. That is what makes the shape total and lossless: no branch
            // of the `switchInt` that consumes the result finds an unbound payload.
            // The receiver's own payload, and the argument's tag/payload. The
            // argument is an `Option` by value, so its parts live on its local.
            //
            // A payload is required only when the operand can be `Some` on some
            // path. A *constructed* `None` records no payload; when its tag is a
            // known non-`Some` discriminant the payload is absent and irrelevant,
            // exactly as the `ok`/`err` conversions handle it. A symbolic tag
            // still requires the payload, because a fabricated value there would
            // be one the operand never holds.
            let arg_opt = match args.get(1).and_then(|d| match d {
                Operand::Copy(p) | Operand::Move(p) => Some(env.pointee(p)),
                _ => None,
            }) {
                Some(a) => a,
                None => return Err(format!("`{name}` on an argument that is not a place")),
            };
            let Some(Val::Sym(arg_tag, _)) = env.discriminants.get(&arg_opt.local).copied() else {
                return Err(format!("`{name}` on an argument whose enum state is not modelled"));
            };
            let recv_payload =
                payload_if_some(env, opt.local, tag, payload_variant, "a receiver", name)?;
            let arg_payload =
                payload_if_some(env, arg_opt.local, arg_tag, payload_variant, "an argument", name)?;
            // The two tags can come from *different* origins -- a seeded enum
            // argument's tag is one bit (`bind_enum`), a `checked_*` result's tag
            // is the operand's width -- so they are normalised to a common width
            // before the `ite`, or the branches mismatch and the query is refused
            // as ill-formed.
            let common_w = smt::bits(tag).max(smt::bits(arg_tag));
            let tag = smt::truncate(tag, common_w);
            let arg_tag = smt::truncate(arg_tag, common_w);
            let is_some = smt::eq_const(tag, payload_variant);
            let (result_tag, result_payload) = match kind {
                // `or` is `Option<T>` on both sides, so the two payloads have the
                // same type: the receiver's on `Some`, the argument's on `None`. An
                // absent payload (a known `None` operand) needs no `ite` -- the
                // other operand is the whole result.
                OptionMethod::Or => {
                    let payload = match (recv_payload, arg_payload) {
                        (Some((r, rs, rw)), Some((a, _, _))) => {
                            Some((smt::ite(is_some, r, a), rs, rw))
                        }
                        (Some((r, rs, rw)), None) => Some((r, rs, rw)),
                        (None, Some((a, as_, aw))) => Some((a, as_, aw)),
                        (None, None) => None,
                    };
                    (smt::ite(is_some, tag, arg_tag), payload)
                }
                // `and` is `Option<T>::and<U> -> Option<U>`: on `Some` the result is
                // the *argument* (`Option<U>`), and on `None` it is `None`, whose
                // payload is never read. So the result's payload is the argument's
                // unconditionally -- `ite`-ing it with the receiver's `T` payload
                // would demand equal widths for two unrelated types.
                _ => (smt::ite(is_some, arg_tag, tag), arg_payload),
            };
            env.set_discriminant(dest.local, Val::Sym(result_tag, Sign::Unsigned));
            if let Some((payload, sign, w)) = result_payload {
                env.set_payload(dest.local, payload_variant, Val::Sym(payload, sign), w);
            }
            // Carry the selected reference's *element identity*, *compositionally*.
            // `slice::first`/`get` produce an `Option<&T>` whose payload names a
            // slice element through `slice_elem_ref`, and a later `*` deref reads
            // it. Each combinator builds a node over its operands' own identities
            // rather than reading a leaf, so a chain composes:
            //
            //   `or`:  result = `is_some ? recv : arg`
            //   `and`: result = `is_some ? arg : recv`
            //
            // A missing operand identity is substituted only when that operand
            // cannot be the one selected -- the receiver's tag proves it. Reading a
            // missing identity as the *other* operand's on a path that could select
            // it was the false proof (`a.first().or(b.first()).or(c.first())` took
            // `c`'s element); a symbolic tag with a missing operand identity is
            // therefore left unset, which makes the deref unknown rather than wrong.
            env.slice_elem_ref.remove(&dest.local);
            let cond = smt::eq_const(tag, payload_variant);
            let r = env.slice_elem_ref.get(&opt.local).cloned();
            let a = env.slice_elem_ref.get(&arg_opt.local).cloned();
            let is_and = matches!(kind, OptionMethod::And);
            let composed = if is_and {
                // `Option<T>::and<U>` returns `Some(arg)` on a `Some` receiver and
                // `None` otherwise, so the *result's* element -- read only on the
                // `Some` path -- is always the argument's. The receiver's element is
                // never the result, and its type may differ (`Option<&u8>` receiver,
                // `Option<&u16>` argument), so a `Select` over both would demand
                // equal widths for unrelated types and mark the query ill-formed.
                // Carrying the argument identity alone is both exact and
                // width-safe.
                a
            } else {
                // `Some(v)` when the receiver's tag is a known discriminant, so the
                // `is_some` test is decided and one operand is provably not selected.
                let known_tag = smt::evaluate(tag, |_| None);
                // Whether the receiver is selected: `or` selects it on `Some`.
                let recv_selected_known = known_tag.map(|v| v == payload_variant);
                match (r, a) {
                    (Some(r), Some(a)) => Some(ElemId::Select(cond, Box::new(r), Box::new(a))),
                    // The receiver's identity is missing: usable only when the tag
                    // says the receiver is not the selected operand.
                    (None, Some(a)) => match recv_selected_known {
                        Some(false) => Some(a),
                        _ => None,
                    },
                    // The argument's identity is missing: usable only when the tag
                    // says the receiver *is* the selected operand.
                    (Some(r), None) => match recv_selected_known {
                        Some(true) => Some(r),
                        _ => None,
                    },
                    (None, None) => None,
                }
            };
            if let Some(id) = composed {
                env.slice_elem_ref.insert(dest.local, id);
            }
            Vec::new()
        }
        // `Option<&T>::copied()`/`cloned()`: the value the payload reference
        // addresses, with the receiver's tag unchanged. The model stores a `&T`
        // payload as the value it addresses, so the result's payload *is* the
        // receiver's -- `v.first().copied()` and `*v.first().unwrap()` name one
        // word. Only the tag passes through; the element identity is dropped,
        // because the result is a value, not a reference, so a later `*` on it is
        // not a modelled read. A receiver with no payload on some path is refused
        // (the same rule `or`/`and` apply), because the copied value would be one
        // the receiver never holds.
        OptionMethod::Copied => {
            let payload =
                payload_if_some(env, opt.local, tag, payload_variant, "a receiver", name)?;
            env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
            if let Some((payload, sign, w)) = payload {
                env.set_payload(dest.local, payload_variant, Val::Sym(payload, sign), w);
            }
            Vec::new()
        }
        // `unwrap`/`unwrap_or` read the payload, which `checked_*` recorded
        // *unconditionally* -- it is only ever read on a path whose tag is the
        // success variant, which rustc guarantees by emitting the downcast
        // projection only inside that arm. So the payload is written without a
        // guard here; the tag's `switchInt` is what keeps a failure path from
        // reaching this read.
        OptionMethod::Unwrap
        | OptionMethod::Expect
        | OptionMethod::UnwrapOr
        | OptionMethod::UnwrapOrDefault => {
            let Some((Val::Sym(payload, sign), _)) =
                env.payloads.get(&(opt.local, payload_variant)).copied()
            else {
                return Err(format!("`{name}` on a receiver whose payload is not modelled"));
            };
            let value = match kind {
                OptionMethod::UnwrapOr => {
                    // `unwrap_or(default)`: the payload on the success variant, the
                    // default on the failure one. The default is the second argument
                    // (`Option::unwrap_or(self, default)`), so a failure receiver
                    // yields it and the method is *total* -- no panic obligation.
                    let default = match args.get(1) {
                        Some(d) => match operand(env, d) {
                            Val::Sym(v, _) => v,
                            _ => return Err(format!("unmodelled default argument to `{name}`")),
                        },
                        None => return Err(format!("`{name}` has no default argument")),
                    };
                    smt::ite(smt::eq_const(tag, payload_variant), payload, default)
                }
                OptionMethod::UnwrapOrDefault => {
                    // `unwrap_or_default()`: the payload on the success variant,
                    // `T::default()` on the failure one. For every scalar payload
                    // this tool models, `Default` is the zero of the payload's own
                    // width -- `0u8`, `0i32`, `false` -- so the default is that
                    // word, not a fresh input. The width is the payload's own (not
                    // the destination's, which is the same type here but a
                    // different local), and a payload with no bit width (a struct)
                    // is refused rather than given a zero it may not have.
                    let w = payload.width();
                    if w == 0 {
                        return Err(format!(
                            "`{name}` on a payload whose default value is not modelled"
                        ));
                    }
                    let default = smt::word(0, w);
                    smt::ite(smt::eq_const(tag, payload_variant), payload, default)
                }
                _ => payload,
            };
            env.set(dest, Val::Sym(value, sign));
            if matches!(kind, OptionMethod::Unwrap | OptionMethod::Expect) {
                // If the payload was a reference to a slice element
                // (`slice::first`/`get` produce `Option<&T>`), the element the
                // reference names travels with the payload, so `*_2` on the
                // destination reads the slice's own element. `unwrap`/`expect`
                // panic on the failure variant, so the payload here is always the
                // `Some` element -- no path reaches the deref without it. The
                // identity may be conditional (a chain of `or`/`and`), and it
                // travels as-is.
                if let Some(e) = env.slice_elem_ref.get(&opt.local).cloned() {
                    env.slice_elem_ref.insert(dest.local, e);
                }
                // `unwrap`/`expect` **panic** on the failure variant. The failure
                // is `tag == failure`, a reachable-failure obligation of the same
                // polarity as a rustc-inserted `assert`: the call is safe exactly
                // where `path ∧ tag == failure` is unsatisfiable. `unwrap_or` has
                // no such obligation -- it is total.
                return Ok(vec![Obligation {
                    kind: ObligationKind::Panic {
                        message: if payload_variant == intrinsics::OK_TAG {
                            format!("`{name}` on an `Err` value")
                        } else {
                            format!("`{name}` on a `None` value")
                        },
                    },
                    verdict: find_obligation(
                        smt::and(path, smt::eq_const(tag, 1 - payload_variant)),
                        pins,
                    ),
                }]);
            }
            Vec::new()
        }
    })
}

/// Answer `Try::branch`, the first call of the `?` desugaring.
///
/// `expr?` is `<T as Try>::branch(expr)`, producing a
/// `ControlFlow<Residual, T>`. `branch` *is* `Continue(expr)` on the success
/// variant and `Break(residual)` on the failure one, so the model writes the
/// `ControlFlow`'s tag and both payloads into the destination's stores and lets
/// the `switchInt` on `discriminant(_)` -- and the `(_ as Continue).0` /
/// `(_ as Break).0` downcasts -- decide:
///
/// * tag `Continue` ([`intrinsics::CONTINUE_TAG`]) on the receiver's success
///   variant, carrying the success payload, which is what the `?` *yields*;
/// * tag `Break` ([`intrinsics::BREAK_TAG`]) on the receiver's failure variant,
///   carrying the *error value*. The residual the desugaring builds from it is
///   always `Err(e)` (for a `Result`) or `None` (for an `Option`) -- `branch`
///   only breaks on failure -- so the residual's own tag is fixed by the receiver
///   type and does not have to be stored. [`from_residual`] re-wraps the error
///   under the return enum's numbering.
///
/// The receiver is a `Result` or an `Option` (the two the desugaring's `Try`
/// impls are modelled for), so the success variant is `Ok` (tag 0) or `Some`
/// (tag 1), and the failure variant is the other. A receiver whose enum state is
/// not modelled is refused rather than given an invented tag.
pub(crate) fn try_branch(
    name: &str,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
) -> Result<(), String> {
    let receiver = args.first().ok_or_else(|| format!("`{name}` has no receiver"))?;
    let p = match receiver {
        Operand::Copy(p) | Operand::Move(p) => p,
        Operand::Const(_) => return Err(format!("unmodelled argument to `{name}`")),
    };
    let opt = env.pointee(p);
    // The receiver's type: `Result` or `Option`, read from the call's self type
    // (`<Result<u8, u8> as Try>::branch` -> `Result`). Only these two have a
    // modelled `Try`.
    let (is_result, success_disc) = match call_type(name).as_deref() {
        Some(t) if t.starts_with("Result") => (true, intrinsics::OK_TAG),
        Some(t) if t.starts_with("Option") => (false, intrinsics::SOME_TAG),
        _ => return Err(format!("`{name}` is not a modelled `Try`")),
    };
    let Some(Val::Sym(tag, _)) = env.discriminants.get(&opt.local).copied() else {
        return Err(format!("`{name}` on a receiver whose enum state is not modelled"));
    };
    let tag_w = env.tag_width(opt.local).or_else(|| env.option_width(opt.local)).unwrap_or(64);
    let tag = smt::truncate(tag, tag_w);
    let is_success = smt::eq_const(tag, success_disc);
    // The success value: the payload on the receiver's success variant. A receiver
    // whose tag is a *known* non-success discriminant cannot reach the `Continue`
    // arm, so leaving it unbound is exact (the read never happens on that path); a
    // symbolic or success tag still needs it.
    let success_payload = match env.payloads.get(&(opt.local, success_disc)).copied() {
        Some((Val::Sym(v, s), w)) => Some((v, s, w)),
        Some(_) => return Err(format!("`{name}` on a receiver whose payload is not modelled")),
        None => match smt::evaluate(tag, |_| None) {
            Some(v) if v != success_disc => None,
            _ => return Err(format!("`{name}` on a receiver whose payload is not modelled")),
        },
    };
    // The `ControlFlow`'s tag: `Continue` iff the receiver is on its success
    // variant, `Break` otherwise. The arm constants are small, so the word is the
    // tag's own width -- the same width `discriminant(_)` will read it back at.
    let cf_tag = smt::ite(
        is_success,
        smt::word(intrinsics::CONTINUE_TAG, tag_w),
        smt::word(intrinsics::BREAK_TAG, tag_w),
    );
    env.set_discriminant(dest.local, Val::Sym(cf_tag, Sign::Unsigned));
    if let Some((v, s, w)) = success_payload {
        env.set_payload(dest.local, intrinsics::CONTINUE_TAG, Val::Sym(v, s), w);
    }
    // The `Break` payload is the error value, which `from_residual` re-wraps. It is
    // read off the receiver's failure variant; a receiver that cannot reach the
    // failure path leaves it unbound, and the `from_residual` call refuses if that
    // arm is actually taken. An `Option`'s `None` carries no payload.
    if is_result {
        if let Some((Val::Sym(v, s), w)) = env.payloads.get(&(opt.local, 1)).copied() {
            env.set_payload(dest.local, intrinsics::BREAK_TAG, Val::Sym(v, s), w);
        }
    }
    Ok(())
}

/// Answer `FromResidual::from_residual`, the second call of the `?` desugaring.
///
/// On the `Break` arm the residual (the error value `branch` recorded) is
/// converted back into the function's return enum: `Result::Err(e)` for a `Result`
/// return, `Option::None` for an `Option` return. The return type is read from the
/// call's own self type (`<Result<u8, u8> as FromResidual<…>>::from_residual`), so
/// the destination's tag is the failure variant's -- `Err` (1) for a `Result`,
/// `None` (0) for an `Option` -- and the error value, when there is one, becomes
/// the `Err` payload. The destination is the function's return place, so this is
/// what the postcondition's `ret.is_err()` / `ret.Err` reads.
pub(crate) fn from_residual(
    name: &str,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
) -> Result<(), String> {
    // The return enum's kind, from the call's self type. `Result`'s residual
    // carries an error value; `Option`'s is the unit `None`.
    let is_result = match call_type(name).as_deref() {
        Some(t) if t.starts_with("Result") => true,
        Some(t) if t.starts_with("Option") => false,
        _ => return Err(format!("`{name}` is not a modelled `FromResidual`")),
    };
    let dest_w = env.tag_width(dest.local).unwrap_or(8);
    if !is_result {
        // `Option`'s `?` returns `None` early; the residual is the unit `None`.
        env.set_discriminant(dest.local, Val::Sym(smt::word(0, dest_w), Sign::Unsigned));
        return Ok(());
    }
    // `Result`'s `?` returns `Err(e)`; the residual argument (the `Break` payload
    // `branch` recorded, copied into a local) is the error value.
    let err = match args.first() {
        Some(Operand::Copy(p) | Operand::Move(p)) => operand(env, &Operand::Copy(env.pointee(p))),
        Some(Operand::Const(_)) | None => Val::Unknown,
    };
    env.set_discriminant(dest.local, Val::Sym(smt::word(1, dest_w), Sign::Unsigned));
    match err {
        Val::Sym(v, s) => env.set_payload(dest.local, 1, Val::Sym(v, s), smt::bits(v)),
        _ => return Err(format!("`{name}` on a residual whose payload is not modelled")),
    }
    Ok(())
}

/// Answer `Ord::cmp`, whose result is a `core::cmp::Ordering` enum.
///
/// The sibling of [`Intrinsic::MinMax`] -- the same trait-method spelling
/// (`<u8 as Ord>::cmp`) admitted by the same narrow rule -- and the first modelled
/// shape whose result is a *three-variant enum* rather than a value or an
/// `Option`. So the executor writes the destination's *discriminant* (and no
/// payload: `Ordering`'s variants are unit) rather than a value, and the
/// `switchInt` on `discriminant(_)` that follows decides.
///
/// A three-way comparison is the sign of `x - y`, so the tag is `Less` where
/// `x < y`, `Greater` where `x > y`, and `Equal` otherwise -- one `ite` over the
/// two comparisons the `PartialOrd` operators already build, at the operands'
/// common width and sign. The tag's width is `Ordering`'s own `i8` discriminant,
/// so the switch compares against the `-1`/`0`/`1` constants rustc prints (the
/// negative one as its eight-bit two's-complement pattern, which is why the tag
/// is built from the pattern and not through `word`, which refuses an
/// out-of-range value).
pub(crate) fn ord_cmp(
    name: &str,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
) -> Result<(), String> {
    use intrinsics::{Intrinsic, Outcome, PartialCmpKind};
    let (Some(a), Some(b)) = (args.first(), args.get(1)) else {
        return Err(format!("unmodelled arity for `{name}`"));
    };
    // Both operands are `&Self` (`&self` and `&other`), so the *referent* is the
    // value; a pointer has no bit-vector meaning, exactly as for the
    // `PartialEq`/`PartialOrd` comparisons. `pointee` follows the reference and is
    // a no-op for a by-value operand.
    let value = |env: &Env, op: &Operand| match op {
        Operand::Copy(p) | Operand::Move(p) => match env.get(&env.pointee(p)) {
            Val::Sym(v, s) => Some((v, s)),
            _ => None,
        },
        Operand::Const(_) => None,
    };
    let (Some((x, sx)), Some((y, _))) = (value(env, a), value(env, b)) else {
        return Err(format!("unmodelled argument to `{name}`"));
    };
    let w = smt::bits(x);
    // The sign is a refusal when it could not be read: ordering `i8::MIN`
    // unsigned would place it above every other value, a wrong ordering rather
    // than a weaker proof.
    let signed =
        sx.known().ok_or_else(|| format!("`{name}` on an operand whose sign is not modelled"))?;
    let bool_of = |kind: PartialCmpKind| -> Result<Pred, String> {
        match intrinsics::eval(Intrinsic::Cmp(kind), x, y, w, signed, w) {
            Some(Outcome::Bool(p)) => Ok(p),
            _ => Err(format!("`{name}` past what the model covers at {w} bits")),
        }
    };
    let lt = bool_of(PartialCmpKind::Lt)?;
    let gt = bool_of(PartialCmpKind::Gt)?;
    let tag_w = 8u8;
    let bits = |d: i64| (d as u64) & ((1u64 << tag_w) - 1);
    let tag = smt::ite(
        lt,
        smt::word(bits(intrinsics::ORDERING_LESS), tag_w),
        smt::ite(
            gt,
            smt::word(bits(intrinsics::ORDERING_GREATER), tag_w),
            smt::word(bits(intrinsics::ORDERING_EQUAL), tag_w),
        ),
    );
    env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
    Ok(())
}

/// The error type of a `Result<T, E>` receiver, for the drop-glue check.
///
/// The receiver's type is printed as `Result<u8, E>` (or with a path prefix), and
/// the error is the second top-level generic argument. A type that is not a
/// `Result`, or whose arguments cannot be split, yields `None` -- the caller then
/// does no glue check, which is the *unsound* direction only if the type really
/// were a `Result` with an unmodelled error, and the receiver reaching this arm is
/// already known to be a modelled `Result` (its tag and payload are in the store).
fn receiver_error_type(f: &MirFn, p: &Place) -> Option<Ty> {
    let Ty::Other(name) = f.ty_of(p.local)? else {
        return None;
    };
    if !name.starts_with("Result") && !name.contains("::Result") {
        return None;
    }
    let inner = spec::angle_inner(name)?;
    let args = crate::mir::parse::split_top_level(inner, ',');
    args.get(1).map(|e| Ty::parse(e.trim()))
}

/// The `T` of a `Result<T, E>` receiver's declared type, for the drop-glue check
/// on `Result::err()` (which drops the `Ok` payload).
fn receiver_ok_type(f: &MirFn, p: &Place) -> Option<Ty> {
    let Ty::Other(name) = f.ty_of(p.local)? else {
        return None;
    };
    if !name.starts_with("Result") && !name.contains("::Result") {
        return None;
    }
    let inner = spec::angle_inner(name)?;
    let args = crate::mir::parse::split_top_level(inner, ',');
    args.first().map(|t| Ty::parse(t.trim()))
}

/// The `T` of an `Option<T>` receiver's declared type, for the drop-glue check on
/// `Option::or`/`Option::and` (which drop one of the two payloads).
fn receiver_some_type(f: &MirFn, p: &Place) -> Option<Ty> {
    let Ty::Other(name) = f.ty_of(p.local)? else {
        return None;
    };
    if !name.starts_with("Option") && !name.contains("::Option") {
        return None;
    }
    let inner = spec::angle_inner(name)?;
    Some(Ty::parse(inner.trim()))
}

/// An operand's `Some` payload, or `None` when the operand's tag is a *known*
/// non-`Some` discriminant (a constructed `None`).
///
/// A payload is required only when the operand can be `Some` on some path. A
/// constructed `None` records no payload, and its absence is not a modelling
/// failure -- the result's tag is already known, so the missing payload is never
/// read. A *symbolic* tag still requires the payload: a fabricated value there
/// would be one the operand never holds, so the shape is refused.
///
/// `whose` names the operand ("a receiver"/"an argument") and `name` the method,
/// so the refusal names what could not be read.
fn payload_if_some(
    env: &Env,
    local: u32,
    tag: Var,
    payload_variant: u64,
    whose: &str,
    name: &str,
) -> Result<Option<(Var, Sign, u8)>, String> {
    match env.payloads.get(&(local, payload_variant)).copied() {
        Some((Val::Sym(payload, sign), w)) => Ok(Some((payload, sign, w))),
        Some(_) => Err(format!("`{name}` on {whose} whose payload is not a value")),
        None => match smt::evaluate(tag, |_| None) {
            // A known tag that is not the payload variant: the operand is `None`
            // on every path, so there is no payload to carry.
            Some(v) if v != payload_variant => Ok(None),
            // A symbolic tag, or a known `Some` tag with no payload recorded: the
            // payload may be read, so it must be modelled.
            _ => Err(format!("`{name}` on {whose} whose payload is not modelled")),
        },
    }
}
