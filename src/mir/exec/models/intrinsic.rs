//! Integer intrinsics: routing a call to `mir::intrinsics` and writing its outcome back.

use crate::mir::exec::callee::{
    CalleeEnv, call_trait_args, call_trait_path, call_type, local_impl_declares,
};
use crate::mir::exec::env::Env;
use crate::mir::exec::models::container::{box_method, mem_drop, string_method, vec_method};
use crate::mir::exec::models::enums::{enum_method, from_residual, ord_cmp, try_branch};
use crate::mir::exec::models::iter::{IterCall, slice_element, slice_iter};
use crate::mir::exec::models::range::range_method;
use crate::mir::exec::obligation::{Obligation, ObligationKind, find_obligation};
use crate::mir::exec::rvalue::operand;
use crate::mir::exec::types::{length_of, type_of_place, width_of};
use crate::mir::exec::value::{Sign, Val};
use crate::mir::intrinsics;
use crate::mir::intrinsics::Outcome;
use crate::mir::parse::{Const, MirFn, MirProgram, Operand, Place, Proj, Ty};
use crate::smt;
use crate::smt::Pred;

/// Whether a name is `core`'s own `Ord::min`/`Ord::max` for a primitive type.
///
/// These are one of the two modelled shapes whose dump spelling carries no `<impl`
/// -- a trait method names the trait, `<u8 as Ord>::min` -- so the executor's guard
/// has to admit them by name. (The other is a conversion; see [`convert`], which
/// checks its own name and types.) It admits only a *primitive* self type: a user
/// type cannot be `Ord`'s receiver here, so `<MyType as Ord>::min` is refused even
/// though `core` really does implement `Ord` for it. That is deliberate and it is
/// the conservative direction -- the model has no definition for a user type's
/// `min` anyway, and refusing it means a name that *could* be a local trait's is
/// never answered by the model. The trait path must be the standard library's
/// `Ord` (see [`intrinsics::names_ord_trait`]), so `m::Ord::min` and
/// `MyOrd::min` are both refused. See [`try_intrinsic`].
fn is_ord_callee(name: &str) -> bool {
    if !intrinsics::names_ord_trait(name) {
        return false;
    }
    let self_ty = call_type(name).unwrap_or_default();
    matches!(
        self_ty.as_str(),
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
    )
}

/// Whether a name is `core`'s own `PartialEq`/`PartialOrd` comparison for a
/// primitive type.
///
/// The comparison twin of [`is_ord_callee`]: `eq`/`ne`/`lt`/`le`/`gt`/`ge` are
/// trait methods, so their dump spelling carries no `<impl` -- `<u8 as
/// PartialEq>::eq` -- and the executor's guard has to admit them by name. The same
/// narrow rules apply: the trait path must be the standard library's (see
/// [`intrinsics::names_cmp_trait`]), and the self type must be a primitive, so a
/// user type's comparison is refused rather than read. A crate-root trait that
/// prints bare is closed by the caller's same-dump lookup, as for `Ord`.
fn is_cmp_callee(name: &str) -> bool {
    if !intrinsics::names_cmp_trait(name) {
        return false;
    }
    let self_ty = call_type(name).unwrap_or_default();
    matches!(
        self_ty.as_str(),
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
    )
}

/// Answer a widening conversion (`From::from`/`Into::into`), or report why not.
///
/// The two types come from the call's *name* (`<u16 as From<u8>>::from`), because
/// the model's whole content is that they differ; the single argument's declared
/// type would give the source twice. Both must be modelled integers, and the
/// destination must be at least as wide as the source: a real integer `From` only
/// widens, so anything else is not the method this model knows. A destination the
/// engine cannot hold is refused by `int_width` (`u128`/`i128`), which is the
/// honest answer rather than a truncated one.
///
/// The source's *signedness* comes from the name's source type, and is what the
/// model extends by; the argument's own `Val` sign is deliberately not consulted,
/// so the value and the extension cannot be read from different places and
/// disagree. The result carries the destination's sign, since the local it is
/// written to has the destination's type.
fn convert(
    name: &str,
    kind: intrinsics::Conversion,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
) -> Result<(), String> {
    let Some((src_ty, dst_ty)) = intrinsics::conversion_types(name, kind) else {
        return Err(format!("unmodelled conversion `{name}`"));
    };
    // `u8::from(b)` / `u32::from(b)`: a `bool` source is a one-bit value, and its
    // conversion is the zero-extension of that bit (`false` -> 0, `true` -> 1). A
    // `bool` has no integer width, so `int_width` would refuse it; it is answered
    // here instead. The source is a *predicate* (`Val::Bool`), so it is widened to
    // the one-bit word the destination holds -- the same step a `bool` `ret` takes.
    if src_ty == Ty::Bool {
        let Some(dst_w) = intrinsics::int_width(&dst_ty) else {
            return Err(format!("`{name}` converts a type the model does not hold"));
        };
        let Some(arg) = args.first() else {
            return Err(format!("unmodelled arity for `{name}`"));
        };
        let Val::Bool(p) = operand(env, arg) else {
            return Err(format!("unmodelled argument to `{name}`"));
        };
        let bit = smt::ite(p, smt::word(1, 1), smt::word(0, 1));
        env.set(dest, Val::Sym(smt::truncate(bit, dst_w), Sign::of(&dst_ty)));
        return Ok(());
    }
    let (Some(src_w), Some(dst_w)) =
        (intrinsics::int_width(&src_ty), intrinsics::int_width(&dst_ty))
    else {
        return Err(format!("`{name}` converts a type the model does not hold"));
    };
    if dst_w < src_w {
        return Err(format!("`{name}` is not a widening conversion"));
    }
    let Some(arg) = args.first() else {
        return Err(format!("unmodelled arity for `{name}`"));
    };
    let Val::Sym(x, _) = operand(env, arg) else {
        return Err(format!("unmodelled argument to `{name}`"));
    };
    // `w` and `signed` are the source's, `result_w` the destination's, so `eval`
    // extends by the source sign to the destination width -- the one place the two
    // types are both read.
    let Some(intrinsics::Outcome::Value(v)) = intrinsics::eval(
        intrinsics::Intrinsic::Conversion(kind),
        x,
        x,
        src_w,
        src_ty.is_signed(),
        dst_w,
    ) else {
        return Err(format!("`{name}` past what the model covers"));
    };
    env.set(dest, Val::Sym(v, Sign::of(&dst_ty)));
    Ok(())
}

/// Answer a modelled `core::num` call, if the callee is one.
///
/// `None` means the callee is not a modelled intrinsic, and the caller falls
/// through to the same-dump inliner. `Some(Err(..))` means it *is* one but this
/// call is outside what the model covers -- an unknown operand, a width past
/// [`intrinsics::DIV_MAX_WIDTH`] -- and the path is reported unknown. The
/// distinction matters: refusing to model a call and refusing to inline it are
/// different answers, and only the first is a coverage gap in `intrinsics`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_intrinsic(
    prog: &MirProgram,
    func: usize,
    name: &str,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
    path: Pred,
    pins: &[(u32, u64)],
    callees: &CalleeEnv<'_>,
) -> Option<Result<Vec<Obligation>, String>> {
    let op = intrinsics::classify(name)?;
    // A modelled method is only ever `core`'s own, and rustc prints a `core`
    // integer method's call with the `<impl …>` projection (`core::num::<impl
    // u8>::wrapping_add`). A *local* method never carries it: a trait impl's call
    // is `<u8 as Trait>::m` and its body is `<impl at …>::m`, so a name without
    // `<impl` is a same-dump call and must be answered by its body, never by the
    // model. Without this, a `Trait::is_power_of_two` on `u8` that returns `false`
    // is modelled as `core`'s predicate and *proves* `ensures: ret == true` at
    // `x == 1` -- a false proof of a body that disagrees with `core`. The caller
    // already resolves same-dump names first (see the `Call` term), so this is the
    // local half of the same guard: it keeps `try_intrinsic` from ever answering
    // for a name that could name a local body. The direction is a refusal, so a
    // spelling the guard misjudges loses a proof rather than inventing one.
    //
    // `Ord::min`/`Ord::max` are the one exception, and only because they cannot be
    // spelled with `<impl`: a *trait* method's call names the trait, `<u8 as
    // Ord>::min`, never the `core::num::<impl u8>` inherent path. Refusing every
    // such name would make them permanently unmodellable. What keeps the exception
    // sound is the same thing that keeps the guard sound -- the caller resolving a
    // same-dump body first -- plus `classify` accepting `min`/`max` only when the
    // trait path is the standard library's `Ord` (a module-qualified `m::Ord` is
    // refused) and only for a *primitive* self type (see `is_ord_callee`): a
    // crate-root trait named `Ord` is the one spelling that could name a local
    // body, and it is in the dump, so `resolve_callee` finds it first and the model
    // is never consulted for it.
    //
    // `From`/`Into` are the same shape of exception for the same reason: a
    // conversion is a trait method, spelled `<u16 as From<u8>>::from`, with no
    // `<impl`. The extra care they need is that the two operand types differ, so
    // the model reads both from the name and refuses anything that is not a
    // widening between modelled integers (see the branch below). The crate-root
    // collision -- a user `From` that prints as the bare `From` -- is again closed
    // by the same-dump lookup, not by the name.
    //
    // The `Option` methods are the same shape once more: rustc prints
    // `Option::<u32>::unwrap`, an inherent method on the `Option` type rather than
    // a `core::num::<impl u32>` path, so there is no `<impl` to match. `classify`
    // accepts them only for the standard library's `Option` (see
    // `names_option_impl`), and the same-dump lookup answers a real `Option` body
    // first, which is what keeps a local type spelled `Option` out.
    let trait_method = is_ord_callee(name)
        || is_cmp_callee(name)
        || matches!(
            op,
            intrinsics::Intrinsic::Conversion(_)
                | intrinsics::Intrinsic::OptionMethod(_)
                | intrinsics::Intrinsic::Range(_)
                | intrinsics::Intrinsic::TryBranch
                | intrinsics::Intrinsic::FromResidual
                | intrinsics::Intrinsic::VecMethod(_)
                // The `String` length model is an inherent method on the standard
                // `String` (`String::new`, `String::push_str`, …) and `String::from`
                // is `<String as From<&str>>::from` -- neither carries `<impl`, so
                // both need the exception. `classify` accepts only the standard
                // `String` path (`names_string_impl`, and the `String`/`&str` types
                // in the conversion branch), and the same-dump lookup answers a real
                // body first, which keeps a local type spelled `String` out.
                | intrinsics::Intrinsic::StringMethod(_)
                // `Box::<T>::new` is an inherent method on the standard `Box` and
                // carries no `<impl`, so it needs the exception too. `classify`
                // accepts it only for the standard `Box` path (`names_box_impl`),
                // and the same-dump lookup answers a real body first.
                | intrinsics::Intrinsic::BoxMethod(_)
                // `std::mem::drop::<T>` carries no `<impl`, so it needs the
                // exception too; `classify` accepts only the standard path.
                | intrinsics::Intrinsic::MemDrop
                // Slice iteration is a *trait* call too (`<&[u8] as
                // IntoIterator>::into_iter`, `<slice::Iter as Iterator>::next`), so
                // it has no `<impl`. `classify` accepts it only for a `[T]` head or
                // a `slice::Iter` head, and the same-dump lookup answers a real body
                // first, so a user iterator cannot be answered by the model.
                | intrinsics::Intrinsic::SliceIntoIter
                | intrinsics::Intrinsic::SliceNext
                | intrinsics::Intrinsic::SliceCopied
                | intrinsics::Intrinsic::SliceRev
                | intrinsics::Intrinsic::SliceSkip
                | intrinsics::Intrinsic::SliceStepBy
                | intrinsics::Intrinsic::SliceTake
                | intrinsics::Intrinsic::SliceFold
                | intrinsics::Intrinsic::SliceMap
                | intrinsics::Intrinsic::SliceFilter
                | intrinsics::Intrinsic::SliceAll
                | intrinsics::Intrinsic::SliceAny
                | intrinsics::Intrinsic::SliceCount
                | intrinsics::Intrinsic::SliceSum
                | intrinsics::Intrinsic::SliceIterLast
                | intrinsics::Intrinsic::SliceNth
                | intrinsics::Intrinsic::SliceExtreme(_)
        );
    if !name.contains("<impl") && !trait_method {
        return None;
    }
    // A *bare* trait path that names a local crate-root trait must not be answered
    // by the model. rustc prints a crate-root trait's call bare (`<u8 as Ord>::min`),
    // so a local `trait Ord` with a *default* body the dump prints as `Ord::min`
    // (no `<impl`, so `resolve_callee` cannot match it) would otherwise be answered
    // by `core`'s ordering -- a false proof of a call the compiler resolved to the
    // local trait. A qualified path (`std::cmp::Ord`, `std::convert::From`) cannot
    // name a local item, and a bare path with no local crate-root trait of that
    // name is the library trait rustc shortened, so both are still modelled. See
    // [`trait_candidate_admits`] for the same identity rule on the body side.
    if let Some(t) = call_trait_path(name) {
        if !t.contains("::") && prog.declared_traits.contains(&t) {
            return None;
        }
    }
    // A trait call whose self type and method a *local* trait impl declares must be
    // answered by that body, not the model -- even when the trait's name is not
    // declared here (`use std::convert::From;`). rustc prints the call with the
    // trait path rather than the impl location, so the location lookup above cannot
    // see it, but the owner type and the method tail name the same method exactly.
    // Answering `<W as From<u8>>::from` from the model would be a false proof of a
    // conversion the compiler resolved to the local body. See [`local_impl_declares`].
    if let Some(t) = call_trait_path(name) {
        let self_ty = call_type(name).unwrap_or_default();
        let tail = name.rsplit("::").next().unwrap_or(name);
        if local_impl_declares(prog, &self_ty, tail, &t, call_trait_args(name).as_deref()) {
            return None;
        }
    }
    // A conversion is the one shape whose *two operand types* differ, so it reads
    // both from the call's own name rather than from the single argument's type,
    // and it is answered before the generic operand read below (which assumes one
    // width for every operand).
    if let intrinsics::Intrinsic::Conversion(kind) = op {
        return Some(convert(name, kind, args, dest, env).map(|()| Vec::new()));
    }
    // The `Vec` methods. They read a length and elements the executor tracks, not a
    // bit-vector operand, so they are answered before the generic operand read
    // below -- a `Vec` receiver has no width to read, and `Vec::new()` has *no*
    // argument at all, so it must run before the `args.first()?` that the operand
    // read needs.
    let cur = &prog.fns[func];
    if let intrinsics::Intrinsic::VecMethod(kind) = op {
        return Some(vec_method(name, kind, args, dest, env, path, pins, cur));
    }
    // The `String` length model. Like `Vec`, it reads a length the executor tracks
    // rather than an operand term, and `String::new()` has no argument, so it runs
    // before the operand read.
    if let intrinsics::Intrinsic::StringMethod(kind) = op {
        return Some(string_method(name, kind, args, dest, env, cur));
    }
    // The `Box` model. `Box::<T>::new` stores the boxed value and a nonzero
    // pointer token; the deref reads it back (see `get`'s `Deref` arm).
    if let intrinsics::Intrinsic::BoxMethod(kind) = op {
        return Some(box_method(name, kind, args, dest, env));
    }
    if let intrinsics::Intrinsic::MemDrop = op {
        return Some(mem_drop(name, callees.structs()));
    }
    // The operand width, from the first argument's declared type. It is not the
    // destination's: `checked_add` on a `u8` writes an `Option<u8>`, and taking
    // the width from there would ask the engine for a 64-bit overflow test.
    let first = args.first()?;
    // `slice::len`/`is_empty`. The receiver is a `&[T]`, whose *length* is the one
    // symbolic input the frontend already binds for the bounds checks, so the
    // model is that variable and not a fresh one. The length is a `usize`, which
    // is why the width is not read from the receiver -- a reference has no
    // bit-vector width -- and why this is handled before the generic operand read.
    if matches!(op, intrinsics::Intrinsic::SliceLen | intrinsics::Intrinsic::SliceIsEmpty) {
        let p = match first {
            Operand::Copy(p) | Operand::Move(p) => p,
            Operand::Const(_) => return Some(Err(format!("unmodelled argument to `{name}`"))),
        };
        // `length_of` follows the reference to the slice local the frontend bound a
        // length for. A receiver whose length is not modelled (a `Vec`, or a slice
        // the contract never bound) is refused here rather than given an invented
        // number.
        let Val::Sym(len, _) = length_of(env, cur, p) else {
            return Some(Err(format!("`{name}` on a receiver whose length is not modelled")));
        };
        return Some(match op {
            intrinsics::Intrinsic::SliceLen => {
                env.set(dest, Val::Sym(len, Sign::Unsigned));
                Ok(Vec::new())
            }
            // `is_empty` is `len == 0`, on the *same* variable `len` reads, so the
            // two cannot disagree. The destination is a `bool`, so it is a
            // predicate and not a one-bit word.
            _ => {
                env.set(dest, Val::Bool(smt::eq_const(len, 0)));
                Ok(Vec::new())
            }
        });
    }
    // `slice::first`/`get`: `Option<&T>`. The element is the executor's own
    // `s[0]`/`s[k]` variable -- the same one a `s[0]` read names -- so the
    // `Option`'s payload *is* that element rather than a fresh value the slice
    // never holds. The `Option` tag is a predicate (`len == 0` for `first`,
    // `k >= len` for `get`), so the arm is decided by the caller's `switchInt`,
    // and the payload is recorded under the `Some` discriminant so a `(_2 as
    // Some).0` downcast -- or the reference's deref -- reads it.
    if matches!(
        op,
        intrinsics::Intrinsic::SliceFirst
            | intrinsics::Intrinsic::SliceGet
            | intrinsics::Intrinsic::SliceLast
    ) {
        let p = match first {
            Operand::Copy(p) | Operand::Move(p) => p,
            Operand::Const(_) => return Some(Err(format!("unmodelled argument to `{name}`"))),
        };
        return Some(slice_element(name, op, p, args, dest, env, cur));
    }
    // `for x in xs` over a slice: `into_iter`/`iter` starts a cursor over the
    // slice local, `next` advances it. Answered from the executor's cursor store,
    // not an operand term.
    if matches!(
        op,
        intrinsics::Intrinsic::SliceIntoIter
            | intrinsics::Intrinsic::SliceNext
            | intrinsics::Intrinsic::SliceCopied
            | intrinsics::Intrinsic::SliceRev
            | intrinsics::Intrinsic::SliceSkip
            | intrinsics::Intrinsic::SliceStepBy
            | intrinsics::Intrinsic::SliceTake
            | intrinsics::Intrinsic::SliceFold
            | intrinsics::Intrinsic::SliceMap
            | intrinsics::Intrinsic::SliceFilter
            | intrinsics::Intrinsic::SliceAll
            | intrinsics::Intrinsic::SliceAny
            | intrinsics::Intrinsic::SliceCount
            | intrinsics::Intrinsic::SliceSum
            | intrinsics::Intrinsic::SliceIterLast
            | intrinsics::Intrinsic::SliceNth
            | intrinsics::Intrinsic::SliceExtreme(_)
    ) {
        let p = match first {
            Operand::Copy(p) | Operand::Move(p) => p,
            Operand::Const(_) => return Some(Err(format!("unmodelled argument to `{name}`"))),
        };
        return Some(slice_iter(
            name,
            op,
            p,
            dest,
            env,
            &IterCall { f: cur, pins, path, args, prog },
        ));
    }
    // The standard library's `Option`/`Result` methods. The receiver is an
    // `Option<T>`/`Result<T, E>` whose tag and payload the model's own
    // `checked_*` family (or an argument the contract bound) recorded in the
    // environment's discriminant and payload stores. The receiver is `self` for
    // `unwrap`/`unwrap_or` and `&self` for the predicates, so it is followed
    // through a reference the same way the ASCII tests are -- `_2 = &_1;
    // is_some(move _2)` reads `_1`.
    if let intrinsics::Intrinsic::OptionMethod(kind) = op {
        return Some(enum_method(
            name,
            kind,
            args,
            dest,
            env,
            path,
            pins,
            &prog.fns[func],
            prog,
            callees,
        ));
    }
    // The `for`-loop range methods. Their receiver is a `RangeInclusive`/`Range`
    // struct whose `start`/`end`/`exhausted` fields the executor holds, so they are
    // answered from that store rather than from an operand term. This is what makes
    // the commonest loop in Rust reachable: the desugaring's `new`/`into_iter`/`next`
    // are modelled, and the loop then decides by its `invariant:` (or is unwound
    // like any other loop).
    if let intrinsics::Intrinsic::Range(kind) = op {
        return Some(range_method(name, kind, args, dest, env));
    }
    // The `?` operator's two calls. Like the `Option`/range methods they read the
    // receiver's enum state from the executor's stores rather than from an operand
    // term, so they are answered here. They run *before* the generic operand read
    // below, which assumes a bit-vector operand and a single width.
    if let intrinsics::Intrinsic::TryBranch = op {
        return Some(try_branch(name, args, dest, env).map(|()| Vec::new()));
    }
    if let intrinsics::Intrinsic::FromResidual = op {
        return Some(from_residual(name, args, dest, env).map(|()| Vec::new()));
    }
    // `Ord::cmp`: the three-way ordering, whose result is an `Ordering` enum. Like
    // the `?` desugaring's calls it writes an enum's discriminant and payload
    // rather than a single value, so it is answered here, before the generic
    // operand read below.
    if let intrinsics::Intrinsic::OrdCmp = op {
        return Some(ord_cmp(name, args, dest, env).map(|()| Vec::new()));
    }
    // The ASCII class tests and the ASCII case conversions take `&self`, so the
    // operand is a reference whose *referent* is the byte. rustc prints `_3 = &_1;
    // is_ascii_digit(move _3)`, and the width and the value both have to come from
    // `_1`, not from the `&u8` local (which is a pointer with no bit-vector
    // meaning). Only these shapes need the step: every other modelled method takes
    // `self` by value.
    // The ASCII class tests, the ASCII case conversions and the `PartialEq`/
    // `PartialOrd` comparisons take their operands by reference, so the operand is
    // a reference whose *referent* is the value. rustc prints `_3 = &_1;
    // is_ascii_digit(move _3)`, and the width and the value both have to come from
    // `_1`, not from the `&u8` local (which is a pointer with no bit-vector
    // meaning). Only these shapes need the step: every other modelled method takes
    // `self` by value.
    let ref_receiver = matches!(
        op,
        intrinsics::Intrinsic::Bool(intrinsics::BoolKind::Ascii(_))
            | intrinsics::Intrinsic::AsciiCase(_)
            | intrinsics::Intrinsic::Cmp(_)
    )
    .then(|| match first {
        Operand::Copy(p) | Operand::Move(p) => Some(env.pointee(p)),
        Operand::Const(_) => None,
    })
    .flatten();
    let w = match &ref_receiver {
        Some(p) => width_of(cur, p),
        None => operand_width(cur, first),
    }?;
    // The operand's signedness comes *from the value*. An operand whose type
    // could not be read was already refused when the value was built (it is
    // `Val::Unknown`, not a `Sym`), so there is no sign to guess here: guessing
    // would give `sdiv`/`srem` the unsigned meaning, which is a wrong value for
    // every negative operand rather than a weaker proof.
    //
    // The ASCII receiver is read through its reference: `operand` on the `&u8`
    // local gives `Unknown` (a pointer has no bit-vector meaning), so the byte is
    // read from the place `pointee` names instead. This is the same value the
    // body's own `*_3` would read.
    let (x, sign) = match &ref_receiver {
        Some(p) => match env.get(p) {
            Val::Sym(v, sign) => (v, sign),
            _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
        },
        None => match operand(env, first) {
            // The sign comes out of the value with the word, so the two cannot be
            // read from different places and disagree.
            Val::Sym(v, sign) => (v, sign),
            // A `bool` operand has no bit-vector to hand the model, and an unknown
            // one has no value at all. Either way there is nothing to compute with.
            _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
        },
    };
    // The unary shapes take one operand and no operator. They are handled here
    // rather than through a `BinOp`, because there is no second operand to read.
    if op.is_unary() {
        // A bit count does not read the sign at all -- the bits of a negative
        // value are just bits -- so a dump that did not print one is still
        // modelled. A unary *operator* and the `bool` predicate both read it:
        // `neg` and `abs` mean different things on the two types, and
        // `is_power_of_two` exists only on the unsigned ones. A missing sign is
        // refused there rather than guessed, and a printed *signed* one makes
        // `eval` decline, so a signed operand cannot be read as an unsigned one.
        let signed = match op {
            intrinsics::Intrinsic::Unary(..)
            | intrinsics::Intrinsic::Bool(_)
            | intrinsics::Intrinsic::Abs
            | intrinsics::Intrinsic::UnsignedAbs
            | intrinsics::Intrinsic::SignednessCast
            | intrinsics::Intrinsic::Signum
            | intrinsics::Intrinsic::Ilog(_)
            | intrinsics::Intrinsic::CheckedIlog(_)
            | intrinsics::Intrinsic::NextPowerOfTwo
            | intrinsics::Intrinsic::CheckedNextPowerOfTwo
            | intrinsics::Intrinsic::BitReverse
            | intrinsics::Intrinsic::ByteSwap
            | intrinsics::Intrinsic::ByteOrder(_)
            | intrinsics::Intrinsic::AsciiCase(_) => sign.known()?,
            _ => false,
        };
        // A bit count returns a type wider than its operand (`u8` -> `u32`), so
        // the result term is built at the destination's width. Taking it from the
        // operand instead would leave an 8-bit term in a 32-bit local, and the
        // next read of that local would be ill-formed.
        let result_w = width_of(cur, dest).unwrap_or(w);
        let Some(outcome) = intrinsics::eval(op, x, x, w, signed, result_w) else {
            return Some(Err(format!("`{name}` past what the model covers at {w} bits")));
        };
        return Some(match outcome {
            Outcome::Value(v) => {
                // The result has the operand's type, so it has the operand's
                // sign. For a bit count that reading is only a label -- the value
                // is unsigned and non-negative -- but it is the type's sign, and
                // labelling it anything else would be a second opinion about a
                // type this code already knows.
                //
                // `unsigned_abs` is the exception: its result type is the unsigned
                // sibling of the operand's (`i32::unsigned_abs` is `u32`), so the
                // label is unsigned. The value is the same magnitude, and reading
                // `128` as `-128` would mis-type the very input the method exists
                // for.
                let sign = match op {
                    intrinsics::Intrinsic::UnsignedAbs => Sign::Unsigned,
                    // The signedness re-interpretation's result type is the
                    // *opposite* of the operand's, so it is read from the call's
                    // destination rather than derived from the operand. A
                    // destination with no readable type is refused (the shape is
                    // sign-reading for exactly this reason).
                    intrinsics::Intrinsic::SignednessCast => match type_of_place(cur, dest) {
                        Some(ty) => Sign::of(&ty),
                        None => return Some(Err(format!("unmodelled destination of `{name}`"))),
                    },
                    _ => Sign::of_bool(signed),
                };
                env.set(dest, Val::Sym(v, sign));
                Ok(Vec::new())
            }
            Outcome::Option { tag, payload } => {
                // `checked_neg`, `checked_abs`, `checked_next_multiple_of` and the
                // `checked_` logarithms return an `Option`. The payload's type is
                // the operand's (`checked_next_multiple_of` returns `Option<T>`),
                // so its sign and width follow the operand -- *except* for a
                // `checked_ilog*`, whose payload is a `u32` whatever the operand's
                // type (`i32::checked_ilog2` is `Option<u32>`), the same
                // result-width rule the plain logarithm already follows.
                let (payload_sign, payload_w) =
                    if matches!(op, intrinsics::Intrinsic::CheckedIlog(_)) {
                        (Sign::Unsigned, result_w)
                    } else {
                        (Sign::of_bool(signed), w)
                    };
                env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
                env.set_payload(
                    dest.local,
                    intrinsics::SOME_TAG,
                    Val::Sym(payload, payload_sign),
                    payload_w,
                );
                Ok(Vec::new())
            }
            Outcome::Tuple { value, overflowed } => {
                // `overflowing_neg` and `overflowing_abs` return `(T, bool)`,
                // which is a plain aggregate: field 0 the value, field 1 the
                // flag. `Val::Agg` is returned so `set` does not clear the parts
                // that were just written.
                let field = |i| Place { local: dest.local, proj: vec![Proj::Field(i)] };
                env.set(&field(0), Val::Sym(value, Sign::of_bool(signed)));
                env.set(&field(1), Val::Bool(overflowed));
                Ok(Vec::new())
            }
            Outcome::Bool(p) => {
                // `is_power_of_two` returns a `bool` and nothing else. The
                // destination local is a `bool`, so the predicate is written as
                // one; a one-bit *word* here would leave the local readable only
                // as a word, and the `if` that consumes it reads a predicate.
                env.set(dest, Val::Bool(p));
                Ok(Vec::new())
            }
            Outcome::ValueOrPanic { value, fails } => {
                // `iN::abs` panics at `MIN`, where the magnitude is
                // unrepresentable, and `ilog2`/`ilog10` panic on a non-positive
                // argument. The value is written unconditionally -- a path where
                // the call panics is reported by the obligation below, so the value
                // it carries is never used on a live path -- and the panic is a
                // *reachable-failure* obligation, the same polarity as a
                // rustc-inserted `assert`: the call is safe exactly where
                // `path ∧ fails` is unsatisfiable.
                //
                // The result's sign is the operand's, except for a logarithm,
                // whose result is a `u32` whatever the operand's type
                // (`i32::ilog2` is `u32`). Declaring the index with the operand's
                // sign would be the wrong type even though the value is small
                // enough that no obligation here observes the difference, and the
                // declaration is what a later reader trusts.
                let result_sign = if matches!(op, intrinsics::Intrinsic::Ilog(_)) {
                    Sign::Unsigned
                } else {
                    Sign::of_bool(signed)
                };
                env.set(dest, Val::Sym(value, result_sign));
                let message = match op {
                    intrinsics::Intrinsic::Ilog(_) => {
                        format!("`{name}` of a non-positive value")
                    }
                    _ => format!("`{name}` overflows"),
                };
                Ok(vec![Obligation {
                    kind: ObligationKind::Panic { message },
                    verdict: find_obligation(smt::and(path, fails), pins),
                }])
            }
        });
    }
    // A sign the dump did not print is a refusal, not an unsigned reading:
    // `sdiv` on an `i8` read as unsigned returns a huge positive quotient for
    // every negative operand, which is a wrong value rather than a weaker proof.
    let signed = sign.known()?;
    // `Ord::clamp` is the one three-operand shape, so it is evaluated by its own
    // function rather than through `eval`'s two-operand signature. `x` is the
    // receiver (the value to clamp), and `lo`/`hi` are the other two operands.
    // The panic is `lo > hi || x < lo || x > hi`, reported the same way `abs`'s
    // overflow is: a reachable-failure obligation, not a value.
    if let intrinsics::Intrinsic::Clamp = op {
        let (Some(lo_arg), Some(hi_arg)) = (args.get(1), args.get(2)) else {
            return Some(Err(format!("unmodelled arity for `{name}`")));
        };
        let lo = match operand(env, lo_arg) {
            Val::Sym(v, _) => v,
            _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
        };
        let hi = match operand(env, hi_arg) {
            Val::Sym(v, _) => v,
            _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
        };
        let Some(outcome) = intrinsics::clamp(x, lo, hi, w, signed) else {
            return Some(Err(format!("`{name}` past what the model covers at {w} bits")));
        };
        let intrinsics::Outcome::ValueOrPanic { value, fails } = outcome else {
            unreachable!("clamp yields a value-or-panic outcome")
        };
        env.set(dest, Val::Sym(value, Sign::of_bool(signed)));
        return Some(Ok(vec![Obligation {
            kind: ObligationKind::Panic { message: format!("`{name}` out of range") },
            verdict: find_obligation(smt::and(path, fails), pins),
        }]));
    }
    // `pow` reads two operands of *different* types: the base has the method's
    // width and sign, the exponent is the `u32` it is declared as. So the exponent
    // is read on its own -- a `Val::Sym` and its width from the argument's type --
    // and the fold is handed the two separately. Reading it as a second operand at
    // `w` bits would read an `i8` exponent for a `u8` base, or a `u8` exponent for
    // a `u32` one, and fold the wrong number of bits.
    if matches!(op, intrinsics::Intrinsic::Pow(_) | intrinsics::Intrinsic::PowPanic) {
        let Some(exp_arg) = args.get(1) else {
            return Some(Err(format!("unmodelled arity for `{name}`")));
        };
        let Some(exp_w) = operand_width(cur, exp_arg) else {
            return Some(Err(format!("unmodelled exponent type for `{name}`")));
        };
        // The exponent is unsigned by construction (`u32`); a signed reading of
        // its bits would make `exp == 0x8000_0000` a negative number.
        let exp = match operand(env, exp_arg) {
            Val::Sym(v, _) => v,
            _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
        };
        if !intrinsics::pow_exponent_fits(exp_w) {
            return Some(Err(format!("`{name}` exponent past the model's 32 bits")));
        }
        let Some(outcome) = intrinsics::eval(op, x, exp, w, signed, w) else {
            return Some(Err(format!("`{name}` past what the model covers at {w} bits")));
        };
        let sign = Sign::of_bool(signed);
        return Some(match outcome {
            Outcome::Value(v) => {
                env.set(dest, Val::Sym(v, sign));
                Ok(Vec::new())
            }
            Outcome::Option { tag, payload } => {
                env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
                env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(payload, sign), w);
                Ok(Vec::new())
            }
            Outcome::Tuple { value, overflowed } => {
                let field = |i| Place { local: dest.local, proj: vec![Proj::Field(i)] };
                env.set(&field(0), Val::Sym(value, sign));
                env.set(&field(1), Val::Bool(overflowed));
                Ok(Vec::new())
            }
            // A `bool` predicate is unary (`is_power_of_two` is the only one),
            // so it never reaches the `pow` path.
            Outcome::Bool(_) => unreachable!("a bool predicate is unary"),
            // The plain inherent `pow` panics on overflow, so its outcome is a
            // value-or-panic. The value is written unconditionally -- a path where
            // it panics is reported by the obligation below -- and the panic is the
            // same reachable-failure obligation a family's `pow` debug-`assert!`
            // would raise.
            Outcome::ValueOrPanic { value, fails } => {
                env.set(dest, Val::Sym(value, sign));
                return Some(Ok(vec![Obligation {
                    kind: ObligationKind::Panic { message: format!("`{name}` overflows") },
                    verdict: find_obligation(smt::and(path, fails), pins),
                }]));
            }
        });
    }
    let y = match args.get(1) {
        // A `PartialEq`/`PartialOrd` second operand is `&other`, so its *referent*
        // is the value -- the same step the receiver takes above. Reading the
        // `&u8` local directly gives `Unknown` (a pointer has no bit-vector
        // meaning).
        Some(a) if matches!(op, intrinsics::Intrinsic::Cmp(_)) => match a {
            Operand::Copy(p) | Operand::Move(p) => match env.get(&env.pointee(p)) {
                Val::Sym(v, _) => v,
                _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
            },
            // A *constant* second operand has no referent to follow, so it is read
            // directly. This arm is defensive: an unoptimised dump promotes a
            // literal operand to its own item and passes a reference to it
            // (`x.eq(&5)` lowers to `_3 = const F::promoted[0]; … Eq(copy _1,
            // copy _3)`), which the `Copy`/`Move` arm above resolves through the
            // promoted constant the parser now records. A bare `const` operand is
            // a shape no current dump prints, so refusing it would only refuse a
            // term a future printer or a deserialised dump could hand in -- and the
            // direct read is the honest one either way.
            Operand::Const(_) => match operand(env, a) {
                Val::Sym(v, _) => v,
                _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
            },
        },
        Some(a) => match operand(env, a) {
            Val::Sym(v, _) => v,
            _ => return Some(Err(format!("unmodelled argument to `{name}`"))),
        },
        // Every two-operand name has both operands printed, so a missing second
        // argument means the dump had a shape the model does not cover.
        None => return Some(Err(format!("unmodelled arity for `{name}`"))),
    };
    let Some(outcome) = intrinsics::eval(op, x, y, w, signed, w) else {
        return Some(Err(format!("`{name}` past what the model covers at {w} bits")));
    };
    // The result of an arithmetic intrinsic has the operand's type, so it has
    // the operand's sign -- `wrapping_sub(0, 1)` on a `u8` is `255` and on an
    // `i8` is `-1`, the same bits read two ways. `abs_diff` is the exception: its
    // result is the *unsigned* magnitude even on a signed operand
    // (`i8::abs_diff(-128, 127)` is `255u8`), so it is written unsigned; labelling
    // it with the operand's sign would read `255` as `-1`.
    let sign = match op {
        intrinsics::Intrinsic::AbsDiff => Sign::Unsigned,
        // `ilog2`/`ilog10` return a `u32` whatever the operand's type
        // (`i32::ilog2` is `u32`), so labelling the result with the operand's sign
        // would read a non-negative index as signed.
        intrinsics::Intrinsic::Ilog(_) => Sign::Unsigned,
        _ => Sign::of_bool(signed),
    };
    match outcome {
        Outcome::Value(v) => env.set(dest, Val::Sym(v, sign)),
        Outcome::Option { tag, payload } => {
            // The payload is recorded under the `Some` projection with the
            // operand width, and the tag alongside it. rustc reads the payload
            // only inside the arm where the tag is `1`, so recording it now is
            // sound; the width is what keeps the read from being mis-sized.
            env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
            env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(payload, sign), w);
        }
        Outcome::Tuple { value, overflowed } => {
            // `overflowing_*` returns `(result, overflowed)`, which is a plain
            // aggregate rather than an `Option`. Field 0 gets the wrapped value
            // and field 1 the flag, so a caller that writes `let (r, o) = …` or
            // asserts `!o` reads a real condition.
            let field = |i| Place { local: dest.local, proj: vec![Proj::Field(i)] };
            env.set(&field(0), Val::Sym(value, sign));
            env.set(&field(1), Val::Bool(overflowed));
        }
        // A `bool` predicate: `is_power_of_two` and the ASCII classes are unary,
        // but `is_multiple_of` reads two operands, so it reaches *this* path and
        // its predicate is written as a `Val::Bool` -- the same value the `if`
        // that consumes it branches on.
        Outcome::Bool(p) => env.set(dest, Val::Bool(p)),
        // The Euclidean pair and `div_ceil`: their *value* is written
        // unconditionally, and the divide-by-zero (or `MIN / -1`) panic is a
        // reachable-failure obligation, the same polarity as `abs`'s overflow --
        // the call is safe exactly where `path ∧ fails` is unsatisfiable. Without
        // this arm a `div_euclid(x, 0)` would be written as a plain value with no
        // panic reported, which is exactly the hidden panic the model must not
        // introduce.
        Outcome::ValueOrPanic { value, fails } => {
            env.set(dest, Val::Sym(value, sign));
            // The message names what actually failed, because the shapes that
            // reach here fail for different reasons: a division by zero or
            // `MIN / -1`, a `next_multiple_of` overflow, a non-positive logarithm.
            let message = match op {
                intrinsics::Intrinsic::DivEuclid
                | intrinsics::Intrinsic::RemEuclid
                | intrinsics::Intrinsic::DivCeil => format!("`{name}` division overflow"),
                intrinsics::Intrinsic::NextMultipleOf => {
                    format!("`{name}` overflows or divides by zero")
                }
                intrinsics::Intrinsic::Ilog(_) => {
                    format!("`{name}` of a non-positive value")
                }
                _ => format!("`{name}` overflow"),
            };
            return Some(Ok(vec![Obligation {
                kind: ObligationKind::Panic { message },
                verdict: find_obligation(smt::and(path, fails), pins),
            }]));
        }
    }
    Some(Ok(Vec::new()))
}

/// The declared bit width of an operand, when it has one.
pub(crate) fn operand_width(f: &MirFn, o: &Operand) -> Option<u8> {
    match o {
        Operand::Copy(p) | Operand::Move(p) => width_of(f, p),
        Operand::Const(Const::UInt(_, ty)) => ty.as_ref().and_then(|t| t.width()),
        Operand::Const(_) => None,
    }
}
