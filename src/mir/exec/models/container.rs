//! `Vec`, `String`, `Box` and `mem::drop`.

use crate::mir::exec::drop_glue::{drop_is_noop, std_container_glue_free};
use crate::mir::exec::element::ElemId;
use crate::mir::exec::env::{Env, Indexed};
use crate::mir::exec::obligation::{Obligation, ObligationKind, find_obligation};
use crate::mir::exec::rvalue::operand;
use crate::mir::exec::types::length_of;
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{Const, MirFn, Operand, Place, Ty, USIZE_WIDTH};
use crate::mir::{intrinsics, spec};
use crate::smt;
use crate::smt::{Pred, Var};
use std::collections::BTreeMap;

/// The element type of a `Vec<T>`, from its printed name.
///
/// rustc prints the standard container's *type* as `std::vec::Vec<u8>` (or
/// `alloc::vec::Vec<u8>`) -- never as a bare `Vec<u8>` -- so the identity is the
/// full path, not the last segment. This matters for soundness: a user type
/// spelled `Vec` (`mod m { struct Vec<T>(..) }`, printed `m::Vec<u8>`, or a
/// crate-root `Vec<u8>`) must **not** be read as the standard container, or a
/// destructor this model skips would be skipped for a type that is not a `Vec`
/// at all. So the module path is checked, not discarded.
///
/// `None` for a name that is not the standard `Vec`, or one whose arguments
/// cannot be read.
pub(crate) fn vec_elem_ty(name: &str) -> Option<Ty> {
    // The head before the generic arguments is the path; the standard container's
    // is `std::vec::Vec` or `alloc::vec::Vec`. A bare `Vec` is a user type (rustc
    // always qualifies the standard one), so it is refused.
    let head = name.split('<').next().unwrap_or(name);
    if head != "std::vec::Vec" && head != "alloc::vec::Vec" {
        return None;
    }
    crate::mir::spec::angle_inner(name).map(Ty::parse)
}

/// Like [`vec_elem_ty`], but also accepts the *bare* `Vec<T>` spelling.
///
/// rustc prints a `Vec` local's type by its shortest crate-unique path, which is
/// the bare `Vec<u8>` when nothing shadows it, and only the `drop`-glue identity
/// check needs the full path (a user `struct Vec` must not be treated as the
/// container and skipped). For the *length and element* model a bare `Vec` is the
/// standard one unless a same-dump body answers first: reading its length as a
/// fresh input and its `v[0]` as a fresh element is an over-approximation, so a
/// user `Vec` mis-read here would be a lost proof, never a false one.
pub(crate) fn vec_elem_ty_loose(name: &str) -> Option<Ty> {
    let head = name.split('<').next().unwrap_or(name).trim();
    if head != "Vec" && head != "std::vec::Vec" && head != "alloc::vec::Vec" {
        return None;
    }
    crate::mir::spec::angle_inner(name).map(Ty::parse)
}

/// The element type of a standard `Box<T>`, from its printed name.
///
/// The head is checked against the *full* path (`std::boxed::Box` /
/// `alloc::boxed::Box`), because a user `struct Box` must not be treated as the
/// container: a `Box<T>`'s drop glue is `T`'s, so a user `Box` mis-read here would
/// be a false "glue-free" and hide a panicking destructor.
pub(crate) fn box_elem_ty(name: &str) -> Option<Ty> {
    let head = name.split('<').next().unwrap_or(name).trim();
    if head != "std::boxed::Box" && head != "alloc::boxed::Box" {
        return None;
    }
    crate::mir::spec::angle_inner(name).map(Ty::parse)
}

/// `std::mem::drop::<T>(v)`: consume `v`. A glue-free `T` runs no destructor, so
/// the call is a no-op; a `T` whose drop glue the tool cannot represent is
/// *refused* rather than assumed inert (a panicking destructor would be hidden).
///
/// The type is read from the call's own name (`drop::<T>`), the same source the
/// `Box` model uses for its element. A *bare* container name (`Box<u8>`,
/// `String`) is the standard type only when the crate declares no struct of that
/// name -- `std_container_glue_free` takes the layouts, so a shadowing user type
/// with a destructor is refused rather than read as glue-free.
pub(crate) fn mem_drop(
    name: &str,
    structs: &BTreeMap<String, spec::StructDef>,
) -> Result<Vec<Obligation>, String> {
    let ty = crate::mir::spec::angle_inner(name).map(Ty::parse).unwrap_or(Ty::Unit);
    if drop_is_noop(&ty) || std_container_glue_free(&ty, structs) {
        return Ok(Vec::new());
    }
    Err(format!("`{name}` destroys a value whose drop glue is not modelled"))
}

/// The `Box<T>` model: `Box::<T>::new` stores the boxed value and a nonzero token
/// pointer, so the compiler's null and alignment checks are discharged and `*b`
/// reads the stored value (see the `Box` section of `AGENTS.md`).
pub(crate) fn box_method(
    name: &str,
    kind: intrinsics::BoxMethod,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
) -> Result<Vec<Obligation>, String> {
    match kind {
        intrinsics::BoxMethod::New => {
            let Some(a) = args.first() else {
                return Err(format!("`{name}` with no argument"));
            };
            let v = operand(env, a);
            env.boxed.insert(dest.local, v);
            // The compiler reads the box's field 0 as the pointer, then checks it
            // against null. A nonzero token makes `Eq(ptr, 0)` false, so the null
            // check (with `Ne(SIZE, 0)`) is discharged and the deref is reachable.
            // A large power of two: nonzero (the null check passes) and a multiple
            // of any primitive alignment up to 2^24 (the alignment check
            // `addr & (ALIGN - 1) == 0` passes for every `T` the model holds).
            env.fields.insert((dest.local, 0), Val::Sym(smt::word(1 << 24, 64), Sign::Unsigned));
            Ok(Vec::new())
        }
    }
}

pub(crate) fn string_method(
    name: &str,
    kind: intrinsics::StringMethod,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
    f: &MirFn,
) -> Result<Vec<Obligation>, String> {
    use intrinsics::StringMethod;
    // The string's tracked length, read through one reference (`len`/`is_empty`
    // take `&self`, `push_str` `&mut self`). `new` has no receiver.
    let receiver = |env: &Env| -> Result<u32, String> {
        match args.first() {
            Some(Operand::Copy(p)) | Some(Operand::Move(p)) => Ok(env.pointee(p).local),
            _ => Err(format!("unmodelled receiver for `{name}`")),
        }
    };
    let length = |env: &Env, l: u32| -> Result<Var, String> {
        match env.indexed.get(&l) {
            Some(s) => Ok(s.len),
            None => Err(format!("`{name}` on a receiver whose length is not modelled")),
        }
    };
    // A `&str`'s byte length, as the same variable `str::len` reads: a symbolic
    // input for an argument, a constant for a literal. A source whose length is
    // not modelled is refused rather than given an invented number.
    let str_len = |env: &Env, a: Option<&Operand>| -> Result<Var, String> {
        // A literal reaches the call either directly (`from(const "abc")`) or
        // through a local (`_4 = const "ab"; push_str(_, move _4)`).
        if let Some(Operand::Const(Const::Str(text))) = a {
            return Ok(smt::word(text.len() as u64, USIZE_WIDTH));
        }
        let p = match a {
            Some(Operand::Copy(p)) | Some(Operand::Move(p)) => p.clone(),
            _ => return Err(format!("unmodelled argument to `{name}`")),
        };
        match length_of(env, f, &p) {
            Val::Sym(v, _) => Ok(v),
            _ => Err(format!("`{name}` on a `&str` whose length is not modelled")),
        }
    };
    match kind {
        StringMethod::New => {
            env.indexed.insert(
                dest.local,
                Indexed {
                    len: smt::word(0, USIZE_WIDTH),
                    len_mutable: true,
                    elem_w: 8,
                    elem_signed: false,
                    elems: BTreeMap::new(),
                    fixed_len: None,
                    slice_steps: None,
                    poisoned: false,
                },
            );
            Ok(Vec::new())
        }
        StringMethod::From => {
            let len = str_len(env, args.first())?;
            env.indexed.insert(
                dest.local,
                Indexed {
                    len,
                    len_mutable: true,
                    elem_w: 8,
                    elem_signed: false,
                    elems: BTreeMap::new(),
                    fixed_len: None,
                    slice_steps: None,
                    poisoned: false,
                },
            );
            Ok(Vec::new())
        }
        StringMethod::PushStr => {
            let l = receiver(env)?;
            let add = str_len(env, args.get(1))?;
            let cur = length(env, l)?;
            if let Some(s) = env.indexed.get_mut(&l) {
                s.len = smt::add(cur, add);
            }
            Ok(Vec::new())
        }
        StringMethod::Clear => {
            let l = receiver(env)?;
            let _ = length(env, l)?;
            if let Some(s) = env.indexed.get_mut(&l) {
                s.len = smt::word(0, USIZE_WIDTH);
            }
            Ok(Vec::new())
        }
        StringMethod::Len => {
            let l = receiver(env)?;
            let len = length(env, l)?;
            env.set(dest, Val::Sym(len, Sign::Unsigned));
            Ok(Vec::new())
        }
        StringMethod::IsEmpty => {
            let l = receiver(env)?;
            let len = length(env, l)?;
            env.set(dest, Val::Bool(smt::eq_const(len, 0)));
            Ok(Vec::new())
        }
    }
}

/// The `Vec<T>` model: a length plus the elements, an `indexed` store exactly as a
/// slice has.
///
/// A `Vec`'s fields (a heap pointer, a length, a capacity) are not printed by the
/// dump, so the model holds the length the calls set and the elements they wrote.
/// `new`/`push`/`len`/`is_empty`/`pop` are the inherent methods; `Index` and
/// `Deref`/`as_slice` are the trait calls `v[i]` and `v.first()`/`v.get(k)` lower
/// to, so a pushed value can be read back -- the half of C11 the length-only model
/// left out.
///
/// The receiver of `push`/`len`/`pop` is a reference, so the state lives on the
/// *referent* local -- `pointee` follows `&mut v`/`&v` to the storage the caller
/// owns, the same local `new` wrote. A receiver whose store the run never set (a
/// `Vec` argument that was never bound) is refused, never given an invented value.
///
/// Three soundness points:
///
/// * `push` records the pushed value at the *current* length only when that length
///   is a constant. A symbolic length (a `Vec` argument) means the store cannot pin
///   the index, so it poisons the elements -- a stale element would be a wrong
///   value, not a missing one. The length still advances exactly.
/// * `Index` emits the bounds panic (`k >= len`) as a reachable-failure obligation.
///   `v[k]` panics inside `core`, not in the dump, so a model that skipped it would
///   report an out-of-bounds read panic-free -- a false proof.
/// * `Deref` copies the store to the destination, sharing the element variables
///   that exist at that point, so `v.first()` and `v[0]` name one element. A push
///   *after* a deref is not seen by the deref'd slice, which is correct: Rust does
///   not let a `&[T]` borrow coexist with a `&mut Vec`. An element the *contract*
///   named (or one `v[k]` created before the deref) is shared; an element first
///   created by a deref'd read is not the one a later `v[k]` creates, so
///   `v.first() == v[0]` is a lost proof in that one ordering -- never a false one.
#[allow(clippy::too_many_arguments)]
pub(crate) fn vec_method(
    name: &str,
    kind: intrinsics::VecMethod,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
    path: Pred,
    pins: &[(u32, u64)],
    f: &MirFn,
) -> Result<Vec<Obligation>, String> {
    use intrinsics::VecMethod;
    // The storage the receiver names, following one reference. `new` is the
    // exception: it is an associated function with no receiver.
    let receiver = |env: &Env| -> Result<u32, String> {
        match args.first() {
            Some(Operand::Copy(p)) | Some(Operand::Move(p)) => Ok(env.pointee(p).local),
            _ => Err(format!("unmodelled receiver for `{name}`")),
        }
    };
    // The vector's `(length, element width, element sign, poisoned)`.
    let shape = |env: &Env, l: u32| -> Result<(Var, u8, bool, bool), String> {
        match env.indexed.get(&l) {
            Some(s) => Ok((s.len, s.elem_w, s.elem_signed, s.poisoned)),
            None => Err(format!("`{name}` on a receiver whose length is not modelled")),
        }
    };
    match kind {
        VecMethod::New => {
            let ty = f.ty_of(dest.local).cloned().unwrap_or(Ty::Other("?".into()));
            let ty = match ty {
                Ty::Ref(inner) => *inner,
                other => other,
            };
            let elem = match &ty {
                Ty::Other(s) => vec_elem_ty_loose(s),
                _ => None,
            }
            .ok_or_else(|| format!("`{name}` on a type whose element is not modelled"))?;
            env.indexed.insert(
                dest.local,
                Indexed {
                    len: smt::word(0, USIZE_WIDTH),
                    len_mutable: true,
                    elem_w: elem.width().unwrap_or(0),
                    elem_signed: elem.is_signed(),
                    elems: BTreeMap::new(),
                    fixed_len: None,
                    slice_steps: None,
                    poisoned: false,
                },
            );
            Ok(Vec::new())
        }
        VecMethod::Push => {
            let l = receiver(env)?;
            let (len, elem_w, _, poisoned) = shape(env, l)?;
            let pushed = match args.get(1).map(|a| operand(env, a)) {
                Some(Val::Sym(v, _)) => Some(v),
                Some(Val::Bool(p)) => Some(smt::ite(p, smt::word(1, 1), smt::word(0, 1))),
                _ => None,
            };
            // The index the push writes is the length *before* the increment. Only a
            // constant length pins it; a symbolic one cannot be recorded per index.
            let k = smt::evaluate(len, |_| None);
            let s = env.indexed.get_mut(&l).expect("checked by `shape`");
            s.len = smt::add(len, smt::word(1, USIZE_WIDTH));
            match (k, pushed) {
                (Some(k), Some(v)) if elem_w != 0 && smt::bits(v) == elem_w && !poisoned => {
                    s.elems.insert(k, v);
                }
                _ => {
                    s.elems.clear();
                    s.poisoned = true;
                }
            }
            Ok(Vec::new())
        }
        VecMethod::Clear => {
            let l = receiver(env)?;
            let (_, elem_w, _, _) = shape(env, l)?;
            // `clear` destroys every element immediately. A glue-free scalar element (a
            // modelled width) has no destructor, so the reset is exact; an element with
            // no modelled width may have a `Drop` that panics, so refuse rather than
            // report the reset panic-free.
            if elem_w == 0 {
                return Err(format!(
                    "`{name}` on a Vec whose element may have drop glue is not modelled"
                ));
            }
            if let Some(s) = env.indexed.get_mut(&l) {
                s.len = smt::word(0, USIZE_WIDTH);
                s.elems.clear();
            }
            Ok(Vec::new())
        }
        VecMethod::Len => {
            let l = receiver(env)?;
            let (len, ..) = shape(env, l)?;
            env.set(dest, Val::Sym(len, Sign::Unsigned));
            Ok(Vec::new())
        }
        VecMethod::IsEmpty => {
            let l = receiver(env)?;
            let (len, ..) = shape(env, l)?;
            env.set(dest, Val::Bool(smt::eq_const(len, 0)));
            Ok(Vec::new())
        }
        VecMethod::Pop => {
            let l = receiver(env)?;
            let (len, elem_w, _, poisoned) = shape(env, l)?;
            let empty = smt::eq_const(len, 0);
            let nonempty = smt::not(empty);
            env.set_discriminant(
                dest.local,
                Val::Sym(
                    smt::ite(
                        nonempty,
                        smt::word(intrinsics::SOME_TAG, 1),
                        smt::word(intrinsics::NONE_TAG, 1),
                    ),
                    Sign::Unsigned,
                ),
            );
            // The popped element is the last one, so it can be pinned only when the
            // length is a constant. `pop` removes it, so the record goes too.
            if let Some(k) = smt::evaluate(len, |_| None) {
                if k > 0 && !poisoned {
                    if let Some((elem, sign)) = env.index_elem(l, k - 1) {
                        env.set_payload(
                            dest.local,
                            intrinsics::SOME_TAG,
                            Val::Sym(elem, sign),
                            elem_w,
                        );
                    }
                    if let Some(s) = env.indexed.get_mut(&l) {
                        s.elems.remove(&(k - 1));
                    }
                }
            }
            if let Some(s) = env.indexed.get_mut(&l) {
                s.len = smt::ite(nonempty, smt::sub(len, smt::word(1, USIZE_WIDTH)), len);
            }
            Ok(Vec::new())
        }
        VecMethod::Index => {
            let l = receiver(env)?;
            let (len, ..) = shape(env, l)?;
            // `v[i]` — the index must be a constant. A `Vec` has no finite domain to
            // enumerate (its length is a tracked term, not a type constant), so a
            // symbolic index has no chain to build and is refused.
            let k = match args.get(1) {
                Some(Operand::Const(Const::UInt(v, _))) => u64::try_from(*v).ok(),
                Some(Operand::Copy(p) | Operand::Move(p)) => match env.locals.get(&p.local) {
                    Some(Val::Sym(v, _)) => smt::evaluate(*v, |_| None),
                    _ => None,
                },
                _ => None,
            };
            let Some(k) = k else {
                return Err(format!(
                    "`{name}` with an index that is not a constant is not modelled"
                ));
            };
            let (elem, sign) = env
                .index_elem(l, k)
                .ok_or_else(|| format!("`{name}` on a receiver whose elements are not modelled"))?;
            // `v[k]` returns `&T`; model the reference as its referent and record the
            // element identity so a later `*` reads the element.
            env.set(dest, Val::Sym(elem, sign));
            env.slice_elem_ref.insert(dest.local, ElemId::Leaf((l, k)));
            // The bounds check `k < len` is `core`'s, not the dump's, so the model
            // must emit it: an out-of-range index panics, and a model that skipped
            // the check would call it panic-free.
            let out_of_bounds = smt::ule_const(len, k);
            Ok(vec![Obligation {
                kind: ObligationKind::Panic {
                    message: format!("index out of bounds: the index is {k}"),
                },
                verdict: find_obligation(smt::and(path, out_of_bounds), pins),
            }])
        }
        VecMethod::Deref | VecMethod::AsSlice => {
            let l = receiver(env)?;
            let s =
                env.indexed.get(&l).cloned().ok_or_else(|| {
                    format!("`{name}` on a receiver whose length is not modelled")
                })?;
            // The destination is the same store viewed as a slice: the element
            // variables are shared (same `Var`s), and the length is the vector's
            // current length, fixed for this borrow.
            env.indexed.insert(
                dest.local,
                Indexed { len_mutable: false, fixed_len: None, slice_steps: None, ..s },
            );
            Ok(Vec::new())
        }
    }
}
