//! What a `drop` terminator does: nothing, a user destructor, or a refusal.

use crate::mir::exec::models::container::{box_elem_ty, vec_elem_ty};
use crate::mir::exec::models::iter::array_into_iter_elem;
use crate::mir::exec::types::ty_label;
use crate::mir::parse::{MirProgram, Ty};
use crate::mir::spec;
use std::collections::BTreeMap;

/// True when a `drop` of this type runs nothing.
///
/// A type with no drop glue -- an integer, `bool`, `()`, a reference, a function
/// pointer, or an aggregate of such -- has no destructor, so its `drop`
/// terminator changes no state and the executor skips it. This is the common
/// case: `let v = [1u8, 2];` lowers to a `drop(_2)` on the array, and before this
/// was recognised every function holding such a local was `incomplete`.
///
/// An `Other` type is the unknown case, and it is *not* a no-op: it may name a
/// `Vec`, a `String`, a `Box`, a guard, or a user struct with a `Drop` field, any
/// of which has a destructor. Treating it as nothing to run would be a false
/// proof whenever that destructor is observable, so it is refused instead. A
/// user `impl Drop` for it is found by [`drop_destructor`] and executed; a
/// A *bare* standard container whose destructor runs no `Drop` (`Box<T>`,
/// `String`, `Vec<T>` with a glue-free element).
///
/// rustc prints a function *argument*'s type by its shortest crate-unique path, so
/// a `Box<u8>` argument's `drop` names `Box<u8>` rather than `std::boxed::Box<u8>`.
/// A bare name is only the standard type when the crate declares no struct of that
/// name: a user `struct Box` shadowing it would otherwise be read as glue-free and
/// hide a panicking destructor, which is a false proof. The declared layouts are
/// what settle it, so this takes them.
pub(super) fn std_container_glue_free(
    ty: &Ty,
    structs: &BTreeMap<String, spec::StructDef>,
) -> bool {
    let Ty::Other(name) = ty else { return false };
    let head = name.split('<').next().unwrap_or(name).trim();
    let elem = || crate::mir::spec::angle_inner(name).map(|t| drop_is_noop(&Ty::parse(t)));
    match head {
        "std::boxed::Box" | "alloc::boxed::Box" => elem().unwrap_or(false),
        "Box" => !structs.contains_key(head) && elem().unwrap_or(false),
        "std::string::String" | "alloc::string::String" => true,
        "String" => !structs.contains_key(head),
        "std::vec::Vec" | "alloc::vec::Vec" => elem().unwrap_or(false),
        "Vec" => !structs.contains_key(head) && elem().unwrap_or(false),
        _ => false,
    }
}

/// container is refused. See the `Term::Drop` executor arm.
pub(super) fn drop_is_noop(ty: &Ty) -> bool {
    match ty {
        Ty::Bool
        | Ty::Char
        | Ty::U8
        | Ty::U16
        | Ty::U32
        | Ty::U64
        | Ty::U128
        | Ty::Usize
        | Ty::I8
        | Ty::I16
        | Ty::I32
        | Ty::I64
        | Ty::I128
        | Ty::Isize
        | Ty::Unit
        | Ty::Ref(_) => true,
        Ty::Tuple(ts) => ts.iter().all(drop_is_noop),
        Ty::Array(inner, _) => drop_is_noop(inner),
        Ty::Slice(inner) => drop_is_noop(inner),
        // A `Vec<T>` is glue-free exactly when `T` is: the container's own
        // destructor only runs `T`'s, so a `Vec<u8>` runs nothing observable. The
        // `T` is read from the printed name; a `T` that is itself an unmodelled
        // type (`Ty::Other`) is *not* glue-free by this test, which is the
        // conservative direction -- it is refused by the `has_field_glue` check
        // rather than assumed to be a no-op.
        Ty::Other(name) => {
            // A slice iterator holds a reference (glue-free); an array iterator
            // holds `T`s, so it is glue-free exactly when `T` is.
            if name.contains("slice::Iter") {
                return true;
            }
            // A standard `String` is a `Vec<u8>` underneath: its destructor only
            // frees the byte buffer, which runs no `Drop`, so it is glue-free. The
            // *qualified* path is checked (`std::string::String`), so a user
            // `struct String` is not treated as the container.
            if name.contains("string::String") {
                return true;
            }
            // A `Box<T>` runs `T`'s destructor, so it is glue-free exactly when `T`
            // is: `Box<u8>` yes, `Box<PanicOnDrop>` no. The head is the full path,
            // so a user `struct Box` is not the container.
            if let Some(elem) = box_elem_ty(name) {
                return drop_is_noop(&elem);
            }
            if let Some(elem) = array_into_iter_elem(name) {
                return drop_is_noop(&elem);
            }
            match vec_elem_ty(name) {
                Some(elem) => drop_is_noop(&elem),
                None => false,
            }
        }
    }
}

/// The index of the `impl Drop` body for a type, if the dump has one.
///
/// A user `impl Drop for T` prints its definition as `<impl at FILE:L:C: L:C>::drop`,
/// so the *owner* of the impl block -- not the type's name spelling -- is what
/// identifies it: `Ty::Other("Guard")` names the type, and the impl block whose
/// owner is `Guard` holds the destructor. A type with no `impl Drop` in the dump
/// -- a `Vec`, a `String`, a `Box`, or any struct with no explicit destructor --
/// has no candidate here, which is what lets the caller refuse it rather than
/// treat the drop as a no-op.
///
/// More than one candidate is refused (the caller gets `None`): two `impl Drop`
/// blocks for one owner is not something a valid crate contains, and picking one
/// would be a guess.
pub(super) fn drop_destructor(prog: &MirProgram, ty: &Ty) -> Option<usize> {
    let Ty::Other(name) = ty else { return None };
    // The impl's owner is stored bare (`Guard`); the type is too, but it may carry
    // a path (`m::Guard`) or generics (`Wrapper<u8>`) the owner does not, so the
    // last `::` segment of the type is what is compared.
    let bare = name.rsplit("::").next().unwrap_or(name);
    let bare = bare.split('<').next().unwrap_or(bare);
    let mut hit = None;
    for (i, f) in prog.fns.iter().enumerate() {
        if f.name.rsplit("::").next() != Some("drop") {
            continue;
        }
        // The snapshot line: `impl_traits`/`impl_owners` are keyed by it.
        let Some(loc) = f.impl_snap else { continue };
        // The *trait* has to be `Drop`. A method named `drop` on any other trait
        // (`trait NotDrop { fn drop(&mut self); }`) is not Rust's destruction hook,
        // and executing it as though it were hides the real field destruction --
        // a false proof (`Outer { inner: Inner }` with an empty `NotDrop::drop` on
        // `Outer` and a panicking `Inner::drop` came back `Verified`). The trait
        // path rustc prints for the standard library's `Drop` is the bare `Drop`
        // (a local trait is qualified with its own module, `m::NotDrop`), so the
        // last `::` segment is what is compared, exactly as the owner is.
        match prog.impl_traits.get(&loc) {
            Some(t) if t.rsplit("::").next() == Some("Drop") => {}
            _ => continue,
        }
        let Some(owner) = prog.impl_owners.get(&loc) else { continue };
        let owner_bare = owner.split('<').next().unwrap_or(owner);
        if owner_bare == bare {
            if hit.is_some() {
                return None;
            }
            hit = Some(i);
        }
    }
    hit
}

/// Whether a type has *any* drop glue -- a user `Drop` impl, or a field (at any
/// depth) that does.
///
/// This is what makes the `drop` handler sound for an aggregate. rustc's `drop`
/// terminator destroys the *whole* value, not only the user-written destructor:
/// after `Outer::drop` returns, Rust also destroys `Outer`'s fields. A frontend
/// that runs only the outer destructor therefore misses a field destructor that
/// can panic, and an empty outer destructor *hides* it -- `Outer { inner: Inner }`
/// with an empty `Outer::drop` and a panicking `Inner::drop` was reported
/// `Verified`.
///
/// `Ok(false)` is "no glue anywhere"; `Ok(true)` is "some glue"; `Err` is a type
/// this tool cannot decide (a container whose destructor it does not model), and
/// the caller refuses rather than assuming. The layout comes from `structs`, read
/// from the same source as the contracts; a type with no layout and no `Drop` impl
/// is a container, which is the `Err` case.
pub(super) fn has_drop_glue(
    prog: &MirProgram,
    structs: &BTreeMap<String, spec::StructDef>,
    ty: &Ty,
) -> Result<bool, String> {
    match ty {
        Ty::Bool
        | Ty::Char
        | Ty::U8
        | Ty::U16
        | Ty::U32
        | Ty::U64
        | Ty::U128
        | Ty::Usize
        | Ty::I8
        | Ty::I16
        | Ty::I32
        | Ty::I64
        | Ty::I128
        | Ty::Isize
        | Ty::Unit
        | Ty::Ref(_) => Ok(false),
        Ty::Tuple(ts) => {
            for t in ts {
                if has_drop_glue(prog, structs, t)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Ty::Array(inner, _) | Ty::Slice(inner) => has_drop_glue(prog, structs, inner),
        Ty::Other(name) => {
            if drop_destructor(prog, ty).is_some() {
                return Ok(true);
            }
            // A slice iterator holds a reference (glue-free); an array iterator
            // holds `T`s, so its glue is `T`'s.
            if name.contains("slice::Iter") {
                return Ok(false);
            }
            if let Some(elem) = array_into_iter_elem(name) {
                return has_drop_glue(prog, structs, &elem);
            }
            match spec::struct_lookup(structs, name) {
                Some(def) => {
                    for (_, fty) in &def.fields {
                        if has_drop_glue(prog, structs, fty)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                // No layout and no `Drop` impl: a container (`Vec`, `String`, a
                // guard) whose destructor this tool does not model. Whether it has
                // observable glue is unknown, so the caller must refuse.
                None => Err(format!("the drop glue of `{}` is not modelled", ty_label(ty))),
            }
        }
    }
}

/// Whether destroying a value of `ty` also destroys a *field* (at any depth)
/// whose own destructor would have to run.
///
/// The `drop` handler runs one destructor body per terminator. When a value's
/// destruction also destroys a field -- `Outer { inner: Inner }` with a `Drop`
/// for `Outer` destroys `inner` too -- running only the user destructor skips the
/// field's, and an empty outer destructor *hides* a panicking inner one: that was
/// a false proof (`Outer` came back `Verified`).
///
/// The layout comes from the source, exactly as [`has_drop_glue`]'s does. A type
/// with no layout is a container or a unit-like item; a container's fields are
/// unknown, so it is refused rather than assumed field-free.
pub(super) fn has_field_glue(
    prog: &MirProgram,
    structs: &BTreeMap<String, spec::StructDef>,
    ty: &Ty,
) -> Result<bool, String> {
    match ty {
        Ty::Bool
        | Ty::Char
        | Ty::U8
        | Ty::U16
        | Ty::U32
        | Ty::U64
        | Ty::U128
        | Ty::Usize
        | Ty::I8
        | Ty::I16
        | Ty::I32
        | Ty::I64
        | Ty::I128
        | Ty::Isize
        | Ty::Unit
        | Ty::Ref(_) => Ok(false),
        Ty::Tuple(ts) => {
            for t in ts {
                if has_drop_glue(prog, structs, t)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Ty::Array(inner, _) | Ty::Slice(inner) => has_drop_glue(prog, structs, inner),
        Ty::Other(name) => {
            if name.contains("slice::Iter") {
                return Ok(false);
            }
            if let Some(elem) = array_into_iter_elem(name) {
                return has_field_glue(prog, structs, &elem);
            }
            match spec::struct_lookup(structs, name) {
                Some(def) => {
                    for (_, fty) in &def.fields {
                        if has_drop_glue(prog, structs, fty)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                None => Err(format!("the fields of `{}` are not modelled", ty_label(ty))),
            }
        }
    }
}
