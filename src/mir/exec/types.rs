//! Type questions asked of a place or an operand: width, length, layout constants.

use crate::mir::exec::env::Env;
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{Const, EnumLayout, MirFn, Operand, Place, Proj, Ty, USIZE_WIDTH};
use crate::smt;
use std::collections::BTreeMap;

/// The `size_of` a `SizedTypeProperties::SIZE` constant names, from its path
/// `<T as std::mem::SizedTypeProperties>::SIZE`.
///
/// Only `SIZE != 0` is used (the compiler's null check before a `Box` deref), so a
/// primitive's size is exact and any other type is a nonzero placeholder -- a
/// zero-sized type's `SIZE` is `0`, but the null check folds to `false` either way.
pub(super) fn size_of_type_name(name: &str) -> u64 {
    let ty = name
        .split_once('<')
        .and_then(|(_, r)| r.split_once(" as "))
        .map(|(t, _)| t.trim())
        .unwrap_or("");
    match ty {
        "u8" | "i8" | "bool" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" | "char" | "f32" => 4,
        "u64" | "i64" | "usize" | "isize" | "f64" => 8,
        "u128" | "i128" => 16,
        _ => 1,
    }
}

/// The `align_of` a `SizedTypeProperties::ALIGN` constant names, from its path
/// `<T as std::mem::SizedTypeProperties>::ALIGN`.
///
/// The deref's alignment check is `address & (ALIGN - 1) == 0`, and the pointer
/// token the model stores is a large power of two, so any alignment up to that
/// power passes. An unknown type's alignment is `1` (no mask), the conservative
/// value: it never makes an aligned pointer look misaligned.
pub(super) fn align_of_type_name(name: &str) -> u64 {
    let ty = name
        .split_once('<')
        .and_then(|(_, r)| r.split_once(" as "))
        .map(|(t, _)| t.trim())
        .unwrap_or("");
    match ty {
        "u16" | "i16" => 2,
        "u32" | "i32" | "char" | "f32" => 4,
        "u64" | "i64" | "usize" | "isize" | "f64" => 8,
        "u128" | "i128" => 16,
        _ => 1,
    }
}

/// A short, printable name for a type, for a refusal message.
pub(super) fn ty_label(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::U8 => "u8".into(),
        Ty::U16 => "u16".into(),
        Ty::U32 => "u32".into(),
        Ty::U64 => "u64".into(),
        Ty::U128 => "u128".into(),
        Ty::Usize => "usize".into(),
        Ty::I8 => "i8".into(),
        Ty::I16 => "i16".into(),
        Ty::I32 => "i32".into(),
        Ty::I64 => "i64".into(),
        Ty::I128 => "i128".into(),
        Ty::Isize => "isize".into(),
        Ty::Unit => "()".into(),
        Ty::Ref(inner) => format!("&{}", ty_label(inner)),
        Ty::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(ty_label).collect();
            format!("({})", parts.join(", "))
        }
        Ty::Array(inner, n) => format!("[{}; {}]", ty_label(inner), n),
        Ty::Slice(inner) => format!("[{}]", ty_label(inner)),
        Ty::Other(s) => s.clone(),
    }
}

/// The declared type of an operand, for the enum-method glue checks.
pub(super) fn operand_ty(f: &MirFn, o: &Operand) -> Option<Ty> {
    match o {
        Operand::Copy(p) | Operand::Move(p) => type_of_place(f, p),
        Operand::Const(Const::UInt(_, Some(t))) => Some(t.clone()),
        Operand::Const(_) => None,
    }
}

/// The tag width for a place whose type is an enum: the discriminants', matching what
/// `spec::FieldEnv::bind_enum` binds a contract's tag to.
///
/// The dump declares an enum local as `isize`, but the tag's *domain* is the set
/// of variant discriminants, so their width is the one that can hold every tag
/// and no more. Using it here keeps a locally built enum's tag in the same width
/// as a seeded one, which is what makes `discriminant` read both back
/// consistently.
pub(super) fn enum_tag_width(
    f: &MirFn,
    p: &Place,
    enums: &BTreeMap<String, EnumLayout>,
) -> Option<u8> {
    let Ty::Other(name) = type_of_place(f, p)? else { return None };
    let def = enums.get(&name)?;
    if def.variants.is_empty() {
        return None;
    }
    Some(def.tag_width())
}

/// The declared width of a place, following one level of tuple/array projection.
pub(super) fn width_of(f: &MirFn, p: &Place) -> Option<u8> {
    let mut ty = f.ty_of(p.local)?.clone();
    for pr in &p.proj {
        ty = match (pr, &ty) {
            (Proj::Field(i), Ty::Tuple(ts)) => ts.get(*i as usize)?.clone(),
            (Proj::Index(_), Ty::Array(inner, _) | Ty::Slice(inner)) => (**inner).clone(),
            // `*r` for a `&T` has type `T`. The dump prints the deref as
            // `(*_1)` with no type, so the width has to come from the referent
            // the local was declared with. This is the same transparency the
            // executor applies when it reads the value.
            (Proj::Deref, Ty::Ref(inner)) => (**inner).clone(),
            // A downcast yields the payload, whose type the dump does not print
            // here. Reading it as the base type would mis-size the value: the
            // `u8` inside `Option<u8>` is not the `Option<u8>` local. The caller
            // supplies the width from the operator instead, so this declines.
            (Proj::Downcast(_), _) => return None,
            _ => return None,
        };
    }
    match &ty {
        Ty::Ref(inner) => inner.width(),
        t => t.width(),
    }
}

/// Whether the `i`-th argument is an indexed value passed through a reference
/// (`&[T]` or `&mut [T; N]`) rather than by value (`[T; N]`).
///
/// The distinction decides what a call does to the caller's store: a reference
/// shares it (the callee's post-state is the caller's), a by-value array is the
/// callee's own copy (the caller's is unchanged). Reading it off the callee's
/// declared parameter type is what keeps the two apart, because the *caller's*
/// operand type is the same for both.
/// True when argument `i` is passed by reference, so the callee's post-state for
/// that local is the caller's storage and must be copied back on return.
pub(super) fn arg_is_ref(f: &MirFn, i: usize) -> bool {
    let Some(&l) = f.arg_locals.get(i) else { return false };
    matches!(f.ty_of(l), Some(Ty::Ref(_)))
}

/// The declared type of a place, resolving the projections the dump spells out.
///
/// A projection changes the type, and therefore the signedness: a `u8` element of
/// an `[u8; 4]` is unsigned, and a field of a tuple is whatever that field's type
/// is. Reading signedness off the base local would read the *wrong* type for
/// exactly the operands this exists to classify.
///
/// A struct-field projection is not resolvable here -- the dump prints
/// `_1: Config` and says nothing about `Config`'s layout -- so it returns `None`,
/// which the caller treats as "refuse" rather than "unsigned". In practice rustc
/// copies a field into a temp before using it as a binary operand, so this is the
/// defensive case; refusing is still the right answer if the shape ever changes.
/// The length of the slice or array a place denotes, or `Unknown`.
///
/// Both `PtrMetadata(p)` (a `&[T]`, from 1.99 on) and `Len(p)` (the same query
/// printed by older compilers, and an array's length) read through this. The place
/// is followed to its pointee first, so `_2 = _3 as &[u8]` after `_3 = &_1` names
/// `_1` here -- the place whose length is actually wanted.
pub(super) fn length_of(env: &Env, f: &MirFn, p: &Place) -> Val {
    let p = env.pointee(p);
    // A reference *argument* is modelled as its referent, so one leading `Deref`
    // on such a local is transparent -- the same rule `set` and `get` apply. A
    // reference stored in a *field* is read as `((*_1).0)`, so the deref is the
    // head of a longer projection; stripping it is what makes the rest of the
    // chain a field path this reader can key on.
    let mut p = p;
    if matches!(p.proj.first(), Some(Proj::Deref)) && env.deref_ok.contains_key(&p.local) {
        p.proj.remove(0);
    }
    let p = &p;
    // A slice- or `str`-typed *field*: `self.slice.len()`. The chain is all `Field`
    // steps, and the length is the symbolic input bound for that path -- until a
    // write replaces that field, at which point `forget_field_lens` drops the seed
    // and the answer is unknown. A field whose *type* is an array is the exception:
    // its length is the type's constant, so it survives the write (`h.arr = [9, 1,
    // 2, 3]` still has four elements). Falling through to the *base local's*
    // stores here would answer a field read with a length that belongs to a
    // different value.
    if !p.proj.is_empty() {
        let mut chain = Vec::with_capacity(p.proj.len());
        for pr in &p.proj {
            match pr {
                Proj::Field(i) => chain.push(*i),
                _ => break,
            }
        }
        if chain.len() == p.proj.len() {
            if let Some(len) = env.field_lens.get(&(p.local, chain)) {
                return Val::Sym(*len, Sign::Unsigned);
            }
            return match type_of_place(f, p) {
                Some(Ty::Array(_, n)) => Val::Sym(smt::word(n, USIZE_WIDTH), Sign::Unsigned),
                _ => Val::Unknown,
            };
        }
        // A projection that is not all fields (`(*_v)`, a `Downcast`) is the base
        // local's own value seen through one step, so it falls through to the
        // stores below rather than being answered here -- that is what makes
        // `v.as_slice()[0]`'s bounds check read the `Vec`'s tracked length. Only a
        // *field* path has a length of its own to look up.
    }
    // A bare local, or one unresolved dereference of it, denotes the value the
    // stores below track. An *indexed* or downcast step selects a different value:
    // `&a[0]` on an `a: &[[u8; 2]]` is a two-element slice, and answering it with
    // the outer slice's length proved `s.len() == 1` for a body Rust runs as 2.
    // Such a place is answered by its own type (an array's length is the type's
    // constant) or not at all.
    let transparent = p.proj.is_empty() || (p.proj.len() == 1 && matches!(p.proj[0], Proj::Deref));
    if !transparent {
        return match type_of_place(f, p) {
            Some(Ty::Array(_, n)) => Val::Sym(smt::word(n, USIZE_WIDTH), Sign::Unsigned),
            _ => Val::Unknown,
        };
    }
    match env.indexed.get(&p.local) {
        // A slice argument, whose length is a symbolic input.
        // A length is a `usize`, so it is unsigned.
        Some(s) => Val::Sym(s.len, Sign::Unsigned),
        // An *array* has its length in its type, not in `indexed`, so an unsized
        // `&[T; N]` would otherwise read unknown. The length is the type's
        // constant -- not a guess, and not a fresh variable: `[T; N]` coerces to a
        // slice of exactly `N`, so the two are the same number and a contract that
        // writes `a.len() == 4` on an `a: [u8; 4]` has something to agree with.
        None => match type_of_place(f, p) {
            Some(Ty::Array(_, n)) => Val::Sym(smt::word(n, USIZE_WIDTH), Sign::Unsigned),
            // A string literal (`const "ab"`) has a *constant* byte length, kept
            // in the string store. It is the receiver of `str::len`/`is_empty` and
            // the source of `String::from`/`push_str`, so its length is read here
            // rather than left unknown.
            _ => match env.strs.get(&p.local) {
                Some(text) => Val::Sym(smt::word(text.len() as u64, USIZE_WIDTH), Sign::Unsigned),
                None => Val::Unknown,
            },
        },
    }
}

pub(super) fn type_of_place(f: &MirFn, p: &Place) -> Option<Ty> {
    let mut ty = f.ty_of(p.local)?.clone();
    for pr in &p.proj {
        ty = match (pr, &ty) {
            (Proj::Field(i), Ty::Tuple(ts)) => ts.get(*i as usize)?.clone(),
            (Proj::Index(_), Ty::Array(inner, _)) => (**inner).clone(),
            // A subscript that is a local names the same element as a constant one,
            // so it types the same. Without this `type_of_place` refused
            // `a[_3]`/`other[_4]` and the whole-element rebase that needs the
            // element's type never ran.
            (Proj::IndexVar(_), Ty::Array(inner, _) | Ty::Slice(inner)) => (**inner).clone(),
            (Proj::Deref, Ty::Ref(inner)) => (**inner).clone(),
            (Proj::Downcast(_), _) => return None,
            _ => return None,
        };
    }
    Some(ty)
}
