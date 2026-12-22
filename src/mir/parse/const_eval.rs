//! A concrete folder for an expression-bodied `const`: every operand a literal, or a refusal.

use crate::mir::parse::ir::{
    BinOp, Const, EnumLayout, MirFn, Operand, Place, Proj, Rvalue, Stmt, Term, Ty, UnOp,
};
use crate::mir::parse::program::parse_fn_body;
use std::collections::BTreeMap;

/// A concrete value read by [`fold_const_block`].
///
/// Deliberately *not* the symbolic `Val`: a `const` item's body is const-evaluated
/// by rustc, so every operand is a literal and the whole block is a concrete
/// computation. Folding it with the symbolic engine would be circular -- the
/// symbolic engine's `const` table is what this feeds -- so it is a small,
/// separate interpreter over the parsed blocks. A width and a signedness travel
/// with a word because a cast and a comparison both need them, and a value that
/// forgot its sign would read `-1i8` as `255`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CVal {
    /// A bit-vector: the value, its width, and whether its type is signed.
    Word(u64, u8, bool),
    Bool(bool),
}

impl CVal {
    pub(super) fn width(self) -> u8 {
        match self {
            CVal::Word(_, w, _) => w,
            CVal::Bool(_) => 1,
        }
    }

    fn word(self) -> Option<u64> {
        match self {
            CVal::Word(v, _, _) => Some(v),
            CVal::Bool(b) => Some(b as u64),
        }
    }

    fn signed(self) -> bool {
        matches!(self, CVal::Word(_, _, true))
    }

    /// A condition's truth: a `bool` is itself, a bit-vector is non-zero -- the
    /// same reading the executor gives an assert condition.
    fn as_bool(self) -> Option<bool> {
        match self {
            CVal::Bool(b) => Some(b),
            CVal::Word(v, _, _) => Some(v != 0),
        }
    }
}

/// The all-ones mask for a width.
fn c_mask(w: u8) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// Whether a width is one the folder's 64-bit `CVal` can hold.
///
/// A 128-bit literal (`const HUGE: i128 = 1 + 2`) reaches the folder as an
/// `AddWithOverflow` whose width is 128, and the exact overflow test negates
/// `1i128 << 127`, i.e. `i128::MIN` -- a panic in a debug build, at *parse* time
/// and for an item no selected function even names. The 64-bit word cannot carry
/// such a value, so the folder refuses it: the item stays unmodelled and a
/// contract that named it is a skip, never a crash and never a wrong fold.
fn c_width_ok(w: u8) -> bool {
    w <= 64
}

/// The signed reading of a `w`-bit pattern, sign-extended to `i128`.
fn c_signed(v: u64, w: u8) -> i128 {
    if w >= 64 {
        v as i64 as i128
    } else {
        let sh = 64 - w;
        (((v << sh) as i64) >> sh) as i128
    }
}

/// The value of a `Const` at a known width, when it is a literal or a path to an
/// item already folded.
///
/// A const body refers to another item by path (`const LIMIT` in `LIMIT + 1`),
/// and that item is printed *before* this one, so it is already in `consts`. A
/// path that is not there -- a `const` this pass has not folded, an associated
/// constant, an enum variant construction -- is refused, which leaves the item
/// unmodelled.
fn cval_of_const(c: &Const, want: Option<u8>, consts: &BTreeMap<String, Const>) -> Option<CVal> {
    match c {
        Const::Bool(b) => Some(CVal::Bool(*b)),
        Const::UInt(v, ty) => {
            let w = ty.as_ref().and_then(|t| t.width()).or(want)?;
            // A 128-bit literal is wider than the folder's word; see
            // [`c_width_ok`].
            if !c_width_ok(w) {
                return None;
            }
            let signed = ty.as_ref().is_some_and(|t| t.is_signed());
            if w == 1 {
                return Some(CVal::Bool(*v != 0));
            }
            Some(CVal::Word((*v as u64) & c_mask(w), w, signed))
        }
        Const::Other(name) => cval_of_const(consts.get(name)?, want, consts),
        // `()` is not a literal this folder can take, and a string has no word.
        Const::Unit | Const::Str(_) | Const::Bytes(_) => None,
    }
}

/// The field-index chain of a place, when every projection is a tuple/struct
/// field. A deref, a subscript or a downcast has no key in the folder's store, so
/// it is refused rather than read from the wrong slot.
fn c_field_chain(proj: &[Proj]) -> Option<Vec<u32>> {
    let mut out = Vec::with_capacity(proj.len());
    for p in proj {
        match p {
            Proj::Field(k) => out.push(*k),
            _ => return None,
        }
    }
    Some(out)
}

/// A tuple component's type, for the `(T, bool)` a checked op yields.
fn c_component_ty(ty: &Ty, field: u32) -> Option<Ty> {
    match ty {
        Ty::Tuple(ts) => ts.get(field as usize).cloned(),
        _ => None,
    }
}

/// The type of a place, walking its projections from the local's declared type.
fn c_place_ty(f: &MirFn, p: &Place) -> Option<Ty> {
    let mut ty = f.ty_of(p.local)?.clone();
    for pr in &p.proj {
        ty = match pr {
            Proj::Field(k) => c_component_ty(&ty, *k)?,
            Proj::Index(_) => match &ty {
                Ty::Array(e, _) => (**e).clone(),
                _ => return None,
            },
            _ => return None,
        };
    }
    Some(ty)
}

/// Read an operand from the folder's store.
fn c_operand(
    env: &BTreeMap<(u32, Vec<u32>), CVal>,
    consts: &BTreeMap<String, Const>,
    o: &Operand,
    want: Option<u8>,
) -> Option<CVal> {
    match o {
        Operand::Const(c) => cval_of_const(c, want, consts),
        Operand::Copy(p) | Operand::Move(p) => {
            let chain = c_field_chain(&p.proj)?;
            env.get(&(p.local, chain)).copied()
        }
    }
}

/// A binary op on two concrete values, at `w` bits with the given signedness.
fn c_binop(op: BinOp, a: CVal, b: CVal, w: u8, signed: bool) -> Option<CVal> {
    use core::cmp::Ordering;
    if !c_width_ok(w) {
        return None;
    }
    let m = c_mask(w);
    match op {
        BinOp::Eq => Some(CVal::Bool(a.word()? == b.word()?)),
        BinOp::Ne => Some(CVal::Bool(a.word()? != b.word()?)),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let (x, y) = (a.word()?, b.word()?);
            let ord = if signed { c_signed(x, w).cmp(&c_signed(y, w)) } else { x.cmp(&y) };
            Some(CVal::Bool(match op {
                BinOp::Lt => ord == Ordering::Less,
                BinOp::Le => ord != Ordering::Greater,
                BinOp::Gt => ord == Ordering::Greater,
                BinOp::Ge => ord != Ordering::Less,
                _ => return None,
            }))
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
            let (x, y) = (a.word()?, b.word()?);
            let r = match op {
                BinOp::Add => x.wrapping_add(y),
                BinOp::Sub => x.wrapping_sub(y),
                BinOp::Mul => x.wrapping_mul(y),
                BinOp::BitAnd => x & y,
                BinOp::BitOr => x | y,
                BinOp::BitXor => x ^ y,
                _ => return None,
            };
            Some(CVal::Word(r & m, w, signed))
        }
        BinOp::Div | BinOp::Rem => {
            let (x, y) = (a.word()?, b.word()?);
            // A zero divisor would have panicked; rustc would not have emitted a
            // const that divides by zero, so refusing is the safe direction.
            if y == 0 {
                return None;
            }
            let r = if signed {
                let (sx, sy) = (c_signed(x, w), c_signed(y, w));
                // `MIN / -1` overflows; refuse rather than wrap into a value the
                // const never had.
                if sx == -(1i128 << (w - 1)) && sy == -1 {
                    return None;
                }
                if op == BinOp::Div { sx / sy } else { sx % sy }
            } else if op == BinOp::Div {
                (x / y) as i128
            } else {
                (x % y) as i128
            };
            Some(CVal::Word((r as u64) & m, w, signed))
        }
        BinOp::Shl | BinOp::Shr => {
            let (x, y) = (a.word()?, b.word()?);
            // A shift at or past the width would have panicked; refuse.
            if y >= w as u64 {
                return None;
            }
            let r = if op == BinOp::Shl {
                (x << y) & m
            } else if signed {
                (c_signed(x, w) >> y) as u64 & m
            } else {
                x >> y
            };
            Some(CVal::Word(r & m, w, signed))
        }
    }
}

/// Whether a binary op yields a `bool` whose operands keep their own type.
///
/// Such an op's width and signedness come from the operands, never from the
/// `bool` destination; see [`c_assign`].
fn is_comparison(op: BinOp) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
}

/// The width and signedness a comparison's two operands agree on.
///
/// A comparison compares like-typed operands, so a mismatch means they were not
/// read at a common width; comparing them would be meaningless, so it is refused
/// rather than guessed.
fn c_operand_shape(x: CVal, y: CVal) -> Option<(u8, bool)> {
    match (x, y) {
        (CVal::Word(_, wx, sx), CVal::Word(_, wy, sy)) if wx == wy && sx == sy => Some((wx, sx)),
        (CVal::Bool(_), CVal::Bool(_)) => Some((1, false)),
        _ => None,
    }
}

/// A unary op on a concrete value.
fn c_unop(op: UnOp, x: CVal, w: u8, signed: bool) -> Option<CVal> {
    if !c_width_ok(w) {
        return None;
    }
    match op {
        UnOp::Not => match x {
            CVal::Bool(b) => Some(CVal::Bool(!b)),
            CVal::Word(v, _, s) => Some(CVal::Word(!v & c_mask(w), w, s)),
        },
        UnOp::Neg => {
            let v = x.word()?;
            Some(CVal::Word(v.wrapping_neg() & c_mask(w), w, signed))
        }
    }
}

/// A checked binary op: the wrapped value *and* whether it overflowed.
///
/// The overflow flag is computed exactly, in a wider integer, rather than from a
/// bit test: the const body's own `assert(!flag)` is what decides whether the
/// constant is valid, and a wrong flag would either refuse a good constant or
/// fold a value the const never had.
fn c_checked(op: BinOp, a: CVal, b: CVal, w: u8, signed: bool) -> Option<(u64, bool)> {
    if !c_width_ok(w) {
        return None;
    }
    let (x, y) = (a.word()?, b.word()?);
    let m = c_mask(w);
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            if signed {
                let (sx, sy) = (c_signed(x, w), c_signed(y, w));
                let full = match op {
                    BinOp::Add => sx + sy,
                    BinOp::Sub => sx - sy,
                    BinOp::Mul => sx * sy,
                    _ => return None,
                };
                let lo = -(1i128 << (w - 1));
                let hi = (1i128 << (w - 1)) - 1;
                Some(((full as u64) & m, full < lo || full > hi))
            } else {
                let (ux, uy) = (x as u128, y as u128);
                let full = match op {
                    BinOp::Add => ux + uy,
                    // `wrapping_sub` in `u128` is huge when `x < y`, which is
                    // exactly the underflow the `> m` test must catch.
                    BinOp::Sub => ux.wrapping_sub(uy),
                    BinOp::Mul => ux * uy,
                    _ => return None,
                };
                Some(((full as u64) & m, full > m as u128))
            }
        }
        _ => None,
    }
}

/// A cast to a concrete type at `dw` bits.
fn c_cast(x: CVal, ty: &Ty, dw: u8) -> Option<CVal> {
    if !c_width_ok(dw) {
        return None;
    }
    let v = x.word()?;
    let sw = x.width();
    let m = c_mask(dw);
    let r = if dw > sw && x.signed() {
        // A widening of a signed value sign-extends, so `-1i8 as i16` is `-1`.
        (c_signed(v, sw) as u64) & m
    } else {
        v & m
    };
    Some(CVal::Word(r & m, dw, ty.is_signed()))
}

/// Execute one assignment into the folder's store.
fn c_assign(
    f: &MirFn,
    env: &mut BTreeMap<(u32, Vec<u32>), CVal>,
    consts: &BTreeMap<String, Const>,
    dest: &Place,
    rv: &Rvalue,
) -> Option<()> {
    let dty = c_place_ty(f, dest)?;
    let chain = c_field_chain(&dest.proj)?;
    // A scalar destination's width, read per arm: a `CheckedBinary` writes a
    // *tuple*, whose width is not a single number, so forcing it up front would
    // refuse every checked op -- the shape every arithmetic const body has.
    let dw = dty.width();
    // Narrow a computed value to the destination's width, then store it. Reading
    // the operands happens first so the immutable and mutable borrows of `env`
    // never overlap.
    let narrow = |v: CVal| match (v, dw) {
        (CVal::Word(x, _, s), Some(w)) => CVal::Word(x & c_mask(w), w, s),
        (v, _) => v,
    };
    match rv {
        Rvalue::Use(o) => {
            let v = c_operand(env, consts, o, dw)?;
            env.insert((dest.local, chain), narrow(v));
        }
        Rvalue::Binary(op, a, b) => {
            if is_comparison(*op) {
                // The destination is a `bool`, but the operands keep their own
                // type (`_0 = Lt(const -1_i8, const 0_i8)` writes a `bool` local
                // from `i8` operands). Reading the width and sign off the `bool`
                // destination would compare the `-1i8` pattern, 255, as unsigned
                // and fold `-1i8 < 0i8` to *false* -- a false proof of a contract
                // that claims it. Take them from the operands instead.
                let x = c_operand(env, consts, a, None)?;
                let y = c_operand(env, consts, b, None)?;
                let (w, signed) = c_operand_shape(x, y)?;
                let v = c_binop(*op, x, y, w, signed)?;
                env.insert((dest.local, chain), narrow(v));
            } else {
                let w = dw?;
                let x = c_operand(env, consts, a, Some(w))?;
                let y = c_operand(env, consts, b, Some(w))?;
                let v = c_binop(*op, x, y, w, dty.is_signed())?;
                env.insert((dest.local, chain), narrow(v));
            }
        }
        Rvalue::Unary(op, a) => {
            let w = dw?;
            let x = c_operand(env, consts, a, Some(w))?;
            let v = c_unop(*op, x, w, dty.is_signed())?;
            env.insert((dest.local, chain), narrow(v));
        }
        Rvalue::CheckedBinary(op, a, b) => {
            let rty = c_component_ty(&dty, 0)?;
            let rw = rty.width()?;
            let x = c_operand(env, consts, a, Some(rw))?;
            let y = c_operand(env, consts, b, Some(rw))?;
            let (val, ovf) = c_checked(*op, x, y, rw, rty.is_signed())?;
            let mut c0 = chain.clone();
            c0.push(0);
            env.insert((dest.local, c0), CVal::Word(val, rw, rty.is_signed()));
            let mut c1 = chain;
            c1.push(1);
            env.insert((dest.local, c1), CVal::Bool(ovf));
        }
        Rvalue::Cast(o, ty) => {
            let w = dw?;
            let x = c_operand(env, consts, o, None)?;
            let v = c_cast(x, ty, w)?;
            env.insert((dest.local, chain), narrow(v));
        }
        // An aggregate, a reference, a length, a discriminant: nothing a
        // literal-folded `const` needs, and each refused rather than guessed.
        _ => return None,
    }
    Some(())
}

/// Fold a `const` item whose body is an expression, by interpreting it.
///
/// rustc prints a `const` that folds to a literal inline (`const K: u8 = const
/// 7_u8;`) but prints one built by an expression as its const-evaluated *body*,
/// with its own locals and basic blocks:
///
/// ```text
/// const NEXT: u8 = {
///     let mut _0: u8;
///     let mut _1: (u8, bool);
///     bb0: { _1 = AddWithOverflow(const 7_u8, const 4_u8); assert(!(_1.1), …); }
///     bb1: { _0 = move (_1.0); return; }
/// }
/// ```
///
/// The use site is still `_0 = const NEXT`, so without reading the body the item
/// stays an unreadable `Const::Other` and a contract that names it is skipped --
/// a lost proof. The body is parsed with [`parse_fn_body`], the same reader a
/// function uses, and then walked as a concrete computation: every operand is a
/// literal, so a branch is resolved by its actual value and an `assert` is
/// *checked* rather than assumed.
///
/// **It refuses more than it accepts, and each refusal is the safe direction.**
/// A call, a loop, an operand that is not a literal, a failed `assert`, a shift or
/// divide that would panic, a place with a non-field projection: each returns
/// `None`, which leaves the item unmodelled and the contract that named it
/// *unreadable* -- a skip, never a false proof. The walk is bounded by the block
/// count so a cyclic body cannot spin.
///
/// `start` is the line after the `const … = {` header, and `ret_ty` is the
/// declared type, which is the width and signedness the folded literal must carry
/// so the use site folds the way an inline literal would.
pub(super) fn fold_const_block(
    lines: &[&str],
    start: usize,
    ret_ty: Ty,
    enums: &BTreeMap<String, EnumLayout>,
    consts: &BTreeMap<String, Const>,
) -> Option<Const> {
    // A `const` declared wider than the folder's word (`i128`/`u128`) is refused
    // before its body is interpreted: the width-taking helpers would each have to
    // refuse it, and the exact overflow test would panic on `i128::MIN` first. See
    // [`c_width_ok`].
    if !ret_ty.width().is_some_and(c_width_ok) {
        return None;
    }
    let mut f = MirFn {
        name: String::new(),
        arg_locals: Vec::new(),
        ret_ty: ret_ty.clone(),
        locals: BTreeMap::new(),
        local_names: BTreeMap::new(),
        debug_bindings: Vec::new(),
        blocks: Vec::new(),
        written: std::collections::BTreeSet::new(),
        impl_loc: None,
        impl_snap: None,
    };
    f.locals.insert(0, ret_ty.clone());
    parse_fn_body(lines, start, &mut f, enums);

    let mut env: BTreeMap<(u32, Vec<u32>), CVal> = BTreeMap::new();
    let mut block = f.blocks.first()?.id;
    // A `const` body cannot loop (const eval requires termination), but the walk
    // is bounded anyway so a malformed body cannot spin the front end.
    let mut steps = 0usize;
    let limit = f.blocks.len() + 4;
    loop {
        steps += 1;
        if steps > limit {
            return None;
        }
        let b = f.blocks.iter().find(|b| b.id == block)?.clone();
        for s in &b.stmts {
            match s {
                Stmt::Nop => {}
                Stmt::Unknown(_) => return None,
                Stmt::Assign(dest, rv) => c_assign(&f, &mut env, consts, dest, rv)?,
            }
        }
        match &b.term {
            Term::Goto(t) => block = *t,
            Term::Return => {
                let v = env.get(&(0, Vec::new()))?;
                return c_const_of(*v, &ret_ty);
            }
            Term::Assert { cond, negated, target, .. } => {
                // The const body's own overflow and shift checks. rustc would not
                // have emitted a const whose check fails, so a failure here means
                // the body is not the shape this folder understands: refuse rather
                // than fold a value the const never had.
                let c = c_operand(&env, consts, cond, None)?.as_bool()?;
                let ok = if *negated { !c } else { c };
                if !ok {
                    return None;
                }
                block = *target;
            }
            Term::SwitchInt { discr, cases, otherwise } => {
                // A branch is resolved by its *value*, which is what makes the
                // "read the first arm" hazard the literal folder warns about
                // impossible here: only the taken edge is followed.
                let d = c_operand(&env, consts, discr, None)?.word()?;
                let mut next = *otherwise;
                for (k, t) in cases {
                    if *k as u64 == d {
                        next = *t;
                        break;
                    }
                }
                if next == usize::MAX {
                    return None;
                }
                block = next;
            }
            // A call, an `unreachable`, or an unmodelled terminator.
            _ => return None,
        }
    }
}

/// Turn a folded concrete value into the `Const` a use site folds.
///
/// The value carries `ret_ty` so the literal has the width and signedness the
/// item was declared with -- exactly the type suffix an inline literal prints --
/// which is what the use site reads the width and sign from.
fn c_const_of(v: CVal, ret_ty: &Ty) -> Option<Const> {
    match v {
        CVal::Bool(b) => Some(Const::Bool(b)),
        CVal::Word(x, w, _) => {
            if w == 1 {
                return Some(Const::Bool(x != 0));
            }
            Some(Const::UInt(x as u128, Some(ret_ty.clone())))
        }
    }
}
