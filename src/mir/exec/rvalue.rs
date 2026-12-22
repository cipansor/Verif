//! Evaluating operands and right-hand sides.

use crate::mir::exec::arith::{eval_binary, overflow_pred};
use crate::mir::exec::env::Env;
use crate::mir::exec::models::intrinsic::operand_width;
use crate::mir::exec::types::{
    align_of_type_name, enum_tag_width, length_of, size_of_type_name, type_of_place, width_of,
};
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{Const, MirFn, Operand, Place, Proj, Rvalue, Ty, UnOp};
use crate::smt;

/// Resolve an operand to a symbolic value.
pub(super) fn operand(env: &mut Env, o: &Operand) -> Val {
    match o {
        Operand::Copy(p) | Operand::Move(p) => {
            // A dereference of an addressed local names the place it addresses,
            // so `_2 = &_1; *_2` reads `_1` -- including through a subscript,
            // which is why the rewrite comes before `read_indexed`.
            let p = &env.resolve(p);
            // A slice element is created on first read, so it goes through the
            // mutable path before the ordinary one.
            if let Some(v) = env.read_indexed(p) {
                return v;
            }
            env.get(p)
        }
        Operand::Const(c) => match c {
            Const::UInt(v, ty) => match ty.as_ref().and_then(|t| t.width()) {
                Some(1) => Val::Bool(smt::truth(*v == 1)),
                // A constant's type suffix is the only place its signedness
                // appears -- `const 0_i8` versus `const 0_u8` -- so the sign is
                // read here, once, and travels with the value.
                Some(w) => {
                    // No suffix means the dump printed no type, so there is no
                    // sign to read. It is `Unknown`, not `Unsigned`: defaulting to
                    // unsigned here is exactly the false proof this type exists to
                    // prevent, and the callers refuse an `Unknown` sign.
                    let sign = ty.as_ref().map(Sign::of).unwrap_or(Sign::Unknown);
                    Val::Sym(smt::word(*v as u64, w), sign)
                }
                None => Val::Unknown,
            },
            Const::Bool(b) => Val::Bool(smt::truth(*b)),
            // A string or byte-string literal has no bit-vector, so it is not a
            // `Val`; the `core::fmt` model reads it through the env's string store
            // instead.
            Const::Str(_) | Const::Bytes(_) => Val::Unknown,
            // An enum variant *construction*: `Mode::Idle`. The dump prints it as
            // a path constant, and it is the one place a tag is a *known* value
            // rather than an input -- a locally built enum then has a constant
            // discriminant, which is what lets `let m = Mode::Idle; match m`
            // decide instead of leaving the switch unmodelled. The variant's index
            // is read from the program's enum layouts, the same table a downcast
            // resolves against, so the construction and the match agree by
            // construction.
            // A variant construction whose destination `eval_rvalue` could not
            // resolve (it has no enum layout) stays unknown; the well-typed path
            // is in `eval_rvalue::Use`, where the destination's width is known.
            // A named `const` item: `_0 = const K`, where the item's own body is
            // printed separately as `const K: u8 = const 5_u8;`. The value is
            // inlined from the table rather than left unknown, so the use site
            // folds. rustc const-evaluates the item, so its body is already a
            // literal with a type suffix -- which is where the width and sign
            // come from, exactly as for an inline literal.
            //
            // A path constant that is *not* a known `const` -- an enum variant
            // construction (`Mode::Idle`), or a constant whose body is an
            // expression rather than a literal -- stays unknown; the enum case is
            // resolved by the caller in `eval_rvalue`, which knows the
            // destination's width.
            Const::Other(name) => {
                // `<T as std::mem::SizedTypeProperties>::SIZE` is the compiler's
                // `size_of` in the null check before a `Box` deref. Only `!= 0` is
                // used, so the primitive sizes are exact and anything else is a
                // nonzero placeholder.
                if name.contains("SizedTypeProperties>::SIZE") {
                    return Val::Sym(smt::word(size_of_type_name(name), 64), Sign::Unsigned);
                }
                // The alignment the deref's mask is built from (`ALIGN - 1`).
                if name.contains("SizedTypeProperties>::ALIGN") {
                    return Val::Sym(smt::word(align_of_type_name(name), 64), Sign::Unsigned);
                }
                match env.consts.get(name) {
                    Some(Const::UInt(v, ty)) => match ty.as_ref().and_then(|t| t.width()) {
                        Some(1) => Val::Bool(smt::truth(*v == 1)),
                        Some(w) => {
                            let sign = ty.as_ref().map(Sign::of).unwrap_or(Sign::Unknown);
                            Val::Sym(smt::word(*v as u64, w), sign)
                        }
                        None => Val::Unknown,
                    },
                    Some(Const::Bool(b)) => Val::Bool(smt::truth(*b)),
                    _ => Val::Unknown,
                }
            }
            Const::Unit => Val::Unknown,
        },
    }
}

/// Evaluate an rvalue into a symbolic value.
pub(super) fn eval_rvalue(f: &MirFn, env: &mut Env, dest: &Place, rv: &Rvalue) -> Val {
    let dest_w = width_of(f, dest);
    match rv {
        Rvalue::Use(o) => {
            // A literal assigned to a typed place takes the place's width when
            // the dump did not print a suffix.
            if let Operand::Const(Const::UInt(v, None)) = o {
                if let Some(w) = dest_w {
                    // The literal has no suffix, so it takes the place's type --
                    // and therefore the place's signedness. A place whose type
                    // the dump did not print leaves the sign unknown, which the
                    // consumers refuse rather than read as unsigned.
                    let sign =
                        type_of_place(f, dest).map(|t| Sign::of(&t)).unwrap_or(Sign::Unknown);
                    return Val::Sym(smt::word(*v as u64, w), sign);
                }
            }
            let v = operand(env, o);
            // An enum variant *construction*: `_1 = Mode::Idle`. It is a
            // constant with no width of its own -- the enum's tag width is the
            // discriminants', which only the destination's enum layout knows --
            // so it is resolved here, against the destination, rather than in
            // `operand`. Getting the width right is what lets the tag be
            // `discriminant`-ed and compared against the arm constants.
            if let Operand::Const(Const::Other(name)) = o {
                if let Some(i) = crate::mir::parse::variant_index(name, &env.enums) {
                    // The discriminants' width wins over `dest_w`: the dump
                    // declares an enum local as `isize`, so `dest_w` is 64 and
                    // would put a locally built tag in a different width from a
                    // seeded one. The discriminants' width is the tag's real
                    // domain.
                    let w = enum_tag_width(f, dest, &env.enums).or(dest_w).unwrap_or(64);
                    env.set_discriminant(dest.local, Val::Sym(smt::word(i, w), Sign::Unsigned));
                    return Val::Agg;
                }
            }
            // A whole-struct copy (`c = d`) carries the value's *parts* across, so
            // `c.lo` afterwards reads `d.lo`. `Val::Agg` is returned when parts
            // moved, which is what tells `set` not to clear the parts just copied
            // -- the same convention an aggregate literal uses.
            if dest.proj.is_empty() {
                if let Operand::Copy(q) | Operand::Move(q) = o {
                    if env.copy_parts(q, dest.local) {
                        return Val::Agg;
                    }
                    // Reading an *element* of an array of aggregates (`_5 = copy
                    // _3[_6]`, the first half of `a[0] = b[0]`) hands over the
                    // element's leaf *scalar*, not its parts, so the leaves under
                    // that element have to be carried onto the temp explicitly.
                    // Without this they died at the temp: the assignment's re-root
                    // then found a scalar and the destination leaf read `Unknown`,
                    // leaving the contract `incomplete` in both directions.
                    if env.carry_elem_leaf_onto_local(q, dest.local) {
                        return Val::Agg;
                    }
                }
            }
            // A `&T` read out of a `first`/`get` Option's payload -- the `match`
            // desugaring's `_4 = copy ((_2 as Some).0)`, as opposed to `unwrap`'s
            // dedicated arm -- names the same slice element, so the reference's
            // later deref (`*_4`) must resolve. Propagating the entry onto the
            // destination is what lets the `match` form decide; without it the
            // deref finds no entry and the postcondition is unreadable.
            if dest.proj.is_empty() {
                if let Operand::Copy(q) | Operand::Move(q) = o {
                    if q.proj.iter().any(|p| matches!(p, Proj::Downcast(_))) {
                        if let Some(e) = env.slice_elem_ref.get(&q.local).cloned() {
                            env.slice_elem_ref.insert(dest.local, e);
                        }
                    }
                }
            }
            v
        }
        Rvalue::Binary(op, a, b) => {
            // The signedness of the *left* operand decides what `Shr` means and
            // what `<`/`<=`/`>`/`>=` mean; the amount's type is irrelevant and
            // rustc keeps it a distinct `u32`. That sign is now *in* the value
            // (`Val::Sym(word, sign)`), so there is no separate lookup that a
            // later caller could forget: an operand whose type cannot be resolved
            // is `Val::Unknown` here, and `eval_binary` refuses it rather than
            // reading it as unsigned.
            let (x, y) = (operand(env, a), operand(env, b));
            eval_binary(*op, x, y, dest_w)
        }
        Rvalue::CheckedBinary(op, a, b) => {
            // The tuple is `(result, overflowed)`. Field 0 gets the wrapped
            // result and field 1 the overflow predicate, so the `assert(!(_3.1))`
            // that follows has a real condition to check.
            // `_3` is `(uN, bool)`, which has no width; the operand width is
            // field 0's. Reading the width from the tuple instead gives 64 for
            // every type, which silently mis-sizes the overflow test.
            let w = width_of(f, &Place { local: dest.local, proj: vec![Proj::Field(0)] })
                .or(dest_w)
                .unwrap_or(64);
            let x = operand(env, a);
            let y = operand(env, b);
            let res = eval_binary(*op, x, y, Some(w));
            env.set(&Place { local: dest.local, proj: vec![Proj::Field(0)] }, res);
            match overflow_pred(*op, x, y, w) {
                Some(p) => {
                    env.set(&Place { local: dest.local, proj: vec![Proj::Field(1)] }, Val::Bool(p));
                }
                None => {
                    // No sound predicate is available for this operator at this
                    // width, so the overflow bit is unknown and the `assert` that
                    // reads it will report the path as unmodelled.
                    env.set(&Place { local: dest.local, proj: vec![Proj::Field(1)] }, Val::Unknown);
                }
            }
            Val::Agg
        }
        Rvalue::Unary(op, a) => {
            let v = operand(env, a);
            match (op, v) {
                (_, Val::Unknown) => Val::Unknown,
                (UnOp::Not, Val::Bool(p)) => Val::Bool(smt::not(p)),
                // `!x` is a bitwise complement, so the result has the operand's
                // type and keeps its sign. The mask must therefore be the
                // *operand's* width, which the value carries; `dest_w` is only a
                // cross-check. Deriving the mask from `dest_w` is right exactly
                // when the two agree, so a disagreement -- the dump and the value
                // disagreeing about the type -- is refused rather than masked at
                // a width the value does not have.
                (UnOp::Not, Val::Sym(s, sign)) => {
                    let w = smt::bits(s);
                    if dest_w.is_some_and(|dw| dw != w) {
                        return Val::Unknown;
                    }
                    Val::Sym(smt::bxor(s, smt::all_ones(w)), sign)
                }
                // `-x` is `0 - x`, which is the right bit pattern for every input
                // including `MIN` (it wraps back to `MIN`, which is what rustc's
                // own `assert(x != MIN)` guards and then computes anyway). The
                // result has the operand's type, so it keeps the operand's sign.
                (UnOp::Neg, Val::Sym(s, sign)) => match dest_w {
                    Some(w) => Val::Sym(smt::sub(smt::word(0, w), s), sign),
                    None => Val::Unknown,
                },
                _ => Val::Unknown,
            }
        }
        Rvalue::Cast(o, ty) => {
            // A cast between reference types (`&[u8; 4]` to `&[u8]`) does not
            // change *what* is addressed, only how it is described. The address
            // mapping is therefore carried across, which is what makes
            // `let r = &a; r.len()` on an array read the array's own length: the
            // `PtrMetadata` after the cast names the slice local, and only the
            // carried mapping gets it back to the array. A cast whose target is
            // not a reference is a numeric cast and carries nothing.
            if matches!(ty, Ty::Ref(_)) {
                if let Operand::Copy(q) | Operand::Move(q) = o {
                    let target = env.resolve(q);
                    // A reference cast preserves the *address*, which is what the
                    // source points at. When the source is itself an `addressed`
                    // reference the target is recorded; otherwise the source is a
                    // reference *argument* (modelled as its referent, so `pointee`
                    // is the argument itself), and the destination must point at it
                    // too. Without this, `let s = xs as &[u8]` (an unsize coercion)
                    // left `s` with no address, so `xs.iter()`/`s.len()` on the
                    // array argument could not reach the array's elements.
                    let p = env
                        .addressed
                        .get(&target.local)
                        .cloned()
                        .unwrap_or_else(|| env.pointee(&target));
                    env.addressed.insert(dest.local, p);
                }
            }
            let v = operand(env, o);
            // A cast to a raw pointer (`*const T`/`*mut T`) is a reinterpretation
            // of a 64-bit word: the `Box` deref's `(_2.0) as *const u8` and the
            // `as *const ()` / `as usize` chain that follows the null check all
            // carry one token. `Ty::width` has no width for a pointer type, so the
            // numeric arms below would refuse it; the pointer value is a `u64`.
            if let Ty::Other(s) = ty {
                if s.starts_with("*const ") || s.starts_with("*mut ") {
                    return match v {
                        Val::Sym(x, _) => Val::Sym(smt::truncate(x, 64), Sign::Unsigned),
                        _ => Val::Unknown,
                    };
                }
            }
            // The cast's *result* has the target type, so its sign is the
            // target's. The source's sign comes out of the value, which is what
            // decides whether a widening sign-extends or zero-fills.
            let out_sign = Sign::of(ty);
            match (v, ty.width()) {
                // Widening a *signed* value sign-extends: `-1i8 as i16` is `-1`,
                // not `255`. `truncate` zero-fills, so using it for every cast
                // modelled `-1i8 as i16` as `255` and proved
                // `requires: a == -1; ensures: ret == 255` -- a reachable false
                // proof. `sign_extend` truncates first when the target is no
                // wider, so a narrowing cast is unaffected. An *unsigned* source
                // zero-fills, which is what `truncate` does.
                (Val::Sym(s, src), Some(w)) => {
                    // A source sign the dump did not print is a refusal: zero
                    // -filling a signed value is the `-1i8 as i16` false proof,
                    // and sign-extending an unsigned one turns `255u8 as u16`
                    // into `65535`. Neither reading is safe to guess.
                    let bits = match src.known() {
                        Some(true) => smt::sign_extend(s, w),
                        Some(false) => smt::truncate(s, w),
                        None => return Val::Unknown,
                    };
                    Val::Sym(bits, out_sign)
                }
                (Val::Bool(p), Some(1)) => Val::Bool(p),
                (Val::Bool(p), Some(w)) => {
                    Val::Sym(smt::ite(p, smt::word(1, w), smt::word(0, w)), out_sign)
                }
                _ => Val::Unknown,
            }
        }
        Rvalue::Variant(name, ops) => {
            // An enum variant construction with a payload. The tag is the
            // variant's discriminant -- resolved against the program's enum
            // layouts, the same table a `match`'s downcast reads -- and the
            // operands are written as the variant's fields, so the downcast read
            // finds what the construction wrote.
            let Some(variant) = crate::mir::parse::variant_index(name, &env.enums) else {
                return Val::Unknown;
            };
            let w = enum_tag_width(f, dest, &env.enums).or(dest_w).unwrap_or(64);
            env.set_discriminant(dest.local, Val::Sym(smt::word(variant, w), Sign::Unsigned));
            for (i, o) in ops.iter().enumerate() {
                let v = operand(env, o);
                let pw = operand_width(f, o).unwrap_or(0);
                // The payload store holds *one* value per variant -- the field a
                // contract names as `ret.Variant` / `m.Variant`, which the binder
                // reads as `payload.first()` (field 0). Writing every operand here
                // left the *last* field, so `E::Pair(1, 2)` made `ret.Pair` denote
                // field 1 and `ensures: ret.Pair == 2` was *verified* against a
                // field-0 value of 1. Each field keeps its own identity in
                // `fields` (below), so a downcast read of `.1` is unaffected; only
                // the single-valued payload summary is pinned to field 0.
                if i == 0 {
                    env.set_payload(dest.local, variant, v, pw);
                }
                env.set(&Place { local: dest.local, proj: vec![Proj::Field(i as u32)] }, v);
            }
            Val::Agg
        }
        Rvalue::Aggregate(ops) => {
            for (i, o) in ops.iter().enumerate() {
                let v = operand(env, o);
                env.set(&Place { local: dest.local, proj: vec![Proj::Index(i as u64)] }, v);
                // An aggregate *operand* keeps its value in its parts, so
                // `[o.i, o.j]` stores the element's value but not the leaves under
                // it, and a later `a[0].v` reads `Unknown` -- the index-first
                // mirror of the `Rvalue::Struct` hole below. The parts are re-rooted
                // onto the element after the `set`, which forgets the paths beneath
                // the element. Gated on the operand's *type* for the same reason the
                // struct case is: a by-value aggregate operand reads `Unknown` as a
                // whole, so a value test would miss it.
                if let Operand::Copy(q) | Operand::Move(q) = o {
                    if matches!(v, Val::Agg) || matches!(type_of_place(f, q), Some(Ty::Other(_))) {
                        env.rebase_elem_parts(q, dest.local, i as u64);
                    }
                }
            }
            Val::Agg
        }
        Rvalue::Struct(ops) => {
            // A struct literal writes *fields*, not elements. The two are
            // different stores on purpose: a contract names a struct field
            // (`c.lo`) and never a tuple component by name, and a field read
            // (`_1.0`) consults `fields` first. Storing these under `Index` would
            // leave the read looking in a store the literal never wrote, which is
            // how `let c = Config { lo: 7, .. }; c.lo` stayed unknown.
            //
            // The printed order is declaration order, which is the order the
            // `Field(N)` projections index, so position `i` here is field `i`.
            for (i, o) in ops.iter().enumerate() {
                let v = operand(env, o);
                let dst = Place { local: dest.local, proj: vec![Proj::Field(i as u32)] };
                env.set(&dst, v);
                // An *aggregate operand* keeps its value in its parts, so `Outer { i: x, .. }`
                // stores the field's value but not `x`'s own `v`. A later read of the returned
                // `mk_outer(o.i).i.v` walks the nested chain and finds nothing. The parts are
                // re-rooted onto the field *after* the `set` above, because a field write
                // forgets the paths beneath it; the operand's own parts are untouched, so this
                // is a copy of what it holds rather than an assumption about it. The gate is the
                // operand's *type*, not its value: a by-value struct argument's parts live in
                // `fields`, so it reads `Unknown` as a whole and would be missed by a value
                // test.
                if let Operand::Copy(q) | Operand::Move(q) = o {
                    if matches!(v, Val::Agg) || matches!(type_of_place(f, q), Some(Ty::Other(_))) {
                        env.rebase_parts(q, &dst);
                    }
                }
            }
            Val::Agg
        }
        Rvalue::Ref(p) => {
            // `&place` addresses `place`. The local itself is not a modelled
            // value -- a pointer has no bit-vector meaning here -- so it reads
            // `Unknown`; what the reference *is* for this frontend is the mapping
            // `resolve` consults, and that is recorded here, at the one place a
            // reference is created.
            //
            // The place is stored as written, so `&_1.0` keeps its projection and
            // `(*_2)` later reads `_1.0` rather than the whole of `_1`.
            env.addressed.insert(dest.local, p.clone());
            // The *origin* of the reference, as the place it was built from -- in
            // this frame's terms. `_3 = &mut _1` records `_1`, and `_0 = &mut
            // (*_1).0` records `_1.0`. It is what lets a reference the callee
            // returns be re-based onto the caller's storage: without the projection
            // `*c.lo_mut() = 5` lost the write (the returned reference named
            // nothing), and the false `ret == 0` was **proved** while the true
            // `ret == 5` was refuted.
            env.ref_origin.insert(dest.local, p.clone());
            Val::Unknown
        }
        // `Len(p)` -- the length of a slice or array. `PtrMetadata` is how 1.99
        // and later lower the same query for a `&[T]`; older compilers (1.85, the
        // MSRV) lower it as `Len((*_1))` instead. The two mean the same number, so
        // they are modelled by the same code: refusing `Len` on a slice leaves the
        // bounds check above `a[i]` unmodelled on 1.85 and turns an otherwise
        // decidable corpus entry into an incomplete one.
        Rvalue::Len(p) => length_of(env, f, p),
        Rvalue::Unknown(_) => Val::Unknown,
        // `PtrMetadata(_1)` -- for a `&[T]` this is the slice's length. Modelled
        // only when the local is a slice the frontend bound a length for; any
        // other pointer has metadata this model cannot express, and answering
        // `Unknown` there is what keeps an invented length out of a proof.
        Rvalue::PtrMetadata(p) => length_of(env, f, p),
        Rvalue::Discriminant(raw) => {
            // The tag lives on the *local*, so only a place that denotes that local
            // whole can be answered. A nested enum's place is projected --
            // `discriminant(((_1 as A).0))` -- and reading the outer local's tag
            // there sent the `match` down the wrong arm: `Outer::A(Inner::X)` and
            // `Outer::A(Inner::Y)` share the outer tag `0`, so the inner match
            // collapsed to one arm and a contract about the other was *proved*. A
            // projected place is refused, which is what the nested shape did before
            // the parser learned to read a parenthesised place at all; `resolve`
            // collapses the one transparent case (`(*_1)`, a reference argument
            // modelled as its referent).
            let mut p = env.resolve(raw);
            // A reference *argument* is modelled as its referent, so one leading
            // `Deref` on such a local is transparent -- the same rule `length_of`,
            // `get` and `set` apply. `discriminant((*_1))` is how every `match` on
            // an enum *reference* lowers, and it must keep deciding.
            if matches!(p.proj.first(), Some(Proj::Deref)) && env.deref_ok.contains_key(&p.local) {
                p.proj.remove(0);
            }
            // A *single field* of a local whose tag was seeded: `match c.op` lowers
            // to `_2 = discriminant(((*_1).0: Op))` -- a direct discriminant of a
            // projected place, with no temp copy. The field's tag is an input, so
            // reading it is exact. A *longer* projection is still refused: the outer
            // tag of `((_1 as A).0)` is not the inner enum's, and answering with it
            // is the wrong-arm bug the guard below documents.
            if let [Proj::Field(i)] = p.proj.as_slice() {
                if let Some(&(tag, w)) = env.field_tags.get(&(p.local, *i)) {
                    return Val::Sym(smt::truncate(tag, w), Sign::Unsigned);
                }
                // No *seeded* tag: the field was built in this frame (`let c = C {
                // op: Op::A }; c.op = Op::B`), and a unit-only enum's value *is* its
                // tag, so the field's own value answers. This is not a guess about a
                // `u8` field: rustc emits `Discriminant` only for an enum-typed
                // place, and a variant with a payload is refused below rather than
                // read as a word.
                return match env.fields.get(&(p.local, *i)) {
                    Some(Val::Sym(v, _)) => {
                        Val::Sym(smt::truncate(*v, smt::bits(*v)), Sign::Unsigned)
                    }
                    _ => Val::Unknown,
                };
            }
            if !p.proj.is_empty() {
                Val::Unknown
            } else {
                match env.discriminants.get(&p.local) {
                    // The tag's width is the payload's, not the dump's `isize`. The
                    // `switchInt` compares it against the small variant constants, so
                    // the width only has to be wide enough to hold them; taking it from
                    // the payload keeps `discriminant` and the payload in one width.
                    Some(Val::Sym(tag, _)) => {
                        // A seeded enum tag carries its own width; a synthesised
                        // `Option` tag takes the payload's. Reading a seeded tag at the
                        // dump's `isize` width would truncate nothing but would also
                        // widen a 2-bit tag to 64, and `eq_const` then compares a
                        // 64-bit word against the `u8`-typed place's expectations --
                        // keeping the tag's own width is what the contract's `m ==
                        // Mode::Run` was checked at.
                        let w = env
                            .tag_width(p.local)
                            .or_else(|| env.option_width(p.local))
                            .unwrap_or(64);
                        // A discriminant is an unsigned integer.
                        Val::Sym(smt::truncate(*tag, w), Sign::Unsigned)
                    }
                    Some(v) => *v,
                    // No modelled call wrote a tag here. An enum this frontend did not
                    // build has an unknown tag, not tag zero -- guessing `None` would
                    // send every path down the wrong arm.
                    None => Val::Unknown,
                }
            }
        }
    }
}
