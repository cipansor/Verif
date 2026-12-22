//! Slice iterators as a cursor at a concrete position, with lazy adapters and consumers.

use crate::mir::exec::arith::{eval_binary, overflow_pred};
use crate::mir::exec::element::{ElemId, LAST_INDEX};
use crate::mir::exec::env::{Env, Indexed};
use crate::mir::exec::obligation::{Obligation, ObligationKind, find_obligation};
use crate::mir::exec::types::{length_of, type_of_place};
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{
    BinOp, Callee, Const, MirFn, MirProgram, Operand, Place, Proj, Rvalue, Stmt, Term, Ty,
};
use crate::mir::{intrinsics, spec};
use crate::smt;
use crate::smt::{Pred, Var, Verdict};

/// A slice iterator's cursor: the base slice local and a concrete position.
///
/// `next` reads `base`'s element at `pos` and advances `pos`. The position is
/// concrete on purpose -- it makes each iteration name a constant index, so the
/// element is the same variable a contract's `s[k]` names, and a loop cut that
/// would make it symbolic drops the cursor (refusing `next`) rather than reading
/// an arbitrary element.
#[derive(Clone, Copy, Debug)]
pub(crate) struct IterState {
    pub(crate) base: u32,
    /// The next element's *base* position when not reversed; when reversed, the
    /// distance from the end (`base index = len-1-pos`). Only `next`/`last`/`nth`
    /// read the direction; `count`/`sum`/`max`/`min` are order-independent.
    pos: u64,
    /// `Iterator::rev`. Reverses which base index a sequence position names.
    pub(crate) rev: bool,
    /// `Iterator::step_by`'s stride (1 unless a `step_by` was applied).
    step: u64,
    /// `Iterator::take`'s absolute end (exclusive), or `None` for the slice's own
    /// length. A `take` needs a constant length so the effective end is constant.
    pub(crate) end: Option<u64>,
    /// `Iterator::map`'s lazy element transform, or `None`.
    pub(crate) map: Option<MapOp>,
    /// `Iterator::filter`'s lazy element predicate, or `None`.
    pub(crate) filter: Option<FilterOp>,
    /// The `pos` when `Iterator::enumerate` was applied, so the yielded index is
    /// `pos - enum_start` (0, 1, ... from the enumerate's own start) rather than the
    /// raw slice position -- `skip(2).enumerate()` must yield index 0 first.
    enum_start: Option<u64>,
    /// Whether a `take` cap was applied while `rev` was *off* (`take(k).rev()`), so
    /// the `rev` reverses the *taken forward prefix* (`hi-1-pos`) rather than the whole
    /// slice (`len-1-pos`). `rev().take(k)` leaves this `false`.
    taken_forward: bool,
}

impl IterState {
    /// The base index a sequence position `p` names. Forward is `p`; a plain `rev`
    /// (or `rev().take(k)`) is `n-1-p`; a `take(k).rev()` -- which reverses the *taken
    /// forward prefix* -- is `hi-1-p`, where `hi` is the take cap. Without the last case
    /// `take(k).rev()` would read the slice's suffix (a false proof).
    fn base_of(&self, p: u64, n: u64) -> u64 {
        if self.rev {
            if self.taken_forward {
                self.end.map_or(n, |e| e.min(n)).saturating_sub(1).saturating_sub(p)
            } else {
                n.saturating_sub(1).saturating_sub(p)
            }
        } else {
            p
        }
    }
}

/// A `map` closure's transform: `|x| x <op> rhs` (or `rhs <op> x`), checked or
/// `wrapping_*`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MapOp {
    pub(crate) op: BinOp,
    checked: bool,
    rhs: u64,
    rhs_left: bool,
}

/// A `filter` closure's predicate: `|x| x <op> rhs` (or `rhs <op> x`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct FilterOp {
    pub(crate) op: BinOp,
    rhs: u64,
    rhs_left: bool,
}

/// Answer `slice::first`/`slice::get`, which produce `Option<&T>`.
///
/// The element is the executor's own `s[0]`/`s[k]` variable -- the same one a
/// `s[0]` read names -- so the `Option`'s payload *is* that element and not a
/// fresh value the slice never holds. The `Option`'s tag is a *predicate*
/// (`len == 0` for `first`, `k >= len` for `get`), so the arm is decided by the
/// caller's `switchInt` on the discriminant, and the payload is recorded under the
/// `Some` discriminant so a `(_2 as Some).0` downcast -- or the reference's deref
/// -- reads it. The element is also recorded in `slice_elem_ref`, so `*_2` on the
/// returned reference reads the slice's element rather than the reference local's
/// absent value.
pub(crate) fn slice_element(
    name: &str,
    op: intrinsics::Intrinsic,
    receiver: &Place,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
    f: &MirFn,
) -> Result<Vec<Obligation>, String> {
    use intrinsics::Intrinsic;
    let recv = env.pointee(receiver);
    let Val::Sym(len, _) = length_of(env, f, receiver) else {
        return Err(format!("`{name}` on a receiver whose length is not modelled"));
    };
    let Some(s) = env.indexed.get(&recv.local) else {
        return Err(format!("`{name}` on a receiver whose elements are not modelled"));
    };
    let (sl, elem_w, fixed_len) = (recv.local, s.elem_w, s.fixed_len);
    // `first` names element 0; `get(k)` names element `k`. The index must be a
    // *constant*: a slice's length is symbolic, so a symbolic index has no finite
    // domain and reading "some element" would make `s[i]` a different value per
    // read -- a wrong proof, not a missing one. A literal index is exact.
    let (index, failure) = match op {
        Intrinsic::SliceFirst => (0u64, smt::eq_const(len, 0)),
        Intrinsic::SliceLast => {
            // An array's length is its type's constant, so `last` names the exact
            // element `N-1`. A slice's length is symbolic, so there is no index to
            // pin; the element is a single fresh variable per slice, keyed by a
            // sentinel so every `last()` call on the same slice reads the *same*
            // value (a fresh variable per call would let two `last()` reads
            // disagree -- a wrong value, not a missing one).
            let idx = match fixed_len {
                Some(0) => 0,
                Some(n) => n - 1,
                None => LAST_INDEX,
            };
            (idx, smt::eq_const(len, 0))
        }
        _ => {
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
            // `get(k)` is `None` exactly when `k >= len`, which is `len <= k`.
            (k, smt::ule_const(len, k))
        }
    };
    let (elem, elem_sign) = env
        .index_elem(sl, index)
        .ok_or_else(|| format!("`{name}` on a receiver whose elements are not modelled"))?;
    // `Some` when the access is in range, `None` otherwise. The tag is one bit
    // (the discriminants are `0`/`1`), and it is a predicate, not a constant.
    let tag = smt::ite(failure, smt::word(0, 1), smt::word(intrinsics::SOME_TAG, 1));
    env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
    env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(elem, elem_sign), elem_w);
    env.slice_elem_ref.insert(dest.local, ElemId::Leaf((sl, index)));
    Ok(Vec::new())
}

/// The context a slice-iterator call needs beyond its receiver: the function (for
/// the destination's type), the precondition's pins (for `sum`'s length), and the
/// current path (for a `sum` step's overflow obligation). Bundled so the helper
/// stays within clippy's argument limit.
pub(crate) struct IterCall<'a> {
    pub(crate) f: &'a MirFn,
    pub(crate) pins: &'a [(u32, u64)],
    pub(crate) path: Pred,
    /// The call's full argument list, so `nth(k)` can read its constant offset.
    pub(crate) args: &'a [Operand],
    /// The whole program, so a `fold`'s reducer closure can be resolved to its
    /// `MirFn` (a closure body is a separate function in the dump).
    pub(crate) prog: &'a MirProgram,
}

/// Model `for x in xs` over a slice: `into_iter`/`iter` starts a cursor, `next`
/// advances it and yields `Option<&T>`.
///
/// The cursor is a concrete position into the *base* slice local, so each
/// iteration names the element at a constant index -- the same element variable a
/// contract's `s[k]` names, so a contract about `xs[0] + xs[1]` and a body that
/// sums `for &x in xs` are about the same values. `next`'s `None` guard is the
/// slice's own length variable (`pos >= len`), so it cannot disagree with
/// `len`/`is_empty`/`first`. A cursor whose base is not a modelled slice (a
/// havoced iterator, a user iterator) is refused rather than read as an arbitrary
/// element.
///
/// `copied` is the identity on the cursor; `count` is `len - pos`; `sum` folds the
/// remaining elements with a checked `+` (see [`slice_sum`]).
/// Resolve a `fold`'s reducer operand to the `MirFn` it names.
///
/// A non-capturing closure prints as `const ZeroSized: {closure@FILE:L:C: L:C}`,
/// so it is matched to the `MirFn` whose first argument type is exactly that
/// closure type (rustc prints the closure's own `&mut {closure@…}` argument with
/// the same string). A function item prints as a bare name and is matched on its
/// tail. An ambiguous or unrecognised operand is refused -- a wrong reducer is a
/// wrong value.
fn closure_fn<'a>(prog: &'a MirProgram, arg: Option<&Operand>) -> Option<&'a MirFn> {
    let Operand::Const(Const::Other(s)) = arg? else {
        return None;
    };
    if let Some(rest) = s.split("ZeroSized: {closure@").nth(1) {
        let ty = format!("{{closure@{rest}");
        return prog.fns.iter().find(|f| {
            f.arg_locals.first().and_then(|&l| f.ty_of(l)).is_some_and(|t| match t {
                Ty::Ref(inner) => matches!(**inner, Ty::Other(ref o) if *o == ty),
                Ty::Other(o) => *o == ty,
                _ => false,
            })
        });
    }
    let tail = s.rsplit("::").next().unwrap_or(s.as_str());
    let mut hits =
        prog.fns.iter().filter(|f| f.name == *s || f.name.rsplit("::").next() == Some(tail));
    let first = hits.next()?;
    // Refuse an ambiguous tail rather than pick one.
    if hits.next().is_some() {
        return None;
    }
    Some(first)
}

/// The reducer a `fold` closure denotes: `(op, checked)` for `|acc, x| acc <op> x`.
/// Only a checked binary op (with its overflow `assert`) or a `wrapping_*` call on
/// `(_2, _3)` in that order is accepted; anything else is refused.
/// How many arithmetic operations or call terminators the closure performs. The
/// iterator model reads *one* operation as the whole closure; a body with more
/// (`|x| { let y = x + 1; y * 2 }`) would be modelled as its first op, so only a
/// single-operation body is accepted.
fn closure_op_count(f: &MirFn) -> usize {
    let mut n = 0;
    for b in &f.blocks {
        for st in &b.stmts {
            if matches!(st, Stmt::Assign(_, Rvalue::Binary(..) | Rvalue::CheckedBinary(..))) {
                n += 1;
            }
        }
        if matches!(&b.term, Term::Call { .. }) {
            n += 1;
        }
    }
    n
}

fn closure_binop(f: &MirFn) -> Option<(BinOp, bool)> {
    if f.arg_locals.len() != 3 || closure_op_count(f) != 1 {
        return None;
    }
    let (acc, x) = (f.arg_locals[1], f.arg_locals[2]);
    let is_arg = |o: &Operand, l: u32| matches!(o, Operand::Copy(p) | Operand::Move(p) if p.local == l && p.proj.is_empty());
    for b in &f.blocks {
        for st in &b.stmts {
            if let Stmt::Assign(_, Rvalue::CheckedBinary(op, a, c)) = st {
                if is_arg(a, acc) && is_arg(c, x) {
                    return Some((*op, true));
                }
            }
        }
        if let Term::Call { callee: Callee::Name(n), args, .. } = &b.term {
            if let (Some(a), Some(c)) = (args.first(), args.get(1)) {
                if is_arg(a, acc) && is_arg(c, x) {
                    let op = match n.rsplit("::").next().unwrap_or(n.as_str()) {
                        "wrapping_add" => BinOp::Add,
                        "wrapping_sub" => BinOp::Sub,
                        "wrapping_mul" => BinOp::Mul,
                        _ => continue,
                    };
                    return Some((op, false));
                }
            }
        }
    }
    None
}

/// A constant operand's value, if it is a numeric literal.
fn const_val(o: &Operand) -> Option<u64> {
    match o {
        Operand::Const(Const::UInt(v, _)) => Some(*v as u64),
        _ => None,
    }
}

/// The local a `Copy`/`Move` operand reads, treating one leading `Deref` as
/// transparent (a reference is modelled as its referent).
fn arg_local(o: &Operand) -> Option<u32> {
    match o {
        Operand::Copy(p) | Operand::Move(p)
            if p.proj.is_empty() || (p.proj.len() == 1 && matches!(p.proj[0], Proj::Deref)) =>
        {
            Some(p.local)
        }
        _ => None,
    }
}

/// Follow `Use` assignments so a local that is only copied from another (the
/// `_3 = copy (*_2)` indirection a closure body introduces) resolves to its source.
fn assign_source(f: &MirFn, local: u32) -> Option<Operand> {
    for b in &f.blocks {
        for st in &b.stmts {
            if let Stmt::Assign(pl, Rvalue::Use(src)) = st {
                if pl.local == local && pl.proj.is_empty() {
                    return Some(src.clone());
                }
            }
        }
    }
    None
}

/// Resolve an operand through `Use` copies (deref-transparent) to the constant or
/// argument it ultimately reads.
fn resolve_operand(f: &MirFn, o: &Operand) -> Operand {
    let mut cur = o.clone();
    for _ in 0..32 {
        let Some(l) = arg_local(&cur) else {
            return cur;
        };
        match assign_source(f, l) {
            Some(src) => cur = src,
            None => return cur,
        }
    }
    cur
}

/// Read a `map` closure `|x| x <op> k` (or `k <op> x`), checked or `wrapping_*`.
fn closure_map(f: &MirFn) -> Option<MapOp> {
    if f.arg_locals.len() != 2 || closure_op_count(f) != 1 {
        return None;
    }
    let x = f.arg_locals[1];
    let op_from = |op: BinOp, a: &Operand, b: &Operand| -> Option<MapOp> {
        let (ra, rb) = (resolve_operand(f, a), resolve_operand(f, b));
        if arg_local(&ra) == Some(x) {
            const_val(&rb).map(|rhs| MapOp { op, checked: true, rhs, rhs_left: false })
        } else if arg_local(&rb) == Some(x) {
            const_val(&ra).map(|rhs| MapOp { op, checked: true, rhs, rhs_left: true })
        } else {
            None
        }
    };
    for b in &f.blocks {
        for st in &b.stmts {
            if let Stmt::Assign(_, Rvalue::CheckedBinary(op, a, c)) = st {
                if let Some(m) = op_from(*op, a, c) {
                    return Some(m);
                }
            }
        }
        if let Term::Call { callee: Callee::Name(n), args, .. } = &b.term {
            if let (Some(a), Some(c)) = (args.first(), args.get(1)) {
                let op = match n.rsplit("::").next().unwrap_or(n.as_str()) {
                    "wrapping_add" => BinOp::Add,
                    "wrapping_sub" => BinOp::Sub,
                    "wrapping_mul" => BinOp::Mul,
                    _ => continue,
                };
                if let Some(m) = op_from(op, a, c) {
                    return Some(MapOp { checked: false, ..m });
                }
            }
        }
    }
    None
}

/// Read a `filter` closure `|x| x <op> k` (or `k <op> x`) as a predicate.
fn closure_filter(f: &MirFn) -> Option<FilterOp> {
    if f.arg_locals.len() != 2 || closure_op_count(f) != 1 {
        return None;
    }
    let x = f.arg_locals[1];
    for b in &f.blocks {
        for st in &b.stmts {
            if let Stmt::Assign(_, Rvalue::Binary(op, a, c)) = st {
                let (ra, rb) = (resolve_operand(f, a), resolve_operand(f, c));
                if arg_local(&ra) == Some(x) {
                    if let Some(rhs) = const_val(&rb) {
                        return Some(FilterOp { op: *op, rhs, rhs_left: false });
                    }
                } else if arg_local(&rb) == Some(x) {
                    if let Some(rhs) = const_val(&ra) {
                        return Some(FilterOp { op: *op, rhs, rhs_left: true });
                    }
                }
            }
        }
    }
    None
}

/// Refuse a terminal that reads base elements when the cursor still carries a lazy
/// `map`/`filter` it does not apply, so `map(..).next()` is a refusal rather than the
/// untransformed element (a wrong value).
fn reject_adapters(it: &IterState, name: &str) -> Result<(), String> {
    if it.map.is_some() || it.filter.is_some() {
        return Err(format!("`{name}` after `map`/`filter` is not modelled"));
    }
    Ok(())
}

pub(crate) fn slice_iter(
    name: &str,
    op: intrinsics::Intrinsic,
    receiver: &Place,
    dest: &Place,
    env: &mut Env,
    cx: &IterCall<'_>,
) -> Result<Vec<Obligation>, String> {
    use intrinsics::Intrinsic;
    let recv = env.pointee(receiver);
    match op {
        Intrinsic::SliceIntoIter => {
            // `for x in xs.iter()` calls `into_iter` on the `Iter` itself, which is
            // the identity: carry the existing cursor to the destination.
            if let Some(it) = env.iters.get(&recv.local).copied() {
                env.iters.insert(dest.local, it);
                return Ok(Vec::new());
            }
            let Some(s) = env.indexed.get(&recv.local) else {
                return Err(format!("`{name}` on a receiver whose elements are not modelled"));
            };
            if s.elem_w == 0 {
                return Err(format!("`{name}` on a slice whose element width is not modelled"));
            }
            env.iters.insert(
                dest.local,
                IterState {
                    base: recv.local,
                    pos: 0,
                    rev: false,
                    step: 1,
                    end: None,
                    map: None,
                    filter: None,
                    enum_start: None,
                    taken_forward: false,
                },
            );
            Ok(Vec::new())
        }
        // `copied()` wraps the cursor in an adapter that yields `T` instead of `&T`.
        // A reference is modelled as its referent, so the cursor is unchanged -- the
        // adapter only carries it to the destination. A receiver with no cursor is a
        // non-modelled iterator, refused rather than guessed.
        Intrinsic::SliceCopied => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            // `enumerate()` rides this arm (its cursor is unchanged), but it records
            // where its own index count starts, so `skip(2).enumerate()` yields index
            // 0 first rather than the raw slice position 2.
            let next = if name.contains("enumerate") {
                IterState { enum_start: Some(it.pos), ..it }
            } else {
                it
            };
            env.iters.insert(dest.local, next);
            Ok(Vec::new())
        }
        // `rev()` flips the cursor's direction. `rev().rev()` on a *plain* cursor is the
        // identity; `take(k).rev().rev()` cancels back to the forward `take(k)`.
        //
        // The cursor stores one `pos`, which means a skipped count forward but a
        // distance-from-the-end under `rev`. So two orders cannot be represented and are
        // refused rather than mis-modelled:
        //   * `skip(n).rev()` -- `pos` is the skipped count, which `rev` would read as a
        //     distance from the end (so it read the wrong element, or a window edge).
        //   * `rev().take(k).rev()` -- the take capped the *reversed* prefix, which
        //     cancelling to a forward take would silently turn into the forward prefix.
        Intrinsic::SliceRev => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            if it.rev {
                // Turning `rev` off.
                if it.end.is_some() && !it.taken_forward {
                    return Err(format!(
                        "`{name}` after a `take` on a reversed cursor is not modelled"
                    ));
                }
                // A `skip` on the reversed cursor advanced `pos` relative to the
                // *reversed* sequence; flipping back to forward with the same `pos`
                // would read from the front, outside the window --
                // `take(3).rev().skip(1).rev()` read `xs[1]` = 20 where the real next
                // element is 10 (a false proof). Only a `rev` with no intervening skip
                // (`pos == 0`) cancels cleanly.
                if it.pos > 0 {
                    return Err(format!(
                        "`{name}` after a `skip` on a reversed cursor is not modelled"
                    ));
                }
                // `take(k).rev().rev()` -> forward `take(k)` (keep `taken_forward`, so a
                // further `rev` is `take(k).rev()` again, not `rev().take(k)`).
                env.iters.insert(dest.local, IterState { rev: false, ..it });
            } else {
                // Turning `rev` on: a preceding `skip` cannot be represented.
                if it.pos > 0 {
                    return Err(format!(
                        "`{name}` after a `skip` is not modelled (a skipped cursor cannot be reversed)"
                    ));
                }
                env.iters.insert(dest.local, IterState { rev: true, ..it });
            }
            Ok(Vec::new())
        }
        // `skip(n)` advances the position by `n`; `step_by(n)` sets the stride.
        // Both read a *constant* `n` and carry the cursor to the destination.
        Intrinsic::SliceSkip | Intrinsic::SliceStepBy => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            let Some(n) = constant_operand(cx.args.get(1), env) else {
                return Err(format!("`{name}` needs a constant argument"));
            };
            let next = if matches!(op, Intrinsic::SliceSkip) {
                // `skip(n)` skips n *yielded* elements, each `step` apart in the base
                // index -- so the base advance is `n*step`, not `n` (which under-skips
                // after `step_by`). With `step == 1` (skip before step_by) it is `n`.
                IterState { pos: it.pos.saturating_add(n.saturating_mul(it.step)), ..it }
            } else {
                if n == 0 {
                    return Err(format!(
                        "`{name}` with a zero step is a panic and is not modelled"
                    ));
                }
                IterState { step: it.step.saturating_mul(n), ..it }
            };
            env.iters.insert(dest.local, next);
            Ok(Vec::new())
        }
        // `take(n)` caps the effective end at `pos + n`. It needs a constant length
        // so the end is a constant (a symbolic length would make it symbolic).
        Intrinsic::SliceTake => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            let Some(k) = constant_operand(cx.args.get(1), env) else {
                return Err(format!("`{name}` needs a constant argument"));
            };
            let const_len =
                env.indexed.get(&it.base).is_some_and(|s| iterator_const_len(s, cx.pins).is_some());
            if !const_len {
                return Err(format!("`{name}` on a slice whose length is not a constant"));
            }
            // `take(k)` takes k *yielded* elements, each `step` apart, so the base cap is
            // `pos + k*step` -- a bare `pos + k` under-counts after `step_by`.
            let cap = it.pos.saturating_add(k.saturating_mul(it.step));
            let end = Some(it.end.map_or(cap, |e| e.min(cap)));
            // A `take` while `rev` is *off* caps the forward prefix; `rev` then reverses
            // that prefix (`take(k).rev()`). A `take` while `rev` is *on* caps the reversed
            // prefix (`rev().take(k)`). `base_of` reads this flag.
            let taken_forward = !it.rev;
            env.iters.insert(dest.local, IterState { end, taken_forward, ..it });
            Ok(Vec::new())
        }
        // `fold(init, f)` folds a modelled reducer closure over the cursor:
        // `acc = init; acc = f(acc, x)` per element. A *checked* reducer raises a
        // reachable-panic obligation per step (exactly as `sum` does for `+`); a
        // `wrapping_*` reducer does not. Needs a constant length (a fixed addend
        // count) and a constant `init`.
        Intrinsic::SliceFold => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            reject_adapters(&it, name)?;
            if it.rev {
                return Err(format!("`{name}` over a reversed iterator is not modelled"));
            }
            let Some(s) = env.indexed.get(&it.base) else {
                return Err(format!("`{name}` on an iterator whose slice is not modelled"));
            };
            let (elem_w, elem_signed) = (s.elem_w, s.elem_signed);
            let Some(n) = iterator_const_len(s, cx.pins) else {
                return Err(format!(
                    "`{name}` over a slice whose length is not a constant (write \
                     `requires: <slice>.len() == N`)"
                ));
            };
            if n > MAX_SUM_LEN {
                return Err(format!(
                    "`{name}` over {n} elements is past the {MAX_SUM_LEN}-element limit"
                ));
            }
            let hi = it.end.map_or(n, |e| e.min(n));
            let Some(init) = constant_operand(cx.args.get(1), env) else {
                return Err(format!("`{name}` needs a constant initial accumulator"));
            };
            let Some(closure) = closure_fn(cx.prog, cx.args.get(2)) else {
                return Err(format!("`{name}` over a reducer closure that is not modelled"));
            };
            let Some((op, checked)) = closure_binop(closure) else {
                return Err(format!(
                    "`{name}` over a reducer closure this frontend does not model"
                ));
            };
            let sign = Sign::of_bool(elem_signed);
            let mut acc = smt::word(init, elem_w);
            let mut obligations = Vec::new();
            let mut k = it.pos;
            while k < hi {
                let Some((elem, _)) = env.index_elem(it.base, k) else {
                    return Err(format!("`{name}` on an iterator whose elements are not modelled"));
                };
                if checked {
                    let Some(over) =
                        overflow_pred(op, Val::Sym(acc, sign), Val::Sym(elem, sign), elem_w)
                    else {
                        return Err(format!("`{name}` overflow predicate is not modelled"));
                    };
                    obligations.push(Obligation {
                        kind: ObligationKind::Panic {
                            message: format!("`{name}` closure overflows"),
                        },
                        verdict: find_obligation(smt::and(cx.path, over), cx.pins),
                    });
                }
                let Val::Sym(v, _) =
                    eval_binary(op, Val::Sym(acc, sign), Val::Sym(elem, sign), Some(elem_w))
                else {
                    return Err(format!("`{name}` closure step is not modelled"));
                };
                acc = v;
                k += it.step;
            }
            env.set(dest, Val::Sym(acc, sign));
            env.iters.remove(&recv.local);
            Ok(obligations)
        }
        // `map(f)` / `filter(f)` are lazy: they set a transform/predicate on the
        // cursor and carry it. The value terminals apply it (`sum` the transform,
        // `count` the predicate); anything else is a refusal.
        Intrinsic::SliceMap => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            // A second `map` (or a `map` after `filter`) would overwrite or mix adapters
            // the consumers read one at a time -- `map(f).map(g)` was modelled as `g`
            // alone (a false proof), so any second/mixed adapter is refused.
            if it.map.is_some() || it.filter.is_some() {
                return Err(format!("`{name}` after `map`/`filter` is not modelled"));
            }
            let Some(closure) = closure_fn(cx.prog, cx.args.get(1)) else {
                return Err(format!("`{name}` over a closure that is not modelled"));
            };
            let Some(m) = closure_map(closure) else {
                return Err(format!("`{name}` over a transform this frontend does not model"));
            };
            env.iters.insert(dest.local, IterState { map: Some(m), ..it });
            Ok(Vec::new())
        }
        Intrinsic::SliceFilter => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            if it.map.is_some() || it.filter.is_some() {
                return Err(format!("`{name}` after `map`/`filter` is not modelled"));
            }
            let Some(closure) = closure_fn(cx.prog, cx.args.get(1)) else {
                return Err(format!("`{name}` over a closure that is not modelled"));
            };
            let Some(fl) = closure_filter(closure) else {
                return Err(format!("`{name}` over a predicate this frontend does not model"));
            };
            env.iters.insert(dest.local, IterState { filter: Some(fl), ..it });
            Ok(Vec::new())
        }
        // `all(f)` / `any(f)`: a predicate fold to a `bool` -- `all` is the
        // conjunction of `pred(x)` over the elements, `any` the disjunction. Reuses
        // the `filter` predicate reader; needs a constant length.
        Intrinsic::SliceAll | Intrinsic::SliceAny => {
            let is_all = matches!(op, Intrinsic::SliceAll);
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            reject_adapters(&it, name)?;
            let Some(s) = env.indexed.get(&it.base) else {
                return Err(format!("`{name}` on an iterator whose slice is not modelled"));
            };
            let (elem_w, elem_signed) = (s.elem_w, s.elem_signed);
            let Some(n) = iterator_const_len(s, cx.pins) else {
                return Err(format!("`{name}` over a slice whose length is not a constant"));
            };
            let hi = it.end.map_or(n, |e| e.min(n));
            let Some(closure) = closure_fn(cx.prog, cx.args.get(1)) else {
                return Err(format!("`{name}` over a closure that is not modelled"));
            };
            let Some(fl) = closure_filter(closure) else {
                return Err(format!("`{name}` over a predicate this frontend does not model"));
            };
            let sign = Sign::of_bool(elem_signed);
            let mut acc = smt::truth(is_all);
            // A `rev` cursor yields base `n-1-pos`, `n-1-pos-step`, ...; read the
            // reversed base so `rev().take(k).any/all` folds the reversed prefix, not the
            // forward one (a false proof of the wrong verdict).
            let base_of = |p: u64| it.base_of(p, n);
            let mut k = it.pos;
            while k < hi {
                let Some((elem, _)) = env.index_elem(it.base, base_of(k)) else {
                    return Err(format!("`{name}` on an iterator whose elements are not modelled"));
                };
                let pred = filter_pred(fl, elem, elem_w, sign)?;
                acc = if is_all { smt::and(acc, pred) } else { smt::or(acc, pred) };
                k += it.step;
            }
            env.set(dest, Val::Bool(acc));
            env.iters.remove(&recv.local);
            Ok(Vec::new())
        }
        Intrinsic::SliceNext => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            reject_adapters(&it, name)?;
            let (base, pos) = (it.base, it.pos);
            let Some(s) = env.indexed.get(&base) else {
                return Err(format!("`{name}` on an iterator whose slice is not modelled"));
            };
            let (len, elem_w) = (s.len, s.elem_w);
            // The base index the sequence position `pos` names: `pos` itself, or
            // `len-1-pos` when reversed. `rev` needs a *constant* length so the
            // index is a constant (a symbolic one would need the ite chain), and a
            // symbolic-length reversed cursor is refused rather than guessed.
            let (idx, tag) = if it.rev {
                let Some(n) = iterator_const_len(s, cx.pins) else {
                    return Err(format!(
                        "`{name}` with `rev` on a slice whose length is not a constant"
                    ));
                };
                let hi = it.end.map_or(n, |e| e.min(n));
                if pos < hi {
                    (it.base_of(pos, n), smt::word(intrinsics::SOME_TAG, 1))
                } else {
                    (0, smt::word(0, 1))
                }
            } else if let Some(e) = it.end {
                // A `take` cursor: `Some` iff `pos < min(len, end)`, which is a
                // constant because `take` needs a constant length.
                let Some(n) = iterator_const_len(s, cx.pins) else {
                    return Err(format!(
                        "`{name}` on a `take`d slice whose length is not a constant"
                    ));
                };
                let hi = e.min(n);
                let tag =
                    if pos < hi { smt::word(intrinsics::SOME_TAG, 1) } else { smt::word(0, 1) };
                (pos, tag)
            } else {
                // `None` exactly when `pos >= len` (a concrete `pos`); `Some`
                // otherwise. The tag is one bit like `first`/`get`.
                (
                    pos,
                    smt::ite(
                        smt::ule_const(len, pos),
                        smt::word(0, 1),
                        smt::word(intrinsics::SOME_TAG, 1),
                    ),
                )
            };
            let (elem, sign) = env.index_elem(base, idx).ok_or_else(|| {
                format!("`{name}` on an iterator whose elements are not modelled")
            })?;
            env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
            if name.contains("Enumerate") {
                // `Enumerate::next` yields `Option<(usize, &T)>`. The payload is a
                // *tuple*: component 0 is the concrete index, component 1 the element.
                // The body destructures it directly -- `((_7 as Some).0).0` and
                // `((_7 as Some).0).1` -- so the two components go in the tuple store
                // (`elems`, the same store a tuple literal writes and a `Field(j)`
                // read falls back to), and the payload itself is `Val::Agg` so a
                // whole-payload copy does not read a wrong single word. The element
                // identity is recorded so `*((_7 as Some).0).1` resolves to `xs[pos]`.
                env.elems.insert(
                    (dest.local, 0),
                    Val::Sym(
                        smt::word(pos.saturating_sub(it.enum_start.unwrap_or(0)), 64),
                        Sign::Unsigned,
                    ),
                );
                env.elems.insert((dest.local, 1), Val::Sym(elem, sign));
                env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Agg, 0);
            } else {
                env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(elem, sign), elem_w);
            }
            env.slice_elem_ref.insert(dest.local, ElemId::Leaf((base, idx)));
            if let Some(it) = env.iters.get_mut(&recv.local) {
                it.pos = it.pos.saturating_add(it.step);
            }
            Ok(Vec::new())
        }
        Intrinsic::SliceCount => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            let Some(s) = env.indexed.get(&it.base) else {
                return Err(format!("`{name}` on an iterator whose slice is not modelled"));
            };
            let len = s.len;
            let w = smt::bits(len);
            // `filter(pred).count()` counts the elements the predicate accepts.
            if let Some(fl) = it.filter {
                let (elem_w, elem_signed) = (s.elem_w, s.elem_signed);
                let Some(n) = iterator_const_len(s, cx.pins) else {
                    return Err(format!(
                        "`{name}` over a filtered slice whose length is not a constant"
                    ));
                };
                let hi = it.end.map_or(n, |e| e.min(n));
                let sign = Sign::of_bool(elem_signed);
                let mut acc = smt::word(0, w);
                let mut k = it.pos;
                while k < hi {
                    let Some((elem, _)) = env.index_elem(it.base, k) else {
                        return Err(format!(
                            "`{name}` on an iterator whose elements are not modelled"
                        ));
                    };
                    let pred = filter_pred(fl, elem, elem_w, sign)?;
                    acc = smt::add(acc, smt::ite(pred, smt::word(1, w), smt::word(0, w)));
                    k += it.step;
                }
                env.set(dest, Val::Sym(acc, Sign::Unsigned));
                env.iters.remove(&recv.local);
                return Ok(Vec::new());
            }
            let count = if it.step != 1 || it.end.is_some() {
                // A stride or a `take` needs a *constant* length to count exactly.
                let Some(n) = iterator_const_len(s, cx.pins) else {
                    return Err(format!(
                        "`{name}` with `step_by`/`take` on a slice whose length is not a constant"
                    ));
                };
                let hi = it.end.map_or(n, |e| e.min(n));
                let c = if it.pos < hi { (hi - 1 - it.pos) / it.step + 1 } else { 0 };
                smt::word(c, w)
            } else if it.pos == 0 {
                // `len - pos`, guarded so a cursor already advanced past the end (a
                // `next` that returned `None` still advances the position) counts
                // zero rather than underflowing.
                len
            } else {
                smt::ite(
                    smt::ule_const(len, it.pos),
                    smt::word(0, w),
                    smt::sub(len, smt::word(it.pos, w)),
                )
            };
            env.set(dest, Val::Sym(count, Sign::Unsigned));
            // The iterator is consumed by value; its cursor has no further use.
            env.iters.remove(&recv.local);
            Ok(Vec::new())
        }
        Intrinsic::SliceSum => slice_sum(name, &recv, dest, env, cx),
        Intrinsic::SliceIterLast => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            let Some(s) = env.indexed.get(&it.base) else {
                return Err(format!("`{name}` on an iterator whose slice is not modelled"));
            };
            let (len, elem_w) = (s.len, s.elem_w);
            // An array's length is a constant, and a slice's is modelled here when the
            // precondition pinned it (`requires: xs.len() == N`), so in either case the
            // last element is the exact `s[n-1]` -- the same variable a contract's
            // `xs[n-1]` names. Only a *symbolic*-length slice falls back to the single
            // fresh `LAST_INDEX` variable, the same over-approximation `slice::last`
            // uses. `None` exactly when the cursor has run out (`pos >= len`).
            let (idx, tag) = if it.rev {
                let Some(n) = iterator_const_len(s, cx.pins) else {
                    return Err(format!(
                        "`{name}` with `rev` on a slice whose length is not a constant"
                    ));
                };
                // The remaining reversed sequence yields bases `n-1-pos`, `n-1-pos-step`,
                // ...; `last()` is its final element, at the largest stride position below
                // the effective end `hi`. A bare `pos` ignored `step` and the `take` cap,
                // so `rev().take(2).last()` named the wrong element (a false refutation).
                let hi = it.end.map_or(n, |e| e.min(n));
                if it.pos < hi {
                    let last_pos = it.pos + ((hi - 1 - it.pos) / it.step) * it.step;
                    (it.base_of(last_pos, n), smt::word(intrinsics::SOME_TAG, 1))
                } else {
                    (0, smt::word(0, 1))
                }
            } else {
                let const_n = iterator_const_len(s, cx.pins);
                let idx = match const_n {
                    Some(0) => 0,
                    Some(n) if it.pos < it.end.map_or(n, |e| e.min(n)) => {
                        // The last index the stride reaches from `pos`, capped by a
                        // `take` end: `pos + m*step`, `m = (hi-1-pos)/step`.
                        let hi = it.end.map_or(n, |e| e.min(n));
                        it.pos + ((hi - 1 - it.pos) / it.step) * it.step
                    }
                    Some(_) => 0,
                    None => LAST_INDEX,
                };
                // `Some` iff the cursor has a remaining element: `pos < hi`, with a
                // `take` cap folded into `hi`. A constant length decides this; a
                // symbolic one (no take cap) stays `len <= pos -> None`. A bare
                // `pos < len` ignored the cap, so `take(0).last()` wrongly returned `Some`.
                let tag = match const_n {
                    Some(n) => {
                        let hi = it.end.map_or(n, |e| e.min(n));
                        if it.pos < hi {
                            smt::word(intrinsics::SOME_TAG, 1)
                        } else {
                            smt::word(0, 1)
                        }
                    }
                    None => smt::ite(
                        smt::ule_const(len, it.pos),
                        smt::word(0, 1),
                        smt::word(intrinsics::SOME_TAG, 1),
                    ),
                };
                (idx, tag)
            };
            let (elem, sign) = env.index_elem(it.base, idx).ok_or_else(|| {
                format!("`{name}` on an iterator whose elements are not modelled")
            })?;
            env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
            env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(elem, sign), elem_w);
            env.slice_elem_ref.insert(dest.local, ElemId::Leaf((it.base, idx)));
            env.iters.remove(&recv.local);
            Ok(Vec::new())
        }
        Intrinsic::SliceNth => {
            let Some(it) = env.iters.get(&recv.local).copied() else {
                return Err(format!(
                    "`{name}` on a receiver that is not a modelled slice iterator"
                ));
            };
            let Some(s) = env.indexed.get(&it.base) else {
                return Err(format!("`{name}` on an iterator whose slice is not modelled"));
            };
            let (len, elem_w) = (s.len, s.elem_w);
            let Some(k) = constant_operand(cx.args.get(1), env) else {
                return Err(format!("`{name}` with a non-constant offset is not modelled"));
            };
            let j = it.pos.saturating_add(k.saturating_mul(it.step));
            let (idx, tag) = if it.rev || it.end.is_some() {
                let Some(n) = iterator_const_len(s, cx.pins) else {
                    return Err(format!(
                        "`{name}` on a `rev`/`take`d slice whose length is not a constant"
                    ));
                };
                let hi = it.end.map_or(n, |e| e.min(n));
                if j < hi {
                    let idx = it.base_of(j, n);
                    (idx, smt::word(intrinsics::SOME_TAG, 1))
                } else {
                    (0, smt::word(0, 1))
                }
            } else {
                (
                    j,
                    smt::ite(
                        smt::ule_const(len, j),
                        smt::word(0, 1),
                        smt::word(intrinsics::SOME_TAG, 1),
                    ),
                )
            };
            let (elem, sign) = env.index_elem(it.base, idx).ok_or_else(|| {
                format!("`{name}` on an iterator whose elements are not modelled")
            })?;
            env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
            env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(elem, sign), elem_w);
            env.slice_elem_ref.insert(dest.local, ElemId::Leaf((it.base, idx)));
            // `nth(k)` consumes the k+1 yielded elements, each `step` apart, so the next
            // yield is at `j + step` -- a bare `j + 1` under-advances after `step_by`.
            if let Some(it) = env.iters.get_mut(&recv.local) {
                it.pos = j.saturating_add(it.step);
            }
            Ok(Vec::new())
        }
        Intrinsic::SliceExtreme(kind) => slice_extreme(name, &recv, dest, env, cx, kind),
        _ => Err(format!("`{name}` is not a slice iterator method")),
    }
}

/// The largest slice length `sum`/`max`/`min` will unroll. Each addend (or
/// comparison) grows the term, so a length past this is refused rather than turned
/// into a term the solver cannot hold.
const MAX_SUM_LEN: u64 = 256;

/// The bound a *symbolic*-length sum is unrolled to. The precondition must prove
/// `<slice>.len() <= MAX_SYMBOLIC_LEN`; past it the shape is refused.
const MAX_SYMBOLIC_LEN: u64 = 8;

/// A constant `u64` from an operand: a literal, or a local the run pinned to a
/// constant (a `smt::evaluate` of its value). `None` for anything symbolic, which
/// the callers refuse rather than guess.
fn constant_operand(o: Option<&Operand>, env: &Env) -> Option<u64> {
    match o? {
        Operand::Const(Const::UInt(v, _)) => u64::try_from(*v).ok(),
        Operand::Copy(p) | Operand::Move(p) => match env.locals.get(&p.local) {
            Some(Val::Sym(v, _)) => smt::evaluate(*v, |_| None),
            _ => None,
        },
        _ => None,
    }
}

/// The constant length of a slice/array cursor's base: an array's type length, or a
/// slice whose length the precondition pinned (`requires: xs.len() == N`). `None`
/// for a symbolic slice length, which `sum`/`max`/`min` refuse.
pub(crate) fn iterator_const_len(s: &Indexed, pins: &[(u32, u64)]) -> Option<u64> {
    if let Some(n) = s.fixed_len {
        return Some(n);
    }
    // A *constant* length -- a `Vec` whose length folds to a literal -- is that value.
    // `smt::index` on a constant returns its *value*, so looking a pin up by it would
    // match an unrelated argument's pin (a one-element Vec modeled as empty). Only a
    // *variable* length (a slice's symbolic length) can carry a pin.
    if let Some(k) = smt::evaluate(s.len, |_| None) {
        return Some(k);
    }
    if !smt::is_var(s.len) {
        return None;
    }
    pins.iter().find(|(i, _)| *i == smt::index(s.len)).map(|(_, k)| *k)
}

/// `Iterator::max`/`Iterator::min` over a slice/array cursor: a fold of comparisons
/// over the remaining elements.
///
/// Needs a *constant* length (the number of comparisons is the length). The payload
/// is the extreme *value*; the element identity is a `Select` tree over the same
/// elements, so a deref of a reference payload (`Option<&T>`) reads the same value a
/// direct read of `Option<T>` does. `None` exactly when the cursor has run out.
fn slice_extreme(
    name: &str,
    recv: &Place,
    dest: &Place,
    env: &mut Env,
    cx: &IterCall<'_>,
    kind: intrinsics::ExtremeKind,
) -> Result<Vec<Obligation>, String> {
    use intrinsics::ExtremeKind;
    let Some(it) = env.iters.get(&recv.local).copied() else {
        return Err(format!("`{name}` on a receiver that is not a modelled slice iterator"));
    };
    let Some(s) = env.indexed.get(&it.base) else {
        return Err(format!("`{name}` on an iterator whose slice is not modelled"));
    };
    let (len, elem_w, elem_signed) = (s.len, s.elem_w, s.elem_signed);
    let Some(n) = iterator_const_len(s, cx.pins) else {
        return Err(format!(
            "`{name}` over a slice whose length is not a constant (write \
             `requires: <slice>.len() == N`)"
        ));
    };
    if n > MAX_SUM_LEN {
        return Err(format!("`{name}` over {n} elements is past the {MAX_SUM_LEN}-element limit"));
    }
    let sign = Sign::of_bool(elem_signed);
    let hi = it.end.map_or(n, |e| e.min(n));
    let tag = if it.end.is_some() {
        smt::word(if it.pos < hi { intrinsics::SOME_TAG } else { 0 }, 1)
    } else {
        smt::ite(smt::ule_const(len, it.pos), smt::word(0, 1), smt::word(intrinsics::SOME_TAG, 1))
    };
    env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
    if it.pos < hi {
        // A `rev` cursor yields base `n-1-pos`, `n-1-pos-step`, ...; read the element at
        // the reversed base so `rev().take(k).max()` folds the reversed prefix, not the
        // forward one (a false refutation of the true extreme).
        let base_of = |p: u64| it.base_of(p, n);
        let (first, _) = env
            .index_elem(it.base, base_of(it.pos))
            .ok_or_else(|| format!("`{name}` on an iterator whose elements are not modelled"))?;
        let mut acc = first;
        let mut tree = ElemId::Leaf((it.base, base_of(it.pos)));
        let mut k = it.pos + it.step;
        while k < hi {
            let idx_k = base_of(k);
            let (elem, _) = env.index_elem(it.base, idx_k).ok_or_else(|| {
                format!("`{name}` on an iterator whose elements are not modelled")
            })?;
            // `keep` is "the running extreme beats the new element", so the `ite`
            // keeps `acc` when true and takes `elem` otherwise -- and the `Select`
            // tree picks the same branch, so the payload and a deref of it agree.
            let keep = match kind {
                ExtremeKind::Max => {
                    if elem_signed {
                        smt::slt(elem, acc)
                    } else {
                        smt::ult(elem, acc)
                    }
                }
                ExtremeKind::Min => {
                    if elem_signed {
                        smt::slt(acc, elem)
                    } else {
                        smt::ult(acc, elem)
                    }
                }
            };
            acc = smt::ite(keep, acc, elem);
            tree = ElemId::Select(keep, Box::new(tree), Box::new(ElemId::Leaf((it.base, idx_k))));
            k += it.step;
        }
        env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(acc, sign), elem_w);
        env.slice_elem_ref.insert(dest.local, tree);
    } else {
        // Empty remaining: `None`, and the payload is never read.
        env.set_payload(
            dest.local,
            intrinsics::SOME_TAG,
            Val::Sym(smt::word(0, elem_w), sign),
            elem_w,
        );
    }
    env.iters.remove(&recv.local);
    Ok(Vec::new())
}

/// `Iterator::sum::<T>` over a slice/array cursor: `s[pos] + ... + s[len-1]`.
///
/// The number of addends is the length, so this is modelled only when that length
/// is a *constant* -- an array's type length, or a slice whose length the
/// precondition pinned (`requires: xs.len() == N`). A symbolic length has no fixed
/// number of addends, so it is refused. Each step is a checked `+`: `sum` uses
/// `Add::add`, which panics on overflow in a debug build, so each partial sum
/// raises a reachable-panic obligation -- a model that summed with a silent wrap
/// would hide a panic, which this frontend must never do.
/// Apply a `map` transform to one element, returning the mapped value and any
/// overflow obligation the transform itself raises.
fn apply_map(
    m: MapOp,
    elem: Var,
    w: u8,
    sign: Sign,
    path: Pred,
    pins: &[(u32, u64)],
) -> Result<(Var, Vec<Obligation>), String> {
    let rhs = smt::word(m.rhs, w);
    let (a, b) = if m.rhs_left {
        (Val::Sym(rhs, sign), Val::Sym(elem, sign))
    } else {
        (Val::Sym(elem, sign), Val::Sym(rhs, sign))
    };
    let mut obs = Vec::new();
    if m.checked {
        let Some(over) = overflow_pred(m.op, a, b, w) else {
            return Err("`map` overflow predicate is not modelled".into());
        };
        obs.push(Obligation {
            kind: ObligationKind::Panic { message: "`map` closure overflows".into() },
            verdict: find_obligation(smt::and(path, over), pins),
        });
    }
    match eval_binary(m.op, a, b, Some(w)) {
        Val::Sym(v, _) => Ok((v, obs)),
        _ => Err("`map` step is not modelled".into()),
    }
}

/// Evaluate a `filter` predicate on one element.
fn filter_pred(fl: FilterOp, elem: Var, w: u8, sign: Sign) -> Result<Pred, String> {
    let rhs = smt::word(fl.rhs, w);
    let (a, b) = if fl.rhs_left {
        (Val::Sym(rhs, sign), Val::Sym(elem, sign))
    } else {
        (Val::Sym(elem, sign), Val::Sym(rhs, sign))
    };
    match eval_binary(fl.op, a, b, Some(w)) {
        Val::Bool(p) => Ok(p),
        _ => Err("`filter` predicate is not modelled".into()),
    }
}

fn slice_sum(
    name: &str,
    recv: &Place,
    dest: &Place,
    env: &mut Env,
    cx: &IterCall<'_>,
) -> Result<Vec<Obligation>, String> {
    let IterCall { f, pins, path, .. } = *cx;
    let Some(it) = env.iters.get(&recv.local).copied() else {
        return Err(format!("`{name}` on a receiver that is not a modelled slice iterator"));
    };
    let Some(s) = env.indexed.get(&it.base) else {
        return Err(format!("`{name}` on an iterator whose slice is not modelled"));
    };
    let (elem_w, elem_signed) = (s.elem_w, s.elem_signed);
    let Some(dest_w) = type_of_place(f, dest).and_then(|t| t.width()) else {
        return Err(format!("`{name}` on a destination whose width is not modelled"));
    };
    // The element type must be the sum's own type: `Sum<&u8> for u8` sums `u8`s at
    // `u8` width, and a mismatched width would be a different operation.
    if elem_w != dest_w {
        return Err(format!(
            "`{name}` over `{elem_w}`-bit elements into a `{dest_w}`-bit sum is not modelled"
        ));
    }
    if it.filter.is_some() {
        return Err(format!("`{name}` over a filtered iterator is not modelled"));
    }
    if it.rev {
        return Err(format!("`{name}` over a reversed iterator is not modelled"));
    }
    // The number of addends. A *constant* length is unrolled exactly. A *symbolic*
    // length is unrolled to a bound `K` and each step is guarded by `k < len`, which
    // is exact exactly when the length is at most `K` -- so the precondition must
    // *prove* `len <= K`; otherwise the sum would silently miss elements, which is a
    // wrong value, so the shape is refused.
    let len = s.len;
    let (hi, symbolic) = match iterator_const_len(s, pins) {
        Some(n) => {
            if n > MAX_SUM_LEN {
                return Err(format!(
                    "`{name}` over {n} elements is past the {MAX_SUM_LEN}-element limit"
                ));
            }
            (it.end.map_or(n, |e| e.min(n)), false)
        }
        None => {
            if it.step != 1 || it.end.is_some() {
                return Err(format!(
                    "`{name}` over a symbolic-length slice with `step_by`/`take` is not modelled"
                ));
            }
            let within = smt::ule_const(len, MAX_SYMBOLIC_LEN);
            if !matches!(find_obligation(smt::and(path, smt::not(within)), pins), Verdict::Unsat) {
                return Err(format!(
                    "`{name}` over a slice whose length is not bounded (write \
                     `requires: <slice>.len() <= {MAX_SYMBOLIC_LEN}`)"
                ));
            }
            (MAX_SYMBOLIC_LEN, true)
        }
    };
    let sign = Sign::of_bool(elem_signed);
    let mut acc = smt::word(0, dest_w);
    let mut obligations = Vec::new();
    let mut k = it.pos;
    while k < hi {
        let Some((elem, _)) = env.index_elem(it.base, k) else {
            return Err(format!("`{name}` on an iterator whose elements are not modelled"));
        };
        // The per-step guard: for a symbolic length only `k < len` is a real element;
        // padding contributes 0. Exact because `len <= MAX_SYMBOLIC_LEN` was proved.
        let within = if symbolic { smt::not(smt::ule_const(len, k)) } else { smt::truth(true) };
        // A `map` transform is applied to each *real* element, then the mapped value is
        // guarded -- the other order (`map` after the guard) applied `map(0)` to the
        // padding, so `x + 1` added `MAX - len` extra and `x - 1` underflowed: a wrong
        // value, and a spurious overflow. The map's overflow obligation is under
        // `within`, so padding cannot raise a panic it does not reach.
        let elem = if let Some(m) = it.map {
            let (v, obs) = apply_map(m, elem, elem_w, sign, smt::and(path, within), pins)?;
            obligations.extend(obs);
            v
        } else {
            elem
        };
        let elem = if symbolic { smt::ite(within, elem, smt::word(0, elem_w)) } else { elem };
        // `Add::add` panics on overflow in a debug build, so each step is a
        // reachable-panic obligation, exactly as the `overflowing_*` family's own
        // `assert` would be. A step whose overflow predicate cannot be built is
        // *refused* rather than summed without a check -- a silent wrap would hide a
        // panic.
        let Some(over) =
            overflow_pred(BinOp::Add, Val::Sym(acc, sign), Val::Sym(elem, sign), dest_w)
        else {
            return Err(format!("`{name}` overflow predicate is not modelled"));
        };
        obligations.push(Obligation {
            kind: ObligationKind::Panic { message: format!("`{name}` overflows") },
            verdict: find_obligation(smt::and(path, over), pins),
        });
        acc = smt::add(acc, elem);
        k += it.step;
    }
    env.set(dest, Val::Sym(acc, sign));
    env.iters.remove(&recv.local);
    Ok(obligations)
}

/// The `T` of a `std::array::IntoIter<T, N>` type, for the drop-glue check.
///
/// `for x in a` (by value) owns an `array::IntoIter<T, N>`, whose drop destroys
/// the *remaining* elements -- so its glue is `T`'s glue. Reading `T` off the name
/// is what lets that drop be a no-op for a glue-free `T` and still refuse a
/// panicking one. Any other type yields `None`.
pub(crate) fn array_into_iter_elem(name: &str) -> Option<Ty> {
    if !name.contains("array::IntoIter") {
        return None;
    }
    let inner = spec::angle_inner(name)?;
    let args = crate::mir::parse::split_top_level(inner, ',');
    args.first().map(|t| Ty::parse(t.trim()))
}
