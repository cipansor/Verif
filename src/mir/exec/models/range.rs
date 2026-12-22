//! `Range`/`RangeInclusive` construction and iteration: the `for i in a..b` desugaring.

use crate::mir::exec::env::Env;
use crate::mir::exec::obligation::Obligation;
use crate::mir::exec::rvalue::operand;
use crate::mir::exec::value::{Sign, Val};
use crate::mir::intrinsics;
use crate::mir::parse::{Operand, Place, Proj};
use crate::smt;

/// Answer a modelled `for`-loop range method from the receiver's struct fields.
///
/// The `for` desugaring lowers to `RangeInclusive::new(start, end)` (or
/// `Range::new`), an `IntoIterator::into_iter` identity, and a loop that calls
/// `<Range as Iterator>::next(&mut range)` until it yields `None`. Those three are
/// the whole of it, and modelling them makes the commonest loop in Rust reachable
/// through the existing loop machinery: an `invariant:` decides the loop, and
/// without one it is unwound like any other.
///
/// # Where the state lives
///
/// A range is a struct, so its fields are in the environment's `fields` store, keyed
/// by `(local, field index)`, exactly as any struct literal's are. `new` writes
/// `start` (0), `end` (1) and, for `RangeInclusive`, `exhausted` (2); `next` reads
/// and advances them. The field *index* is the declaration order, which is the order
/// the dump's `_1.0`/`_1.1`/`_1.2` projections count in -- `RangeInclusive { start,
/// end, exhausted }` and `Range { start, end }`.
///
/// # The receiver is `&mut`
///
/// `next` takes `&mut self`, so the dump prints `_6 = &mut _3; next(copy _7)`. The
/// reference is followed with `pointee`, so the fields read and written are `_3`'s,
/// the same ones the loop's own `_3.0` reads would name.
///
/// # What is refused
///
/// A receiver whose range state is not in the store -- one the frontend never
/// modelled -- is refused rather than guessed, and so is a `next` whose element
/// width or sign cannot be read from the destination's `Option<Idx>`. Reading a
/// fresh variable would be a wrong value, not a weaker proof.
pub(crate) fn range_method(
    name: &str,
    kind: intrinsics::RangeMethod,
    args: &[Operand],
    dest: &Place,
    env: &mut Env,
) -> Result<Vec<Obligation>, String> {
    use intrinsics::RangeMethod;
    // The exclusive `Range` has no `exhausted` field and yields `None` at
    // `start >= end`; the inclusive `RangeInclusive` has the field and yields
    // `None` once it is exhausted. The `name` says which: only `RangeInclusive`
    // carries `RangeInclusive` in its path.
    let inclusive = name.contains("RangeInclusive");
    // The element width and sign, from the destination's `Option<Idx>` (for
    // `next`) or the range's own type. `next`'s destination is the `Option<Idx>`
    // the loop matches on, and `Idx`'s width is what the `start`/`end` words were
    // built at.
    match kind {
        RangeMethod::New => {
            // `new(start, end)` writes the two bounds and, for the inclusive
            // range, `exhausted = false`.
            let start = match args.first().map(|a| operand(env, a)) {
                Some(Val::Sym(v, s)) => (v, s),
                _ => return Err(format!("unmodelled argument to `{name}`")),
            };
            let end = match args.get(1).map(|a| operand(env, a)) {
                Some(Val::Sym(v, s)) => (v, s),
                _ => return Err(format!("unmodelled argument to `{name}`")),
            };
            let field = |i: u32| Place { local: dest.local, proj: vec![Proj::Field(i)] };
            env.set(&field(0), Val::Sym(start.0, start.1));
            env.set(&field(1), Val::Sym(end.0, end.1));
            if inclusive {
                // `exhausted: false`. A one-bit word, so it is a plain `Val::Sym`
                // at width 1 rather than a `Val::Bool`: the body compares it with
                // `!=`/`==` in `next`, and a predicate would not fit that store.
                env.set(&field(2), Val::Sym(smt::word(0, 1), Sign::Unsigned));
            }
            Ok(Vec::new())
        }
        RangeMethod::IntoIter => {
            // `into_iter` is the identity the desugaring wraps the range in: it
            // copies the receiver and returns it. Every field the source holds is
            // copied to the destination, so the loop's `next` reads the same state
            // `new` wrote.
            let src = match args.first() {
                Some(Operand::Copy(p)) | Some(Operand::Move(p)) => p.clone(),
                _ => return Err(format!("unmodelled receiver for `{name}`")),
            };
            let src = env.pointee(&src);
            // The fields present: `RangeInclusive` has three, `Range` two.
            let n = if inclusive { 3 } else { 2 };
            let mut vals = Vec::new();
            for i in 0..n {
                let p = Place { local: src.local, proj: vec![Proj::Field(i as u32)] };
                vals.push(env.get(&p));
            }
            for (i, v) in vals.into_iter().enumerate() {
                let p = Place { local: dest.local, proj: vec![Proj::Field(i as u32)] };
                env.set(&p, v);
            }
            Ok(Vec::new())
        }
        RangeMethod::Next => {
            // `next(&mut range) -> Option<Idx>`. The receiver is the `&mut` the
            // desugaring passes, so `pointee` follows it to the range local the
            // fields live on. The element width and sign come from the destination's
            // `Option<Idx>`, which is the type the `switchInt` reads.
            let recv = match args.first() {
                Some(Operand::Copy(p)) | Some(Operand::Move(p)) => p.clone(),
                _ => return Err(format!("unmodelled receiver for `{name}`")),
            };
            let range = env.pointee(&recv);
            let start_p = Place { local: range.local, proj: vec![Proj::Field(0)] };
            let end_p = Place { local: range.local, proj: vec![Proj::Field(1)] };
            let (start, start_sign) = match env.get(&start_p) {
                Val::Sym(v, s) => (v, s),
                _ => return Err(format!("`{name}` on a range whose start is not modelled")),
            };
            let (end, end_sign) = match env.get(&end_p) {
                Val::Sym(v, s) => (v, s),
                _ => return Err(format!("`{name}` on a range whose end is not modelled")),
            };
            let w = smt::bits(start);
            // The `exhausted` flag, for the inclusive range. A range whose field is
            // not modelled is refused rather than treated as not-exhausted.
            let exhausted = if inclusive {
                let ex_p = Place { local: range.local, proj: vec![Proj::Field(2)] };
                match env.get(&ex_p) {
                    Val::Sym(v, _) => Some(v),
                    _ => {
                        return Err(format!(
                            "`{name}` on a range whose exhausted flag is not modelled"
                        ));
                    }
                }
            } else {
                None
            };
            // The predicate for "the range is empty" (`is_empty`):
            //
            // * exclusive `Range`: `start >= end`;
            // * inclusive `RangeInclusive`: `exhausted || start > end`.
            //
            // The comparison is the element type's own, so a signed range reads
            // `i8::MIN` as below `0`. A mismatch between the two bounds' signs is a
            // dump shape the model does not hold, so it is refused rather than read
            // as either one.
            let Some(signed) = start_sign.known().or(end_sign.known()) else {
                return Err(format!("`{name}` on a range whose element sign is not modelled"));
            };
            if let (Some(a), Some(b)) = (start_sign.known(), end_sign.known()) {
                if a != b {
                    return Err(format!("`{name}` on a range whose bounds have different signs"));
                }
            }
            let empty = match (signed, exhausted) {
                (true, Some(ex)) => smt::or(smt::eq_const(ex, 1), smt::slt(end, start)),
                (false, Some(ex)) => smt::or(smt::eq_const(ex, 1), smt::ult(end, start)),
                (true, None) => smt::sle(end, start),
                (false, None) => smt::ule(end, start),
            };
            // `start + 1`, and whether it overflowed. `forward_overflowing(start, 1)`
            // is `overflowing_add(start, 1)`, so the successor is `start + 1` and the
            // overflow flag is "the result is the type's `MIN`". The inclusive range
            // marks itself exhausted exactly when the successor overflows, and the
            // last element (the `end` value) is yielded on the pass where `start ==
            // end` before that flag is set.
            //
            // The `MIN` depends on the sign: for an *unsigned* range the successor
            // wraps to `0`, but for a *signed* one `MAX + 1` wraps to `MIN` (`1 <<
            // (w-1)`), not to zero. Testing only for zero is the unsigned rule, and on
            // a signed inclusive range it never fires: `127i8..=127i8` would keep
            // yielding past `127` (into `-128`, `-127`, ...) and the loop would run to
            // the `unwind:` bound instead of ending after one iteration, turning a
            // true contract into a bound failure.
            let one = smt::word(1, w);
            let succ = smt::add(start, one);
            let min = if signed { 1u64 << (w - 1) } else { 0 };
            let overflowed = smt::eq_const(succ, min);
            // The yielded value is `start` (both ranges yield `start`), the tag is
            // `Some` unless the range is empty. The tag is a term at width 1: the
            // loop's `switchInt` on the `Option<Idx>` discriminant compares it
            // against `SOME_TAG`/`NONE_TAG`, so it must be a value the discriminant
            // store can hold and the switch can read.
            let tag = smt::ite(empty, smt::word(0, 1), smt::word(1, 1));
            env.set_discriminant(dest.local, Val::Sym(tag, Sign::Unsigned));
            env.set_payload(dest.local, intrinsics::SOME_TAG, Val::Sym(start, start_sign), w);
            // Advance the range *in place*: `start := start + 1`, and for the
            // inclusive range `exhausted := overflowed`. This is the mutation the
            // `&mut self` performs, and it is what makes the loop progress -- and
            // what a `variant:` can be proved against.
            //
            // Rust's `Iterator::next` leaves the range *unchanged* when it returns
            // `None`, so the advance is guarded by `!empty`. Advancing an empty range
            // would let a later call resurrect an element Rust never yields: an
            // exclusive `255u8..255` is empty (`start >= end`), and wrapping its start
            // to `0` would make the *next* call return `Some(0)`. Both calls return
            // `None` in Rust.
            let start_next = smt::ite(empty, start, succ);
            env.set(&start_p, Val::Sym(start_next, start_sign));
            if inclusive {
                let ex_p = Place { local: range.local, proj: vec![Proj::Field(2)] };
                let ex = exhausted.expect("inclusive range carries an exhausted flag");
                let ex_next =
                    smt::ite(empty, ex, smt::ite(overflowed, smt::word(1, 1), smt::word(0, 1)));
                env.set(&ex_p, Val::Sym(ex_next, Sign::Unsigned));
            }
            Ok(Vec::new())
        }
    }
}
