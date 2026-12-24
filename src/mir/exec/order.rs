//! What it takes for one value to equal another, or to come before it.

use crate::mir::exec::arith::{binary, compare};
use crate::mir::exec::layout::REVERSE;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::quantifier::{Property, Range, Relation};
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Index, Seq, Value, constant};
use crate::mir::parse::BinOp;
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// The longest sequences that are compared element by element.
const MAX_COMPARED: u64 = 64;

impl Symbols<'_> {
    /// The value behind any number of references, to look at. A value that is behind none is
    /// as it is.
    pub(crate) fn follow(&self, mem: &Memory, v: &Value) -> Value {
        let mut v = self.force(v);
        while let Value::Ref(at) = &v {
            v = mem.whole(self, &mem.read_target(self, at));
        }
        v
    }

    /// The order of two numbers, two `bool`s, two of the library's enums, two sequences or
    /// two tuples. `None` for what the crate compares itself, and for what has no order.
    pub(crate) fn order(&self, mem: &Memory, a: &Value, b: &Value, op: BinOp) -> Option<Pred> {
        let look = |v: &Value| self.follow(mem, &mem.opened(self, v.clone()));
        let (a, b) = (look(a), look(b));
        match (&a, &b) {
            (Value::Word(..), Value::Word(..))
            | (Value::Float(_), Value::Float(_))
            | (Value::Bool(_), Value::Bool(_)) => match binary(op, &a, &b) {
                Value::Bool(p) => Some(p),
                _ => None,
            },
            // The library's enums order by variant, then by what they hold.
            (Value::Enum(x), Value::Enum(y)) if x.def.is_std() && x.def.name == y.def.name => {
                let (s, t) = (x.tag?, y.tag?);
                if x.def.is_fieldless() {
                    return Some(compare(op, s, t, false));
                }
                let mut same = smt::truth(true);
                for (k, v) in x.def.variants.iter().enumerate() {
                    if v.payload.fields.is_empty() {
                        continue;
                    }
                    let k = k as u32;
                    if !x.admits(k) || !y.admits(k) {
                        continue;
                    }
                    let (p, q) = (x.payload.get(&k)?, y.payload.get(&k)?);
                    for (p, q) in p.iter().zip(q) {
                        let eq = self.order(mem, p, q, BinOp::Eq)?;
                        same = smt::and(same, smt::implies(x.is(k)?, eq));
                    }
                }
                let same = smt::and(smt::eq(s, t), same);
                let less = || {
                    let mut less = smt::truth(false);
                    for k in 0..x.def.variants.len() as u32 {
                        if !x.admits(k) || !y.admits(k) || x.def.payload_len(k) == 0 {
                            continue;
                        }
                        let (p, q) = (x.payload.get(&k)?, y.payload.get(&k)?);
                        less = smt::or(less, smt::and(x.is(k)?, self.first_less(mem, p, q)?));
                    }
                    let less = smt::and(smt::eq(s, t), less);
                    // `Err` is above `Ok` and `Some` above `None`: the order of the tags.
                    Some(smt::or(compare(BinOp::Lt, s, t, false), less))
                };
                by_order(op, less, same)
            }
            (Value::Seq(x), Value::Seq(y)) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                let (n, m) = (self.settled(x.len), self.settled(y.len));
                let same = match constant(n).or(constant(m)).filter(|n| *n <= MAX_COMPARED) {
                    Some(few) => {
                        let mut same = smt::truth(true);
                        for k in 0..few {
                            let at = Index::At(k);
                            let (p, q) = (self.element(x, at), self.element(y, at));
                            same = smt::and(same, self.order(mem, &p, &q, BinOp::Eq)?);
                        }
                        same
                    }
                    None => {
                        let (x, y, mem) = (x.clone(), y.clone(), mem.clone());
                        self.throughout(
                            0,
                            n,
                            Rc::new(move |cx, i| {
                                let at = Index::of(i);
                                let (p, q) = (cx.element(&x, at), cx.element(&y, at));
                                cx.order(&mem, &p, &q, BinOp::Eq).ok_or_else(no_order)
                            }),
                        )
                        .ok()?
                    }
                };
                by_order(op, || None, smt::and(smt::eq(n, m), same))
            }
            // The address, and the length for those that have one.
            (Value::Ptr(x), Value::Ptr(y)) => {
                if x == y {
                    return Some(smt::truth(matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge)));
                }
                let mut lens = Vec::new();
                for at in [x, y] {
                    let mut thin = true;
                    at.each(&mut |loc| thin &= loc.is_thin());
                    if !thin {
                        match mem.held_target(self, at) {
                            Value::Seq(s) => lens.push(s.len),
                            // It can be one to a `dyn Trait`.
                            Value::Unknown => return None,
                            _ => {}
                        }
                    }
                }
                let same = |op| self.compare_pointers(mem, op, x, y);
                match (&lens[..], op) {
                    ([], op) => Some(same(op)),
                    ([a, b], BinOp::Eq) => Some(smt::and(same(op), smt::eq(*a, *b))),
                    ([a, b], BinOp::Ne) => Some(smt::or(same(op), smt::not(smt::eq(*a, *b)))),
                    _ => None,
                }
            }
            (Value::Record(d, xs), Value::Record(e, ys))
                if d.name == REVERSE && e.name == REVERSE =>
            {
                self.order(mem, ys.first()?, xs.first()?, op)
            }
            (Value::Record(d, xs), Value::Record(_, ys)) if d.name.is_empty() => {
                let mut same = smt::truth(true);
                for (x, y) in xs.iter().zip(ys) {
                    same = smt::and(same, self.order(mem, x, y, BinOp::Eq)?);
                }
                by_order(op, || self.first_less(mem, xs, ys), same)
            }
            _ => None,
        }
    }

    /// Whether the first of two equally long lists is less at the first place where they
    /// differ. `None` with a floating point number among them: where one is NaN neither list
    /// is less, and they are not equal either.
    fn first_less(&self, mem: &Memory, xs: &[Value], ys: &[Value]) -> Option<Pred> {
        if xs.iter().any(|x| matches!(self.follow(mem, x), Value::Float(_))) {
            return None;
        }
        let mut less = smt::truth(false);
        for (x, y) in xs.iter().zip(ys).rev() {
            let same = self.order(mem, x, y, BinOp::Eq)?;
            less = smt::or(self.order(mem, x, y, BinOp::Lt)?, smt::and(same, less));
        }
        Some(less)
    }

    /// Whether an element equals a value.
    pub(crate) fn contains(&self, mem: &Memory, s: &Seq, v: &Value) -> Option<Pred> {
        let n = self.settled(s.len);
        if let Some(n) = constant(n).filter(|n| *n <= MAX_COMPARED) {
            let mut any = smt::truth(false);
            for k in 0..n {
                let e = self.element(s, Index::At(k));
                any = smt::or(any, self.order(mem, &e, v, BinOp::Eq)?);
            }
            return Some(any);
        }
        let (s, v, mem) = (s.clone(), v.clone(), mem.clone());
        let other: Property = Rc::new(move |cx, i| {
            let e = cx.element(&s, Index::of(i));
            cx.order(&mem, &e, &v, BinOp::Ne).ok_or_else(no_order)
        });
        Some(smt::not(self.throughout(0, n, other).ok()?))
    }

    /// Whether no element comes before the one in front of it.
    pub(crate) fn sorted(&self, mem: &Memory, s: &Seq) -> Option<Pred> {
        let n = self.settled(s.len);
        let up: Relation = {
            let (s, mem) = (s.clone(), mem.clone());
            Rc::new(move |cx, i, j| {
                let (x, y) = (cx.element(&s, Index::of(i)), cx.element(&s, Index::of(j)));
                cx.order(&mem, &x, &y, BinOp::Le).ok_or_else(no_order)
            })
        };
        let next = up.clone();
        let before = |i| smt::sub(i, smt::word(1, 64));
        let sorted = self.throughout(1, n, Rc::new(move |cx, i| next(cx, before(i), i))).ok()?;
        self.chain(sorted, n, up);
        Some(sorted)
    }

    /// Whether every index from a number on, up to a length, has a property.
    pub(crate) fn throughout(&self, from: u64, to: Var, p: Property) -> Result<Pred, String> {
        self.all_in(smt::word(from.into(), 64), to, p)
    }

    pub(crate) fn all_in(&self, from: Var, to: Var, p: Property) -> Result<Pred, String> {
        let range = Range { from, to, closed: false, signed: false };
        if let Some(all) = range.spelled_out() {
            let each: Result<Vec<_>, _> = all.into_iter().map(|i| p(self, i)).collect();
            return Ok(smt::all(&each?));
        }
        let probe = self.probe(64);
        // What is relied on about the probe is of no use to anything else.
        let ((seen, reads), _) = self.with_facts(|cx| cx.watch(|| p(cx, probe)));
        Ok(self.every(range, p, probe, seen?, &reads))
    }
}

fn no_order() -> String {
    "values with no order that is known".into()
}

/// A comparison of two values of which it is known when they are less and when equal.
fn by_order(op: BinOp, less: impl FnOnce() -> Option<Pred>, same: Pred) -> Option<Pred> {
    Some(match op {
        BinOp::Eq => same,
        BinOp::Ne => smt::not(same),
        BinOp::Lt => less()?,
        BinOp::Le => smt::or(less()?, same),
        BinOp::Gt => smt::not(smt::or(less()?, same)),
        BinOp::Ge => smt::not(less()?),
        _ => return None,
    })
}
