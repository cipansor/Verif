//! What it takes for one value to equal another, or to come before it.

use crate::mir::exec::arith::{binary, compare};
use crate::mir::exec::layout::{EnumDef, REVERSE, Shape};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::models::shared::VALUE;
use crate::mir::exec::quantifier::{Property, Range, Relation};
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{EnumValue, Index, Loc, Seq, Target, Value, constant};
use crate::mir::parse::{BinOp, Ty};
use crate::smt::{self, Pred, Var};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

/// The longest sequences that are compared element by element.
const MAX_COMPARED: u64 = 64;
/// How deep values are compared, and how many pairs of them. One of a type that holds itself has
/// no end where nothing is known of it.
const MAX_DEEP: u32 = 64;
const MAX_PAIRS: u32 = 10_000;

impl Symbols<'_> {
    /// The value behind any number of references, to look at. A value that is behind none is
    /// as it is.
    pub(crate) fn follow(&self, mem: &Memory, v: &Value) -> Value {
        let mut v = self.force(v);
        while let Value::Ref(at) = &v {
            v = mem.same_whole(self, &mem.read_target(self, at));
        }
        v
    }

    /// How two values compare, of the library's types or of those that the crate declares.
    /// `None` for what has no order, or one that somebody wrote: nothing says that it is one.
    pub(crate) fn order(&self, mem: &Memory, a: &Value, b: &Value, op: BinOp) -> Option<Pred> {
        self.order_by(mem, a, b, op, Trust::Derived)
    }

    /// `a < b` and its like, which an order that somebody wrote also has an answer to.
    pub(crate) fn order_by(
        &self,
        mem: &Memory,
        a: &Value,
        b: &Value,
        op: BinOp,
        trust: Trust,
    ) -> Option<Pred> {
        let same = || self.same(mem, a, b);
        match op {
            BinOp::Eq => same(),
            BinOp::Ne => same().map(smt::not),
            _ => match (self.looked_at(mem, a), self.looked_at(mem, b)) {
                (a, b) if is_simple(&a) && is_simple(&b) => match binary(op, &a, &b) {
                    Value::Bool(p) => Some(p),
                    _ => None,
                },
                (a, b) => {
                    let (less, equal) = self.level_by(mem, &a, &b, trust)?;
                    Some(match op {
                        BinOp::Lt => less,
                        BinOp::Le => smt::or(less, equal),
                        BinOp::Gt => smt::not(smt::or(less, equal)),
                        BinOp::Ge => smt::not(less),
                        _ => return None,
                    })
                }
            },
        }
    }

    /// The value behind references and boxes.
    fn looked_at(&self, mem: &Memory, v: &Value) -> Value {
        let mut v = self.force(v);
        loop {
            v = match v {
                Value::Ref(at) => mem.whole(self, &mem.read_target(self, &at)),
                Value::Boxed(held) => self.force(&held),
                Value::Owned(..) => mem.opened(self, v),
                Value::Record(ref def, _) if def.is_shared() => match self.led_to_by(mem, &v) {
                    Some(at) => mem.whole(self, &mem.read_target(self, &at.step(VALUE))),
                    None => return v,
                },
                v => return v,
            }
        }
    }

    /// What `f` finds by comparing two values, if it is not too much.
    pub(crate) fn comparing<T>(&self, f: impl FnOnce() -> T) -> Option<T> {
        let (deep, pairs) = self.compared.get();
        let pairs = if deep == 0 { 0 } else { pairs };
        if deep == MAX_DEEP || pairs == MAX_PAIRS {
            return None;
        }
        self.compared.set((deep + 1, pairs + 1));
        let out = f();
        self.compared.set((deep, self.compared.get().1));
        Some(out)
    }

    /// `a == b`
    fn same(&self, mem: &Memory, a: &Value, b: &Value) -> Option<Pred> {
        self.comparing(|| self.same_parts(mem, a, b))?
    }

    /// Whether both are one part of an input that nothing has looked at, of a type of which
    /// every value equals itself.
    pub(crate) fn is_one_input(&self, a: &Value, b: &Value) -> bool {
        let (Value::Lazy(a), Value::Lazy(b)) = (a, b) else { return false };
        let equals_itself = |s: &Shape| match s {
            Shape::Float(_) | Shape::Opaque(_) => false,
            Shape::Pointer { raw, .. } => *raw,
            Shape::Record(def) => !self.compares_itself(&def.name),
            Shape::Enum(def) => !self.compares_itself(&def.name),
            _ => true,
        };
        Rc::ptr_eq(&a.cell, &b.cell)
            && self.layouts.holds_only(&a.ty, &mut BTreeSet::new(), &equals_itself)
    }

    /// Whether two values are `Rc`s that can lead to one place, of a type that somebody wrote a
    /// `PartialEq` for. The library need not ask that whether the value equals itself.
    pub(crate) fn may_be_one_shared(&self, mem: &Memory, a: &Value, b: &Value) -> bool {
        let of = |v: &Value| match self.follow(mem, v) {
            Value::Record(def, _) if def.is_shared() => def.args.first().cloned(),
            _ => None,
        };
        if of(a).is_none_or(|ty| self.is_compared_by_parts(ty)) {
            return false;
        }
        match (self.led_to_by(mem, a), self.led_to_by(mem, b)) {
            (Some(p), Some(q)) => {
                let (p, q) = (p.cases(), q.cases());
                let is_apart = |x: &Loc| q.iter().all(|(_, y)| mem.are_apart(self, x.slot, y.slot));
                !p.iter().all(|(_, x)| is_apart(x))
            }
            _ => true,
        }
    }

    /// Whether nobody wrote how a value of a type is compared, or what is in an `Rc` in it, and it
    /// is known.
    fn is_compared_by_parts(&self, ty: Ty) -> bool {
        let left = RefCell::new(vec![ty]);
        let is_said = |s: &Shape| match s {
            Shape::Record(def) => !self.compares_itself(&def.name),
            Shape::Enum(def) => !self.compares_itself(&def.name),
            Shape::Pointer { to, raw: false, .. } => match self.layouts.shape(to) {
                Shape::Record(def) if def.has_counts() => {
                    left.borrow_mut().extend(def.args.first().cloned());
                    true
                }
                _ => false,
            },
            // One of a number is what that is. To compare a `RefCell` can panic.
            Shape::Opaque(name) => self.layouts.cell(&Ty::Other(name.clone())).is_some_and(|of| {
                let is_plain = |s: &Shape| matches!(s, Shape::Int(_) | Shape::Bool);
                of.is_plain() && is_plain(&self.layouts.shape(&of.of))
            }),
            _ => true,
        };
        let mut seen = BTreeSet::new();
        loop {
            let Some(ty) = left.borrow_mut().pop() else { return true };
            if !self.layouts.holds_only(&ty, &mut seen, &is_said) {
                return false;
            }
        }
    }

    /// Whether two values have the same numbers in them, whatever a `PartialEq` says of that.
    /// `None` for what is made of more than numbers.
    pub(super) fn is_same_data(&self, mem: &Memory, a: &Value, b: &Value) -> Option<Pred> {
        let all = |xs: &[Value], ys: &[Value]| {
            let mut pairs = xs.iter().zip(ys);
            pairs.try_fold(smt::truth(true), |all, (x, y)| {
                Some(smt::and(all, self.is_same_data(mem, x, y)?))
            })
        };
        self.comparing(|| match (self.looked_at(mem, a), self.looked_at(mem, b)) {
            (Value::Float(_), _) => None,
            (a, b) if is_simple(&a) && is_simple(&b) => match binary(BinOp::Eq, &a, &b) {
                Value::Bool(p) => Some(p),
                _ => None,
            },
            (Value::Enum(x), Value::Enum(y)) if x.def.name == y.def.name => {
                let (s, t) = (self.settled(x.tag?), self.settled(y.tag?));
                in_both(&x, &y).try_fold(smt::eq(s, t), |same, (k, p, q)| {
                    let is_it = smt::eq_const(s, u128::from(k));
                    Some(smt::and(same, smt::implies(is_it, all(p?, q?)?)))
                })
            }
            (Value::Record(d, xs), Value::Record(e, ys))
                if d.name == e.name && d.goes_by_parts() && xs.len() == ys.len() =>
            {
                all(&xs, &ys)
            }
            _ => None,
        })?
    }

    fn same_parts(&self, mem: &Memory, a: &Value, b: &Value) -> Option<Pred> {
        if self.is_one_input(a, b) {
            return Some(smt::truth(true));
        }
        if self.may_be_one_shared(mem, a, b) {
            return None;
        }
        let (a, b) = (self.looked_at(mem, a), self.looked_at(mem, b));
        let all = |xs: &[Value], ys: &[Value]| {
            let mut pairs = xs.iter().zip(ys);
            pairs.try_fold(smt::truth(true), |all, (x, y)| {
                Some(smt::and(all, self.same(mem, x, y)?))
            })
        };
        match (&a, &b) {
            (a, b) if is_simple(a) && is_simple(b) => match binary(BinOp::Eq, a, b) {
                Value::Bool(p) => Some(p),
                _ => None,
            },
            (Value::Enum(x), Value::Enum(y)) if x.def.name == y.def.name => {
                if let Some(same) = self.equals_itself(&x.def.ty(), &a, &b, mem).ok()? {
                    return Some(same);
                }
                let (s, t) = (self.settled(x.tag?), self.settled(y.tag?));
                let mut same = smt::eq(s, t);
                for (k, p, q) in in_both(x, y) {
                    let is_it = |tag| smt::eq_const(tag, u128::from(k));
                    let both = smt::and(is_it(s), is_it(t));
                    if smt::truth_of(both) != Some(false) {
                        same = smt::and(same, smt::implies(is_it(s), all(p?, q?)?));
                    }
                }
                Some(same)
            }
            (Value::Tag(d, x), Value::Tag(e, y)) if d.name == e.name => Some(smt::eq(*x, *y)),
            (Value::Record(d, xs), Value::Record(e, ys))
                if d.name == e.name && (d.goes_by_parts() || d.name == REVERSE) =>
            {
                match self.equals_itself(&d.ty(), &a, &b, mem).ok()? {
                    Some(same) => Some(same),
                    None if xs.len() == ys.len() => all(xs, ys),
                    None => None,
                }
            }
            (Value::Seq(x), Value::Seq(y)) => {
                let (n, m) = (self.settled(x.len), self.settled(y.len));
                let same = match constant(n).or(constant(m)).filter(|n| *n <= MAX_COMPARED) {
                    Some(few) => {
                        let mut same = smt::truth(true);
                        for k in 0..few {
                            let at = Index::At(k);
                            let (p, q) = (self.element(x, at), self.element(y, at));
                            same = smt::and(same, self.same(mem, &p, &q)?);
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
                                cx.same(&mem, &p, &q).ok_or_else(no_order)
                            }),
                        )
                        .ok()?
                    }
                };
                Some(smt::and(smt::eq(n, m), same))
            }
            (Value::Ptr(x), Value::Ptr(y)) => {
                if x == y {
                    return Some(smt::truth(true));
                }
                let same = self.compare_pointers(mem, BinOp::Eq, x, y);
                Some(match self.lengths(mem, x, y)? {
                    None => same,
                    Some((a, b)) => smt::and(same, smt::eq(a, b)),
                })
            }
            _ => None,
        }
    }

    /// Whether a value comes before another one, and whether neither of them does. That is not
    /// always when they are equal, where somebody wrote what that means.
    pub(crate) fn level(&self, mem: &Memory, a: &Value, b: &Value) -> Option<(Pred, Pred)> {
        self.level_by(mem, a, b, Trust::Derived)
    }

    pub(crate) fn level_by(
        &self,
        mem: &Memory,
        a: &Value,
        b: &Value,
        trust: Trust,
    ) -> Option<(Pred, Pred)> {
        self.comparing(|| self.level_of_parts(mem, a, b, trust))?
    }

    fn level_of_parts(
        &self,
        mem: &Memory,
        a: &Value,
        b: &Value,
        trust: Trust,
    ) -> Option<(Pred, Pred)> {
        let (a, b) = (self.looked_at(mem, a), self.looked_at(mem, b));
        let by = |op| match binary(op, &a, &b) {
            Value::Bool(p) => Some(p),
            _ => None,
        };
        let itself = match (&a, &b) {
            (Value::Record(d, _), Value::Record(e, _)) if d.name == e.name => d.ty(),
            (Value::Enum(x), Value::Enum(y)) if x.def.name == y.def.name => x.def.ty(),
            _ => Ty::Unit,
        };
        if self.orders_itself(&itself) {
            return match trust {
                Trust::Derived => None,
                Trust::Any => self.level_itself(&itself, &a, &b, mem),
            };
        }
        match (&a, &b) {
            // Where one is NaN neither is less, and they are not equal either.
            (Value::Float(_), _) => None,
            (a, b) if is_simple(a) && is_simple(b) => Some((by(BinOp::Lt)?, by(BinOp::Eq)?)),
            // By the discriminants, and then by what they hold.
            (Value::Enum(x), Value::Enum(y)) if x.def.name == y.def.name => {
                let (s, t) = (rank(&x.def, x.tag?), rank(&y.def, y.tag?));
                let (mut less, mut equal) = (smt::truth(false), smt::truth(true));
                for (k, p, q) in in_both(x, y) {
                    let (l, e) = self.level_of_all(mem, p?, q?, trust)?;
                    let is = x.is(k)?;
                    less = smt::or(less, smt::and(is, l));
                    equal = smt::and(equal, smt::implies(is, e));
                }
                let one = smt::eq(s, t);
                let before = compare(BinOp::Lt, s, t, false);
                Some((smt::or(before, smt::and(one, less)), smt::and(one, equal)))
            }
            (Value::Tag(d, x), Value::Tag(e, y)) if d.name == e.name => {
                Some((compare(BinOp::Lt, rank(d, *x), rank(e, *y), false), smt::eq(*x, *y)))
            }
            (Value::Record(d, xs), Value::Record(e, ys))
                if d.name == REVERSE && e.name == REVERSE =>
            {
                self.level_by(mem, ys.first()?, xs.first()?, trust)
            }
            (Value::Record(d, xs), Value::Record(e, ys))
                if d.name == e.name && d.goes_by_parts() =>
            {
                self.level_of_all(mem, xs, ys, trust)
            }
            // The one that ends first comes first, if it is the beginning of the other.
            (Value::Seq(x), Value::Seq(y)) => {
                let few = |s: &Seq| constant(self.settled(s.len)).filter(|n| *n <= MAX_COMPARED);
                let Some((n, m)) = few(x).zip(few(y)) else {
                    return self.level_of_long(mem, x, y, trust);
                };
                let (mut less, mut equal) = (smt::truth(n < m), smt::truth(n == m));
                for k in (0..n.min(m)).rev() {
                    let (p, q) = (self.element(x, Index::At(k)), self.element(y, Index::At(k)));
                    let (l, e) = self.level_by(mem, &p, &q, trust)?;
                    less = smt::or(l, smt::and(e, less));
                    equal = smt::and(e, equal);
                }
                Some((less, equal))
            }
            // The address.
            (Value::Ptr(x), Value::Ptr(y)) => {
                if x == y {
                    return Some((smt::truth(false), smt::truth(true)));
                }
                self.lengths(mem, x, y)?.is_none().then(|| {
                    let is = |op| self.compare_pointers(mem, op, x, y);
                    (is(BinOp::Lt), is(BinOp::Eq))
                })
            }
            _ => None,
        }
    }

    /// How two sequences of any length compare: by the elements at the first index where they
    /// differ, or by their lengths where the shorter one ends before that.
    fn level_of_long(&self, mem: &Memory, x: &Seq, y: &Seq, trust: Trust) -> Option<(Pred, Pred)> {
        let (n, m) = (self.settled(x.len), self.settled(y.len));
        let shorter = smt::ite(smt::ult(n, m), n, m);
        let one = |at: Index| {
            let (x, y, mem) = (x.clone(), y.clone(), mem.clone());
            move |cx: &Symbols<'_>| {
                cx.level_by(&mem, &cx.element(&x, at), &cx.element(&y, at), trust)
            }
        };
        let at = self.hidden(64);
        let (less, equal) = one(Index::of(at))(self)?;
        let (x, y, mem) = (x.clone(), y.clone(), mem.clone());
        let alike = self.throughout(
            0,
            at,
            Rc::new(move |cx, i| {
                let (p, q) = (cx.element(&x, Index::of(i)), cx.element(&y, Index::of(i)));
                Ok(cx.level_by(&mem, &p, &q, trust).ok_or_else(no_order)?.1)
            }),
        );
        let ended = smt::eq(at, shorter);
        let here = smt::or(ended, smt::not(equal));
        self.assume(smt::all(&[smt::ule(at, shorter), alike.ok()?, here]));
        let less = smt::or(smt::and(ended, smt::ult(n, m)), smt::and(smt::not(ended), less));
        Some((less, smt::and(ended, smt::eq(n, m))))
    }

    /// How two lists compare at the first place where they differ.
    fn level_of_all(
        &self,
        mem: &Memory,
        xs: &[Value],
        ys: &[Value],
        trust: Trust,
    ) -> Option<(Pred, Pred)> {
        if xs.len() != ys.len() {
            return None;
        }
        let (mut less, mut equal) = (smt::truth(false), smt::truth(true));
        for (x, y) in xs.iter().zip(ys).rev() {
            let (l, e) = self.level_by(mem, x, y, trust)?;
            less = smt::or(l, smt::and(e, less));
            equal = smt::and(e, equal);
        }
        Some((less, equal))
    }

    /// The lengths that two raw pointers have besides the address, if they have some.
    fn lengths(&self, mem: &Memory, x: &Target, y: &Target) -> Option<Option<(Var, Var)>> {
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
        match lens[..] {
            [] => Some(None),
            [a, b] => Some(Some((a, b))),
            _ => None,
        }
    }

    /// Whether an element equals a value.
    pub(crate) fn contains(&self, mem: &Memory, s: &Seq, v: &Value) -> Option<Pred> {
        let n = self.settled(s.len);
        if let Some(n) = constant(n).filter(|n| *n <= MAX_COMPARED) {
            let mut any = smt::truth(false);
            for k in 0..n {
                let e = self.element(s, Index::At(k));
                any = smt::or(any, self.same(mem, &e, v)?);
            }
            return Some(any);
        }
        let (s, v, mem) = (s.clone(), v.clone(), mem.clone());
        let other: Property = Rc::new(move |cx, i| {
            let e = cx.element(&s, Index::of(i));
            cx.same(&mem, &e, &v).map(smt::not).ok_or_else(no_order)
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

/// Whose word is taken for what comes before what.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Trust {
    /// That of the library and of `#[derive]`, which is a total order.
    Derived,
    /// That of code as well, which need not be one.
    Any,
}

/// Whether the comparison of a value is one operation.
fn is_simple(v: &Value) -> bool {
    matches!(v, Value::Word(..) | Value::Float(_) | Value::Bool(_))
}

/// What two values of one enum hold, for each variant that both can be and that holds
/// something. `None` for what is not known.
pub(super) type Held<'v> = (u32, Option<&'v [Value]>, Option<&'v [Value]>);

pub(super) fn in_both<'v>(x: &'v EnumValue, y: &'v EnumValue) -> impl Iterator<Item = Held<'v>> {
    let all = 0..x.def.variants.len() as u32;
    all.filter(move |&k| x.admits(k) && y.admits(k) && x.def.payload_len(k) > 0).map(move |k| {
        let of = |v: &'v EnumValue| v.payload.get(&k).map(Vec::as_slice);
        (k, of(x), of(y))
    })
}

/// The place of a variant among all of them by their discriminants.
fn rank(def: &EnumDef, tag: Var) -> Var {
    let mut all: Vec<usize> = (0..def.variants.len()).collect();
    all.sort_by_key(|&i| def.variants[i].discriminant);
    if all.is_sorted() {
        return tag;
    }
    let w = def.tag_width();
    all.iter().enumerate().fold(smt::word(0, w), |rest, (place, &i)| {
        smt::ite(smt::eq_const(tag, i as u128), smt::word(place as u128, w), rest)
    })
}
