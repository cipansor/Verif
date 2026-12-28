//! The elements of a sequence in another order, as a sort leaves them.
//!
//! Which order that is comes from who sorts. Here it is said that each of them was there before, and
//! that each that was there before is among them. How often an equal one is there is not said.

use crate::mir::exec::order::in_both;
use crate::mir::exec::quantifier::{Property, Range};
use crate::mir::exec::symbols::{Kind, Symbols};
use crate::mir::exec::value::{Among, Contents, Index, Lazy, Maker, Rest, Seq, Value};
use crate::smt::{self, Pred, Var};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

impl Symbols<'_> {
    /// The elements of `s` in some other order, and that each of them is still there.
    pub(crate) fn arranged(&self, s: &Seq, label: &str) -> (Rc<Contents>, Pred) {
        let any = self.sequence(s.elem.clone(), s.len, Kind::Fixed, label, None, Maker::ANYWHERE);
        let Value::Seq(any) = any else { unreachable!("a sequence") };
        let Contents::Base { rest: Rest::Origin(n), .. } = &*any.contents else {
            return (any.contents, smt::truth(true));
        };
        let (n, len) = (*n, self.settled(s.len));
        let old = Rc::new(s.clone());
        self.made_of(n, old.clone());
        // Where each of them is now.
        let now: RefCell<BTreeMap<u32, Var>> = RefCell::default();
        let of = old.clone();
        let is_there: Property = Rc::new(move |cx, i| {
            // The one that it was asked for is there.
            if cx.was_somewhere(i) {
                return Ok(smt::truth(true));
            }
            let at = *now.borrow_mut().entry(i.0.id()).or_insert_with(|| cx.hidden(64));
            cx.is_put(n, at, Among { of: of.clone(), at, was: i });
            Ok(smt::ult(at, len))
        });
        let probe = self.probe(64);
        let look = |cx: &Self| cx.watch(|| cx.force(&cx.element(&old, Index::of(probe))));
        let ((_, reads), _) = self.with_facts(look);
        let range = Range { from: smt::word(0, 64), to: len, closed: false, signed: false };
        (any.contents, self.of_what_is_read(range, is_there, probe, &reads))
    }

    /// Take up that the element of an origin at an index that nothing else has is one of those.
    fn is_put(&self, origin: u32, at: Var, among: Among) {
        let value = self.element_of(origin, Index::of(at));
        let Value::Lazy(lazy) = &value else { return };
        let lazy = Lazy { among: Some(Rc::new(among)), ..lazy.clone() };
        self.force(&Value::Lazy(lazy));
    }

    /// Say of an element that it is one of those.
    pub(super) fn is_among(&self, v: &Value, among: &Among) {
        let len = self.settled(among.of.len);
        let one = self.element(&among.of, Index::of(among.was));
        let same = smt::and(smt::ult(among.was, len), self.identical(v, &one));
        self.assume(smt::implies(smt::ult(among.at, len), same));
    }

    /// That two values are the same one, as far as they are numbers. What else is in them is left
    /// out.
    fn identical(&self, a: &Value, b: &Value) -> Pred {
        let yes = smt::truth(true);
        let all = |xs: &[Value], ys: &[Value]| {
            xs.iter().zip(ys).fold(yes, |all, (x, y)| smt::and(all, self.identical(x, y)))
        };
        match (&self.force(a), &self.force(b)) {
            (Value::Word(x, t), Value::Word(y, u)) if t == u => smt::eq(*x, *y),
            (Value::Float(x), Value::Float(y)) if x.real == y.real => {
                match (self.exact_bits(x), self.exact_bits(y)) {
                    (Some(x), Some(y)) => smt::eq(x, y),
                    _ => yes,
                }
            }
            (Value::Bool(p), Value::Bool(q)) => smt::iff(*p, *q),
            (Value::Tag(d, x), Value::Tag(e, y)) if d.name == e.name => smt::eq(*x, *y),
            (Value::Record(d, xs), Value::Record(e, ys)) if d.name == e.name => all(xs, ys),
            (Value::Enum(x), Value::Enum(y)) if x.def.name == y.def.name => {
                let (Some(s), Some(t)) = (x.tag, y.tag) else { return yes };
                in_both(x, y).fold(smt::eq(s, t), |same, (k, p, q)| {
                    let (Some(p), Some(q)) = (p, q) else { return same };
                    smt::and(same, smt::implies(smt::eq_const(s, k.into()), all(p, q)))
                })
            }
            _ => yes,
        }
    }
}
