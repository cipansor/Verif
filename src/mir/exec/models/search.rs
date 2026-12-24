//! `binary_search` and `partition_point`, by what they are documented to return.
//!
//! Which elements are looked at is not said, and neither is which one is found where several
//! are the same. Of a slice that is not in order the result is documented to mean nothing: it is
//! any number then, and what goes wrong only for such a slice is reported as not known.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::models::numeric::one;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::quantifier::{Property, Relation};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{EnumValue, Index, Loc, Seq, Target, Value};
use crate::mir::parse::{BinOp, Int};
use crate::smt::{self, Pred, Var, Verdict};
use std::collections::BTreeMap;
use std::rc::Rc;

/// Where an element is, as seen from what is looked for.
struct Place {
    /// It comes before.
    less: Pred,
    /// It is one of those that are looked for.
    equal: Pred,
    /// Asking panics.
    panics: Pred,
}

type Asked = Rc<dyn Fn(&Symbols<'_>, Var) -> Result<Place, String>>;

impl Machine<'_, '_> {
    pub(super) fn search(&mut self, mut st: State, c: &StdCall<'_>, s: Seq, len: Var) -> Model {
        // The result is a choice, and a formula makes none.
        if !self.chooses() {
            return None;
        }
        let ask = self.where_is(&st, c, &s)?;
        let refuse = |why: &str| Some(Err(c.refuse(why)));
        let ask_panics = ask.clone();
        let quiet: Property = Rc::new(move |cx, i| Ok(smt::not(ask_panics(cx, i)?.panics)));
        let quiet = match self.cx.all_in(smt::word(0, 64), len, quiet) {
            Ok(quiet) => quiet,
            Err(why) => return refuse(&format!("by a closure that cannot be followed: {why}")),
        };
        st.absorb(self.cx);
        if self.find(smt::and(st.path, smt::not(quiet))) != Verdict::Unsat {
            return refuse("by a closure that can panic for an element");
        }
        let in_order = self.in_order(&st, c, &s, len, &ask)?;
        st.absorb(self.cx);
        if self.find(smt::and(st.path, smt::not(in_order))) != Verdict::Unsat {
            let why = "of a slice that may not be in order, and then the result means nothing";
            self.unsaid.push((smt::and(st.path, smt::not(in_order)), c.refuse(why)));
        }
        let (i, found) = (self.cx.hidden(64), self.cx.hidden(1).eq_val(1));
        let before = smt::sub(i, smt::word(1, 64));
        let (Ok(here), Ok(there)) = (ask(self.cx, i), ask(self.cx, before)) else {
            return refuse("by a closure that cannot be followed");
        };
        let is_end = smt::eq(i, len);
        let above = |p: &Place| smt::not(smt::or(p.less, p.equal));
        let at_one = smt::and(smt::ult(i, len), here.equal);
        let (ask_before, ask_after) = (ask.clone(), ask.clone());
        let in_front =
            self.cx.all_in(smt::word(0, 64), i, Rc::new(move |cx, k| Ok(ask_before(cx, k)?.less)));
        let behind = self.cx.all_in(
            i,
            len,
            Rc::new(move |cx, k| ask_after(cx, k).map(|p| smt::not(smt::or(p.less, p.equal)))),
        );
        let (Ok(in_front), Ok(behind)) = (in_front, behind) else { return None };
        let between = smt::all(&[
            smt::ule(i, len),
            smt::or(smt::eq_const(i, 0), there.less),
            smt::or(is_end, above(&here)),
            in_front,
            behind,
        ]);
        let result = Value::Word(i, Int::Usize);
        let (says, v) = match self.cx.layouts.shape(&c.call.ret) {
            Shape::Enum(def) if c.method() != "partition_point" => {
                let tag = Some(smt::ite(found, smt::word(0, 1), smt::word(1, 1)));
                let payload = BTreeMap::from([(0, vec![result.clone()]), (1, vec![result])]);
                let v = Value::Enum(EnumValue { def, tag, payload });
                (smt::and(smt::implies(found, at_one), smt::or(found, between)), v)
            }
            _ => (between, result),
        };
        st.assume(smt::implies(in_order, says));
        Some(one(st, v))
    }

    /// Whether the elements are in the order that the search relies on.
    fn in_order(
        &self,
        st: &State,
        c: &StdCall<'_>,
        s: &Seq,
        len: Var,
        ask: &Asked,
    ) -> Option<Pred> {
        if c.method() == "binary_search" {
            return self.cx.sorted(&st.mem, s);
        }
        // The first is not after the second as seen from what is looked for.
        let ask = ask.clone();
        let up: Relation = Rc::new(move |cx, i, j| {
            let (x, y) = (ask(cx, i)?, ask(cx, j)?);
            let same = smt::and(x.equal, smt::not(y.less));
            let above = smt::not(smt::or(y.less, y.equal));
            Ok(smt::any(&[x.less, same, above]))
        });
        let next = up.clone();
        let before = |i| smt::sub(i, smt::word(1, 64));
        let next: Property = Rc::new(move |cx, i| next(cx, before(i), i));
        let ordered = self.cx.throughout(1, len, next).ok()?;
        self.cx.chain(ordered, len, up);
        Some(ordered)
    }

    fn where_is(&self, st: &State, c: &StdCall<'_>, s: &Seq) -> Option<Asked> {
        let (s, mem) = (s.clone(), st.mem.clone());
        let element = move |cx: &Symbols<'_>, i: Var| cx.element(&s, Index::of(i));
        let no_order = || "elements that have no order".to_string();
        let never = smt::truth(false);
        // What a closure gives of an element, and when it panics instead.
        let told = |f: Value, mem: Memory| {
            let element = element.clone();
            move |cx: &Symbols<'_>, i: Var| {
                let of = Value::Ref(Target::At(Loc::slot(cx.outside(element(cx, i)))));
                let told = cx.apply(&f, vec![of], &mem)?;
                let panics: Vec<Pred> = told.panics.into_iter().map(|(p, _)| p).collect();
                Ok::<_, String>((cx.force(&told.value), smt::any(&panics)))
            }
        };
        Some(match c.method() {
            "binary_search" => {
                let x = c.arg(1);
                Rc::new(move |cx, i| {
                    let e = element(cx, i);
                    let is = |op| cx.order(&mem, &e, &x, op).ok_or_else(no_order);
                    Ok(Place { less: is(BinOp::Lt)?, equal: is(BinOp::Eq)?, panics: never })
                })
            }
            "partition_point" => {
                let told = told(c.arg(1), mem);
                Rc::new(move |cx, i| match told(cx, i)? {
                    (Value::Bool(less), panics) => Ok(Place { less, equal: never, panics }),
                    _ => Err("its answer is not known".into()),
                })
            }
            "binary_search_by" => {
                let told = told(c.arg(1), mem);
                Rc::new(move |cx, i| match told(cx, i)? {
                    (Value::Enum(e), panics) => {
                        let is = |variant| e.is(variant).ok_or("its answer is not known");
                        Ok(Place { less: is(0)?, equal: is(1)?, panics })
                    }
                    _ => Err("its answer is not known".into()),
                })
            }
            "binary_search_by_key" => {
                let (told, key) = (told(c.arg(2), mem.clone()), c.arg(1));
                Rc::new(move |cx, i| {
                    let (of, panics) = told(cx, i)?;
                    let is = |op| cx.order(&mem, &of, &key, op).ok_or_else(no_order);
                    Ok(Place { less: is(BinOp::Lt)?, equal: is(BinOp::Eq)?, panics })
                })
            }
            _ => return None,
        })
    }
}
