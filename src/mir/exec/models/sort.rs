//! Sorting.
//!
//! Which elements a sort compares, and how often, is not documented. So what a closure answers
//! has to be the same for every sort: it changes nothing, and it orders the elements that there
//! are. The order that comes out is then the only one there is, but for elements that are equal
//! in it. Those keep their order, or are in any order after an unstable sort.
//!
//! A few elements are sorted here by comparing each with each. Of any number of them it is said
//! that they are in order, and that each was there before. That is less than there is to say: it
//! says nothing of how often an element is there, or of which of two equal ones comes first.

use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::models::numeric::one;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::quantifier::{Property, Relation};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{GUESSED, Symbols};
use crate::mir::exec::value::{Index, Loc, Seq, Target, Text, Value, constant};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred};
use std::rc::Rc;

/// The most elements that are sorted, by comparing each with each.
const MAX_SORTED: u64 = 8;

/// How many lengths are tried, where a slice of any length is sorted to find what goes wrong.
const SIZES: u64 = 4;

/// When a sort finds an element less than another, when equal, and when it panics instead.
struct Compared {
    less: Pred,
    equal: Pred,
    panics: Pred,
}

/// Whether the answer for two elements is the one for them the other way round.
fn is_turned(one: &Compared, other: &Compared) -> Pred {
    let above = |c: &Compared| smt::not(smt::or(c.less, c.equal));
    smt::all(&[
        smt::iff(one.equal, other.equal),
        smt::iff(one.less, above(other)),
        smt::iff(other.less, above(one)),
    ])
}

/// Whether what is not above something that is not above a third is not above that one, and
/// whether what is equal to it is equal to the third.
fn goes_through(xy: &Compared, yz: &Compared, xz: &Compared) -> Pred {
    let below = |c: &Compared| smt::or(c.less, c.equal);
    smt::and(
        smt::implies(smt::and(below(xy), below(yz)), below(xz)),
        smt::implies(smt::and(xy.equal, yz.equal), xz.equal),
    )
}

/// What says which element comes first.
#[derive(Clone)]
enum Order {
    /// The one of the elements' type.
    Own,
    /// A closure that gets two of them.
    By(Value),
    /// The one of what a closure makes of an element.
    Key(Value),
}

impl Machine<'_, '_> {
    /// `sort` and its variants, on the elements `s` at a place.
    pub(super) fn sort(&mut self, mut st: State, c: &StdCall<'_>, (at, s): (Target, Seq)) -> Model {
        let order = match c.method() {
            "sort" | "sort_unstable" => Order::Own,
            "sort_by" | "sort_unstable_by" => Order::By(c.arg(1)),
            "sort_by_key" | "sort_unstable_by_key" | "sort_by_cached_key" => Order::Key(c.arg(1)),
            _ => return None,
        };
        let stable = !c.method().contains("unstable");
        let refuse = |why: &str| Some(Err(c.refuse(why)));
        let Some(n) = constant(self.cx.settled(s.len)).filter(|n| *n <= MAX_SORTED) else {
            return self.sort_any(st, c, (at, s), &order);
        };
        let mut all: Vec<Value> = (0..n).map(|k| self.cx.element(&s, Index::At(k))).collect();
        if let Order::By(_) | Order::Key(_) = order {
            match self.is_an_order(&mut st, c, &order, (&all, &s.elem)) {
                Ok(true) => {}
                Ok(false) => return refuse("by a closure that is not known to be a total order"),
                Err(why) => return refuse(&format!("by a closure that cannot be followed: {why}")),
            }
        }
        for end in (1..all.len()).rev() {
            for k in 0..end {
                let (a, b) = (all[k].clone(), all[k + 1].clone());
                let asked = match self.compared(&st, &order, &b, &a) {
                    Ok(asked) => asked,
                    Err(why) => return refuse(&why),
                };
                let mut swap = asked.less;
                // What is equal in the order of its own type is the same value.
                if !stable && !matches!(order, Order::Own) {
                    if !self.chooses() {
                        return refuse("where equal elements can come out in any order");
                    }
                    let any = self.cx.hidden(1);
                    swap = smt::or(swap, smt::and(asked.equal, smt::eq_const(any, 1)));
                }
                all[k] = self.cx.select(swap, &b, &a);
                all[k + 1] = self.cx.select(swap, &a, &b);
            }
        }
        // This follows, and is hard to find again from how it came about.
        for (x, y) in all.iter().zip(all.iter().skip(1)) {
            if let Ok(asked) = self.compared(&st, &order, x, y) {
                self.cx.assume(smt::implies(st.path, smt::or(asked.less, asked.equal)));
            }
        }
        let Value::Seq(new) = Value::array(s.elem.clone(), all) else { return None };
        let sorted = Seq { contents: new.contents, text: Text::No, ..s };
        match st.mem.refill(self.cx, &at, sorted) {
            Ok(()) => Some(one(st, Value::unit())),
            Err(_) => refuse("of a place that could not be followed"),
        }
    }

    /// Whether a closure orders these elements, once it panics on none of them.
    fn is_an_order(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        order: &Order,
        (all, elem): (&[Value], &Ty),
    ) -> Result<bool, Stuck> {
        let n = all.len();
        if n < 2 {
            return Ok(true);
        }
        let mut asked = Vec::new();
        for (i, x) in all.iter().enumerate() {
            for (_, y) in all.iter().enumerate().filter(|(j, _)| *j != i) {
                asked.push(self.compared(st, order, x, y)?);
            }
        }
        let at = |i: usize, j: usize| &asked[i * (n - 1) + if j < i { j } else { j - 1 }];
        let others = |i: usize| (0..n).filter(move |j| *j != i);
        // Every element is compared with another, but not with every other one.
        let mut surely = smt::truth(false);
        let mut maybe = smt::truth(false);
        for i in 0..n {
            let mut each = smt::truth(true);
            for j in others(i) {
                each = smt::and(each, smt::and(at(i, j).panics, at(j, i).panics));
                maybe = smt::or(maybe, at(i, j).panics);
            }
            surely = smt::or(surely, each);
        }
        let name = c.method();
        self.panic_if(st, surely, format!("the closure of `{name}` panics"));
        if !self.never(smt::and(st.path, maybe)) {
            return Err("it can panic for two elements that may not be compared".into());
        }
        // Most closures order whatever they get, and others only what is there.
        if self.orders_any(st, order, elem) {
            return Ok(true);
        }
        for i in 0..n {
            for j in others(i) {
                let mut total = is_turned(at(i, j), at(j, i));
                for k in others(i).filter(|k| *k != j) {
                    total = smt::and(total, goes_through(at(i, j), at(j, k), at(i, k)));
                }
                if !self.never(smt::and(st.path, smt::not(total))) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Whether any three elements, on which it does not panic, have an order by a closure.
    fn orders_any(&self, st: &State, order: &Order, elem: &Ty) -> bool {
        let any = || self.cx.any(elem, "");
        self.puts_in_order(st, order, &[any(), any(), any()])
    }

    /// The same of these three.
    fn puts_in_order(&self, st: &State, order: &Order, [x, y, z]: &[Value; 3]) -> bool {
        let ask = |x: &Value, y: &Value| self.compared(st, order, x, y);
        let all = [ask(x, y), ask(y, x), ask(y, z), ask(x, z)];
        let [Ok(xy), Ok(yx), Ok(yz), Ok(xz)] = all else { return false };
        let total = smt::and(is_turned(&xy, &yx), goes_through(&xy, &yz, &xz));
        let panics = [&xy, &yx, &yz, &xz].map(|c| c.panics);
        let wrong = smt::not(smt::or(smt::any(&panics), total));
        self.never(wrong) || self.never(smt::and(st.path, wrong))
    }

    /// How `x` compares with `y`.
    fn compared(&self, st: &State, order: &Order, x: &Value, y: &Value) -> Result<Compared, Stuck> {
        order.compares(self.cx, &st.mem, x, y)
    }

    /// The same of any number of them.
    fn sort_any(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        (at, s): (Target, Seq),
        order: &Order,
    ) -> Model {
        let refuse = |why: &str| Some(Err(c.refuse(why)));
        let any = || self.cx.any(&s.elem, "");
        if let Err(why) = self.compared(&st, order, &any(), &any()) {
            return refuse(&format!("in an order that cannot be followed: {why}"));
        }
        if !self.chooses() || !self.mode.cuts {
            self.report.sorted_a_few = true;
            return self.sort_a_few(&st, c, (at, s));
        }
        let len = self.cx.settled(s.len);
        if !matches!(order, Order::Own) {
            // Any three that are there.
            let mut there = st.clone();
            let three = [(); 3].map(|()| {
                let i = self.cx.hidden(64);
                there.assume(smt::ult(i, len));
                self.cx.element(&s, Index::of(i))
            });
            let Ok(asked) = self.compared(&there, order, &three[0], &three[1]) else { return None };
            if !self.never(smt::and(there.path, asked.panics)) {
                return refuse("by a closure that can panic for some elements");
            }
            let is_order = self.orders_any(&there, order, &s.elem);
            if !is_order && !self.puts_in_order(&there, order, &three) {
                return refuse("by a closure that is not known to be a total order");
            }
        }
        let left = format!("{GUESSED}what `{}` leaves", c.method());
        self.are_mixed(&mut st, &s.elem);
        let (contents, are_there) = self.cx.arranged(&s, &left);
        let sorted = Seq { contents, text: Text::No, ..s };
        let up: Relation = {
            let (s, mem, order) = (sorted.clone(), st.mem.clone(), order.clone());
            Rc::new(move |cx, i, j| {
                let (x, y) = (cx.element(&s, Index::of(i)), cx.element(&s, Index::of(j)));
                let asked = order.compares(cx, &mem, &x, &y)?;
                Ok(smt::or(asked.less, asked.equal))
            })
        };
        let before = |i| smt::sub(i, smt::word(1, 64));
        let next = up.clone();
        let next: Property = Rc::new(move |cx, i| next(cx, before(i), i));
        let in_order = match self.cx.throughout(1, len, next) {
            Ok(in_order) => in_order,
            Err(why) => return refuse(&format!("in an order that cannot be followed: {why}")),
        };
        self.cx.chain(in_order, len, up);
        st.assume(smt::and(in_order, are_there));
        st.absorb(self.cx);
        match st.mem.refill(self.cx, &at, sorted) {
            Ok(()) => Some(one(st, Value::unit())),
            Err(_) => refuse("of a place that could not be followed"),
        }
    }

    /// Each small number of elements on a path of its own. What there is of more is left open.
    fn sort_a_few(&mut self, st: &State, c: &StdCall<'_>, (at, s): (Target, Seq)) -> Model {
        let len = self.cx.settled(s.len);
        let (mut ways, mut sizes, mut most) = (Vec::new(), 0, 0);
        for n in 0..=MAX_SORTED {
            let mut st = st.clone();
            st.assume(smt::eq_const(len, n.into()));
            if sizes == SIZES || self.is_dead(st.path) {
                continue;
            }
            (sizes, most) = (sizes + 1, n);
            let few = Seq { len: smt::word(n.into(), 64), ..s.clone() };
            ways.extend(self.sort(st, c, (at.clone(), few))?.ok()?);
        }
        let more = smt::and(st.path, smt::not(smt::ule_const(len, most.into())));
        if !self.never(more) {
            self.unknown(c.refuse(MORE));
        }
        Some(Ok(ways))
    }
}

/// What is said where a sort is of more elements than are followed.
pub(crate) const MORE: &str = "of more elements than are followed";

impl Order {
    /// How `x` compares with `y`.
    fn compares(
        &self,
        cx: &Symbols<'_>,
        mem: &Memory,
        x: &Value,
        y: &Value,
    ) -> Result<Compared, Stuck> {
        let by_type = |x: &Value, y: &Value| {
            cx.level(mem, x, y).ok_or_else(|| "of elements with no order that is known".to_string())
        };
        let any = |panics: Vec<(Pred, String)>| {
            panics.into_iter().fold(smt::truth(false), |any, (p, _)| smt::or(any, p))
        };
        let behind = |v: &Value| Value::Ref(Target::At(Loc::slot(cx.fixed(v.clone()))));
        match self {
            Order::Own => {
                let (less, equal) = by_type(x, y)?;
                Ok(Compared { less, equal, panics: smt::truth(false) })
            }
            Order::Key(f) => {
                let of = |v: &Value| cx.apply(f, vec![behind(v)], mem);
                let (a, b) = (of(x)?, of(y)?);
                let (less, equal) = by_type(&a.value, &b.value)?;
                Ok(Compared { less, equal, panics: smt::or(any(a.panics), any(b.panics)) })
            }
            Order::By(f) => {
                let asked = cx.apply(f, vec![behind(x), behind(y)], mem)?;
                let Value::Enum(e) = cx.force(&asked.value) else {
                    return Err("its answer is not known".into());
                };
                let is = |variant| e.is(variant).ok_or("its answer is not known");
                Ok(Compared { less: is(0)?, equal: is(1)?, panics: any(asked.panics) })
            }
        }
    }
}
