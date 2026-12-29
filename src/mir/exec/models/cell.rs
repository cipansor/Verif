//! `Cell`, `RefCell` and what of an `UnsafeCell` is not unsafe. Where their content is, and what is known of it, is said in
//! [`crate::mir::exec::cells`].

use crate::mir::exec::call::Call;
use crate::mir::exec::destructor::FREED;
use crate::mir::exec::layout::{CellKind, CellOf, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{EnumValue, Guard, Loc, Step, Target, Value};
use crate::mir::parse::path::type_head;
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The parts of what is in a `RefCell`: who has borrowed it, and the value.
const BORROWED: Step = Step::Field(0);
const VALUE: Step = Step::Field(1);

/// Why no invariant can be about one.
pub(crate) const CHANGES: &str = "is about what is in a cell, which changes behind a `&`";

/// How the count of a `RefCell` goes: so many `Ref`s, or one `RefMut` for each below zero.
fn count(n: i64) -> Var {
    smt::word(n as u64 as u128, 64)
}

impl Machine<'_, '_> {
    /// A function of a `Cell`, a `RefCell`, or of what the second gives out.
    pub(super) fn cell_function(&mut self, st: State, c: &StdCall<'_>) -> Model {
        match type_head(&c.of()) {
            "Cell" | "RefCell" | "UnsafeCell" => {}
            "std::cell::Cell" | "std::cell::RefCell" | "std::cell::UnsafeCell" => {}
            "Ref" | "RefMut" | "std::cell::Ref" | "std::cell::RefMut" => {
                return self.guard_function(st, c);
            }
            _ => return None,
        }
        if self.cx.stays.get() {
            return Some(Err(c.refuse(CHANGES)));
        }
        if c.method() == "new" {
            let of = self.cx.layouts.cell(&c.call.ret)?;
            if self.cx.layouts.owes_invariant(&of.of) {
                return Some(Err(c.refuse("of what has an invariant")));
            }
            return Some(one(st, self.cx.a_cell(&of, c.arg(0))));
        }
        let of = self.cx.layouts.cell(c.call.tys.first()?.referent())?;
        let at = match self.cx.force(&c.arg(0)) {
            Value::Cell(at) => Some(at),
            v => self.cell_of(&st, &v),
        };
        let Some(at) = at else {
            let which = "of a cell of which it is not known which one it is";
            return Some(Err(c.refuse(which)));
        };
        match of.kind {
            CellKind::Counting => self.of_ref_cell(st, c, &of, &at),
            // The others are for what nobody else has: `get` gives a raw pointer.
            CellKind::Raw if !matches!(c.method(), "get_mut" | "into_inner") => None,
            _ => self.of_cell(st, c, &of, &at),
        }
    }

    fn of_cell(&mut self, mut st: State, c: &StdCall<'_>, of: &CellOf, at: &Target) -> Model {
        self.look_in(&mut st, at)?;
        let depth = c.call.depth;
        Some(match c.method() {
            "get" | "into_inner" => {
                let v = st.mem.moved(self.cx, at);
                one(st, v)
            }
            "get_mut" => one(st, Value::Ref(at.clone())),
            "set" => self.set(st, at, &of.of, c.arg(1), depth),
            "replace" => self.exchanged(st, at, c.arg(1)),
            "take" => {
                let ways = self.default_by(st, &of.of, depth)?;
                ways.and_then(|ways| {
                    let each = ways.into_iter().map(|(st, v)| self.exchanged(st, at, v));
                    Ok(each.collect::<Result<Vec<_>, _>>()?.into_iter().flatten().collect())
                })
            }
            "swap" => {
                let other = self.cell_of(&st, &c.arg(1))?;
                self.look_in(&mut st, &other)?;
                self.swap_cells(st, at, &other)
            }
            "update" => {
                let old = st.mem.moved(self.cx, at);
                let done = self.call_once(st, c.arg(1), depth, |m, st, f| {
                    m.invoke(st, f, vec![old.clone()].into(), of.of.clone(), depth)
                });
                done.and_then(|ways| {
                    let mut out = Vec::new();
                    for (mut st, v) in ways {
                        let lost = || c.refuse("of a cell that could not be followed");
                        self.look_in(&mut st, at).ok_or_else(lost)?;
                        // Before 1.88 it gave back what it put there.
                        let gives = c.call.ret == of.of && of.of != Ty::Tuple(Vec::new());
                        let ret = if gives { v.clone() } else { Value::unit() };
                        let done = self.set(st, at, &of.of, v, depth)?;
                        out.extend(done.into_iter().map(|(st, _)| (st, ret.clone())));
                    }
                    Ok(out)
                })
            }
            _ => return None,
        })
    }

    /// The cell that a `&` leads to.
    pub(super) fn cell_of(&self, st: &State, v: &Value) -> Option<Target> {
        let (Value::Ref(at) | Value::Ptr(at)) = self.cx.force(v) else { return None };
        match self.cx.force(&st.mem.held_target(self.cx, &at)) {
            Value::Cell(at) => Some(at),
            _ => None,
        }
    }

    /// Put a value in a cell, at `place` in what is there, and drop what was there before.
    fn set(
        &mut self,
        st: State,
        place: &Target,
        ty: &Ty,
        v: Value,
        depth: u32,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        let mut out = Vec::new();
        for (st, old) in self.exchanged(st, place, v)? {
            let certain = !self.cx.layouts.keeps_some(ty);
            self.not_freed(&st, &old, Some(ty), FREED);
            for mut st in self.drop_loose(st, old.clone(), ty, depth)? {
                st.mem.free(self.cx, &old, Some(ty), smt::truth(true), certain);
                out.push((st, Value::unit()));
            }
        }
        Ok(out)
    }

    /// The same, and give back what was there.
    pub(super) fn exchanged(
        &mut self,
        mut st: State,
        place: &Target,
        v: Value,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        let old = st.mem.moved(self.cx, place);
        self.put_in(&mut st, place, v)?;
        Ok(vec![(st, old)])
    }

    /// Put a value in a cell of which it is known what is in it.
    pub(super) fn put_in(&mut self, st: &mut State, place: &Target, v: Value) -> Result<(), Stuck> {
        st.mem
            .put(self.cx, place, v)
            .map_err(|_| "what is put in a cell could not be followed".to_string())?;
        self.wrote_in(st, place);
        st.absorb(self.cx);
        Ok(())
    }

    fn swap_cells(
        &mut self,
        mut st: State,
        a: &Target,
        b: &Target,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        let (of_a, of_b) = (st.mem.moved(self.cx, a), st.mem.moved(self.cx, b));
        self.put_in(&mut st, a, of_b)?;
        self.put_in(&mut st, b, of_a)?;
        Ok(vec![(st, Value::unit())])
    }

    /// Who has borrowed what is in a `RefCell`, as it counts them.
    fn borrows_of(&self, st: &State, at: &Target) -> Option<Var> {
        self.cx.force(&st.mem.held_target(self.cx, &at.step(BORROWED))).word()
    }

    fn of_ref_cell(&mut self, mut st: State, c: &StdCall<'_>, of: &CellOf, at: &Target) -> Model {
        self.look_in(&mut st, at)?;
        let value = at.step(VALUE);
        let now = self.borrows_of(&st, at)?;
        let depth = c.call.depth;
        let is_free = smt::eq_const(now, 0);
        // The count can also run over.
        let is_shared = smt::slt(count(0), smt::add(now, count(1)));
        let borrowed = "a `RefCell` that is borrowed is borrowed as mutable";
        Some(match c.method() {
            "into_inner" => {
                let v = st.mem.moved(self.cx, &value);
                one(st, v)
            }
            "get_mut" => one(st, Value::Ref(value)),
            m @ ("borrow" | "borrow_mut") => {
                let mutable = m == "borrow_mut";
                let what = match mutable {
                    true => borrowed,
                    false => "a `RefCell` that is borrowed as mutable is borrowed",
                };
                let guard = self.lend(&mut st, at, mutable, what)?;
                guard.map(|g| vec![(st, Value::Guard(Rc::new(g)))])
            }
            m @ ("try_borrow" | "try_borrow_mut") => {
                let mutable = m == "try_borrow_mut";
                let (done, by) = match mutable {
                    true => (is_free, count(-1)),
                    false => (is_shared, smt::add(now, count(1))),
                };
                if let Err(why) = self.counts(&mut st, at, smt::ite(done, by, now)) {
                    return Some(Err(why));
                }
                st.mem.lends(at, done, mutable);
                let guard = Value::Guard(Rc::new(Guard { cell: at.clone(), value, mutable }));
                let tag = Some(smt::ite(done, smt::word(0, 1), smt::word(1, 1)));
                let payload = BTreeMap::from([(0, vec![guard]), (1, vec![Value::Unknown])]);
                let def = enum_def(self, &c.call.ret)?;
                one(st, Value::Enum(EnumValue { def, tag, payload }))
            }
            "replace" => {
                self.panic_if(&mut st, smt::not(is_free), borrowed);
                self.exchanged(st, &value, c.arg(1))
            }
            "take" => {
                self.panic_if(&mut st, smt::not(is_free), borrowed);
                let ways = self.default_by(st, &of.of, depth)?;
                ways.and_then(|ways| {
                    let each = ways.into_iter().map(|(st, v)| self.exchanged(st, &value, v));
                    Ok(each.collect::<Result<Vec<_>, _>>()?.into_iter().flatten().collect())
                })
            }
            "swap" => {
                self.panic_if(&mut st, smt::not(is_free), borrowed);
                let other = self.cell_of(&st, &c.arg(1))?;
                let Some(are_one) = self.cx.is_the_same_cell(at, &other) else {
                    return Some(Err(c.refuse("of two of which one may be a part of the other")));
                };
                // The first one has it by then.
                self.panic_if(&mut st, are_one, borrowed);
                self.look_in(&mut st, &other)?;
                let there = self.borrows_of(&st, &other)?;
                self.panic_if(&mut st, smt::not(smt::eq_const(there, 0)), borrowed);
                self.swap_cells(st, &value, &other.step(VALUE))
            }
            _ => return None,
        })
    }

    /// Borrow what is in a `RefCell`, or panic with this.
    fn lend(
        &mut self,
        st: &mut State,
        at: &Target,
        mutable: bool,
        what: &str,
    ) -> Option<Result<Guard, Stuck>> {
        self.look_in(st, at)?;
        let now = self.borrows_of(st, at)?;
        let (is_not, by) = match mutable {
            true => (smt::eq_const(now, 0), count(-1)),
            // The count can also run over.
            false => (smt::slt(count(0), smt::add(now, count(1))), smt::add(now, count(1))),
        };
        self.panic_if(st, smt::not(is_not), what);
        Some(self.counts(st, at, by).map(|()| {
            st.mem.lends(at, smt::truth(true), mutable);
            Guard { cell: at.clone(), value: at.step(VALUE), mutable }
        }))
    }

    /// Say how often what is in a `RefCell` is borrowed from now on.
    fn counts(&mut self, st: &mut State, at: &Target, n: Var) -> Result<(), Stuck> {
        self.put_in(st, &at.step(BORROWED), Value::Word(n, Int::Isize))
    }

    /// A `Ref` or a `RefMut` is dropped.
    pub(crate) fn gives_back(&mut self, st: &mut State, g: &Guard) -> Result<(), Stuck> {
        let lost = || "a `RefCell` that could not be followed".to_string();
        // As long as it was there, nobody could write to what is in the cell but through it. How
        // many had a `Ref` is another question.
        self.look_in(st, &g.cell).ok_or_else(lost)?;
        let now = match g.mutable {
            true => count(0),
            false => smt::sub(self.borrows_of(st, &g.cell).ok_or_else(lost)?, count(1)),
        };
        st.mem.has_back(&g.cell, g.mutable);
        if g.mutable {
            // What was written through it.
            self.wrote_in(st, &g.cell.step(VALUE));
        }
        self.counts(st, &g.cell, now)
    }

    /// `Ref::map` and the like.
    fn guard_function(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let is_mut = self.cx.layouts.guard(&c.call.ret)?.0;
        match c.method() {
            "clone" => {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let Value::Guard(g) = st.mem.held_target(self.cx, &at) else { return None };
                self.another_guard(st, &g)
            }
            "map" => {
                let Value::Guard(g) = self.cx.force(&c.arg(0)) else { return None };
                let depth = c.call.depth;
                let (_, to) = self.cx.layouts.guard(&c.call.ret)?;
                let ret = Ty::Ref { to: Box::new(to), mutable: is_mut };
                let arg = Value::Ref(g.value.clone());
                let done = self.call_once(st, c.arg(1), depth, |m, st, f| {
                    m.invoke(st, f, vec![arg.clone()].into(), ret.clone(), depth)
                });
                Some(done.and_then(|ways| {
                    let each = ways.into_iter().map(|(st, v)| match self.cx.force(&v) {
                        Value::Ref(value) => {
                            let g = Guard { value, ..(*g).clone() };
                            Ok((st, Value::Guard(Rc::new(g))))
                        }
                        _ => Err(c.refuse("to something that could not be followed")),
                    });
                    each.collect()
                }))
            }
            _ => None,
        }
    }

    /// One more `Ref` of the same.
    fn another_guard(&mut self, mut st: State, g: &Rc<Guard>) -> Model {
        self.look_in(&mut st, &g.cell)?;
        let now = self.borrows_of(&st, &g.cell)?;
        let over = smt::eq_const(now, smt::mask(63));
        self.panic_if(&mut st, over, "too many `Ref`s of one `RefCell`");
        if let Err(why) = self.counts(&mut st, &g.cell, smt::add(now, count(1))) {
            return Some(Err(why));
        }
        st.mem.lends(&g.cell, smt::truth(true), false);
        Some(one(st, Value::Guard(g.clone())))
    }

    /// What a trait of the library does for a cell, or for what a `RefCell` gives out.
    pub(super) fn cell_trait(&mut self, mut st: State, c: &StdCall<'_>, name: &str) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        if self.cx.layouts.guard(ty).is_some() {
            let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
            let Value::Guard(g) = st.mem.held_target(self.cx, &at) else { return None };
            return match (name, c.method()) {
                ("Deref", "deref") | ("DerefMut", "deref_mut") => {
                    Some(one(st, Value::Ref(g.value.clone())))
                }
                _ => None,
            };
        }
        let of = self.cx.layouts.cell(ty)?;
        match (name, c.method()) {
            ("Default", "default") => {
                let ways = self.default_by(st, &of.of, c.call.depth)?;
                Some(ways.map(|ways| {
                    ways.into_iter().map(|(st, v)| (st, self.cx.a_cell(&of, v))).collect()
                }))
            }
            ("From", "from") if c.path.trait_args.first() == Some(&of.of) => {
                Some(one(st, self.cx.a_cell(&of, c.arg(0))))
            }
            ("PartialEq" | "PartialOrd" | "Ord", _) => self.compared_cells(st, c, &of),
            ("Clone", "clone") => {
                let at = self.cell_of(&st, &c.arg(0))?;
                if !of.counts() {
                    self.look_in(&mut st, &at)?;
                    let v = st.mem.whole(self.cx, &st.mem.held_target(self.cx, &at));
                    return Some(one(st, self.cx.a_cell(&of, v)));
                }
                let what = "a `RefCell` that is borrowed as mutable is cloned";
                let g = match self.lend(&mut st, &at, false, what)? {
                    Ok(g) => g,
                    Err(why) => return Some(Err(why)),
                };
                let name = format!("<{} as std::clone::Clone>::clone", ty_label(&of.of));
                let args = vec![Value::Ref(g.value.clone())];
                let ways = self.run_with(st, c, (name, of.of.clone()), args, &[g], &of.of);
                Some(ways.map(|ways| {
                    ways.into_iter().map(|(st, v)| (st, self.cx.a_cell(&of, v))).collect()
                }))
            }
            _ => None,
        }
    }

    /// Run a function on `&`s to what is in some cells, and give back what was borrowed for that.
    fn run_with(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        (name, ret): (String, Ty),
        args: Vec<Value>,
        guards: &[Guard],
        of: &Ty,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        let to = || Ty::Ref { to: Box::new(of.clone()), mutable: false };
        let tys = args.iter().map(|_| to()).collect();
        let mut ways = self.dispatch(st, &Call { name, args, tys, ret, ..c.call.clone() })?;
        for (st, _) in &mut ways {
            for g in guards {
                self.gives_back(st, g)?;
            }
        }
        Ok(ways)
    }

    /// `a == b` of two cells is that of what is in them, and `a < b` too.
    fn compared_cells(&mut self, mut st: State, c: &StdCall<'_>, of: &CellOf) -> Model {
        let name =
            format!("<{} as {}>::{}", ty_label(&of.of), c.path.trait_path.as_deref()?, c.method());
        let what = "a `RefCell` that is borrowed as mutable is compared";
        let mut guards = Vec::new();
        for arg in [c.arg(0), c.arg(1)] {
            let cell = self.cell_of(&st, &arg)?;
            guards.push(match of.counts() {
                true => match self.lend(&mut st, &cell, false, what)? {
                    Ok(g) => g,
                    Err(why) => return Some(Err(why)),
                },
                // A copy is compared, so it has to stay what it is meanwhile.
                false if self.cx.layouts.reaches_a_cell(&of.of) => return None,
                false => {
                    self.look_in(&mut st, &cell)?;
                    Guard { cell: cell.clone(), value: cell, mutable: false }
                }
            });
        }
        let ret = c.call.ret.clone();
        let gives_back = if of.counts() { &guards[..] } else { &[] };
        let args = guards.iter().map(|g| Value::Ref(g.value.clone())).collect();
        Some(self.run_with(st, c, (name, ret), args, gives_back, &of.of))
    }
}

impl crate::mir::exec::symbols::Symbols<'_> {
    /// A new cell with a value in it.
    pub(super) fn a_cell(&self, of: &CellOf, v: Value) -> Value {
        let has = match of.counts() {
            true => Value::tuple(vec![Value::Word(count(0), Int::Isize), v]),
            false => v,
        };
        Value::Cell(Target::At(Loc::slot(self.made_cell(has, of))))
    }

    /// Whether what is in a `RefCell` can be borrowed.
    pub(crate) fn can_borrow(&self, has: &Value, mutable: bool) -> Option<Pred> {
        let Value::Record(_, parts) = has else { return None };
        let now = self.force(parts.first()?).word()?;
        Some(match mutable {
            true => smt::eq_const(now, 0),
            false => smt::slt(count(0), smt::add(now, count(1))),
        })
    }
}
