//! Atomics.
//!
//! Behind a `&` that the function was given, and in a `static`, another thread can write between
//! any two operations. So what is read there can be any value each time, whatever was written
//! before, and that is all that is said of it. The same goes for one that the function made, from
//! where it is first given to code that is not here.
//!
//! Until then nobody else has a way to it, and neither is there one to what the function was given
//! by value or has a `&mut` to. Such an atomic has in it what was put there, as a `Cell` has.
//!
//! In a `static` that only this crate can name there is one of what it stores there, which
//! `held.rs` finds. That the program ever gets to one of these is not said by that. So what only
//! goes wrong for a value that was not there from the start is left undecided.

use crate::mir::exec::layout::{EnumDef, Shape};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::numeric::one;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{GUESSED, Symbols};
use crate::mir::exec::value::{EnumValue, Maker, Slot, Target, Value};
use crate::mir::parse::{BinOp, Ty};
use crate::smt::{self, Pred};
use std::collections::BTreeMap;

impl Machine<'_, '_> {
    /// A method of `AtomicUsize` and the like.
    pub(crate) fn atomic_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        let of = self.cx.layouts.atomic(ty)?;
        match c.method() {
            "new" | "from" => return Some(one(st, self.cx.new_atomic(ty, c.arg(0))?)),
            "default" => {
                let ways = self.default_by(st, &of, c.call.depth)?;
                let each = |(st, v)| Some((st, self.cx.new_atomic(ty, v)?));
                return ways.map(|ways| ways.into_iter().map(each).collect()).transpose();
            }
            _ => {}
        }
        if let Some(at) = self.own_atomic(&st, &c.arg(0)) {
            return self.of_own_atomic(st, c, &of, &at);
        }
        let leads = matches!(self.cx.layouts.shape(&of), Shape::Pointer { raw: true, .. })
            && matches!(c.method(), "load" | "store");
        if !leads && !matches!(self.cx.layouts.shape(&of), Shape::Int(_) | Shape::Bool) {
            return None;
        }
        let (order, wrong) = ordering_of(c.method())?;
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        let mut others = true;
        at.each(&mut |loc| {
            others &= matches!(loc.slot, Slot::Outside(_)) && !self.cx.is_alone(loc.slot);
        });
        // It can be one of those that the function made, if it was put in a list of them.
        if others {
            let mut is_any = false;
            at.each(&mut |loc| is_any |= self.cx.anywhere.borrow().contains(&loc.slot));
            if is_any {
                self.cx.gives_out_all();
            }
        }
        // Whether they do is not known of one that such code was given.
        let was_shown = !others && self.is_shown(&st, &c.arg(0));
        if !others && !was_shown {
            return Some(Err(c.refuse("of an atomic of which it is not known which one it is")));
        }
        let bad = self.is_one_of(&c.arg(order), wrong)?;
        self.panic_if(&mut st, bad, format!("`{}` with an ordering it cannot have", c.name()));
        if self.is_watched(&st, c, &at) {
            return Some(Ok(Vec::new()));
        }
        // Another thread can have come by in between.
        self.others_may_write(&st);
        if leads {
            if c.method() == "store" {
                match self.cx.force(&c.arg(1)) {
                    Value::Ptr(to) => st.mem.goes_abroad(self.cx, &to),
                    Value::Fn(_) => {}
                    _ => st.mem.all_abroad(),
                }
            }
            return Some(self.held_pointer(st, c, &at));
        }
        let now = match was_shown {
            true => {
                self.cx.begins_to_guess();
                let label = format!("{GUESSED}what `{}` read", c.method());
                self.cx.any_at(&of, &label, None, Maker::ANYWHERE)
            }
            false => self.cx.given(&of, &format!("what `{}` read", c.method())),
        };
        if c.method() == "load" {
            self.assume_held(&mut st, &at, &now);
        }
        let mut of_static = None;
        at.each(&mut |loc| of_static = of_static.take().or(self.statics.get(&loc.slot).cloned()));
        if let Some(name) = of_static.filter(|_| c.method() != "store") {
            let first = self.cx.force(&st.mem.read_target(self.cx, &at));
            let first = self.cx.first_in_atomic(&first).filter(|_| self.at_start);
            let same = first.and_then(|v| self.cx.order(&st.mem, &now, &v, BinOp::Eq));
            let other = same.map_or(st.path, |same| smt::and(st.path, smt::not(same)));
            self.unsaid.push((other, format!("what `{name}` has by then")));
        }
        self.at_start &= c.method() == "load";
        match c.method() {
            "store" => Some(one(st, Value::unit())),
            "compare_exchange" | "compare_exchange_weak" => {
                let same = self.cx.order(&st.mem, &now, &c.arg(1), BinOp::Eq)?;
                // The weak one can fail for no reason.
                let weak = c.method() == "compare_exchange_weak";
                let luck = self.cx.hidden(1).eq_val(1);
                let done = if weak { smt::and(same, luck) } else { same };
                st.absorb(self.cx);
                Some(one(st, exchange(&of, done, now)))
            }
            _ => Some(one(st, now)),
        }
    }

    /// The atomic that this is, or is a reference to, as long as nobody else has a way to it.
    fn own_atomic(&self, st: &State, v: &Value) -> Option<Target> {
        let at = match self.cx.force(v) {
            Value::Cell(at) => at,
            v => self.cell_of(st, &v)?,
        };
        at.cases().iter().all(|(_, loc)| self.cx.is_ours(loc.slot)).then_some(at)
    }

    /// Whether this leads to an atomic that the function had for itself at first.
    fn is_shown(&self, st: &State, v: &Value) -> bool {
        let shown = |at: Target| !at.cases().iter().any(|(_, loc)| self.cx.is_ours(loc.slot));
        self.cell_of(st, v).is_some_and(shown)
    }

    /// A method of an atomic that nobody else has a way to.
    fn of_own_atomic(&mut self, mut st: State, c: &StdCall<'_>, of: &Ty, at: &Target) -> Model {
        let (order, wrong) = match c.method() {
            "get_mut" => return Some(one(st, Value::Ref(at.clone()))),
            "into_inner" => {
                let v = st.mem.moved(self.cx, at);
                return Some(one(st, v));
            }
            m => ordering_of(m)?,
        };
        let bad = self.is_one_of(&c.arg(order), wrong)?;
        self.panic_if(&mut st, bad, format!("`{}` with an ordering it cannot have", c.name()));
        self.others_may_write(&st);
        let now = self.cx.force(&st.mem.moved(self.cx, at));
        let new = match c.method() {
            "load" => return Some(one(st, now)),
            "store" => {
                let done = self.exchanged(st, at, c.arg(1));
                return Some(
                    done.map(|all| all.into_iter().map(|(st, _)| (st, Value::unit())).collect()),
                );
            }
            "swap" => c.arg(1),
            m @ ("compare_exchange" | "compare_exchange_weak") => {
                let same = self.cx.order(&st.mem, &now, &c.arg(1), BinOp::Eq)?;
                // The weak one can fail for no reason.
                let done = match m {
                    "compare_exchange" => same,
                    _ => smt::and(same, self.cx.hidden(1).eq_val(1)),
                };
                let new = self.cx.select(done, &self.cx.force(&c.arg(2)), &now);
                let ret = exchange(of, done, now);
                let ways = self.exchanged(st, at, new);
                return Some(
                    ways.map(|all| all.into_iter().map(|(st, _)| (st, ret.clone())).collect()),
                );
            }
            m => self.fetched(&now, &self.cx.force(&c.arg(1)), m)?,
        };
        Some(self.exchanged(st, at, new))
    }

    /// What `fetch_add` and its like leave there.
    fn fetched(&self, now: &Value, by: &Value, method: &str) -> Option<Value> {
        Some(match (now, by) {
            (Value::Word(x, int), Value::Word(y, _)) => {
                let (x, y) = (*x, *y);
                let less = if int.is_signed() { smt::slt(x, y) } else { smt::ult(x, y) };
                let new = match method {
                    "fetch_add" => smt::add(x, y),
                    "fetch_sub" => smt::sub(x, y),
                    "fetch_and" => smt::band(x, y),
                    "fetch_or" => smt::bor(x, y),
                    "fetch_xor" => smt::bxor(x, y),
                    "fetch_nand" => smt::bxor(smt::band(x, y), smt::all_ones(int.width())),
                    "fetch_max" => smt::ite(less, y, x),
                    "fetch_min" => smt::ite(less, x, y),
                    _ => return None,
                };
                Value::Word(new, *int)
            }
            (Value::Bool(p), Value::Bool(q)) => {
                let (p, q) = (*p, *q);
                Value::Bool(match method {
                    "fetch_and" => smt::and(p, q),
                    "fetch_or" => smt::or(p, q),
                    "fetch_xor" => smt::not(smt::iff(p, q)),
                    "fetch_nand" => smt::not(smt::and(p, q)),
                    _ => return None,
                })
            }
            _ => return None,
        })
    }

    /// Whether an ordering is one of some.
    fn is_one_of(&self, v: &Value, names: &[&str]) -> Option<Pred> {
        let Value::Enum(e) = self.cx.force(v) else { return None };
        let each = names.iter().map(|n| e.is(e.def.position(n)?));
        Some(each.collect::<Option<Vec<_>>>()?.into_iter().fold(smt::truth(false), smt::or))
    }
}

impl Symbols<'_> {
    fn new_atomic(&self, ty: &Ty, v: Value) -> Option<Value> {
        Some(self.a_cell(&self.layouts.cell(ty)?, v))
    }

    /// What was in an atomic when the function was called, or when it was made.
    pub(crate) fn first_in_atomic(&self, v: &Value) -> Option<Value> {
        match v {
            Value::Cell(Target::At(loc)) if loc.path.is_empty() => self.at_entry(loc.slot),
            _ => None,
        }
    }
}

/// Which argument of a method is the ordering, and those that it panics for: a load cannot release,
/// and a store cannot acquire.
fn ordering_of(method: &str) -> Option<(usize, &'static [&'static str])> {
    Some(match method {
        "load" => (1, &["Release", "AcqRel"]),
        "store" => (2, &["Acquire", "AcqRel"]),
        "swap" | "fetch_add" | "fetch_sub" | "fetch_max" | "fetch_min" => (2, &[]),
        "fetch_and" | "fetch_or" | "fetch_xor" | "fetch_nand" => (2, &[]),
        "compare_exchange" | "compare_exchange_weak" => (4, &["Release", "AcqRel"]),
        _ => return None,
    })
}

/// What `compare_exchange` gives back.
fn exchange(of: &Ty, done: Pred, was: Value) -> Value {
    let tag = Some(smt::ite(done, smt::word(0, 1), smt::word(1, 1)));
    let payload = BTreeMap::from([(0, vec![was.clone()]), (1, vec![was])]);
    Value::Enum(EnumValue { def: EnumDef::result(of.clone(), of.clone()), tag, payload })
}
