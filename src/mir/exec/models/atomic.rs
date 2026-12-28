//! Atomics that other threads may have as well.
//!
//! Behind a `&` that the function was given, and in a `static`, another thread can write between
//! any two operations. So what is read there can be any value each time, whatever was written
//! before, and that is all that is said of it. One that the function made itself is refused:
//! nobody else writes there, and to call its value unknown would be wrong the other way round.
//!
//! In a `static` that only this crate can name there is one of what it stores there, which
//! `held.rs` finds. That the program ever gets to one of these is not said by that. So what only
//! goes wrong for a value that was not there from the start is left undecided.

use crate::mir::exec::layout::{EnumDef, RecordDef, Shape};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::numeric::one;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{EnumValue, Slot, Value};
use crate::mir::parse::BinOp;
use crate::smt::{self, Pred};
use std::collections::BTreeMap;
use std::rc::Rc;

impl Machine<'_, '_> {
    /// A method of `AtomicUsize` and the like.
    pub(crate) fn atomic_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let of = self.cx.layouts.atomic(c.path.self_ty.as_ref()?)?;
        if c.method() == "new" {
            let def = Rc::new(RecordDef::tuple(vec![of]));
            return Some(one(st, Value::Record(def, vec![c.arg(0)])));
        }
        let leads = matches!(self.cx.layouts.shape(&of), Shape::Pointer { raw: true, .. })
            && matches!(c.method(), "load" | "store");
        if !leads && !matches!(self.cx.layouts.shape(&of), Shape::Int(_) | Shape::Bool) {
            return None;
        }
        // What each ordering is of: a load cannot release, and a store cannot acquire.
        let (order, wrong): (usize, &[&str]) = match c.method() {
            "load" => (1, &["Release", "AcqRel"]),
            "store" => (2, &["Acquire", "AcqRel"]),
            "swap" | "fetch_add" | "fetch_sub" | "fetch_max" | "fetch_min" => (2, &[]),
            "fetch_and" | "fetch_or" | "fetch_xor" | "fetch_nand" => (2, &[]),
            "compare_exchange" | "compare_exchange_weak" => (4, &["Release", "AcqRel"]),
            _ => return None,
        };
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        let mut others = true;
        at.each(&mut |loc| {
            others &= matches!(loc.slot, Slot::Outside(_)) && !self.cx.is_alone(loc.slot);
        });
        if !others {
            return Some(Err(c.refuse("of an atomic that no other thread can have")));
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
        let now = self.cx.given(&of, &format!("what `{}` read", c.method()));
        if c.method() == "load" {
            self.assume_held(&mut st, &at, &now);
        }
        let mut of_static = None;
        at.each(&mut |loc| of_static = of_static.take().or(self.statics.get(&loc.slot).cloned()));
        if let Some(name) = of_static.filter(|_| c.method() != "store") {
            let first = match self.cx.force(&st.mem.read_target(self.cx, &at)) {
                Value::Record(_, parts) if self.at_start => parts.first().cloned(),
                _ => None,
            };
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
                let tag = Some(smt::ite(done, smt::word(0, 1), smt::word(1, 1)));
                let payload = BTreeMap::from([(0, vec![now.clone()]), (1, vec![now])]);
                let def = EnumDef::result(of.clone(), of);
                Some(one(st, Value::Enum(EnumValue { def, tag, payload })))
            }
            _ => Some(one(st, now)),
        }
    }

    /// Whether an ordering is one of some.
    fn is_one_of(&self, v: &Value, names: &[&str]) -> Option<Pred> {
        let Value::Enum(e) = self.cx.force(v) else { return None };
        let each = names.iter().map(|n| e.is(e.def.position(n)?));
        Some(each.collect::<Option<Vec<_>>>()?.into_iter().fold(smt::truth(false), smt::or))
    }
}
