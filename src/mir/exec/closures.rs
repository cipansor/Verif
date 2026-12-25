//! What a closure took with it, and who drops that.
//!
//! The MIR has a body for a closure, which gets the closure or a reference to it. What the
//! compiler adds around that is not in the dump: a closure that is called for the last time by
//! `call_once`, or was given to a function of the library, is dropped with all that it owns.

use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::destructor::Runs;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Loc, Step, Target, Value};
use crate::mir::parse::Ty;
use crate::mir::parse::path::{split_last, tail, type_head};

/// The functions that put a value somewhere or give it back as it is, by the type or module
/// they are in. Every other one that is given a closure calls it, and then drops it.
const STORES: [(&str, &[&str]); 8] = [
    ("Box", &["new"]),
    ("Vec", &["push", "insert"]),
    ("Option", &["insert", "replace", "get_or_insert"]),
    ("ManuallyDrop", &["new"]),
    ("MaybeUninit", &["new", "write"]),
    ("mem", &["drop", "forget", "replace"]),
    ("iter", &["once"]),
    ("ptr", &["write"]),
];

impl<'a> Machine<'_, 'a> {
    /// The type of a closure that is a value of its own, or is in a box, and what it holds.
    fn closure_in(&self, v: &Value) -> Option<(String, Vec<Value>)> {
        match self.cx.force(v) {
            Value::Closure(ty, held) => Some((ty.to_string(), held)),
            Value::Boxed(v) => self.closure_in(&v),
            _ => None,
        }
    }

    /// `f()` of an `F: FnOnce()`. A body that gets a reference leaves the closure to whoever
    /// called it, and here that is nobody else.
    pub(super) fn call_once(
        &mut self,
        st: State,
        f: Value,
        depth: u32,
        call: impl FnOnce(&mut Self, State, Value) -> Result<Returns, Stuck>,
    ) -> Result<Returns, Stuck> {
        let lent = self.closure_in(&f).is_some_and(|(ty, _)| {
            let body = self.env.closure_body(&ty);
            body.is_ok_and(|b| b.ty_of(b.arg_locals[0]).is_some_and(Ty::is_ref))
        });
        if !lent {
            return call(self, st, f);
        }
        let mut at = Target::At(Loc::slot(self.cx.outside(f)));
        let mut out = Vec::new();
        for (st, v) in call(self, st, Value::Ref(at.clone()))? {
            while let Value::Boxed(_) = st.mem.read_target(self.cx, &at) {
                at = at.step(Step::Unbox);
            }
            let left = self.drop_closure(st, &at, depth)?;
            out.extend(left.into_iter().map(|st| (st, v.clone())));
        }
        Ok(out)
    }

    /// Keep the types of what a closure is made of.
    pub(super) fn takes_with_it(&self, name: &str, tys: impl FnOnce() -> Option<Vec<Ty>>) {
        if !name.starts_with("{closure@") {
            return;
        }
        let tys = tys();
        let mut all = self.cx.captured.borrow_mut();
        let known = all.entry(name.to_string()).or_insert_with(|| tys.clone());
        if *known != tys {
            *known = None;
        }
    }

    /// The types of what a closure holds, where it was made in sight.
    pub(super) fn captured(&self, ty: &str) -> Option<Vec<Ty>> {
        self.cx.captured.borrow().get(ty).cloned().flatten()
    }

    /// Whether nothing runs when a closure is dropped.
    pub(super) fn is_inert_closure(&self, ty: &str, held: &[Value]) -> bool {
        match self.captured(ty) {
            Some(tys) if tys.len() == held.len() => {
                let mut each = held.iter().zip(&tys);
                each.all(|(v, ty)| self.needs_drop(ty) == Ok(false) || self.inert(v))
            }
            _ => held.iter().all(|v| self.inert(v)),
        }
    }

    /// Drop what the closure at a place holds.
    pub(super) fn drop_closure(
        &mut self,
        st: State,
        at: &Target,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        let Value::Closure(ty, held) = self.cx.force(&st.mem.read_target(self.cx, at)) else {
            return Err("drop of a closure that is not known".into());
        };
        if self.is_inert_closure(&ty, &held) {
            return Ok(vec![st]);
        }
        let Some(tys) = self.captured(&ty).filter(|tys| tys.len() == held.len()) else {
            return Err(format!("drop of `{ty}` is not modelled"));
        };
        let parts = tys.into_iter().enumerate();
        let parts: Vec<_> = parts.map(|(i, of)| (at.step(Step::Field(i as u32)), of)).collect();
        self.drop_all(vec![st], &parts, depth)
    }

    /// What a function of the library returns, once it has let go of the closures that it was
    /// given. Dropping what is in one is not followed, but where it is code that came with a type.
    pub(super) fn lets_go(&mut self, c: &Call, mut done: Returns) -> Result<Returns, Stuck> {
        let all: Vec<_> = c.args.iter().filter_map(|v| self.closure_in(v)).collect();
        if all.iter().all(|(ty, held)| self.is_inert_closure(ty, held)) {
            return Ok(done);
        }
        let (of, method) = split_last(&c.name);
        let (of, method) = (tail(type_head(of.trim_end_matches("::"))), type_head(method));
        // Each of these answers for the closure that it calls.
        if matches!(method, "call" | "call_mut" | "call_once") {
            return Ok(done);
        }
        if STORES.iter().any(|(t, all)| *t == of && all.contains(&method)) {
            return Ok(done);
        }
        for (ty, held) in all {
            let tys = self.captured(&ty);
            for (i, v) in held.iter().enumerate() {
                let of = tys.as_ref().and_then(|tys| tys.get(i));
                let runs = of.map_or(Ok(Runs::Something), |of| self.dropped(of));
                match (runs, of) {
                    _ if self.inert(v) => {}
                    (Ok(Runs::Nothing), _) => {}
                    (Ok(Runs::Brought), Some(of)) => {
                        for (st, _) in &mut done {
                            *st = self.drop_brought(st.clone(), of);
                        }
                    }
                    _ => {
                        return Err(format!(
                            "`{}` drops `{ty}`, and what that has in it may have a destructor",
                            c.name
                        ));
                    }
                }
            }
        }
        Ok(done)
    }
}
