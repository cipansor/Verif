//! Functions of the library that compare elements, where how they compare came with a type or is a
//! function that is given.
//!
//! Which elements are compared, and how often, is not documented, and what the answers are is not
//! known. What is left is what holds for any: a slice has as many elements after a sort as before,
//! and nothing is in an empty one. What is found in one that is not in order is documented to mean
//! nothing, and whether it is in order cannot be known here.

use crate::mir::exec::brought::{Lasts, Visit};
use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::destructor::Runs;
use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::State;
use crate::mir::exec::steps::number;
use crate::mir::exec::symbols::{GUESSED, Kind};
use crate::mir::exec::value::{Seq, Text, Value};
use crate::mir::parse::Ty;
use crate::mir::parse::path::std_path;
use crate::smt::{self, Var};

const SAME: (&str, &str) = ("PartialEq", "eq");
const ORDER: (&str, &str) = ("Ord", "cmp");

/// Whose answers a function goes by.
struct Asks {
    /// That of the elements, by a trait and its method.
    own: Option<(&'static str, &'static str)>,
    /// Which argument is a function.
    given: Option<usize>,
    /// Which of its type parameters is what the function makes of an element, to be put in order.
    key: Option<usize>,
}

impl Asks {
    fn of(method: &str) -> Option<Asks> {
        let own = |by| Asks { own: Some(by), given: None, key: None };
        let given = |i, key| Asks { own: None, given: Some(i), key };
        Some(match method {
            "contains" | "starts_with" | "ends_with" => own(SAME),
            "is_sorted" => own(("PartialOrd", "partial_cmp")),
            "sort" | "sort_unstable" | "binary_search" => own(ORDER),
            "sort_by" | "sort_unstable_by" | "binary_search_by" | "partition_point" => {
                given(1, None)
            }
            "sort_by_key" | "sort_unstable_by_key" | "sort_by_cached_key" => given(1, Some(0)),
            "binary_search_by_key" => given(2, Some(0)),
            _ => return None,
        })
    }
}

impl<'a> Machine<'_, 'a> {
    /// Answer a call of such a function. `None` for any other, and where it runs code of the crate.
    pub(super) fn compared_by_others(
        &mut self,
        st: &State,
        c: &Call,
    ) -> Option<Result<Returns, Stuck>> {
        if self.owed.is_some() || self.exact {
            return None;
        }
        let path = CalleeName::parse(&c.name);
        if path.trait_path.is_some() {
            return None;
        }
        if let Some(done) = self.the_greater(st, c, &path) {
            return Some(done);
        }
        let ty = path.self_ty.as_ref()?;
        let (Shape::Slice(elem) | Shape::Vec(elem) | Shape::Array(elem, _)) =
            self.cx.layouts.shape(ty)
        else {
            return None;
        };
        let asks = Asks::of(&path.method)?;
        // How the report calls what is run.
        let mut run: Vec<String> = Vec::new();
        if let Some(by) = asks.own {
            match self.parts_run(&elem, by, 0) {
                Runs::Brought => run.push(self.name_of_own(&elem, by)),
                _ => return None,
            }
        }
        if let Some(i) = asks.given {
            let (f, ty) = (c.args.get(i)?, c.tys.get(i)?);
            let name = match self.given_code(st, f) {
                Some(name) => name,
                None if self.is_brought(ty.referent()) => self.param_of(ty.referent()),
                None => return None,
            };
            run.push(format!("`{}`", name.replace(GUESSED, "")));
        }
        if let Some(key) = asks.key.and_then(|i| path.generics.get(i)) {
            match self.parts_run(key, ORDER, 0) {
                Runs::Nothing => {}
                Runs::Brought => run.push(self.name_of_own(key, ORDER)),
                Runs::Something => return None,
            }
        }
        // It is given the elements to look at, and what else the function is given.
        let all = Ty::Slice(Box::new(elem.clone()));
        let mut tys = c.tys.clone();
        *tys.first_mut()? = Ty::Ref { to: Box::new(all), mutable: false };
        let Value::Seq(s) = self.follow(st, c.args.first()?) else { return None };
        let takes = self.counting(st).and_then(|_| self.elements_take(st, c));
        let mut st = st.clone();
        for (i, name) in run.iter().enumerate() {
            let label = format!("{GUESSED}{}(..)", Self::short_name(&c.name));
            // All of it is counted with the last one.
            let lasts = if i + 1 == run.len() { takes } else { Some(number(0)) };
            let (args, tys, ret) = (&c.args, &tys, &Ty::Unit);
            let lasts = Lasts::Steps(lasts);
            let visit = Visit { name, label, args, tys, ret, lasts, is_of_library: false };
            st = match self.visit(st, &visit) {
                Ok(mut done) => done.pop()?.0,
                Err(why) => return Some(Err(why)),
            };
        }
        Some(self.gives_any(st, c, &path.method, s).map(|done| vec![done]))
    }

    /// How a report calls the comparison of what came with a type.
    pub(super) fn name_of_own(&self, ty: &Ty, (tr, method): (&str, &str)) -> String {
        match self.is_brought(ty.referent()) {
            true => format!("`<{} as {tr}>::{method}`", ty_label(ty.referent())),
            false => format!("the `{tr}` of `{}`", ty_label(ty)),
        }
    }

    /// What such a function gives, whatever the answers are.
    fn gives_any(
        &mut self,
        mut st: State,
        c: &Call,
        method: &str,
        s: Seq,
    ) -> Result<(State, Value), Stuck> {
        let label = format!("{GUESSED}{}(..)", Self::short_name(&c.name));
        let len = self.cx.settled(s.len);
        if method.starts_with("sort") {
            let left = format!("{GUESSED}what {} leaves", Self::short_name(&c.name));
            let lost = || format!("`{}` of a place that could not be followed", c.name);
            let Value::Ref(at) = self.cx.force(&c.args[0]) else { return Err(lost()) };
            self.are_mixed(&mut st, &s.elem);
            let any =
                self.cx.sequence(s.elem.clone(), len, Kind::Fixed, &left, None, self.cx.anybody());
            let Value::Seq(any) = any else { return Err(lost()) };
            let sorted = Seq { contents: any.contents, text: Text::No, ..s };
            st.mem.refill(self.cx, &at, sorted).map_err(|_| lost())?;
            st.absorb(self.cx);
            return Ok((st, Value::unit()));
        }
        let gives = self.cx.given(&c.ret, &label);
        if let Value::Bool(yes) = self.cx.force(&gives) {
            let at_most = |n: Var, m| smt::ule_const(n, m);
            let says = match method {
                "contains" => smt::implies(yes, smt::not(at_most(len, 0))),
                "is_sorted" => smt::implies(at_most(len, 1), yes),
                _ => match c.args.get(1).map(|v| self.follow(&st, v)) {
                    Some(Value::Seq(other)) => {
                        let n = self.cx.settled(other.len);
                        let is_none = smt::implies(at_most(n, 0), yes);
                        smt::and(smt::implies(yes, smt::ule(n, len)), is_none)
                    }
                    _ => smt::truth(true),
                },
            };
            st.assume(says);
        }
        st.absorb(self.cx);
        Ok((st, gives))
    }

    /// `cmp::max` and `cmp::min` of what came with the caller, which are those of `Ord`.
    fn the_greater(
        &mut self,
        st: &State,
        c: &Call,
        path: &CalleeName,
    ) -> Option<Result<Returns, Stuck>> {
        let module = std_path(&path.qualifier).unwrap_or(&path.qualifier);
        let is_one = matches!(module, "cmp" | "") && matches!(path.method.as_str(), "max" | "min");
        let of = path.generics.first().filter(|ty| is_one && self.is_brought(ty))?;
        let name = format!("<{} as std::cmp::Ord>::{}", ty_label(of), path.method);
        Some(self.dispatch(st.clone(), &Call { name, ..c.clone() }))
    }
}
