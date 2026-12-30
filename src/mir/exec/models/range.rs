//! The ranges of `core::ops`, and where they begin and end.

use crate::mir::exec::call::Passed;
use crate::mir::exec::layout::{EnumDef, Shape};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{EnumValue, Step, Target, Value};
use crate::mir::parse::{BinOp, Ty};
use crate::smt;
use std::collections::BTreeMap;
use std::rc::Rc;

/// The variants of a `Bound`, as [`EnumDef::bound`] has them.
const INCLUDED: u32 = 0;
const EXCLUDED: u32 = 1;
const UNBOUNDED: u32 = 2;

impl<'a> Machine<'_, 'a> {
    /// `RangeInclusive::new(a, b)` and the accessors of the range types.
    pub(crate) fn range_method(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let Shape::Record(def) = self.cx.layouts.shape(c.path.self_ty.as_ref()?) else {
            return None;
        };
        let inclusive = def.name == "std::ops::RangeInclusive";
        match c.method() {
            "new" if inclusive => {
                let parts = vec![c.arg(0), c.arg(1), Value::Bool(smt::truth(false))];
                Some(one(st, Value::Record(def, parts)))
            }
            "start" | "end" if inclusive => {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let i = u32::from(c.method() == "end");
                Some(one(st, Value::Ref(at.step(Step::Field(i)))))
            }
            "contains" => {
                let Value::Record(_, ends) = self.follow(&st, &c.arg(0)) else { return None };
                let item = c.arg(1);
                let end = |k: usize| ends.get(k).cloned().unwrap_or(Value::Unknown);
                let from = |m: &Self, v: &Value| m.order(&st, v, &item, BinOp::Le);
                let p = match def.name.as_str() {
                    "std::ops::Range" => {
                        smt::and(from(self, &end(0))?, self.order(&st, &item, &end(1), BinOp::Lt)?)
                    }
                    "std::ops::RangeInclusive" => {
                        // `contains` ignores that iteration may have used it up only
                        // while it has not.
                        let Value::Bool(done) = self.cx.force(&end(2)) else { return None };
                        if smt::truth_of(done) != Some(false) {
                            return None;
                        }
                        smt::and(from(self, &end(0))?, self.order(&st, &item, &end(1), BinOp::Le)?)
                    }
                    "std::ops::RangeFrom" => from(self, &end(0))?,
                    "std::ops::RangeTo" => self.order(&st, &item, &end(0), BinOp::Lt)?,
                    "std::ops::RangeToInclusive" => self.order(&st, &item, &end(0), BinOp::Le)?,
                    _ => return None,
                };
                Some(one(st, Value::Bool(p)))
            }
            "is_empty" => {
                let Value::Record(_, ends) = self.follow(&st, &c.arg(0)) else { return None };
                let op = if inclusive { BinOp::Le } else { BinOp::Lt };
                let mut some = self.order(&st, ends.first()?, ends.get(1)?, op)?;
                if inclusive {
                    let Value::Bool(done) = self.cx.force(ends.get(2)?) else { return None };
                    some = smt::and(some, smt::not(done));
                }
                Some(one(st, Value::Bool(smt::not(some))))
            }
            _ => None,
        }
    }

    /// The methods of `RangeBounds` on a range of the library, or on two `Bound`s.
    pub(crate) fn range_bounds(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let is_end = match c.method() {
            "start_bound" => false,
            "end_bound" => true,
            // One that ends in a reference is asked for what that is of.
            "contains" => return self.range_method(st, c),
            _ => return None,
        };
        let ty = c.path.self_ty.as_ref()?;
        let bound = enum_def(self, &c.call.ret).filter(|d| d.name == EnumDef::BOUND)?;
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        if let Ty::Tuple(both) = ty {
            let one_of_them = both.get(usize::from(is_end)).filter(|_| both.len() == 2)?;
            let at = at.step(Step::Field(u32::from(is_end)));
            let v = self.bound_behind(&st, &at, one_of_them, &bound)?;
            return Some(one(st, v));
        }
        let Shape::Record(def) = self.cx.layouts.shape(ty) else { return None };
        // Which field it is, and whether that is in the range.
        let (n, kind) = match (def.name.strip_prefix("std::ops::")?, is_end) {
            ("Range" | "RangeInclusive" | "RangeFrom", false) => (0, INCLUDED),
            ("Range", true) => (1, EXCLUDED),
            ("RangeTo", true) => (0, EXCLUDED),
            ("RangeInclusive", true) => (1, INCLUDED),
            ("RangeToInclusive", true) => (0, INCLUDED),
            ("RangeFrom" | "RangeFull", true) => (0, UNBOUNDED),
            ("RangeTo" | "RangeToInclusive" | "RangeFull", false) => (0, UNBOUNDED),
            _ => return None,
        };
        if kind == UNBOUNDED {
            return Some(one(st, Value::Enum(EnumValue::new(bound, kind, Vec::new()))));
        }
        let field = at.step(Step::Field(n));
        // `Range<&T>` is a range of `T` too.
        let to = match (c.path.trait_args.first(), &def.fields.get(n as usize)?.ty) {
            (Some(want), Ty::Ref { to, .. }) if **to == *want => {
                match self.cx.force(&st.mem.read_target(self.cx, &field)) {
                    v @ Value::Ref(_) => v,
                    _ => return None,
                }
            }
            (Some(want), ty) if ty == want => Value::Ref(field),
            _ => return None,
        };
        if (def.name.as_str(), is_end) != ("std::ops::RangeInclusive", true) {
            return Some(one(st, Value::Enum(EnumValue::new(bound, kind, vec![to]))));
        }
        // One that was gone through does not have its end in it any more.
        let done = st.mem.read_target(self.cx, &at.step(Step::Field(2)));
        let Value::Bool(done) = self.cx.force(&done) else { return None };
        let word = |k: u32| smt::word(k.into(), bound.tag_width());
        let tag = Some(smt::ite(done, word(EXCLUDED), word(INCLUDED)));
        let payload = BTreeMap::from([(INCLUDED, vec![to.clone()]), (EXCLUDED, vec![to])]);
        Some(one(st, Value::Enum(EnumValue { def: bound, tag, payload })))
    }

    /// A `Bound<&T>` for the `Bound<T>` or the `Bound<&T>` at a place.
    fn bound_behind(&self, st: &State, at: &Target, ty: &Ty, want: &Rc<EnumDef>) -> Option<Value> {
        let has = enum_def(self, ty).filter(|d| d.name == EnumDef::BOUND)?;
        let v = self.cx.force(&st.mem.read_target(self.cx, at));
        let Value::Enum(e) = &v else { return None };
        if has.args == want.args {
            return Some(v);
        }
        let of = |k: u32| vec![Value::Ref(at.step(Step::Payload(k)).step(Step::Field(0)))];
        let payload = BTreeMap::from([(INCLUDED, of(INCLUDED)), (EXCLUDED, of(EXCLUDED))]);
        Some(Value::Enum(EnumValue { def: want.clone(), tag: e.tag, payload }))
    }

    /// The methods of a `Bound`.
    pub(super) fn bound_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        match c.method() {
            "as_ref" => {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let want = enum_def(self, &c.call.ret)?;
                let has = enum_def(self, ty)?;
                // Of a `Bound<&T>` it makes a `Bound<&&T>`.
                if has.args == want.args {
                    return None;
                }
                let v = self.bound_behind(&st, &at, ty, &want)?;
                Some(one(st, v))
            }
            m @ ("map" | "cloned" | "copied") => {
                let Value::Enum(e) = self.cx.force(&c.arg(0)) else { return None };
                let want = enum_def(self, &c.call.ret)?;
                let mut payload = BTreeMap::new();
                for k in [INCLUDED, EXCLUDED] {
                    let Some(held) = e.payload.get(&k).and_then(|p| p.first()) else { continue };
                    let made = if m == "map" {
                        let is = e.is(k)?;
                        let args = Passed { args: vec![held.clone()], tys: e.def.args.clone() };
                        let ret = want.args.first()?;
                        match self.apply(&mut st, is, &c.arg(1), args, ret, c.call.depth) {
                            Ok(v) => v,
                            Err(why) => return Some(Err(why)),
                        }
                    } else {
                        want.args.first().filter(|t| self.copies(t))?;
                        let Value::Ref(at) = self.cx.force(held) else { return None };
                        st.mem.read_target(self.cx, &at)
                    };
                    payload.insert(k, vec![made]);
                }
                Some(one(st, Value::Enum(EnumValue { def: want, tag: e.tag, payload })))
            }
            _ => None,
        }
    }
}
