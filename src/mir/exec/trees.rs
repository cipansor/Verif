//! How much there is in a value that can have more of its own type in it, as a tree or a list.
//!
//! That is how many structs and enums a value is made of. It is a number for every value, since
//! what owns something was made after it, and it does not matter what the numbers and the texts in
//! it are. So a function that calls itself with fewer of them returns, and a loop that has fewer
//! left after each round ends.

use crate::mir::exec::layout::{EnumDef, Shape};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::value::{EnumValue, Target, Value};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred};
use std::rc::Rc;

/// How often something is taken apart to compare two of them.
const MAX_TAKEN_APART: usize = 200;

/// A value, and its type.
#[derive(Clone, Debug)]
struct Part {
    value: Value,
    ty: Ty,
    /// Whether it is in a variable itself. What a reference there leads to counts as well. What
    /// one leads to that is behind another one, or that a `Box` owns, does not: there can be a way
    /// back from there, as in `static A: Node = Node { next: Some(&A) };`.
    is_near: bool,
}

/// Some values, of which a number of structs and enums was counted already.
#[derive(Clone, Debug)]
pub(super) struct Pile<'m> {
    mem: &'m Memory,
    counted: usize,
    left: Vec<Part>,
    /// Those that there is no looking into.
    closed: Vec<Part>,
}

/// What a value is made of.
enum Apart {
    /// So many structs and enums, and more values.
    Into(usize, Vec<Part>),
    /// One of two.
    Either(Pred, Box<[Value; 2]>),
    /// An enum, and when it is each of its variants.
    OneOf(Vec<Pred>),
    Closed,
}

impl<'m> Pile<'m> {
    pub(super) fn new(mem: &'m Memory, of: Vec<(Value, Ty)>) -> Pile<'m> {
        let near = |(value, ty)| Part { value, ty, is_near: true };
        Pile { mem, counted: 0, left: of.into_iter().map(near).collect(), closed: Vec::new() }
    }

    fn with(&self, one: Part) -> Pile<'m> {
        let mut out = self.clone();
        out.left.push(one);
        out
    }
}

impl Machine<'_, '_> {
    /// Whether there is less in some values than in others wherever `path` is. What is in both
    /// need not be known.
    pub(super) fn is_less(&self, path: Pred, was: Pile<'_>, now: Pile<'_>) -> bool {
        let mut left = MAX_TAKEN_APART;
        self.is_less_in(path, was, now, &mut left)
    }

    fn is_less_in<'p>(
        &self,
        path: Pred,
        mut was: Pile<'p>,
        mut now: Pile<'p>,
        left: &mut usize,
    ) -> bool {
        loop {
            let mut both = |part: &Part| {
                let value = self.as_seen(&part.value);
                let is_it = |was: &Part| {
                    self.as_seen(&was.value) == value && self.counts_as_much(part, was)
                };
                if !is_whole(&value) {
                    return false;
                }
                let one = was.left.iter().position(is_it);
                let closed = was.closed.iter().position(is_it);
                match (one, closed) {
                    (Some(i), _) => drop(was.left.remove(i)),
                    (None, Some(i)) => drop(was.closed.remove(i)),
                    (None, None) => return false,
                }
                true
            };
            now.left.retain(|part| !both(part));
            now.closed.retain(|part| !both(part));
            let is_all = now.left.is_empty() && now.closed.is_empty();
            if is_all && now.counted < was.counted {
                return true;
            }
            let Some(fewer) = left.checked_sub(1) else { return false };
            *left = fewer;
            // An input that both have may be in the first a little further down.
            let is_input = |p: &Part| matches!(&p.value, Value::Lazy(l) if l.either.is_none());
            let of_now = now.left.iter().position(|one| !is_input(one));
            let (pile, i) = match of_now {
                Some(i) => (&mut now, i),
                None if !was.left.is_empty() => (&mut was, 0),
                None if !now.left.is_empty() => (&mut now, 0),
                None => return self.never(path),
            };
            let part = pile.left.remove(i);
            match self.taken_apart(path, pile.mem, &part) {
                Apart::Into(counted, parts) => {
                    pile.counted += counted;
                    pile.left.extend(parts);
                }
                Apart::OneOf(cases) if of_now.is_some() => {
                    return cases.into_iter().all(|is_it| {
                        let now = now.with(part.clone());
                        self.is_less_in(smt::and(path, is_it), was.clone(), now, left)
                    });
                }
                Apart::Closed | Apart::OneOf(_) => pile.closed.push(part),
                Apart::Either(c, both) => {
                    let [a, b] = *both;
                    let is_now = of_now.is_some() || was.left.is_empty();
                    return [(c, a), (smt::not(c), b)].into_iter().all(|(when, value)| {
                        let one = Part { value, ..part.clone() };
                        let (was, now) = match is_now {
                            true => (was.clone(), now.with(one)),
                            false => (was.with(one), now.clone()),
                        };
                        self.is_less_in(smt::and(path, when), was, now, left)
                    });
                }
            }
        }
    }

    /// Whether there is no more in a part than in one of before that is the same value. What a
    /// reference leads to need not be, and does not count where that is not in the variable.
    fn counts_as_much(&self, now: &Part, was: &Part) -> bool {
        let layouts = &self.cx.layouts;
        !(now.is_near && layouts.refers_to_a_tree(&now.ty))
            || was.is_near && !layouts.holds_exclusive(&now.ty)
    }

    /// An input that somebody looked into is the same as what is there.
    fn as_seen(&self, v: &Value) -> Value {
        match v {
            Value::Lazy(input) if input.cell.get().is_some() => self.cx.force(v),
            v => v.clone(),
        }
    }

    fn taken_apart(&self, path: Pred, mem: &Memory, of: &Part) -> Apart {
        let Part { value: v, ty, is_near } = of;
        let shape = self.cx.layouts.shape(ty);
        if let (Shape::Pointer { to, raw: false, .. }, true) = (&shape, is_near) {
            return match self.cx.force(v) {
                Value::Ref(Target::At(at)) => {
                    Apart::Into(0, vec![inner(mem.read(self.cx, &at), to.clone())])
                }
                Value::Ref(Target::Either(c, a, b)) => {
                    Apart::Either(c, Box::new([&a, &b].map(|t| Value::Ref((**t).clone()))))
                }
                _ => Apart::Closed,
            };
        }
        // There is no more of anything in it.
        let layouts = &self.cx.layouts;
        if !(layouts.has_a_tree(ty) || *is_near && layouts.refers_to_a_tree(ty)) {
            return Apart::Into(0, Vec::new());
        }
        if let Value::Lazy(input) = v {
            if let Some((c, a, b)) = input.either.as_deref() {
                return Apart::Either(*c, Box::new([a, b].map(|v| Value::Lazy(v.clone()))));
            }
            // Nobody looked into it, so nobody has what is there.
            if input.cell.get().is_none() {
                return Apart::Closed;
            }
        }
        let part = |(value, ty)| Part { value, ty, is_near: *is_near };
        match (mem.opened(self.cx, self.cx.force(v)), shape) {
            // A tuple does not say itself what is in it.
            (Value::Record(_, parts), Shape::Record(def)) if parts.len() == def.fields.len() => {
                let tys = def.fields.iter().map(|f| f.ty.clone());
                Apart::Into(1, parts.into_iter().zip(tys).map(part).collect())
            }
            (Value::Enum(e), Shape::Enum(def)) => {
                self.variant_taken_apart(path, (&e, &def), *is_near)
            }
            (Value::Boxed(v), Shape::Box(to)) => {
                Apart::Into(0, vec![inner(Rc::unwrap_or_clone(v), to)])
            }
            _ => Apart::Closed,
        }
    }

    /// The same of an enum that is one variant on the path.
    fn variant_taken_apart(
        &self,
        path: Pred,
        (e, def): (&EnumValue, &EnumDef),
        is_near: bool,
    ) -> Apart {
        let there = (0..def.variants.len() as u32).filter(|k| e.admits(*k));
        let Some(cases) = there.map(|k| Some((k, e.is(k)?))).collect::<Option<Vec<_>>>() else {
            return Apart::Closed;
        };
        let Some((k, _)) = cases.iter().find(|(_, is_it)| self.always(path, *is_it)) else {
            return Apart::OneOf(cases.into_iter().map(|(_, is_it)| is_it).collect());
        };
        let fields = &def.variants[*k as usize].payload.fields;
        match e.payload.get(k) {
            _ if fields.is_empty() => Apart::Into(0, Vec::new()),
            Some(parts) if parts.len() == fields.len() => {
                let tys = fields.iter().map(|f| f.ty.clone());
                let parts = parts.iter().cloned().zip(tys);
                Apart::Into(1, parts.map(|(value, ty)| Part { value, ty, is_near }).collect())
            }
            _ => Apart::Closed,
        }
    }
}

fn inner(value: Value, ty: Ty) -> Part {
    Part { value, ty, is_near: false }
}

/// Whether two values that look like this one are the same, whatever is in memory.
fn is_whole(v: &Value) -> bool {
    match v {
        Value::Word(..) | Value::Bool(_) | Value::Lazy(_) | Value::Seq(_) => true,
        Value::Record(_, parts) => parts.iter().all(is_whole),
        Value::Enum(e) => e.tag.is_some() && e.payload.values().flatten().all(is_whole),
        Value::Boxed(v) => is_whole(v),
        _ => false,
    }
}
