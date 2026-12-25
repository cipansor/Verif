//! Raw pointers as pointers to another type.
//!
//! The address stays, and what is read there is what Rust promises of the bytes: the same value
//! where the types are alike, an integer out of the bytes of others, or what is seen when a
//! value is looked at as another one that is laid out like it. Where nothing is promised, a
//! pointer is still an address, and nothing can be read there.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::pointer::first_element;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::sight::{Parts, Sight, plain_width};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Cursor, Index, Loc, Slot, Step, Target, Value, View, constant};
use crate::mir::parse::{Int, Ty};
use crate::smt;

impl Machine<'_, '_> {
    /// The same address as a pointer to another type.
    ///
    /// `from` is the type that it points at now, where that is known.
    pub(crate) fn cast_pointer(
        &self,
        st: &State,
        at: &Target,
        from: Option<&Ty>,
        to: &Ty,
    ) -> Target {
        self.lends_open(&st.mem, at, to);
        let casts = at.casts();
        let before = at.uncast();
        // rustc looks at an address through a `*const ()`. That the pointer was cast before is
        // still known then.
        if *to == Ty::Unit {
            let once = before.step(Step::Recast);
            return if casts > 0 { once.step(Step::Recast) } else { once };
        }
        let from = from.filter(|t| casts == 0 && **t != Ty::Unit).map(|t| self.cx.layouts.bare(t));
        let to = self.cx.layouts.bare(to);
        before.map(&mut |loc| {
            if matches!(loc.slot, Slot::Nowhere(_)) {
                return Target::At(loc.clone());
            }
            let cast = self.cast_loc(st, loc, from.as_ref(), &to);
            Target::At(cast.unwrap_or_else(|| loc.step(Step::Recast)))
        })
    }

    fn cast_loc(&self, st: &State, loc: &Loc, from: Option<&Ty>, to: &Ty) -> Option<Loc> {
        if from.is_some_and(|from| self.cx.layouts.alike(from, to)) {
            return Some(loc.clone());
        }
        // The first of what is seen somewhere is where that begins.
        if let Some(at) = self.looked_at(loc).and_then(|from| self.cast_loc(st, &from, None, to)) {
            return Some(at);
        }
        let inside = self.cast_inside(st, loc, to);
        // Numbers of the same size are seen as each other, and only a single one is put together
        // out of bytes.
        let is_same_size = |loc: &Loc| {
            let view = loc.cursor().and_then(|(_, c)| c.view.filter(|_| !c.one));
            view.is_some_and(|v| v.unit == v.elem && v.int.width() == v.elem * 8)
        };
        match inside {
            Some(at) if is_same_size(&at) => self.see_as(st, loc, to).or(Some(at)),
            Some(at) => Some(at),
            None => self.see_as(st, loc, to),
        }
    }

    /// The place that is looked at as another type, where a pointer is to the first of what is
    /// seen there and may go to all the rest.
    fn looked_at(&self, loc: &Loc) -> Option<Loc> {
        let (row, c) = loc.cursor()?;
        let (Step::Seen(n), of) = row.path.split_last()? else { return None };
        let first = c.within.is_none() && c.view.is_none() && constant(c.at) == Some(0);
        let of = first.then(|| row.before(of.len()))?;
        Some(match &*self.cx.sight(*n) {
            Sight::Apart(_) | Sight::One(_) => of,
            Sight::Row { from, len, .. } => {
                of.step(Step::Cursor(Cursor { within: Some((*from, *len)), ..Cursor::to(*from) }))
            }
        })
    }

    /// A pointer to elements, or to a value, as one to something else that they are by what is
    /// promised of how they are laid out.
    fn see_as(&self, st: &State, loc: &Loc, to: &Ty) -> Option<Loc> {
        let layouts = &self.cx.layouts;
        // A pointer to a slice keeps the number that is in it.
        let (one, slice) = match layouts.shape(to) {
            Shape::Slice(elem) => (elem, true),
            _ => (to.clone(), false),
        };
        let want = layouts.parts(&one)?;
        let held = |loc: &Loc| self.cx.force(&st.mem.held(self.cx, loc));
        let (of, c) = match loc.cursor() {
            Some((_, c)) if c.view.is_some() || !c.strict => return None,
            Some((of, c)) if c.one => {
                return (constant(c.at) == Some(0) && !slice)
                    .then(|| self.take_apart_at(st, &of, to, &want))?;
            }
            Some(found) => found,
            None => match held(loc) {
                Value::Seq(_) => first_element(loc).cursor()?,
                _ if slice => return None,
                _ => return self.take_apart_at(st, loc, to, &want),
            },
        };
        let Value::Seq(s) = held(&of) else { return None };
        if s.growable {
            return None;
        }
        let have = layouts.parts(&s.elem)?;
        if slice && have.count != want.count {
            return None;
        }
        let Some(row) = layouts.regrouped(&have, &want) else {
            return match slice {
                true => None,
                false => self.take_apart_at(st, &loc.landed(), to, &want),
            };
        };
        let (from, len) = match c.within {
            Some((from, len)) if from == c.at => (from, len),
            _ => {
                let left = smt::sub(s.len, c.at);
                (c.at, smt::ite(smt::ule(c.at, s.len), left, usize_word(0)))
            }
        };
        let n = self.cx.settled(len);
        let row = of.step(self.cx.seen(Sight::Row { from, len: n, of: row }));
        Some(row.step(match slice {
            true => Step::window(usize_word(0), n),
            false => Step::Cursor(Cursor::to(usize_word(0))),
        }))
    }

    /// A pointer to one value as one to something that it begins with.
    fn take_apart_at(&self, st: &State, loc: &Loc, to: &Ty, want: &Parts) -> Option<Loc> {
        let ty = match self.cx.force(&st.mem.held(self.cx, loc)) {
            Value::Record(def, _) => def.ty(),
            Value::Seq(s) if !s.growable => {
                Ty::Array(Box::new(s.elem.clone()), constant(self.cx.settled(s.len))?)
            }
            _ => return None,
        };
        if self.cx.layouts.mirrors(&ty, to) {
            let one = self.cx.as_array(loc, &ty).step(Step::Cursor(Cursor::to(usize_word(0))));
            return self.see_as(st, &one, to);
        }
        let have = self.cx.layouts.parts(&ty)?;
        let numbers = plain_width(&have.part).is_some() && plain_width(&want.part).is_some();
        // What is one part only is no other type when it is taken apart.
        if have.uninit || have.of == have.part || !(have.part == want.part || numbers) {
            return None;
        }
        let parts = loc.step(self.cx.seen(Sight::Apart(have)));
        let first = parts.step(Step::Cursor(Cursor::to(usize_word(0))));
        self.cast_inside(st, &first, to).or_else(|| self.see_as(st, &first, to))
    }

    /// A pointer to something as one to what is in it, or to a number out of its bytes.
    fn cast_inside(&self, st: &State, loc: &Loc, to: &Ty) -> Option<Loc> {
        let Some((of, c)) = loc.cursor() else { return self.cast_value(st, loc, to) };
        let elem = match (self.cx.force(&st.mem.held(self.cx, &of)), c.one) {
            (Value::Seq(s), false) => s.elem,
            (Value::Word(_, int), true) => int.ty(),
            _ => return None,
        };
        let inside = self.cx.layouts.bare(&elem);
        if c.view.is_none() {
            if inside == *to {
                return Some(loc.clone());
            }
            if let Shape::Array(x, n) = &self.cx.layouts.shape(to) {
                let all = Step::window(c.at, self.cx.array_len(n)?);
                return (self.cx.layouts.bare(x) == inside && !c.one).then(|| of.step(all));
            }
            if let Shape::Array(..) = self.cx.layouts.shape(&inside) {
                // From one array a pointer cannot go on to the next one.
                let single =
                    c.within.is_some_and(|(from, n)| from == c.at && constant(n) == Some(1));
                return single
                    .then(|| self.cast_value(st, &of.step(Step::Elem(Index::of(c.at))), to))?;
            }
        }
        self.view_as(&of, &elem, c, to)
    }

    /// An integer out of others, from `c.at` elements or units on.
    fn view_as(&self, of: &Loc, elem: &Ty, c: Cursor, to: &Ty) -> Option<Loc> {
        let plain = |t: &Ty| Int::of(t).filter(|i| *i != Int::Char);
        let (have, want) = (plain(&self.cx.layouts.bare(elem))?, plain(to)?);
        let (elem, wide) = (have.width() / 8, want.width() / 8);
        let old = c.view.map_or(elem, |v| v.unit);
        let unit = old.min(wide);
        let at = smt::mul(c.at, usize_word(u64::from(old / unit)));
        let view = View { int: want, unit, elem };
        let view = (unit != elem || want != have).then_some(view);
        Some(of.step(Step::Cursor(Cursor { at, view, ..c })))
    }

    /// The same for a pointer to all of a value.
    fn cast_value(&self, st: &State, loc: &Loc, to: &Ty) -> Option<Loc> {
        let wanted = self.cx.layouts.shape(to);
        match self.cx.force(&st.mem.held(self.cx, loc)) {
            Value::Seq(s) => {
                let first = first_element(loc);
                let inside = self.cx.layouts.bare(&s.elem);
                if inside == *to {
                    return Some(first);
                }
                match &wanted {
                    Shape::Slice(x) if self.cx.layouts.bare(x) == inside => {
                        return Some(loc.clone());
                    }
                    Shape::Str if inside == Ty::U8 => return Some(loc.clone()),
                    Shape::Array(x, n) if self.cx.layouts.bare(x) == inside => {
                        let all = self.cx.array_len(n)?;
                        return Some(match self.cx.settled(s.len) == all {
                            true => loc.clone(),
                            false => {
                                let (of, c) = first.cursor()?;
                                of.step(Step::window(c.at, all))
                            }
                        });
                    }
                    _ => {}
                }
                let (of, c) = first.cursor()?;
                self.view_as(&of, &s.elem, c, to)
            }
            Value::Word(_, int) if int.ty() == *to => Some(loc.clone()),
            Value::Word(_, int) => self.view_as(loc, &int.ty(), Cursor::single(), to),
            Value::Float(f) => (f.real.ty() == *to).then(|| loc.clone()),
            Value::Bool(_) => (wanted == Shape::Bool).then(|| loc.clone()),
            Value::Record(have, _) => match &wanted {
                Shape::Record(want) => (have == *want).then(|| loc.clone()),
                _ => None,
            },
            Value::Enum(have) => match &wanted {
                Shape::Enum(want) => (have.def == *want).then(|| loc.clone()),
                _ => None,
            },
            _ => None,
        }
    }
}
