//! Methods of slices and arrays that cut one, or put its elements in other places.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Contents, Iter, Seq, Step, Target, Text, Value};
use crate::mir::parse::{Int, Len, Ty};
use crate::smt::{self, Var};
use std::rc::Rc;

impl Machine<'_, '_> {
    /// A method of the slice or the array `s` of `len` elements at a place.
    pub(super) fn slice_method(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        (at, s, len): (Target, Seq, Var),
    ) -> Model {
        let part = |from: Var, n: Var| Value::Ref(at.step(Step::window(from, n)));
        let zero = usize_word(0);
        match c.method() {
            "split_at_checked" | "split_at_mut_checked" => {
                let def = enum_def(self, &c.call.ret)?;
                let mid = self.word_of(&c.arg(1))?;
                let parts = vec![part(zero, mid), part(mid, smt::sub(len, mid))];
                Some(one(st, Value::some(&def, smt::ule(mid, len), Value::tuple(parts))))
            }
            "first_chunk"
            | "first_chunk_mut"
            | "last_chunk"
            | "last_chunk_mut"
            | "split_first_chunk"
            | "split_first_chunk_mut"
            | "split_last_chunk"
            | "split_last_chunk_mut" => {
                let def = enum_def(self, &c.call.ret)?;
                let n = self.cx.array_len(&Len::parse(&c.path.generics.first()?.label())?)?;
                let rest = smt::sub(len, n);
                let first = c.method().contains("first");
                let chunk = part(if first { zero } else { rest }, n);
                let v = match (c.method().starts_with("split"), first) {
                    (false, _) => chunk,
                    (true, true) => Value::tuple(vec![chunk, part(n, rest)]),
                    (true, false) => Value::tuple(vec![part(zero, rest), chunk]),
                };
                Some(one(st, Value::some(&def, smt::ule(n, len), v)))
            }
            "reverse" => {
                let last = smt::sub(len, usize_word(1));
                self.rearrange(st, c, &at, s, |old| Contents::Back(last, old))
            }
            "rotate_left" | "rotate_right" => {
                let k = self.word_of(&c.arg(1))?;
                let what = if c.method() == "rotate_left" { "mid" } else { "k" };
                let beyond = smt::ult(len, k);
                self.panic_if(&mut st, beyond, format!("assertion failed: {what} <= self.len()"));
                let (first, moved) = match c.method() {
                    "rotate_left" => (k, smt::sub(len, k)),
                    _ => (smt::sub(len, k), k),
                };
                self.rearrange(st, c, &at, s, |old| Contents::Splice {
                    from: moved,
                    len: first,
                    inner: old.clone(),
                    outer: Rc::new(Contents::From(first, old)),
                })
            }
            "copy_within" => {
                let Value::Record(range, ends) = self.cx.force(&c.arg(1)) else { return None };
                let (from, to) = self.ends(&range, &ends, len)?;
                self.cut(&mut st, range.name.ends_with("Inclusive"), (from, to), len);
                let (dest, n) = (self.word_of(&c.arg(2))?, smt::sub(to, from));
                let beyond = smt::ult(smt::sub(len, n), dest);
                self.panic_if(&mut st, beyond, "dest is out of bounds");
                self.rearrange(st, c, &at, s, |old| Contents::Splice {
                    from: dest,
                    len: n,
                    inner: Rc::new(Contents::From(from, old.clone())),
                    outer: old,
                })
            }
            "swap_with_slice" => {
                let Value::Ref(other) = self.cx.force(&c.arg(1)) else { return None };
                let Value::Seq(t) = st.mem.read_target(self.cx, &other) else { return None };
                let differ = smt::not(smt::eq(len, self.cx.settled(t.len)));
                let message = "destination and source slices have different lengths";
                self.panic_if(&mut st, differ, message);
                let (mine, theirs) = (s.contents.clone(), t.contents.clone());
                let lost = || Some(Err(c.refuse("of a place that could not be followed")));
                let new = Seq { contents: mine, text: Text::No, ..t };
                if st.mem.refill(self.cx, &other, new).is_err() {
                    return lost();
                }
                self.rearrange(st, c, &at, s, |_| Rc::unwrap_or_clone(theirs))
            }
            "each_ref" | "each_mut" => {
                let Shape::Array(elem, _) = self.cx.layouts.shape(&c.call.ret) else { return None };
                let it = Self::elements(at.clone(), len);
                let done = self.array_of(&mut st, it, (elem, len), c);
                Some(done.map(|v| vec![(st, v)]))
            }
            _ => None,
        }
    }

    /// `[T; N]::map`, whose receiver is the array itself, and `array::from_fn`.
    pub(super) fn made_array(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let Shape::Array(elem, n) = self.cx.layouts.shape(&c.call.ret) else { return None };
        let n = self.cx.array_len(&n)?;
        let (it, f) = match c.method() {
            "map" => {
                let Value::Seq(s) = self.cx.force(&c.arg(0)) else { return None };
                (Self::items_of(s, n), c.arg(1))
            }
            "from_fn" => {
                let range = self.cx.layouts.shape(&Ty::Other("std::ops::Range<usize>".into()));
                let Shape::Record(range) = range else { return None };
                let ends = [usize_word(0), n].map(|v| Value::Word(v, Int::Usize));
                (Iter::Range(Value::Record(range, ends.into())), c.arg(0))
            }
            _ => return None,
        };
        let it = Iter::Map(Box::new(it), self.in_a_place(f));
        let done = self.array_of(&mut st, it, (elem, n), c);
        Some(done.map(|v| vec![(st, v)]))
    }

    /// The array of the items of an iterator that has as many.
    fn array_of(
        &mut self,
        st: &mut State,
        it: Iter,
        (elem, len): (Ty, Var),
        c: &StdCall<'_>,
    ) -> Result<Value, Stuck> {
        match self.all_of(st, it, elem, c.call.depth, c.name())? {
            Value::Seq(s) => Ok(Value::Seq(Seq { len, growable: false, room: None, ..s })),
            v => Ok(v),
        }
    }

    fn rearrange(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: &Target,
        s: Seq,
        make: impl FnOnce(Rc<Contents>) -> Contents,
    ) -> Model {
        let contents = Rc::new(make(s.contents.clone()));
        Some(match st.mem.refill(self.cx, at, Seq { contents, text: Text::No, ..s }) {
            Ok(()) => one(st, Value::unit()),
            Err(_) => Err(c.refuse("of a place that could not be followed")),
        })
    }

    /// Panic where a range is not one of a sequence of `len` elements.
    pub(super) fn cut(
        &mut self,
        st: &mut State,
        inclusive: bool,
        (from, to): (Var, Var),
        len: Var,
    ) {
        if inclusive {
            // What follows the last `usize` is 0.
            let wraps = smt::eq_const(to, 0);
            self.panic_if(st, wraps, "attempt to index slice up to maximum usize");
        }
        self.panic_if(st, smt::ult(to, from), "slice index starts past where it ends");
        self.panic_if(st, smt::ult(len, to), "range end index out of range for slice");
    }
}
