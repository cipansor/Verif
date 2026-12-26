//! Values that are looked at as another type with the same bytes.
//!
//! `#[repr(C)] struct Rgb { r: u8, g: u8, b: u8 }` is three `u8`s in a row, and Rust promises
//! that. So `unsafe` code may take a `&[u8]` for a `&[Rgb]`, an `Rgb` for a `[u8; 3]`, and the
//! first three of a `Rgba` for an `Rgb`. What such a pointer leads to is a place with a
//! [`Step::Seen`] on the way: it is read out of the value that is there, and what is written to
//! it is written to that value.
//!
//! Only what is laid out by a promise is taken apart: a struct that is `#[repr(C)]` or
//! `#[repr(transparent)]`, and an array. In front of the first part that is of another type
//! than the others there is nothing between two of them, whatever their size is.

use crate::mir::exec::float::Float;
use crate::mir::exec::layout::{Field, Layouts, RecordDef, Shape};
use crate::mir::exec::memory::{set_element, update};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Contents, Index, Loc, Rest, Seq, Step, Text, Value, constant};
use crate::mir::parse::{Int, Real, Ty};
use crate::mir::spec::krate::{Repr, Rules};
use crate::smt::{self, Var};
use std::rc::Rc;

/// The most parts that a value is taken apart into.
const MAX_PARTS: u64 = 64;

/// What a type begins with: so many values of one type, with nothing between them.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Parts {
    pub(crate) of: Ty,
    /// The type of each part. It has no parts that are known.
    pub(crate) part: Ty,
    pub(crate) count: u64,
    /// Whether that is all there is in it.
    pub(crate) whole: bool,
    /// Whether its type says of some of them that nothing may have been written there.
    pub(crate) uninit: bool,
}

impl Parts {
    /// A value that is one part, whatever is in it.
    fn solid(ty: &Ty) -> Parts {
        Parts { of: ty.clone(), part: ty.clone(), count: 1, whole: true, uninit: false }
    }

    fn is_solid(&self) -> bool {
        self.of == self.part
    }
}

/// How a place is looked at.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Sight {
    /// A value as the array of what it begins with.
    Apart(Parts),
    /// So many elements of a sequence, from one on, as elements of another type.
    Row { from: Var, len: Var, of: Rc<Regrouped> },
    /// A value of a type as an array of one.
    One(Ty),
}

/// The elements of a sequence as those of another one. The number of parts of one of the two is
/// a multiple of that of the other.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Regrouped {
    pub(crate) had: Parts,
    pub(crate) seen: Parts,
}

impl Regrouped {
    /// How many elements there are for so many.
    fn how_many(&self, len: Var, takes_space: bool) -> Var {
        let (had, seen) = (self.had.count, self.seen.count);
        if seen == had {
            return len;
        }
        if seen > had {
            return smt::udiv(len, usize_word(seen / had));
        }
        let by = had / seen;
        let all = smt::mul(len, usize_word(by));
        if takes_space {
            return all;
        }
        // There can be any number of what takes no space.
        smt::ite(smt::ule_const(len, (u64::MAX / by).into()), all, usize_word(u64::MAX))
    }
}

/// What there is in a value of a type, in the order that it is in memory.
enum Made {
    /// Nothing at all: `()` or a `PhantomData`.
    Nothing(Rc<RecordDef>),
    Fields(Rc<RecordDef>),
    Array(Ty, u64),
    /// One part, of which nothing more is said.
    Part,
}

impl Layouts<'_> {
    /// What a value of a type begins with. `None` where that is too much, or nothing that can
    /// be copied like this.
    pub(crate) fn parts(&self, ty: &Ty) -> Option<Parts> {
        let mut all =
            Parts { of: self.bare(ty), part: Ty::Unit, count: 0, whole: false, uninit: false };
        all.whole = self.count_parts(ty, &mut all);
        let few = 0 < all.count && all.count <= MAX_PARTS;
        let copied = !self.owns_heap(&all.part) && !self.holds_exclusive(&all.part);
        (few && copied && !self.owes_invariant(&all.of)).then_some(all)
    }

    /// Whether every part of a type was counted.
    fn count_parts(&self, ty: &Ty, all: &mut Parts) -> bool {
        let mut ty = ty.clone();
        while let Some(held) = self.wrapped(&ty) {
            all.uninit |= self.is_uninit(&ty);
            ty = held;
        }
        let ty = self.bare(&ty);
        match self.made_of(&ty) {
            Made::Nothing(_) => true,
            Made::Fields(def) => def.fields.iter().all(|f| self.count_parts(&f.ty, all)),
            Made::Array(elem, n) => {
                (0..n).all(|_| all.count <= MAX_PARTS && self.count_parts(&elem, all))
            }
            Made::Part if all.count > 0 && all.part != ty => false,
            Made::Part => {
                all.part = ty;
                all.count += 1;
                true
            }
        }
    }

    fn made_of(&self, ty: &Ty) -> Made {
        match (ty, self.shape(ty)) {
            (_, Shape::Record(def))
                if def.fields.is_empty() && (def.name.is_empty() || def.is_std()) =>
            {
                Made::Nothing(def)
            }
            (_, Shape::Record(def)) if self.is_in_order(&def) => Made::Fields(def),
            (Ty::Array(elem, n), _) => Made::Array((**elem).clone(), *n),
            _ => Made::Part,
        }
    }

    /// Whether the fields of a struct are where the source has them, and nothing is said of
    /// where the struct is.
    fn is_in_order(&self, def: &RecordDef) -> bool {
        let is = |r: Repr| {
            matches!(r.rules, Rules::C | Rules::Transparent)
                && r.packed.is_none()
                && r.align.is_none()
        };
        let own = !def.name.is_empty() && !def.is_std();
        def.is_wide_vector() || own && self.repr(&def.name).is_some_and(is)
    }

    /// The elements of a sequence as those of another type, where every value of the one is one
    /// of the other by its bytes.
    pub(crate) fn regrouped(&self, had: &Parts, seen: &Parts) -> Option<Rc<Regrouped>> {
        let same = had.part == seen.part
            || plain_width(&had.part).is_some_and(|w| plain_width(&seen.part) == Some(w));
        let fits = had.count % seen.count == 0 || seen.count % had.count == 0;
        if had.whole && seen.whole && !had.uninit && fits && same {
            return Some(Rc::new(Regrouped { had: had.clone(), seen: seen.clone() }));
        }
        let of = |parts: &Parts| Parts::solid(&parts.of);
        self.mirrors(&had.of, &seen.of).then(|| Rc::new(Regrouped { had: of(had), seen: of(seen) }))
    }

    /// Whether two types have the same fields one after another, so that every value of the one
    /// is one of the other by its bytes.
    pub(crate) fn mirrors(&self, from: &Ty, to: &Ty) -> bool {
        if self.is_uninit(from) != self.is_uninit(to) {
            return false;
        }
        let (from, to) = (self.bare(from), self.bare(to));
        if from == to {
            return !self.owns_heap(&from) && !self.holds_exclusive(&from);
        }
        if self.owes_invariant(&from) || self.owes_invariant(&to) {
            return false;
        }
        match (self.made_of(&from), self.made_of(&to)) {
            (Made::Fields(a), Made::Fields(b)) => {
                let rules = |def: &RecordDef| self.repr(&def.name).map(|r| r.rules);
                rules(&a) == rules(&b)
                    && a.fields.len() == b.fields.len()
                    && a.fields.iter().zip(&b.fields).all(|(a, b)| self.mirrors(&a.ty, &b.ty))
            }
            (Made::Array(a, n), Made::Array(b, m)) => {
                n == m && n <= MAX_PARTS && self.mirrors(&a, &b)
            }
            (Made::Part, Made::Part) => {
                plain_width(&from).is_some_and(|w| plain_width(&to) == Some(w))
            }
            _ => false,
        }
    }
}

/// The number of a type with these bits.
fn number(bits: Var, ty: &Ty) -> Value {
    match (Int::of(ty), Real::of(ty)) {
        (Some(int), _) => Value::Word(bits, int),
        (_, Some(real)) => Value::Float(Float::of(bits, real)),
        _ => Value::Unknown,
    }
}

/// How many bits a number has, where any bits are one.
pub(crate) fn plain_width(ty: &Ty) -> Option<u8> {
    let int = Int::of(ty).filter(|i| *i != Int::Char).map(|i| i.width());
    int.or_else(|| Real::of(ty).map(|r| r.width()))
}

impl Symbols<'_> {
    /// The step to what is seen when a place is looked at like this.
    pub(crate) fn seen(&self, sight: Sight) -> Step {
        let mut all = self.sights.borrow_mut();
        let n = all.iter().position(|s| **s == sight).unwrap_or_else(|| {
            all.push(Rc::new(sight));
            all.len() - 1
        });
        Step::Seen(n as u32)
    }

    /// A place with a value of this type as an array of one.
    pub(crate) fn as_array(&self, loc: &Loc, ty: &Ty) -> Loc {
        loc.step(self.seen(Sight::One(ty.clone())))
    }

    pub(crate) fn sight(&self, n: u32) -> Rc<Sight> {
        self.sights.borrow()[n as usize].clone()
    }

    /// What is seen in the value that is at a place.
    pub(crate) fn seen_in(&self, v: &Value, sight: &Sight) -> Value {
        match (sight, v) {
            (Sight::Apart(parts), v) => Value::array(parts.part.clone(), self.take_apart(v, parts)),
            (Sight::Row { from, len, of }, Value::Seq(s)) => {
                let row = match constant(*from) {
                    Some(0) => s.contents.clone(),
                    _ => Rc::new(Contents::From(*from, s.contents.clone())),
                };
                Value::Seq(Seq {
                    elem: of.seen.of.clone(),
                    len: of.how_many(*len, self.layouts.takes_space(&of.had.part)),
                    growable: false,
                    room: None,
                    text: Text::No,
                    contents: seen_contents(of.clone(), row),
                })
            }
            (Sight::One(ty), v) => Value::array(ty.clone(), vec![v.clone()]),
            _ => Value::Unknown,
        }
    }

    /// An element of a sequence that is seen in another one. `read` reads those of that one: it
    /// takes the index, and how many there are where there are `len` of these.
    pub(crate) fn seen_element(
        &self,
        of: &Regrouped,
        at: Index,
        len: Option<u64>,
        read: &dyn Fn(Index, Option<u64>) -> Value,
    ) -> Value {
        let (had, seen) = (of.had.count, of.seen.count);
        let as_seen = |parts: &[Value]| {
            let new = |v: &Value| self.converted(v, &of.had.part, &of.seen.part);
            self.put_together(&of.seen, &mut parts.iter().map(new))
        };
        if seen >= had {
            let by = seen / had;
            let len = len.and_then(|n| n.checked_mul(by));
            let one = |k| self.take_apart(&read(at.times(by).plus(usize_word(k)), len), &of.had);
            return as_seen(&(0..by).flat_map(one).collect::<Vec<_>>());
        }
        let by = had / seen;
        let (at, which) = at.divided(by);
        let parts = self.take_apart(&read(at, len.map(|n| n.div_ceil(by))), &of.had);
        let one = |k: u64| as_seen(&parts[(k * seen) as usize..][..seen as usize]);
        match which {
            Index::At(k) => one(k),
            Index::Sym(which) => (0..by - 1).rev().fold(one(by - 1), |rest, k| {
                self.select(smt::eq_const(which, k.into()), &one(k), &rest)
            }),
        }
    }

    /// Write to what is seen in a value, and so to the value. `path` leads on from what is
    /// seen. `None` where it cannot be said what is there afterwards.
    pub(crate) fn write_seen(
        &self,
        v: &mut Value,
        sight: &Sight,
        path: &[Step],
        new: Value,
    ) -> Option<()> {
        let mut row = self.seen_in(v, sight);
        let (from, len, of) = match sight {
            Sight::Apart(parts) => {
                update(self, &mut row, path, new).ok()?;
                let mut all = self.take_apart(&row, &row_of(parts)).into_iter().peekable();
                return self.replace_parts(v, &parts.of, &mut all);
            }
            Sight::One(_) => {
                update(self, &mut row, path, new).ok()?;
                let Value::Seq(row) = row else { return None };
                *v = self.element(&row, Index::At(0));
                return Some(());
            }
            Sight::Row { from, len, of } => (*from, *len, of),
        };
        let (Value::Seq(s), Value::Seq(row)) = (v, row) else { return None };
        let window = match path {
            [] => Some((usize_word(0), row.len)),
            [Step::Window(first, n, _)] => Some((*first, *n)),
            _ => None,
        };
        s.text = Text::No;
        if let Some((first, n)) = window {
            let Value::Seq(new) = new else { return None };
            // Elements that hold more of those that are seen are only all written to as a whole
            // where every one that is seen is.
            let whole = constant(first) == Some(0) && self.settled(n) == self.settled(row.len);
            let there = match of.seen.count >= of.had.count {
                true => {
                    let by = usize_word(of.seen.count / of.had.count);
                    Some((smt::add(from, smt::mul(first, by)), smt::mul(n, by)))
                }
                false => whole.then_some((from, len)),
            };
            if let Some((from, len)) = there {
                let back = Regrouped { had: of.seen.clone(), seen: of.had.clone() };
                s.contents = Rc::new(Contents::Splice {
                    from,
                    len,
                    inner: seen_contents(Rc::new(back), new.contents),
                    outer: s.contents.clone(),
                });
                return Some(());
            }
            for k in 0..constant(n).filter(|n| *n <= MAX_PARTS)? {
                let at = Index::At(k).plus(first);
                self.put_back(s, from, of, at, &self.element(&new, Index::At(k)));
            }
            return Some(());
        }
        let (at, rest) = match path.split_first()? {
            (Step::Elem(at), rest) => (*at, rest),
            (Step::Cursor(c), []) => match (c.view, &new) {
                (None, _) => (Index::of(c.at), &[][..]),
                (Some(view), Value::Word(new, _)) => {
                    for (at, one) in self.scattered(&row, c.at, view, *new)? {
                        self.put_back(s, from, of, at, &one);
                    }
                    return Some(());
                }
                _ => return None,
            },
            _ => return None,
        };
        let mut one = self.force(&self.element(&row, at));
        update(self, &mut one, rest, new).ok()?;
        self.put_back(s, from, of, at, &one);
        Some(())
    }

    /// Put an element that was seen in a sequence back into it.
    fn put_back(&self, s: &mut Seq, from: Var, of: &Regrouped, at: Index, new: &Value) {
        let (had, seen) = (of.had.count, of.seen.count);
        let old = |v: &Value| self.converted(v, &of.seen.part, &of.had.part);
        let new: Vec<Value> = self.take_apart(new, &of.seen).iter().map(old).collect();
        let together = |parts: Vec<Value>| self.put_together(&of.had, &mut parts.into_iter());
        if seen >= had {
            let at = at.times(seen / had).plus(from);
            for (k, parts) in new.chunks(had as usize).enumerate() {
                let at = at.plus(usize_word(k as u64));
                set_element(Rc::make_mut(&mut s.contents), at, together(parts.to_vec()));
            }
            return;
        }
        let (at, which) = at.divided(had / seen);
        let at = at.plus(from);
        let parts = self.take_apart(&self.element(s, at), &of.had).into_iter().enumerate();
        let parts = parts.map(|(k, old)| {
            let (group, part) = (k as u64 / seen, k % seen as usize);
            self.select(smt::eq_const(which.word(), group.into()), &new[part], &old)
        });
        let one = together(parts.collect());
        set_element(Rc::make_mut(&mut s.contents), at, one);
    }

    /// A value as one of another type with the same bytes. `None` where nothing promises that
    /// they are, or that these are a value of it.
    pub(crate) fn regrouped_value(&self, v: &Value, from: &Ty, to: &Ty) -> Option<Value> {
        let (had, seen) = (self.layouts.parts(from)?, self.layouts.parts(to)?);
        match self.layouts.regrouped(&had, &seen).filter(|_| had.count == seen.count) {
            Some(of) => Some(self.seen_element(&of, Index::At(0), None, &|_, _| v.clone())),
            None => self.repacked(v, &had, &seen),
        }
    }

    /// Numbers as others of another size, out of the bytes that they are in memory.
    fn repacked(&self, v: &Value, had: &Parts, seen: &Parts) -> Option<Value> {
        let (have, want) = (plain_width(&had.part)?, plain_width(&seen.part)?);
        let bits = |parts: &Parts, width: u8| parts.count * u64::from(width);
        let same = had.whole && seen.whole && bits(had, have) == bits(seen, want);
        if !same || had.uninit || cfg!(target_endian = "big") {
            return None;
        }
        let all: Option<Vec<Var>> = self.take_apart(v, had).iter().map(|v| self.bits(v)).collect();
        let all = all?;
        let parts: Vec<Var> = match have < want {
            // The first is in the lowest bits.
            true => all
                .chunks((want / have).into())
                .map(|few| {
                    few.iter().rev().fold(smt::word(0, want), |high, low| {
                        smt::bor(smt::shl(high, have.into()), smt::truncate(*low, want))
                    })
                })
                .collect(),
            false => {
                let part = |x: Var, k: u8| smt::truncate(smt::lshr(x, (k * want).into()), want);
                all.iter().flat_map(|x| (0..have / want).map(move |k| part(*x, k))).collect()
            }
        };
        let mut parts = parts.into_iter().map(|x| number(x, &seen.part));
        Some(self.put_together(seen, &mut parts))
    }

    /// The bits of a number.
    fn bits(&self, v: &Value) -> Option<Var> {
        match self.force(v) {
            Value::Word(x, _) => Some(x),
            Value::Float(f) => self.exact_bits(&f),
            _ => None,
        }
    }

    /// A number as one of another type with the same bits, or a value as one of a type that
    /// [mirrors](Layouts::mirrors) its own.
    fn converted(&self, v: &Value, from: &Ty, to: &Ty) -> Value {
        let (from, to) = (&self.layouts.bare(from), &self.layouts.bare(to));
        if from == to {
            return v.clone();
        }
        match (self.layouts.made_of(from), self.layouts.made_of(to)) {
            (Made::Fields(a), Made::Fields(b)) => {
                let v = self.force(v);
                let one = |(i, (a, b)): (u32, (&Field, &Field))| {
                    self.converted(&self.part(&v, Step::Field(i)), &a.ty, &b.ty)
                };
                let fields = (0..).zip(a.fields.iter().zip(&b.fields)).map(one).collect();
                return Value::Record(b, fields);
            }
            (Made::Array(a, n), Made::Array(b, _)) => {
                let v = self.force(v);
                let one = |k| self.part(&v, Step::Elem(Index::At(k)));
                return Value::array(
                    b.clone(),
                    (0..n).map(|k| self.converted(&one(k), &a, &b)).collect(),
                );
            }
            _ => {}
        }
        self.bits(v).map_or(Value::Unknown, |x| number(x, to))
    }

    /// The parts that a value begins with, each as it is there.
    fn take_apart(&self, v: &Value, parts: &Parts) -> Vec<Value> {
        if parts.is_solid() {
            return vec![v.clone()];
        }
        let mut out = Vec::new();
        self.gather(v, &parts.of, parts.count as usize, &mut out);
        out
    }

    fn gather(&self, v: &Value, ty: &Ty, most: usize, out: &mut Vec<Value>) {
        if out.len() == most {
            return;
        }
        match self.layouts.made_of(&self.layouts.bare(ty)) {
            Made::Nothing(_) => {}
            Made::Part => out.push(v.clone()),
            Made::Fields(def) => {
                let v = self.force(v);
                for (i, f) in def.fields.iter().enumerate() {
                    self.gather(&self.part(&v, Step::Field(i as u32)), &f.ty, most, out);
                }
            }
            Made::Array(elem, n) => {
                let v = self.force(v);
                for k in 0..n {
                    self.gather(&self.part(&v, Step::Elem(Index::At(k))), &elem, most, out);
                }
            }
        }
    }

    /// A value with these parts.
    fn put_together(&self, of: &Parts, parts: &mut dyn Iterator<Item = Value>) -> Value {
        match of.is_solid() {
            true => parts.next().unwrap_or(Value::Unknown),
            false => self.build(&of.of, parts),
        }
    }

    fn build(&self, ty: &Ty, parts: &mut dyn Iterator<Item = Value>) -> Value {
        match self.layouts.made_of(&self.layouts.bare(ty)) {
            Made::Nothing(def) => Value::Record(def, Vec::new()),
            Made::Part => parts.next().unwrap_or(Value::Unknown),
            Made::Fields(def) => {
                let fields = def.fields.iter().map(|f| self.build(&f.ty, parts)).collect();
                Value::Record(def, fields)
            }
            Made::Array(elem, n) => {
                let all = (0..n).map(|_| self.build(&elem, parts)).collect();
                Value::array(elem, all)
            }
        }
    }

    /// Put other parts where those are that a value begins with.
    fn replace_parts(&self, v: &mut Value, ty: &Ty, parts: &mut Left) -> Option<()> {
        if parts.peek().is_none() {
            return Some(());
        }
        let made = self.layouts.made_of(&self.layouts.bare(ty));
        if matches!(v, Value::Lazy(_)) && !matches!(made, Made::Part) {
            *v = self.force(v);
        }
        match (made, v) {
            (Made::Nothing(_), _) => Some(()),
            (Made::Part, v) => {
                *v = parts.next()?;
                Some(())
            }
            (Made::Fields(def), Value::Record(_, vs)) if vs.len() == def.fields.len() => {
                let mut all = vs.iter_mut().zip(&def.fields);
                all.try_for_each(|(v, f)| self.replace_parts(v, &f.ty, parts))
            }
            (Made::Array(elem, n), Value::Seq(s)) => {
                s.text = Text::No;
                (0..n).map(Index::At).try_for_each(|k| {
                    let mut one = self.element(s, k);
                    self.replace_parts(&mut one, &elem, parts)?;
                    set_element(Rc::make_mut(&mut s.contents), k, one);
                    Some(())
                })
            }
            _ => None,
        }
    }
}

/// The parts that are not put anywhere yet.
type Left = std::iter::Peekable<std::vec::IntoIter<Value>>;

/// The elements that are seen in those of another sequence.
fn seen_contents(of: Rc<Regrouped>, inner: Rc<Contents>) -> Rc<Contents> {
    Rc::new(Contents::Base { rest: Rest::Seen(of, inner), writes: Vec::new() })
}

/// The array that is seen when a value is taken apart.
fn row_of(parts: &Parts) -> Parts {
    let of = Ty::Array(Box::new(parts.part.clone()), parts.count);
    Parts { of, whole: true, ..parts.clone() }
}
