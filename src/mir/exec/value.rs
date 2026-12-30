//! The values a program computes, and the places they live in.
//!
//! A value is a tree with the shape of its type. Copying, overwriting, forgetting
//! and merging a value are each one recursion over that tree, so no part of an
//! aggregate can be left behind by an operation that did not know about it.

use crate::mir::exec::cells::Home;
use crate::mir::exec::float::Float;
use crate::mir::exec::layout::{EnumDef, RecordDef};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::sight::Regrouped;
use crate::mir::exec::symbols::Symbols;
use crate::mir::parse::{Int, LocalIdx, Num, Ty};
use crate::smt::{self, Pred, Var};
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

/// A value, or as much of one as is known.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Value {
    /// Nothing is known about it. Every operation on it is refused, never guessed.
    Unknown,
    Word(Var, Int),
    Float(Float),
    Bool(Pred),
    Record(Rc<RecordDef>, Vec<Value>),
    Enum(EnumValue),
    Seq(Seq),
    /// A reference.
    Ref(Target),
    /// A raw pointer. Unlike a reference it can lead to nothing, and two are equal when they
    /// are one address.
    Ptr(Target),
    /// A `Box`, holding what it owns.
    Boxed(Rc<Value>),
    /// What is in a `MaybeUninit`: when it was written, and what it is then. A struct or an array
    /// is not one but its parts are.
    Held(Written, Box<Value>),
    /// A `Box` or a `Vec` that is not the only way to what it owns: a raw pointer leads there,
    /// or a copy that rustc made of it. Like in the program, it is only a pointer then, and
    /// moving it moves nothing of what is there.
    Owned(Target, Owner),
    /// A `Cell` or a `RefCell`, by the place that what it has is in. That is a place of its own,
    /// so whoever has the value has the same cell, and nobody finds in it what was there before.
    Cell(Target),
    /// What borrows from a `RefCell`.
    Guard(Rc<Guard>),
    /// The result of `discriminant(place)`: which variant of this enum it is.
    Tag(Rc<EnumDef>, Var),
    /// A function item, by its printed path. It has no size and no state.
    Fn(Rc<str>),
    /// A closure, by its printed type, with what it captured.
    Closure(Rc<str>, Vec<Value>),
    Iter(Box<Iter>),
    /// A `core::fmt::Arguments`, or one of the arguments in it.
    Message(Rc<Message>),
    /// A `core::fmt::Formatter` that writes to a `String`.
    Sink(Rc<Sink>),
    /// A function, or a value behind a `dyn Tr`, that whoever calls the function gave it, by
    /// the name of the argument. Unlike of an unknown one it is certain that no function of the
    /// crate got lost here.
    Brought(Rc<str>),
    /// An input nothing has looked at yet.
    Lazy(Lazy),
}

/// What owns something on the heap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Owner {
    Box,
    /// A `Vec` or a `String`. The place holds the elements and how many there are, and that
    /// is so for one `Vec` at a time: the one with the last number that the place gave.
    Vec(u32),
    /// A value of a type of which nothing is known, as a type parameter, that `unsafe` code made
    /// a copy of. The place has what is known of it, and is there to tell that both are one: who
    /// drops one of them has dropped the other one too.
    Own,
}

/// Whether something was written: when it certainly was, and when some part of it certainly was
/// not. Where neither holds it is not known.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Written {
    pub(crate) yes: Pred,
    pub(crate) no: Pred,
}

impl Written {
    pub(crate) fn of(yes: Pred) -> Written {
        Written { yes, no: smt::not(yes) }
    }

    pub(crate) fn unsure() -> Written {
        Written { yes: smt::truth(false), no: smt::truth(false) }
    }

    /// Whether both were.
    pub(crate) fn and(self, other: Written) -> Written {
        Written { yes: smt::and(self.yes, other.yes), no: smt::or(self.no, other.no) }
    }

    /// Whether it was, where that is asked only under a condition.
    pub(crate) fn when(self, asked: Pred) -> Written {
        Written { yes: smt::or(smt::not(asked), self.yes), no: smt::and(asked, self.no) }
    }

    pub(crate) fn either(c: Pred, a: Written, b: Written) -> Written {
        let one = |a, b| smt::or(smt::and(c, a), smt::and(smt::not(c), b));
        Written { yes: one(a.yes, b.yes), no: one(a.no, b.no) }
    }

    pub(crate) fn is_certain(self) -> bool {
        smt::truth_of(self.yes) == Some(true)
    }

    pub(crate) fn never(self) -> bool {
        smt::truth_of(self.yes) == Some(false)
    }
}

/// An enum: which variant, and what each variant would hold if it were that one.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct EnumValue {
    pub(crate) def: Rc<EnumDef>,
    /// The position of the variant in `def`, or `None` when it is not known.
    pub(crate) tag: Option<Var>,
    /// Payloads by variant position. A variant that is absent was never written and
    /// is not the value's variant on any path that reaches here.
    pub(crate) payload: BTreeMap<u32, Vec<Value>>,
}

impl EnumValue {
    /// What a method of `Ordering` that takes nothing says of this one.
    pub(crate) fn asked_as_order(&self, method: &str) -> Option<Value> {
        // The variants are `Less`, `Equal`, `Greater`, in that order.
        let (less, equal, greater) = (self.is(0)?, self.is(1)?, self.is(2)?);
        Some(match method {
            "is_lt" => Value::Bool(less),
            "is_eq" => Value::Bool(equal),
            "is_gt" => Value::Bool(greater),
            "is_ge" => Value::Bool(smt::not(less)),
            "is_ne" => Value::Bool(smt::not(equal)),
            "is_le" => Value::Bool(smt::not(greater)),
            "reverse" => Value::ordering(greater, equal),
            _ => return None,
        })
    }

    pub(crate) fn new(def: Rc<EnumDef>, variant: u32, fields: Vec<Value>) -> EnumValue {
        let tag = smt::word(variant.into(), def.tag_width());
        EnumValue { def, tag: Some(tag), payload: BTreeMap::from([(variant, fields)]) }
    }

    /// The condition under which the value is `variant`.
    pub(crate) fn is(&self, variant: u32) -> Option<Pred> {
        self.tag.map(|t| smt::eq_const(t, variant.into()))
    }

    /// False when the tag is one of known variants of which none is `variant`.
    pub(crate) fn admits(&self, variant: u32) -> bool {
        self.is(variant).and_then(smt::truth_of) != Some(false)
    }
}

/// The elements of an array, a slice, a string, a `Vec` or a `String`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Seq {
    pub(crate) elem: Ty,
    pub(crate) len: Var,
    /// True for a `Vec` or a `String`, whose length a write can change.
    pub(crate) growable: bool,
    /// How many elements fit where these are, for a `Vec` or a `String` of which that matters.
    pub(crate) room: Option<Var>,
    pub(crate) text: Text,
    pub(crate) contents: Rc<Contents>,
}

/// Whether a sequence of bytes is certainly UTF-8, which it is as long as it is a `str` or a
/// `String`. What nobody says it of may be as well.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Text {
    No,
    Utf8,
    /// This literal, for a message that quotes it.
    Is(Rc<str>),
}

impl Seq {
    /// The elements at these places, where each is known by itself.
    pub(crate) fn written(&self, at: Range<u64>) -> Option<Vec<Value>> {
        at.map(|i| self.contents.written(Index::At(i)).cloned()).collect()
    }

    /// What this is a part of, if it is, and where in that it begins. Asked about as `from..from +
    /// len` of the whole, an element is at the number that is asked about, and not at the sum of
    /// that and `from`. What there is behind the end of the part is not in this whole.
    pub(crate) fn whole(&self) -> Option<(Var, Seq)> {
        let Contents::From(from, of) = &*self.contents else { return None };
        let len = smt::add(*from, self.len);
        Some((*from, Seq { contents: of.clone(), len, ..self.clone() }))
    }

    /// The same bytes, which are UTF-8 because they are a `str` or a `String` now.
    pub(crate) fn into_text(self) -> Seq {
        match self.text {
            Text::No => Seq { text: Text::Utf8, ..self },
            _ => self,
        }
    }

    pub(crate) fn is_text(&self) -> bool {
        self.text != Text::No
    }

    /// As many of one value as there should be.
    pub(crate) fn filled(elem: Ty, len: Var, with: Value) -> Seq {
        let rest = Rest::Fill(Box::new(with));
        let contents = Rc::new(Contents::Base { rest, writes: Vec::new() });
        Seq { elem, len, growable: false, room: None, text: Text::No, contents }
    }

    /// Whether an element that was written owns something in a place of its own.
    pub(crate) fn owns(&self) -> bool {
        let plain = matches!(self.elem, Ty::Bool | Ty::Ref { .. } | Ty::Ptr { .. });
        !plain && Num::of(&self.elem).is_none() && self.contents.owns()
    }
}

/// Which element an operation names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Index {
    At(u64),
    Sym(Var),
}

impl Index {
    pub(crate) fn of(v: Var) -> Index {
        constant(v).map_or(Index::Sym(v), Index::At)
    }

    pub(crate) fn word(self) -> Var {
        match self {
            Index::At(k) => smt::word(k.into(), 64),
            Index::Sym(v) => v,
        }
    }

    /// The same one, written the way that it is however it was come by.
    pub(crate) fn tidied(self) -> Index {
        match self {
            Index::Sym(v) => Index::of(smt::tidied(v)),
            at => at,
        }
    }

    pub(crate) fn times(self, by: u64) -> Index {
        match (self, by) {
            (i, 1) => i,
            (Index::At(k), _) => Index::At(k.wrapping_mul(by)),
            (Index::Sym(v), _) => Index::of(smt::mul(v, smt::word(by.into(), 64))),
        }
    }

    /// How often a number goes into it, and what is left.
    pub(crate) fn divided(self, by: u64) -> (Index, Index) {
        match self {
            Index::At(k) => (Index::At(k / by), Index::At(k % by)),
            Index::Sym(v) => {
                let (n, left) = smt::divmod(v, smt::word(by.into(), 64));
                (Index::of(n), Index::of(left))
            }
        }
    }

    pub(crate) fn minus(self, by: Var) -> Index {
        match (self, constant(by)) {
            (i, Some(0)) => i,
            (Index::At(k), Some(n)) => Index::At(k.wrapping_sub(n)),
            _ => Index::of(smt::sub(self.word(), by)),
        }
    }

    pub(crate) fn plus(self, by: Var) -> Index {
        match (self, constant(by)) {
            (i, Some(0)) => i,
            (Index::At(k), Some(n)) => Index::At(k.wrapping_add(n)),
            _ => Index::of(smt::add(self.word(), by)),
        }
    }
}

/// What a sequence holds, as the history of how it came to hold it.
///
/// One history can be in another more than once: what was inserted into is in front of what was
/// inserted and behind it. Written out it would be twice as long with every step, so nothing here
/// goes into the same one twice, and a write goes on top of what has two sides and not into both.
#[derive(Clone, Debug)]
pub(crate) enum Contents {
    /// The elements written, newest last, over what the rest of them hold.
    Base { rest: Rest, writes: Vec<(Index, Value)> },
    /// The first when the condition holds, the second when it does not.
    Either(Pred, Rc<Contents>, Rc<Contents>),
    /// The elements of another sequence, from this one on.
    From(Var, Rc<Contents>),
    /// Those of another one the other way round, from this one down to the first.
    Back(Var, Rc<Contents>),
    /// The elements of `outer`, with `len` of them, from `from` on, taken from `inner`.
    Splice { from: Var, len: Var, inner: Rc<Contents>, outer: Rc<Contents> },
    /// Those of another one, which were written.
    Sure(Rc<Contents>),
}

/// What was compared by now of two histories, and is the same.
type Compared = BTreeSet<(*const Contents, *const Contents)>;

impl PartialEq for Contents {
    fn eq(&self, other: &Contents) -> bool {
        std::ptr::eq(self, other) || self.is_same(other, &mut Compared::new())
    }
}

impl Contents {
    fn is_same(&self, other: &Contents, compared: &mut Compared) -> bool {
        let alike = match (self, other) {
            (Contents::Base { rest: r, writes: w }, Contents::Base { rest: s, writes: x }) => {
                w == x
                    && match (r, s) {
                        (Rest::Over(_), Rest::Over(_)) => true,
                        (Rest::Seen(of, _), Rest::Seen(as_, _)) => of == as_,
                        _ => return r == s,
                    }
            }
            (Contents::Either(c, ..), Contents::Either(d, ..)) => c == d,
            (Contents::From(x, _), Contents::From(y, _))
            | (Contents::Back(x, _), Contents::Back(y, _)) => x == y,
            (Contents::Sure(_), Contents::Sure(_)) => true,
            (
                Contents::Splice { from, len, .. },
                Contents::Splice { from: also_from, len: also, .. },
            ) => from == also_from && len == also,
            _ => false,
        };
        alike
            && self.made_of().iter().flatten().zip(other.made_of().iter().flatten()).all(
                |(a, b)| {
                    // One that is not the same ends all of it, so what was compared before is.
                    Rc::ptr_eq(a, b)
                        || !compared.insert((Rc::as_ptr(a), Rc::as_ptr(b)))
                        || a.is_same(b, compared)
                },
            )
    }

    /// Those that this one is made of.
    fn made_of(&self) -> [Option<&Rc<Contents>>; 2] {
        match self {
            Contents::Base { rest: Rest::Seen(_, c) | Rest::Over(c), .. } => [Some(c), None],
            Contents::Base { .. } => [None, None],
            Contents::Either(_, a, b) => [Some(a), Some(b)],
            Contents::From(_, c) | Contents::Back(_, c) | Contents::Sure(c) => [Some(c), None],
            Contents::Splice { inner, outer, .. } => [Some(inner), Some(outer)],
        }
    }

    /// Whether something is so of this one or of one that it is made of. Each is asked once.
    /// `None` is for asking those that it is made of.
    pub(crate) fn has(&self, is: &mut dyn FnMut(&Contents) -> Option<bool>) -> bool {
        let mut asked = BTreeSet::new();
        let mut open = vec![self];
        while let Some(c) = open.pop() {
            match is(c) {
                Some(true) => return true,
                Some(false) => {}
                None => {
                    let new = c.made_of().into_iter().flatten();
                    open.extend(new.filter(|c| asked.insert(Rc::as_ptr(c))).map(|c| &**c));
                }
            }
        }
        false
    }

    fn owns(&self) -> bool {
        self.has(&mut |c| {
            let Contents::Base { rest, writes } = c else { return None };
            let rest = matches!(rest, Rest::Fill(v) if v.owns());
            (rest || writes.iter().any(|(_, v)| v.owns())).then_some(true)
        })
    }

    /// Whether nothing in it was left as nobody wrote it.
    pub(crate) fn is_known(&self) -> bool {
        !self.has(&mut |c| match c {
            Contents::Base { rest, writes } => {
                let rest = match rest {
                    Rest::Unknown => true,
                    Rest::Fill(v) => **v == Value::Unknown,
                    _ => false,
                };
                (rest || writes.iter().any(|(_, v)| *v == Value::Unknown)).then_some(true)
            }
            Contents::Sure(_) => Some(false),
            _ => None,
        })
    }

    /// What was written at an index, where nothing that came after can be there too.
    pub(crate) fn written(&self, at: Index) -> Option<&Value> {
        let Contents::Base { writes, .. } = self else { return None };
        let apart = |i: &Index| matches!((i, at), (Index::At(_), Index::At(_))) && *i != at;
        writes.iter().rev().find(|(i, _)| !apart(i)).filter(|(i, _)| *i == at).map(|(_, v)| v)
    }

    /// The same with each element that was written changed.
    pub(crate) fn map(self: &Rc<Self>, f: &mut dyn FnMut(&Value) -> Value) -> Rc<Self> {
        self.map_once(f, &mut BTreeMap::new())
    }

    fn map_once(
        self: &Rc<Self>,
        f: &mut dyn FnMut(&Value) -> Value,
        mapped: &mut BTreeMap<*const Contents, Rc<Self>>,
    ) -> Rc<Self> {
        if let Some(c) = mapped.get(&Rc::as_ptr(self)) {
            return c.clone();
        }
        let new = match &**self {
            Contents::Base { rest, writes } => Contents::Base {
                rest: match rest {
                    Rest::Fill(v) => Rest::Fill(Box::new(f(v))),
                    Rest::Seen(of, c) => Rest::Seen(of.clone(), c.map_once(f, mapped)),
                    Rest::Over(c) => Rest::Over(c.map_once(f, mapped)),
                    rest => rest.clone(),
                },
                writes: writes.iter().map(|(i, v)| (*i, f(v))).collect(),
            },
            Contents::Either(c, a, b) => {
                Contents::Either(*c, a.map_once(f, mapped), b.map_once(f, mapped))
            }
            Contents::From(by, c) => Contents::From(*by, c.map_once(f, mapped)),
            Contents::Back(last, c) => Contents::Back(*last, c.map_once(f, mapped)),
            Contents::Sure(c) => Contents::Sure(c.map_once(f, mapped)),
            Contents::Splice { from, len, inner, outer } => Contents::Splice {
                from: *from,
                len: *len,
                inner: inner.map_once(f, mapped),
                outer: outer.map_once(f, mapped),
            },
        };
        let new = Rc::new(new);
        mapped.insert(Rc::as_ptr(self), new.clone());
        new
    }
}

/// The elements of a sequence nothing has written.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Rest {
    Unknown,
    /// There are none: every element that the sequence has was written.
    Nothing,
    /// An input's own. Every element of an origin is read from one table, so two
    /// reads of one index agree.
    Origin(u32),
    /// `[value; n]`
    Fill(Box<Value>),
    /// The items of an iterator, each worked out when it is read.
    Each(Rc<Each>),
    /// Those that are seen in the elements of another sequence.
    Seen(Rc<Regrouped>, Rc<Contents>),
    /// Those of another one.
    Over(Rc<Contents>),
}

/// What was collected, and the memory that its closures read.
#[derive(Clone, Debug)]
pub(crate) struct Each {
    pub(crate) items: Iter,
    pub(crate) mem: Memory,
}

impl PartialEq for Each {
    fn eq(&self, other: &Each) -> bool {
        self.items == other.items && self.mem.is(&other.mem)
    }
}

/// A `Ref` or a `RefMut`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Guard {
    /// The content of the `RefCell` that it is of.
    pub(crate) cell: Target,
    /// What it leads to.
    pub(crate) value: Target,
    pub(crate) mutable: bool,
}

/// A local of one call. Each call gets a number of its own, so a recursive call's
/// `_1` is a different place from its caller's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Slot {
    Local {
        call: u32,
        local: LocalIdx,
    },
    /// Storage the program was handed a reference to, or that lives as long as it
    /// does: what an argument points at, a string literal, a promoted constant.
    Outside(u32),
    /// What a [`Value::Owned`] owns. It is there until it is freed.
    Heap(u32),
    /// An address that nothing is at, by the number that the run gave it: null, for one.
    Nowhere(u32),
    /// The number of steps that were taken by now. Nothing leads there.
    Steps,
    /// What is in a [`Value::Cell`].
    Cell(u32),
    /// How many `Ref`s of the cell with this number the function has, or [`u64::MAX`] for a
    /// `RefMut`. Nothing leads there.
    Lent(u32),
}

/// One step from a value to a part of it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Step {
    Field(u32),
    /// The payload of a variant, by position. A [`Step::Field`] follows.
    Payload(u32),
    Elem(Index),
    /// So many elements from one on, and whether they are a `str`: they begin and end between
    /// two characters of a text then.
    Window(Var, Var, bool),
    /// What a `Box` owns.
    Unbox,
    /// The same address, read as another type. Nothing can be read or written there,
    /// but it is still an address.
    Recast,
    /// The same place, of which it was shown that something is written there: what is in a
    /// `MaybeUninit`.
    Written,
    /// The same bytes, looked at as another type: by the number of a [`Sight`].
    ///
    /// [`Sight`]: crate::mir::exec::sight::Sight
    Seen(u32),
    /// The last step to where a raw pointer leads that is counted from the first element of a
    /// sequence, or from a single value.
    Cursor(Cursor),
}

impl Step {
    /// So many elements of a sequence from one on.
    pub(crate) fn window(from: Var, len: Var) -> Step {
        Step::Window(from, len, false)
    }

    /// A part of a text that is one as well.
    pub(crate) fn cut(from: Var, len: Var) -> Step {
        Step::Window(from, len, true)
    }
}

/// Where a raw pointer is in a sequence.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Cursor {
    /// How much is in front of it: elements, or the units of `view`.
    pub(crate) at: Var,
    /// The first element and the number of those that it was made to reach, where these are
    /// not all there are.
    pub(crate) within: Option<(Var, Var)>,
    /// What is read there, where that is not an element.
    pub(crate) view: Option<View>,
    /// Whether it was only moved to places in the sequence, or right behind the last one.
    pub(crate) strict: bool,
    /// Whether it is in front of a single value, which is as good as a sequence of one.
    pub(crate) one: bool,
}

/// An integer that is read out of others, from the bytes that they are in memory.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct View {
    pub(crate) int: Int,
    /// The bytes in a unit, which is a part of an element and of what is read.
    pub(crate) unit: u8,
    /// The bytes in an element.
    pub(crate) elem: u8,
}

impl View {
    /// How many units an element has.
    pub(crate) fn per_elem(self) -> u8 {
        self.elem / self.unit
    }

    /// How many units are read.
    pub(crate) fn units(self) -> u8 {
        self.int.width() / 8 / self.unit
    }
}

impl Cursor {
    /// To one element among all that there are.
    pub(crate) fn to(at: Var) -> Cursor {
        Cursor { at, within: None, view: None, strict: true, one: false }
    }

    /// To a value that is not in a sequence.
    pub(crate) fn single() -> Cursor {
        Cursor { one: true, ..Cursor::to(smt::word(0, 64)) }
    }

    /// Whichever of two that are in one sequence. `None` when they do not read alike.
    fn either(c: Pred, a: Cursor, b: Cursor) -> Option<Cursor> {
        let word = |x: Var, y: Var| if x == y { x } else { smt::ite(c, x, y) };
        let within = match (a.within, b.within) {
            (Some((x, n)), Some((y, m))) => Some((word(x, y), word(n, m))),
            // The one that can go anywhere is held to what the other one can reach.
            (one, other) => one.or(other),
        };
        (a.view == b.view && a.one == b.one).then(|| Cursor {
            at: word(a.at, b.at),
            within,
            strict: a.strict && b.strict,
            ..a
        })
    }
}

/// Whether something may be written where a raw pointer leads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Grant {
    Write,
    /// It is not known.
    Unsure,
    /// It was made of a `&`, and there is no cell there.
    Read,
}

/// A place in memory.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Loc {
    pub(crate) slot: Slot,
    pub(crate) path: Vec<Step>,
    /// What the raw pointer that led here allows, if there was one.
    pub(crate) grant: Grant,
}

impl Loc {
    pub(crate) fn slot(slot: Slot) -> Loc {
        Loc { slot, path: Vec::new(), grant: Grant::Write }
    }

    /// The place that the first steps of its path lead to.
    pub(crate) fn before(&self, steps: usize) -> Loc {
        Loc { path: self.path[..steps].to_vec(), ..*self }
    }

    /// The same place, however it was reached.
    pub(crate) fn plain(&self) -> Loc {
        let path = self.path.iter().filter(|s| **s != Step::Written).copied().collect();
        Loc { path, grant: Grant::Write, ..*self }
    }

    /// The same place, of which it was shown that something is written there.
    pub(crate) fn as_written(&self) -> Loc {
        let in_a_row = matches!(
            self.path.last(),
            Some(Step::Window(..) | Step::Elem(_) | Step::Cursor(Cursor { one: false, .. }))
        );
        let at = self.path.len() - usize::from(in_a_row);
        if self.path[..at].last() == Some(&Step::Written) {
            return self.clone();
        }
        let mut path = self.path.clone();
        path.insert(at, Step::Written);
        Loc { path, ..*self }
    }

    /// This place's part one step in. An element of a window is an element of the
    /// sequence the window looks at, so a window is never followed by an element.
    pub(crate) fn step(&self, step: Step) -> Loc {
        let mut path = self.path.clone();
        match (path.last().copied(), step) {
            (Some(Step::Window(from, ..)), Step::Elem(i)) => {
                path.pop();
                path.push(Step::Elem(i.plus(from)));
            }
            (Some(Step::Window(outer, ..)), Step::Window(from, len, text)) => {
                path.pop();
                path.push(Step::Window(Index::of(from).plus(outer).word(), len, text));
            }
            _ => path.push(step),
        }
        Loc { path, ..*self }
    }

    /// Whether a pointer that leads here is certainly nothing but an address.
    pub(crate) fn is_thin(&self) -> bool {
        matches!(self.path.last(), Some(Step::Cursor(_) | Step::Elem(_)))
            || matches!(self.slot, Slot::Nowhere(_))
    }

    /// The sequence that a raw pointer to this place is in, and where it is there. `None`
    /// when the place is not one of many.
    pub(crate) fn cursor(&self) -> Option<(Loc, Cursor)> {
        let last = self.path.last()?;
        let cursor = match last {
            Step::Cursor(c) => *c,
            Step::Elem(i) => {
                Cursor { within: Some((i.word(), smt::word(1, 64))), ..Cursor::to(i.word()) }
            }
            _ => return None,
        };
        Some((self.before(self.path.len() - 1), cursor))
    }

    /// The sequence that this is a part of, where it begins there, how long it is, and whether
    /// it is a text.
    pub(crate) fn window(&self) -> Option<(Loc, Var, Var, bool)> {
        let Some(Step::Window(from, len, text)) = self.path.last() else { return None };
        Some((self.before(self.path.len() - 1), *from, *len, *text))
    }

    /// The place that a raw pointer to here points at.
    pub(crate) fn landed(&self) -> Loc {
        match self.path.last() {
            Some(Step::Cursor(c)) if c.view.is_none() => {
                let of = self.before(self.path.len() - 1);
                if c.one { of } else { of.step(Step::Elem(Index::of(c.at))) }
            }
            _ => self.clone(),
        }
    }
}

/// Where a reference points.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Target {
    At(Loc),
    Either(Pred, Rc<Target>, Rc<Target>),
}

impl Target {
    /// Whichever of two. Two pointers into one sequence are one that is at either place, so
    /// that a pointer which a loop moves stays one.
    pub(crate) fn either(c: Pred, a: Target, b: Target) -> Target {
        if a == b {
            return a;
        }
        if let (Target::At(x), Target::At(y)) = (&a, &b) {
            if let (Some((of, i)), Some((same, j))) = (x.cursor(), y.cursor()) {
                if let Some(both) = Cursor::either(c, i, j).filter(|_| of == same) {
                    return Target::At(of.step(Step::Cursor(both)));
                }
            }
        }
        Target::one_of(c, a, b)
    }

    /// Whichever of two, where no place is one of them twice. Otherwise one that many paths have
    /// in common would be there once for every way to come together, and it doubles with each.
    pub(crate) fn one_of(c: Pred, a: Target, b: Target) -> Target {
        let both = Target::Either(c, Rc::new(a), Rc::new(b));
        let mut cases = both.cases();
        if cases.len() == both.places() {
            return both;
        }
        let Some((_, last)) = cases.pop() else { return both.clone() };
        let mut one = Target::At(last.clone());
        for (case, loc) in cases.into_iter().rev() {
            one = Target::Either(case, Rc::new(Target::At(loc.clone())), Rc::new(one));
        }
        one
    }

    /// Whichever of two that references lead to. Two parts of one sequence are one part of it,
    /// from the one place or from the other, or a slice that is cut again and again would be
    /// another one for every way there was to cut it.
    pub(crate) fn which(c: Pred, a: Target, b: Target) -> Target {
        if let (Target::At(x), Target::At(y)) = (&a, &b) {
            if let Some((of, from, len, text)) = x.window() {
                if let Some((_, start, n, also)) = y.window().filter(|w| w.0 == of) {
                    let word = |x: Var, y: Var| if x == y { x } else { smt::ite(c, x, y) };
                    let part = Step::Window(word(from, start), word(len, n), text && also);
                    return Target::At(of.step(part));
                }
            }
        }
        if a == b { a } else { Target::one_of(c, a, b) }
    }

    /// Without the addresses that nothing is at. Whoever looks through a pointer has shown, or
    /// reported, that it is at none of them: see [`Machine::reach`].
    ///
    /// [`Machine::reach`]: crate::mir::exec::machine::Machine::reach
    pub(crate) fn there(&self) -> &Target {
        match self {
            Target::Either(_, a, b) if b.is_nowhere() => a.there(),
            Target::Either(_, a, b) if a.is_nowhere() => b.there(),
            t => t,
        }
    }

    fn is_nowhere(&self) -> bool {
        match self {
            Target::At(loc) => matches!(loc.slot, Slot::Nowhere(_)),
            Target::Either(_, a, b) => a.is_nowhere() && b.is_nowhere(),
        }
    }

    /// Each place that this can be, with the condition that it is the one.
    pub(crate) fn cases(&self) -> Vec<(Pred, &Loc)> {
        let mut all = Vec::new();
        self.cases_when(smt::truth(true), &mut all);
        all
    }

    fn cases_when<'t>(&'t self, when: Pred, all: &mut Vec<(Pred, &'t Loc)>) {
        match self {
            Target::At(loc) => match all.iter_mut().find(|(_, at)| *at == loc) {
                Some((case, _)) => *case = smt::or(*case, when),
                None => all.push((when, loc)),
            },
            Target::Either(c, a, b) => {
                a.cases_when(smt::and(when, *c), all);
                b.cases_when(smt::and(when, smt::not(*c)), all);
            }
        }
    }

    /// The same without the addresses that nothing is at, as [`Self::there`].
    pub(crate) fn cases_there(&self) -> Vec<(Pred, &Loc)> {
        match self.there() {
            Target::At(loc) => vec![(smt::truth(true), loc)],
            Target::Either(c, a, b) => {
                let when = |c: Pred, all: Vec<_>| {
                    all.into_iter().map(move |(p, l): (Pred, _)| (smt::and(c, p), l))
                };
                when(*c, a.cases_there()).chain(when(smt::not(*c), b.cases_there())).collect()
            }
        }
    }

    /// How many places it can lead to.
    pub(crate) fn places(&self) -> usize {
        match self {
            Target::At(_) => 1,
            Target::Either(_, a, b) => a.places() + b.places(),
        }
    }

    /// Whether it is certainly a part of a sequence, by its first element and its length.
    pub(crate) fn is_window(&self) -> bool {
        matches!(self, Target::At(loc) if matches!(loc.path.last(), Some(Step::Window(..))))
    }

    /// Any place in the sequence that this one is in. `None` when it is in none.
    pub(crate) fn moved_to(&self, any: impl FnOnce() -> Var) -> Option<Target> {
        let Target::At(loc) = self else { return None };
        let (of, c) = loc.cursor()?;
        Some(Target::At(of.step(Step::Cursor(Cursor { at: any(), ..c }))))
    }

    /// Whether another one is in the same sequence, and reads alike there.
    pub(crate) fn covers(&self, other: &Target) -> bool {
        let (Target::At(any), Target::At(now)) = (self, other) else { return self == other };
        match (any.cursor(), now.cursor()) {
            (Some((of, c)), Some((same, now))) => {
                let alike = c.view == now.view && c.within == now.within && c.one == now.one;
                of == same && alike && (now.strict || !c.strict)
            }
            _ => any == now,
        }
    }

    /// The raw pointer that is some values behind this one, which only a cursor can be.
    pub(crate) fn nth(&self, k: u64) -> Target {
        if k == 0 {
            return self.clone();
        }
        self.map(&mut |loc| match loc.cursor() {
            Some((of, c)) => {
                let units = c.view.map_or(1, |v| u64::from(v.units()));
                let at = smt::add(c.at, smt::word((k * units).into(), 64));
                Target::At(of.step(Step::Cursor(Cursor { at, ..c })))
            }
            None => Target::At(loc.clone()),
        })
    }

    /// The same place, reached in a way that allows what is said here.
    pub(crate) fn granted(&self, grant: Grant) -> Target {
        self.map(&mut |loc| Target::At(Loc { grant, ..loc.clone() }))
    }

    /// The place that a raw pointer to here points at.
    pub(crate) fn landed(&self) -> Target {
        self.map(&mut |loc| Target::At(loc.landed()))
    }

    /// The same for each place that this can be.
    pub(crate) fn map(&self, f: &mut dyn FnMut(&Loc) -> Target) -> Target {
        match self {
            Target::At(loc) => f(loc),
            Target::Either(c, a, b) => Target::Either(*c, Rc::new(a.map(f)), Rc::new(b.map(f))),
        }
    }

    /// The same place, before it was shown that something is written there.
    pub(crate) fn unsure(&self) -> Target {
        self.map(&mut |loc| Target::At(Loc { grant: loc.grant, ..loc.plain() }))
    }

    /// Each place that this can be.
    pub(crate) fn each<'t>(&'t self, f: &mut dyn FnMut(&'t Loc)) {
        match self {
            Target::At(loc) => f(loc),
            Target::Either(_, a, b) => {
                a.each(f);
                b.each(f);
            }
        }
    }

    /// The place a path leads to from what an owner owns.
    pub(crate) fn inside(&self, owner: Owner, path: &[Step]) -> Option<Target> {
        let path = match (owner, path.split_first()) {
            (Owner::Box, Some((Step::Unbox, rest))) => rest,
            (Owner::Box, _) => return None,
            (Owner::Vec(_), _) | (Owner::Own, None) => path,
            (Owner::Own, _) => return None,
        };
        Some(self.map(&mut |loc| {
            let mut loc = loc.clone();
            for step in path {
                loc = loc.step(*step);
            }
            Target::At(loc)
        }))
    }

    /// Whether it is where a box is, and not a place that what it owns has of its own.
    pub(crate) fn is_owned(&self) -> bool {
        let mut owned = true;
        self.each(&mut |loc| owned &= loc.path.last() == Some(&Step::Unbox));
        owned
    }

    /// How many times its address was cast to another pointee.
    pub(crate) fn casts(&self) -> usize {
        match self {
            Target::At(loc) => {
                loc.path.iter().rev().take_while(|s| matches!(s, Step::Recast)).count()
            }
            Target::Either(_, a, b) => a.casts().max(b.casts()),
        }
    }

    /// The place before its address was cast to another pointee.
    pub(crate) fn uncast(&self) -> Target {
        match self {
            Target::At(loc) => {
                let mut loc = loc.clone();
                while loc.path.last() == Some(&Step::Recast) {
                    loc.path.pop();
                }
                Target::At(loc)
            }
            Target::Either(c, a, b) => Target::Either(*c, Rc::new(a.uncast()), Rc::new(b.uncast())),
        }
    }

    pub(crate) fn step(&self, step: Step) -> Target {
        match self {
            Target::At(loc) => Target::At(loc.step(step)),
            Target::Either(c, a, b) => {
                Target::Either(*c, Rc::new(a.step(step)), Rc::new(b.step(step)))
            }
        }
    }
}

/// An iterator from `core`, as the adapters it was built from.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Iter {
    /// `slice::Iter`, or `array::IntoIter` when `owned` holds the array itself. The
    /// elements left are `front..len - back`.
    Elements {
        of: Elements,
        len: Var,
        front: Var,
        back: Var,
    },
    /// `ops::Range` or `ops::RangeInclusive`, as the record it is.
    Range(Value),
    Chars(Chars),
    Pieces(Pieces),
    /// `&mut I`: the iterator at a place, and what is not asked for stays there.
    At(Target),
    Copied(Box<Iter>),
    Enumerate(Box<Iter>, Var),
    Rev(Box<Iter>),
    Skip(Box<Iter>, Var),
    Take(Box<Iter>, Var),
    /// The step, and whether the first element is still to come.
    StepBy(Box<Iter>, u64, Pred),
    Map(Box<Iter>, Value),
    /// And whether both are known to be over as many elements of slices, so that they are at their
    /// end together from either side.
    Zip(Box<Iter>, Box<Iter>, bool),
    Chain(Box<Iter>, Box<Iter>),
    Filter(Box<Iter>, Value),
    FilterMap(Box<Iter>, Value),
    /// These two with whether an item has failed the test already.
    TakeWhile(Box<Iter>, Value, Pred),
    SkipWhile(Box<Iter>, Value, Pred),
    /// The positions in front of one, and those from one on, dropped items included. Only
    /// where a `take_while` or a `skip_while` ended is known like this.
    Front(Box<Iter>, Var),
    Past(Box<Iter>, Var),
    /// Without those that were dropped, and the position of each that was asked for.
    Kept(Box<Iter>, Picks),
    /// The items still to come, each with the condition under which it is one.
    Queue(Queue),
    /// Stopped by a consumer that quits early, at a place that depends on the input.
    Lost,
}

/// An item with the condition under which it is one.
pub(crate) type Perhaps = (Pred, Value);

/// The items of an iterator that were all worked out at once.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Queue {
    /// Each with whether it is there and was not taken yet.
    pub(crate) items: Vec<Perhaps>,
    /// What it takes to come to them, where steps are counted and it is known.
    pub(crate) gone: Option<Gone>,
}

/// The steps that it takes to come to the items.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Gone {
    pub(crate) all: Went,
    /// Until each item, from the front.
    pub(crate) with: Vec<Went>,
    /// By now, from either end.
    pub(crate) front: Went,
    pub(crate) back: Went,
    /// The most that it takes for one of those that are gone over. `None` where it takes longer to
    /// ask for them from behind.
    pub(crate) one: Option<u64>,
}

/// How far an iterator went, in 128 bits.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Went {
    pub(crate) steps: Var,
    /// How many items it went over that were given on.
    pub(crate) items: Var,
}

impl Went {
    pub(crate) fn nowhere() -> Went {
        let none = smt::word(0, 128);
        Went { steps: none, items: none }
    }

    /// How far it is from here on.
    pub(crate) fn beyond(self, from: Went) -> Went {
        Went { steps: smt::sub(self.steps, from.steps), items: smt::sub(self.items, from.items) }
    }

    pub(crate) fn or_else(self, some: Pred, other: Went) -> Went {
        Went {
            steps: smt::ite(some, self.steps, other.steps),
            items: smt::ite(some, self.items, other.items),
        }
    }
}

impl Iter {
    /// A `Range` or `RangeInclusive`, as an iterator over a type with a known step, or a
    /// `&mut` to an iterator, which is one itself.
    pub(crate) fn of(v: Value) -> Option<Iter> {
        match v {
            Value::Iter(it) => Some(*it),
            Value::Ref(place) => Some(Iter::At(place)),
            Value::Record(ref def, _)
                if matches!(def.name.as_str(), "std::ops::Range" | "std::ops::RangeInclusive") =>
            {
                // A `char` range steps over the surrogates.
                let int = Int::of(&def.fields[0].ty)?;
                (int != Int::Char).then_some(Iter::Range(v))
            }
            _ => None,
        }
    }

    /// One with no items left.
    pub(crate) fn nothing() -> Iter {
        Iter::Queue(Queue::default())
    }

    /// Whether an item is taken from an iterator that stays in its place.
    pub(crate) fn is_borrowed(&self) -> bool {
        let asks = self.clone().asks_mut().into_iter().flatten().any(|i| i.is_borrowed());
        asks || matches!(self, Iter::At(_))
    }

    /// Whether numbers and not what is in memory say how many items there are at least.
    pub(crate) fn is_counted(&self) -> bool {
        match self {
            Iter::Range(_) | Iter::At(_) => true,
            Iter::Zip(a, b, _) => a.is_counted() && b.is_counted(),
            Iter::Chain(a, b) => a.is_counted() || b.is_counted(),
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Skip(i, _) => {
                i.is_counted()
            }
            Iter::Take(i, _) | Iter::StepBy(i, ..) | Iter::Map(i, _) => i.is_counted(),
            Iter::Elements { .. } | Iter::Chars(_) | Iter::Pieces(_) => false,
            Iter::Queue(_) | Iter::Lost => false,
            Iter::Filter(..) | Iter::FilterMap(..) => false,
            Iter::TakeWhile(..) | Iter::SkipWhile(..) => false,
            Iter::Front(..) | Iter::Past(..) | Iter::Kept(..) => false,
        }
    }

    /// What has to be put back once it is dropped.
    pub(crate) fn each_drained(&self, f: &mut dyn FnMut(&Rc<Left>)) {
        if let Iter::Elements { of: Elements::Drained(_, left), .. } = self {
            f(left);
        }
        for i in self.clone().asks_mut().into_iter().flatten() {
            i.each_drained(f);
        }
    }

    /// Each place that its items are at, or that one of those that it asks is at.
    pub(crate) fn each_target(&self, f: &mut dyn FnMut(&Target)) {
        match self {
            Iter::Elements {
                of: Elements::Borrowed(at) | Elements::Parts { of: at, .. }, ..
            }
            | Iter::Chars(Chars { at, .. })
            | Iter::Pieces(Pieces { at, .. })
            | Iter::At(at) => f(at),
            Iter::Elements { of: Elements::Drained(_, left), .. } => f(&left.at),
            _ => {
                for i in self.clone().asks_mut().into_iter().flatten() {
                    i.each_target(f);
                }
            }
        }
    }

    /// Where the elements are that it gives references to, of each one that it asks.
    pub(crate) fn each_borrowed(&mut self, f: &mut dyn FnMut(&mut Target)) {
        if let Iter::Elements { of: Elements::Borrowed(at), .. } = self {
            f(at);
        }
        for i in self.asks_mut().into_iter().flatten() {
            i.each_borrowed(f);
        }
    }

    /// The function that it calls for an item.
    pub(crate) fn closure_mut(&mut self) -> Option<&mut Value> {
        match self {
            Iter::Map(_, f) | Iter::Filter(_, f) | Iter::FilterMap(_, f) => Some(f),
            Iter::TakeWhile(_, f, _) | Iter::SkipWhile(_, f, _) => Some(f),
            _ => None,
        }
    }

    /// Each function that it calls, or that one of those that it asks does.
    pub(crate) fn functions(&self) -> Vec<Value> {
        let mut it = self.clone();
        let mut all: Vec<Value> = it.closure_mut().map(|f| f.clone()).into_iter().collect();
        if let Iter::Pieces(p) = &it {
            all.push(p.sought.clone());
        }
        for i in it.asks_mut().into_iter().flatten() {
            all.extend(i.functions());
        }
        all
    }

    /// The items that it owns and did not give yet, with when each of them is one, as far as that
    /// is known.
    pub(crate) fn items_left(&self, cx: &Symbols<'_>) -> Vec<(Option<Pred>, Value, Option<Ty>)> {
        let mut all = match self {
            Iter::Elements {
                of: Elements::Owned(s) | Elements::Drained(s, _),
                len,
                front,
                back,
            } => {
                let known = |x: Var| constant(cx.settled(x));
                let end = known(*len).zip(known(*back)).map(|(n, back)| n.saturating_sub(back));
                let left = known(*front)
                    .zip(end)
                    .filter(|(from, to)| to.saturating_sub(*from) <= MAX_LEFT);
                match left {
                    Some((from, to)) => {
                        let one = |i| {
                            (
                                Some(smt::truth(true)),
                                cx.element(s, Index::At(i)),
                                Some(s.elem.clone()),
                            )
                        };
                        (from..to).map(one).collect()
                    }
                    None => vec![(None, Value::Seq(s.clone()), None)],
                }
            }
            Iter::Queue(q) => q.items.iter().map(|(is, v)| (Some(*is), v.clone(), None)).collect(),
            Iter::Lost => vec![(None, Value::Unknown, None)],
            _ => Vec::new(),
        };
        for i in self.clone().asks_mut().into_iter().flatten() {
            all.extend(i.items_left(cx));
        }
        all
    }

    /// The iterators that this one asks.
    pub(crate) fn asks_mut(&mut self) -> [Option<&mut Iter>; 2] {
        match self {
            Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) | Iter::At(_) => [None, None],
            Iter::Pieces(_) | Iter::Queue(_) | Iter::Lost => [None, None],
            Iter::Zip(a, b, _) | Iter::Chain(a, b) => [Some(a), Some(b)],
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Skip(i, _) => {
                [Some(i), None]
            }
            Iter::Take(i, _) | Iter::StepBy(i, ..) | Iter::Map(i, _) => [Some(i), None],
            Iter::Filter(i, _) | Iter::FilterMap(i, _) => [Some(i), None],
            Iter::TakeWhile(i, ..) | Iter::SkipWhile(i, ..) => [Some(i), None],
            Iter::Front(i, _) | Iter::Past(i, _) | Iter::Kept(i, _) => [Some(i), None],
        }
    }
}

/// The most items that are named when an iterator is dropped with them.
const MAX_LEFT: u64 = 16;

/// The characters of a text, or what is left of them: those in the bytes `front..len - back`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Chars {
    /// Where the text is. Nobody writes there as long as this is used.
    pub(crate) at: Target,
    pub(crate) of: Seq,
    pub(crate) front: Var,
    pub(crate) back: Var,
    /// Whether each of them comes with the index where it begins, as `char_indices` gives it.
    pub(crate) placed: bool,
}

/// The parts of a text, or what is left of them: those of the bytes `front..len - back`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Pieces {
    pub(crate) at: Target,
    pub(crate) of: Seq,
    pub(crate) by: Cutter,
    /// The pattern that is between them.
    pub(crate) sought: Value,
    pub(crate) front: Var,
    pub(crate) back: Var,
    /// Whether the last one was given.
    pub(crate) done: Pred,
    /// How many more are given at most, for `splitn`.
    pub(crate) left: Option<Var>,
}

/// What the parts of a text are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cutter {
    /// What is between two matches. Whether what is behind the `last` one is a part even where
    /// it is empty.
    At { last: bool },
    /// The same with the match at its end.
    After,
    /// The same without the end of the line.
    Line,
    /// What is between two matches and not empty.
    Word,
    /// The match itself, and whether it comes with where it is.
    Match { placed: bool },
}

/// Where the item at an index is, for each index that was asked for.
pub(crate) type Picks = Rc<RefCell<Vec<(Index, Var)>>>;

/// What is to be printed.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Message {
    /// The text, with a `{}` for each argument.
    pub(crate) text: String,
    /// Those arguments that something else than the library prints. `None` where they are not
    /// known.
    pub(crate) runs: Option<Vec<Printed>>,
    /// The other arguments, whatever they are printed with. `None` where they are not known, or a
    /// width is.
    pub(crate) by_library: Option<Vec<Printed>>,
    /// What it is made of from the first to the last, where all of that is known.
    pub(crate) pieces: Option<Vec<Piece>>,
}

/// A piece of what is printed.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Piece {
    /// What the library writes for a value.
    Text(Value),
    /// What the `fmt` of a type of the crate writes, asked for no more than `{}` or `{:?}`.
    Run(Printed),
}

/// What there is of a text that a `fmt` writes to.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Sink {
    /// The text so far, where it is known.
    pub(crate) wrote: Option<Seq>,
    /// Whether nothing was asked for but the value: no width and no `#`.
    pub(crate) plain: bool,
    /// Whether something that a `debug_struct` or the like printed gave an error. `None` where
    /// that is not known.
    pub(crate) failed: Option<bool>,
}

impl Message {
    pub(crate) fn text(text: impl Into<String>) -> Value {
        let (runs, by_library) = (Some(Vec::new()), Some(Vec::new()));
        Value::Message(Rc::new(Message { text: text.into(), runs, by_library, pieces: None }))
    }

    /// What it is made of, where only the library prints that.
    pub(crate) fn parts(&self) -> Option<Vec<&Value>> {
        let texts = self.pieces.as_ref()?.iter().map(|piece| match piece {
            Piece::Text(v) => Some(v),
            Piece::Run(_) => None,
        });
        texts.collect()
    }

    /// Whether printing it runs only the library.
    pub(crate) fn is_plain(&self) -> bool {
        self.runs.as_ref().is_some_and(Vec::is_empty)
    }
}

/// A value that is printed by a trait of [`std::fmt`].
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Printed {
    pub(crate) with: Rc<str>,
    pub(crate) ty: Ty,
    /// The reference to it.
    pub(crate) at: Value,
    /// Whether the library writes something right before it. That can fail, and then this is
    /// not printed.
    pub(crate) after_text: bool,
}

/// What an [`Iter::Elements`] walks.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Elements {
    /// A borrowed sequence: an item is a reference to an element.
    Borrowed(Target),
    /// An owned array: an item is the element.
    Owned(Seq),
    /// The same for what is taken out of a `Vec`, which is not known until this is dropped.
    Drained(Seq, Rc<Left>),
    /// The parts of a borrowed sequence of `all` elements: an item is a slice of up to
    /// `size` of them, which starts `step` after the one before.
    Parts { of: Target, all: Var, size: u64, step: u64 },
}

/// What a `Drain` leaves in its `Vec` when it is dropped. Rust says nothing of a `Vec` whose
/// `Drain` never is.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Left {
    pub(crate) at: Target,
    pub(crate) rest: Value,
}

/// An input whose value is made the first time something reads it.
///
/// A type can nest without end (`Option<Box<List>>`), and most of an input is never
/// read, so an input starts as its type. The cell is shared by every copy: all of
/// them are one value.
#[derive(Clone, Debug)]
pub(crate) struct Lazy {
    pub(crate) ty: Ty,
    /// How a counterexample names it.
    pub(crate) label: Rc<str>,
    /// Which element of an input it is in.
    pub(crate) place: Option<Place>,
    pub(crate) by: Maker,
    pub(crate) cell: Rc<OnceCell<(Value, Vec<Pred>)>>,
    /// The two that it is one of, where the first is it when the condition holds.
    pub(crate) either: Option<Rc<(Pred, Lazy, Lazy)>>,
    /// Which elements it is one of.
    pub(crate) among: Option<Rc<Among>>,
}

/// The elements that one is among that a sort put at `at`: it was at `was` before.
#[derive(Clone, Debug)]
pub(crate) struct Among {
    pub(crate) of: Rc<Seq>,
    pub(crate) at: Var,
    pub(crate) was: Var,
}

/// Who made an arbitrary value, and so what is known of it besides its type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Maker {
    /// Whether each `&mut` in it is the only way to what it points at, as in an argument.
    /// One that a loop or a callee left behind can point at a variable that is in sight.
    pub(crate) alone: bool,
    /// Whether the `invariant:` of each struct in it holds: it comes from where only a function
    /// that keeps it can have made it. In the middle of a function it need not.
    pub(crate) kept: bool,
    /// When there is such a value at all: not in the `Some` of a `None`, and not behind the end
    /// of a slice. Only then does an invariant say something of what else is in it, as of a
    /// const parameter. `None` for always.
    pub(crate) there: Option<Pred>,
    /// Whether it comes from outside of the function that is verified, so that a function in it
    /// is none that is known here.
    pub(crate) outside: bool,
    /// The loop that made it, where each `&mut` in it was made of a place that is noted there.
    pub(crate) lent: Option<u32>,
    /// Whether it is what an earlier round of a loop left, so that nothing is found to be wrong
    /// because of a value that no program can make.
    pub(crate) round: bool,
    /// Which others the cells in it can be.
    pub(crate) home: Home,
    /// The number of the places that a reference in it can lead to, where one that is gone can
    /// be among them.
    pub(crate) source: Option<u32>,
}

impl Maker {
    /// A callee, or an earlier round of a loop.
    pub(crate) const ANYWHERE: Maker = Maker {
        alone: false,
        kept: false,
        there: None,
        outside: false,
        lent: None,
        round: false,
        home: Home::Own,
        source: None,
    };
    /// An earlier round of a loop.
    pub(crate) const ROUND: Maker = Maker { round: true, ..Maker::ANYWHERE };
    /// A callee that is known to keep the invariants, or whoever has what it returned.
    pub(crate) const KEEPER: Maker = Maker { kept: true, ..Maker::ANYWHERE };
    /// Whoever calls the function.
    pub(crate) const CALLER: Maker = Maker { alone: true, ..Maker::KEEPER };
    /// Nobody: it is there to ask what is true of any value of the type.
    pub(crate) const NOBODY: Maker = Maker { alone: true, ..Maker::ANYWHERE };

    /// The same, of a part that is only there when `when` is true.
    pub(crate) fn when(self, when: Pred) -> Maker {
        match self.kept {
            true => Maker { there: Some(self.there.map_or(when, |t| smt::and(t, when))), ..self },
            false => self,
        }
    }
}

/// A part of an element of an input: the same shape at the same indices is the same part.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Place {
    /// The input and the steps from it, with a hole for each index.
    pub(crate) shape: Rc<str>,
    pub(crate) at: Vec<Index>,
}

impl Place {
    /// The place one step further in.
    pub(crate) fn then(&self, step: &str) -> Place {
        Place { shape: format!("{}{step}", self.shape).into(), at: self.at.clone() }
    }
}

impl PartialEq for Lazy {
    fn eq(&self, other: &Lazy) -> bool {
        Rc::ptr_eq(&self.cell, &other.cell)
    }
}

/// The constant a word is, when it is one that a length or an index can be.
pub(crate) fn constant(v: Var) -> Option<u64> {
    smt::const_of(v)?.try_into().ok()
}

impl Value {
    pub(crate) fn unit() -> Value {
        Value::tuple(Vec::new())
    }

    pub(crate) fn tuple(parts: Vec<Value>) -> Value {
        // The component types are not needed to read a tuple built here, only their
        // number, so they are left unnamed rather than guessed.
        let def = RecordDef::tuple(vec![Ty::Other("_".into()); parts.len()]);
        Value::Record(Rc::new(def), parts)
    }

    pub(crate) fn int(k: u128, ty: Int) -> Value {
        Value::Word(smt::word(k, ty.width()), ty)
    }

    pub(crate) fn usize(v: Var) -> Value {
        Value::Word(v, Int::Usize)
    }

    pub(crate) fn some(def: &Rc<EnumDef>, is_some: Pred, payload: Value) -> Value {
        let tag = smt::ite(is_some, smt::word(1, 1), smt::word(0, 1));
        let payload = BTreeMap::from([(1, vec![payload]), (0, Vec::new())]);
        Value::Enum(EnumValue { def: def.clone(), tag: Some(tag), payload })
    }

    /// An `Ordering`: `Less` or `Equal` where these hold, and `Greater` elsewhere.
    pub(crate) fn ordering(less: Pred, equal: Pred) -> Value {
        // The variants are `Less`, `Equal`, `Greater`, in that order.
        let tag = smt::ite(equal, smt::word(1, 2), smt::word(2, 2));
        let tag = Some(smt::ite(less, smt::word(0, 2), tag));
        let payload = (0..3).map(|k| (k, Vec::new())).collect();
        Value::Enum(EnumValue { def: EnumDef::ordering(), tag, payload })
    }

    /// A sequence of exactly these elements.
    pub(crate) fn array(elem: Ty, parts: Vec<Value>) -> Value {
        let len = smt::word(parts.len() as u128, 64);
        let writes = parts.into_iter().enumerate().map(|(i, v)| (Index::At(i as u64), v));
        let contents = Rc::new(Contents::Base { rest: Rest::Nothing, writes: writes.collect() });
        Value::Seq(Seq { elem, len, growable: false, room: None, text: Text::No, contents })
    }

    /// `[value; n]`
    pub(crate) fn filled(elem: Ty, n: u64, value: Value) -> Value {
        let contents = Contents::Base { rest: Rest::Fill(Box::new(value)), writes: Vec::new() };
        let (len, contents) = (smt::word(n.into(), 64), Rc::new(contents));
        Value::Seq(Seq { elem, len, growable: false, room: None, text: Text::No, contents })
    }

    /// The bytes of a literal, which is `text` if it is one.
    pub(crate) fn bytes(bytes: &[u8], text: Option<&str>) -> Value {
        let parts = bytes.iter().map(|b| Value::int((*b).into(), Int::U8)).collect();
        match Value::array(Ty::U8, parts) {
            Value::Seq(s) => {
                Value::Seq(Seq { text: text.map_or(Text::No, |t| Text::Is(t.into())), ..s })
            }
            other => other,
        }
    }

    /// Whether it owns something in a place of its own.
    pub(crate) fn owns(&self) -> bool {
        let any = |vs: &[Value]| vs.iter().any(Value::owns);
        match self {
            Value::Owned(..) | Value::Cell(_) => true,
            Value::Record(_, vs) | Value::Closure(_, vs) => any(vs),
            Value::Enum(e) => e.payload.values().any(|vs| any(vs)),
            Value::Boxed(v) => v.owns(),
            Value::Held(_, v) => v.owns(),
            Value::Seq(s) => s.owns(),
            _ => false,
        }
    }

    /// A one-word reading, for an operation that only takes a word.
    pub(crate) fn word(&self) -> Option<Var> {
        match self {
            Value::Word(v, _) => Some(*v),
            _ => None,
        }
    }
}
