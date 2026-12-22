//! Making symbolic values, reading parts of them, and merging two of them.

use crate::mir::exec::layout::{EnumDef, Layouts, Shape};
use crate::mir::exec::value::{
    Contents, EnumValue, Index, Iter, Lazy, Loc, Rest, Seq, Slot, Step, Target, Value, constant,
};
use crate::mir::parse::{Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Cex, Pred, Var};
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The longest array whose elements a symbolic subscript is compared against one by
/// one. A longer one still answers, but as an element nothing else is known about.
const MAX_CHAIN: u64 = 16;

/// Everything the symbolic inputs of one run share.
///
/// Two paths that read one input must see one value, so what an input turned out to
/// be is recorded here and not in either path's memory.
pub(crate) struct Symbols<'a> {
    pub(crate) layouts: Layouts<'a>,
    /// The elements read so far from each origin.
    elements: RefCell<Vec<Origin>>,
    /// What each [`Slot::Outside`] held at entry.
    outside: RefCell<Vec<Value>>,
    /// Variable index to the source expression it stands for.
    names: RefCell<BTreeMap<u32, (String, Show)>>,
    /// Facts true of every input that the current step relied on: a tag is one of
    /// the enum's variants, one index has one element. The path takes them up.
    facts: RefCell<Vec<Pred>>,
    /// Variables the precondition fixes to a constant.
    pins: RefCell<BTreeMap<u32, u64>>,
    /// Set once inputs may no longer be named after a declared argument.
    next_named: Cell<u32>,
}

#[derive(Clone, Debug)]
struct Origin {
    elem: Ty,
    label: Rc<str>,
    read: Vec<(Index, Value)>,
}

/// What the number in a variable stands for.
#[derive(Clone, Debug)]
pub(crate) enum Show {
    Int(Int),
    Bool,
    Variant(Rc<EnumDef>),
}

/// How to show a counterexample: what each variable is in the source.
#[derive(Clone, Debug, Default)]
pub struct Witness(BTreeMap<u32, (String, Show)>);

impl Witness {
    /// The inputs that make a run fail, as `x = -8, o is Some, o.Some = 9`.
    ///
    /// The addresses, positions and counts the executor made up are left out: nothing
    /// in the source has their value.
    pub fn render(&self, cex: &Cex) -> String {
        let mut shown = Vec::new();
        for (var, _, value) in cex.iter() {
            let Some((label, show)) = self.0.get(&var) else { continue };
            shown.push(match show {
                Show::Int(Int::Char) => match char::from_u32(value as u32) {
                    Some(c) => format!("{label} = {c:?}"),
                    None => format!("{label} = {value}"),
                },
                Show::Int(int) if int.is_signed() => {
                    let unused = 64 - u32::from(int.width());
                    format!("{label} = {}", ((value << unused) as i64) >> unused)
                }
                Show::Int(_) => format!("{label} = {value}"),
                Show::Bool => format!("{label} = {}", value != 0),
                Show::Variant(def) => match def.variants.get(value as usize) {
                    Some(v) => format!("{label} is {}", v.name),
                    None => continue,
                },
            });
        }
        if !cex.is_complete() {
            shown.push(format!("and {} more", cex.total() as usize - cex.len()));
        }
        match shown.is_empty() {
            true => "for some input, whatever its value".into(),
            false => shown.join(", "),
        }
    }
}

impl<'a> Symbols<'a> {
    pub(crate) fn new(layouts: Layouts<'a>, first_free: u32) -> Symbols<'a> {
        Symbols {
            layouts,
            elements: RefCell::default(),
            outside: RefCell::default(),
            names: RefCell::default(),
            facts: RefCell::default(),
            pins: RefCell::default(),
            next_named: Cell::new(first_free),
        }
    }

    pub(crate) fn assume(&self, fact: Pred) {
        self.facts.borrow_mut().push(fact);
    }

    pub(crate) fn take_facts(&self) -> Vec<Pred> {
        std::mem::take(&mut self.facts.borrow_mut())
    }

    pub(crate) fn pin(&self, pins: &[(u32, u64)]) {
        self.pins.borrow_mut().extend(pins.iter().copied());
    }

    pub(crate) fn witness(self) -> Witness {
        Witness(self.names.into_inner())
    }

    /// The variables made so far, by the name a counterexample would give them.
    #[cfg(test)]
    pub(crate) fn names(&self) -> Vec<(u32, String)> {
        self.names.borrow().iter().map(|(v, (name, _))| (*v, name.clone())).collect()
    }

    /// A new variable that no counterexample shows.
    pub(crate) fn hidden(&self, width: u8) -> Var {
        self.var(width, "", Show::Int(Int::U64))
    }

    /// A new variable, named for the report. One without a name is not shown.
    pub(crate) fn var(&self, width: u8, label: &str, show: Show) -> Var {
        let idx = self.next_named.get();
        self.next_named.set(idx + 1);
        // Past the engine's variable limit `smt::var` marks the query as one it
        // cannot answer; `var_named` would panic.
        let v = if (idx as usize) < smt::MAX_VARS {
            smt::var_named(idx, width)
        } else {
            smt::var(width)
        };
        if !label.is_empty() {
            self.names.borrow_mut().insert(smt::index(v), (label.to_string(), show));
        }
        v
    }

    /// An argument's own variable. Its index is the argument's local, so a report can
    /// be read beside the dump.
    pub(crate) fn argument(&self, local: u32, width: u8, label: &str, show: Show) -> Var {
        self.names.borrow_mut().insert(local, (label.to_string(), show));
        smt::var_named(local, width)
    }

    /// An arbitrary number of a type, held in `v`.
    pub(crate) fn word(&self, v: Var, int: Int) -> Value {
        if int == Int::Char {
            self.assume(char_domain(v));
        }
        Value::Word(v, int)
    }

    /// The literal a pinned variable stands for, or the word itself.
    pub(crate) fn settled(&self, v: Var) -> Var {
        if !smt::is_var(v) {
            return v;
        }
        match self.pins.borrow().get(&smt::index(v)) {
            Some(k) => {
                let w = smt::bits(v);
                let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
                smt::word(k & mask, w)
            }
            None => v,
        }
    }

    /// Storage outside every call, holding `value` at entry.
    pub(crate) fn outside(&self, value: Value) -> Slot {
        let mut outside = self.outside.borrow_mut();
        outside.push(value);
        Slot::Outside(outside.len() as u32 - 1)
    }

    pub(crate) fn at_entry(&self, slot: Slot) -> Option<Value> {
        match slot {
            Slot::Outside(n) => self.outside.borrow().get(n as usize).cloned(),
            Slot::Local { .. } => None,
        }
    }

    /// An arbitrary value of a type, not made until something reads it.
    pub(crate) fn any(&self, ty: &Ty, label: &str) -> Value {
        Value::Lazy(Lazy { ty: ty.clone(), label: label.into(), cell: Rc::new(OnceCell::new()) })
    }

    /// An arbitrary value of a type, made now one level deep.
    fn make(&self, ty: &Ty, label: &str) -> Value {
        match self.layouts.shape(ty) {
            Shape::Int(int) => self.word(self.var(int.width(), label, Show::Int(int)), int),
            Shape::Bool => Value::Bool(self.var(1, label, Show::Bool).eq_val(1)),
            Shape::Record(def) => {
                let fields = def.fields.iter().enumerate().map(|(i, f)| {
                    let name = f.name.clone().unwrap_or_else(|| i.to_string());
                    self.any(&f.ty, &format!("{label}.{name}"))
                });
                Value::Record(def.clone(), fields.collect())
            }
            Shape::Enum(def) => {
                let payload = def.variants.iter().enumerate().map(|(i, v)| {
                    let fields = v.payload.fields.iter().enumerate().map(|(k, f)| {
                        let step = if k == 0 { String::new() } else { format!(".{k}") };
                        self.any(&f.ty, &format!("{label}.{}{step}", v.name))
                    });
                    (i as u32, fields.collect())
                });
                let payload = payload.collect();
                let tag = self.tag(&def, label);
                Value::Enum(EnumValue { def, tag: Some(tag), payload })
            }
            Shape::Array(elem, n) => {
                let len = smt::word(n, USIZE_WIDTH);
                self.sequence(elem, len, false, label)
            }
            Shape::Slice(elem) => self.sized(elem, false, label),
            Shape::Str => self.sized(Ty::U8, false, label),
            Shape::Vec(elem) => self.sized(elem, true, label),
            Shape::String => self.sized(Ty::U8, true, label),
            Shape::Pointer { to, .. } => {
                let slot = self.outside(self.any(&to, label));
                Value::Ref(Target::At(Loc::slot(slot)))
            }
            Shape::Box(to) => Value::Boxed(Box::new(self.any(&to, label))),
            Shape::Opaque(_) => Value::Unknown,
        }
    }

    /// An arbitrary tag of an enum, assumed to be one of its variants.
    fn tag(&self, def: &Rc<EnumDef>, label: &str) -> Var {
        let w = def.tag_width();
        let tag = self.var(w, label, Show::Variant(def.clone()));
        let n = def.variants.len() as u64;
        if n > 0 && (w == 64 || n < 1 << w) {
            self.assume(smt::ult_const(tag, n));
        }
        tag
    }

    /// A sequence of any length Rust allows: no allocation is larger than
    /// `isize::MAX` bytes.
    fn sized(&self, elem: Ty, growable: bool, label: &str) -> Value {
        let len = self.var(USIZE_WIDTH, &format!("{label}.len()"), Show::Int(Int::Usize));
        let bytes = match self.layouts.shape(&elem) {
            Shape::Int(int) => Some(u64::from(int.width() / 8)),
            Shape::Bool => Some(1),
            // Another type may take no space at all.
            _ => None,
        };
        if let Some(n) = bytes {
            self.assume(smt::ule_const(len, i64::MAX as u64 / n));
        }
        self.sequence(elem, len, growable, label)
    }

    fn sequence(&self, elem: Ty, len: Var, growable: bool, label: &str) -> Value {
        let rest = Rest::Origin(self.origin(elem.clone(), label));
        let contents = Rc::new(Contents::Base { rest, writes: Vec::new() });
        Value::Seq(Seq { elem, len, growable, text: None, contents })
    }

    fn origin(&self, elem: Ty, label: &str) -> u32 {
        let mut elements = self.elements.borrow_mut();
        elements.push(Origin { elem, label: label.into(), read: Vec::new() });
        elements.len() as u32 - 1
    }

    /// The value itself, once an input nothing had read is made.
    pub(crate) fn force(&self, v: &Value) -> Value {
        let Value::Lazy(lazy) = v else { return v.clone() };
        if lazy.cell.get().is_none() {
            // The facts belong to the value, so whoever reads it later needs them
            // too; they are kept beside it and offered again on every read.
            let outer = self.take_facts();
            let made = self.make(&lazy.ty, &lazy.label);
            let facts = std::mem::replace(&mut *self.facts.borrow_mut(), outer);
            let _ = lazy.cell.set((made, facts));
        }
        let (made, facts) = lazy.cell.get().expect("just made");
        self.facts.borrow_mut().extend(facts.iter().copied());
        made.clone()
    }

    /// One element of an origin. The same index is the same element on every path,
    /// and two symbolic indices that turn out equal name one element.
    fn origin_element(&self, origin: u32, at: Index) -> Value {
        let known = self.elements.borrow()[origin as usize]
            .read
            .iter()
            .find(|(i, _)| *i == at)
            .map(|(_, v)| v.clone());
        let value = known.unwrap_or_else(|| {
            let (elem, label) = {
                let o = &self.elements.borrow()[origin as usize];
                let sub = match at {
                    Index::At(k) => format!("{}[{k}]", o.label),
                    Index::Sym(v) => format!("{}[{}]", o.label, self.index_name(v)),
                };
                (o.elem.clone(), sub)
            };
            let value = self.any(&elem, &label);
            self.elements.borrow_mut()[origin as usize].read.push((at, value.clone()));
            value
        });
        let others: Vec<(Index, Value)> = self.elements.borrow()[origin as usize].read.clone();
        for (other, seen) in others {
            if other == at || matches!((other, at), (Index::At(_), Index::At(_))) {
                continue;
            }
            // Only an element something has looked into constrains anything.
            let (a, b) = (self.force(&value), self.force(&seen));
            if let Some(same) = self.same(&a, &b) {
                self.assume(smt::implies(smt::eq(at.word(), other.word()), same));
            }
        }
        value
    }

    fn index_name(&self, v: Var) -> String {
        if smt::is_var(v) {
            let idx = smt::index(v);
            if let Some((n, _)) = self.names.borrow().get(&idx) {
                return n.clone();
            }
        }
        "_".into()
    }

    /// Two values of one type being equal, or `None` when that cannot be said.
    fn same(&self, a: &Value, b: &Value) -> Option<Pred> {
        Some(match (a, b) {
            (Value::Word(x, _), Value::Word(y, _)) => smt::eq(*x, *y),
            (Value::Bool(x), Value::Bool(y)) => smt::iff(*x, *y),
            (Value::Record(_, xs), Value::Record(_, ys)) => self.all_same(xs, ys)?,
            (Value::Enum(x), Value::Enum(y)) => {
                let mut all = smt::eq(x.tag?, y.tag?);
                for (k, xs) in &x.payload {
                    all = smt::and(all, self.all_same(xs, y.payload.get(k)?)?);
                }
                all
            }
            _ => return None,
        })
    }

    fn all_same(&self, xs: &[Value], ys: &[Value]) -> Option<Pred> {
        let mut all = smt::truth(true);
        for (x, y) in xs.iter().zip(ys) {
            all = smt::and(all, self.same(&self.force(x), &self.force(y))?);
        }
        Some(all)
    }

    /// The element of a sequence at an index inside it.
    pub(crate) fn element(&self, seq: &Seq, at: Index) -> Value {
        self.content(&seq.contents, at, constant(self.settled(seq.len)))
    }

    fn content(&self, c: &Contents, at: Index, len: Option<u64>) -> Value {
        match c {
            Contents::Either(cond, a, b) => {
                let (a, b) = (self.content(a, at, len), self.content(b, at, len));
                self.select(*cond, &a, &b)
            }
            Contents::From(by, inner) => {
                let len = len.zip(constant(*by)).map(|(n, b)| n + b);
                self.content(inner, at.plus(*by), len)
            }
            Contents::Base { rest, writes } => {
                let mut guards: Vec<(Pred, Value)> = Vec::new();
                let mut settled = None;
                for (i, v) in writes.iter().rev() {
                    match (*i, at) {
                        (a, b) if a == b => {
                            settled = Some(v.clone());
                            break;
                        }
                        (Index::At(_), Index::At(_)) => {}
                        (i, at) => guards.push((smt::eq(i.word(), at.word()), v.clone())),
                    }
                }
                let base = settled.unwrap_or_else(|| match rest {
                    Rest::Origin(o) => self.symbolic_element(*o, at, len),
                    Rest::Fill(v) => (**v).clone(),
                    // Every element of an array literal is written. A subscript is
                    // checked before it is read, so when the writes cover the whole
                    // length the last of them stands for "none of the others".
                    Rest::Unknown if covers(writes, len) => {
                        guards.pop().map_or(Value::Unknown, |g| g.1)
                    }
                    Rest::Unknown => Value::Unknown,
                });
                guards.iter().rev().fold(base, |rest, (c, v)| self.select(*c, v, &rest))
            }
        }
    }

    /// An element of an input at an index that may not be a constant.
    fn symbolic_element(&self, origin: u32, at: Index, len: Option<u64>) -> Value {
        let elem = self.elements.borrow()[origin as usize].elem.clone();
        let scalar = matches!(self.layouts.shape(&elem), Shape::Int(_) | Shape::Bool);
        match (at, len) {
            // An element that is a sequence of its own cannot be tied to the others
            // by an equation, so a short array is asked about one element at a time.
            (Index::Sym(i), Some(n)) if !scalar && (1..=MAX_CHAIN).contains(&n) => {
                let last = self.origin_element(origin, Index::At(n - 1));
                (0..n - 1).rev().fold(last, |rest, k| {
                    let v = self.origin_element(origin, Index::At(k));
                    self.select(smt::eq_const(i, k), &v, &rest)
                })
            }
            _ => self.origin_element(origin, at),
        }
    }

    /// One step from a value to a part of it.
    pub(crate) fn part(&self, v: &Value, step: Step) -> Value {
        match (self.force(v), step) {
            (Value::Record(_, fields) | Value::Closure(_, fields), Step::Field(i)) => {
                fields.get(i as usize).cloned().unwrap_or(Value::Unknown)
            }
            (Value::Enum(e), Step::Payload(k)) => match e.payload.get(&k) {
                Some(fields) => Value::tuple(fields.clone()),
                None => Value::Unknown,
            },
            (Value::Seq(s), Step::Elem(i)) => self.element(&s, i),
            (Value::Seq(s), Step::Window(from, len)) => Value::Seq(Seq {
                len,
                growable: false,
                text: None,
                contents: match constant(from) {
                    Some(0) => s.contents.clone(),
                    _ => Rc::new(Contents::From(from, s.contents.clone())),
                },
                ..s
            }),
            (Value::Boxed(v), Step::Unbox) => *v,
            _ => Value::Unknown,
        }
    }

    /// The first value when the condition holds, the second when it does not.
    pub(crate) fn select(&self, c: Pred, a: &Value, b: &Value) -> Value {
        if a == b {
            return a.clone();
        }
        match smt::evaluate_pred(c, |_| None) {
            Some(true) => return a.clone(),
            Some(false) => return b.clone(),
            None => {}
        }
        let both = |xs: &[Value], ys: &[Value]| -> Vec<Value> {
            xs.iter().zip(ys).map(|(x, y)| self.select(c, x, y)).collect()
        };
        match (self.force(a), self.force(b)) {
            (Value::Word(x, t), Value::Word(y, u)) if t == u => Value::Word(smt::ite(c, x, y), t),
            (Value::Bool(p), Value::Bool(q)) => {
                Value::Bool(smt::or(smt::and(c, p), smt::and(smt::not(c), q)))
            }
            (Value::Record(d, xs), Value::Record(e, ys))
                if d.name == e.name && xs.len() == ys.len() =>
            {
                Value::Record(d, both(&xs, &ys))
            }
            (Value::Enum(x), Value::Enum(y)) if x.def.name == y.def.name => {
                let tag = x.tag.zip(y.tag).map(|(s, t)| smt::ite(c, s, t));
                let mut payload = BTreeMap::new();
                for k in 0..x.def.variants.len() as u32 {
                    // A side whose tag rules the variant out has no payload to merge.
                    let xs = x.payload.get(&k).filter(|_| x.admits(k));
                    let ys = y.payload.get(&k).filter(|_| y.admits(k));
                    let merged = match (xs, ys) {
                        (Some(xs), Some(ys)) => both(xs, ys),
                        (Some(fs), None) if !y.admits(k) => fs.clone(),
                        (None, Some(fs)) if !x.admits(k) => fs.clone(),
                        _ => continue,
                    };
                    payload.insert(k, merged);
                }
                Value::Enum(EnumValue { def: x.def, tag, payload })
            }
            (Value::Seq(x), Value::Seq(y)) if x.elem == y.elem => Value::Seq(Seq {
                len: if x.len == y.len { x.len } else { smt::ite(c, x.len, y.len) },
                growable: x.growable && y.growable,
                text: None,
                contents: if x.contents == y.contents {
                    x.contents.clone()
                } else {
                    Rc::new(Contents::Either(c, x.contents.clone(), y.contents.clone()))
                },
                elem: x.elem,
            }),
            (Value::Ref(x), Value::Ref(y)) => Value::Ref(Target::Either(c, Rc::new(x), Rc::new(y))),
            (Value::Boxed(x), Value::Boxed(y)) => Value::Boxed(Box::new(self.select(c, &x, &y))),
            (Value::Tag(d, x), Value::Tag(e, y)) if d == e => Value::Tag(d, smt::ite(c, x, y)),
            (Value::Iter(x), Value::Iter(y)) => match self.select_iter(c, &x, &y) {
                Some(it) => Value::Iter(Box::new(it)),
                None => Value::Unknown,
            },
            (x, y) if x == y => x,
            _ => Value::Unknown,
        }
    }

    /// Two iterators built the same way, at whichever of two positions.
    fn select_iter(&self, c: Pred, a: &Iter, b: &Iter) -> Option<Iter> {
        let word = |x: Var, y: Var| if x == y { x } else { smt::ite(c, x, y) };
        let inner = |x: &Iter, y: &Iter| self.select_iter(c, x, y).map(Box::new);
        Some(match (a, b) {
            (a, b) if a == b => a.clone(),
            (
                Iter::Elements { of, len, front, back },
                Iter::Elements { of: of2, len: len2, front: f2, back: b2 },
            ) if of == of2 && len == len2 => Iter::Elements {
                of: of.clone(),
                len: *len,
                front: word(*front, *f2),
                back: word(*back, *b2),
            },
            (Iter::Range(x), Iter::Range(y)) => Iter::Range(self.select(c, x, y)),
            (Iter::Copied(x), Iter::Copied(y)) => Iter::Copied(inner(x, y)?),
            (Iter::Rev(x), Iter::Rev(y)) => Iter::Rev(inner(x, y)?),
            (Iter::Enumerate(x, n), Iter::Enumerate(y, m)) => {
                Iter::Enumerate(inner(x, y)?, word(*n, *m))
            }
            (Iter::Map(x, f), Iter::Map(y, g)) if f == g => Iter::Map(inner(x, y)?, f.clone()),
            _ => return None,
        })
    }

    /// The same iterator after any number of items.
    fn havoc_iter(&self, it: &Iter, label: &str) -> Option<Iter> {
        let inner = |x: &Iter| self.havoc_iter(x, label).map(Box::new);
        Some(match it {
            Iter::Elements { of, len, .. } => {
                let (front, back) = (self.hidden(USIZE_WIDTH), self.hidden(USIZE_WIDTH));
                // It never gives an item twice, whichever end it is taken from.
                self.assume(smt::ule(front, *len));
                self.assume(smt::ule(back, smt::sub(*len, front)));
                Iter::Elements { of: of.clone(), len: *len, front, back }
            }
            Iter::Range(v) => Iter::Range(self.havoc(v, label)),
            Iter::Copied(x) => Iter::Copied(inner(x)?),
            Iter::Rev(x) => Iter::Rev(inner(x)?),
            Iter::Enumerate(x, _) => Iter::Enumerate(inner(x)?, self.hidden(USIZE_WIDTH)),
            Iter::Map(x, f) => Iter::Map(inner(x)?, f.clone()),
            _ => return None,
        })
    }

    /// An arbitrary value of the type this one has, keeping what a write to it cannot
    /// change: an array's or a slice's length, an enum's list of variants.
    pub(crate) fn havoc(&self, v: &Value, label: &str) -> Value {
        match v {
            Value::Word(_, int) => self.word(self.var(int.width(), label, Show::Int(*int)), *int),
            Value::Bool(_) => Value::Bool(self.var(1, label, Show::Bool).eq_val(1)),
            Value::Record(def, fields) => {
                let parts = fields.iter().zip(&def.fields).enumerate().map(|(i, (v, f))| {
                    let name = f.name.clone().unwrap_or_else(|| i.to_string());
                    self.havoc(v, &format!("{label}.{name}"))
                });
                Value::Record(def.clone(), parts.collect())
            }
            Value::Enum(e) => {
                let payload = e.def.variants.iter().enumerate().map(|(i, v)| {
                    let any = v.payload.fields.iter().map(|f| self.any(&f.ty, label));
                    (i as u32, any.collect())
                });
                let payload = payload.collect();
                let tag = Some(self.tag(&e.def, label));
                Value::Enum(EnumValue { def: e.def.clone(), tag, payload })
            }
            Value::Seq(s) if s.growable => self.sized(s.elem.clone(), true, label),
            Value::Seq(s) => self.sequence(s.elem.clone(), s.len, false, label),
            Value::Boxed(v) => Value::Boxed(Box::new(self.havoc(v, label))),
            Value::Lazy(l) => self.any(&l.ty, label),
            Value::Iter(it) => match self.havoc_iter(it, label) {
                Some(it) => Value::Iter(Box::new(it)),
                None => Value::Unknown,
            },
            // A pointer or a function that a loop replaces could be any of them, which
            // is more than this can say.
            Value::Ref(_)
            | Value::Tag(..)
            | Value::Fn(_)
            | Value::Closure(..)
            | Value::Message(_)
            | Value::Unknown => Value::Unknown,
        }
    }

    /// The value a place starts with before anything is written to it: parts of the
    /// right shape, none of them known.
    pub(crate) fn unwritten(&self, ty: &Ty) -> Value {
        match self.layouts.shape(ty) {
            Shape::Record(def) => {
                let parts = def.fields.iter().map(|f| self.unwritten(&f.ty)).collect();
                Value::Record(def, parts)
            }
            Shape::Enum(def) => Value::Enum(EnumValue { def, tag: None, payload: BTreeMap::new() }),
            Shape::Array(elem, n) => Value::Seq(Seq {
                elem,
                len: smt::word(n, USIZE_WIDTH),
                growable: false,
                text: None,
                contents: Rc::new(Contents::Base { rest: Rest::Unknown, writes: Vec::new() }),
            }),
            _ => Value::Unknown,
        }
    }
}

/// True when the writes name every index below `len`.
fn covers(writes: &[(Index, Value)], len: Option<u64>) -> bool {
    len.is_some_and(|n| {
        n <= writes.len() as u64 && (0..n).all(|k| writes.iter().any(|(i, _)| *i == Index::At(k)))
    })
}

/// The Unicode scalar values: every code point but the surrogates.
fn char_domain(v: Var) -> Pred {
    let surrogate = smt::and(smt::uge_const(v, 0xD800), smt::ule_const(v, 0xDFFF));
    smt::and(smt::ule_const(v, 0x10_FFFF), smt::not(surrogate))
}
