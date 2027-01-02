//! Calls through a trait of the standard library.

use crate::mir::exec::call::{Call, Passed};
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::destructor::is_plain;
use crate::mir::exec::float::Float;
use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::numeric::one;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{EnumValue, Loc, Seq, Step, Target, Value, constant};
use crate::mir::parse::{Int, Ty};
use crate::smt;
use std::collections::BTreeSet;
use std::rc::Rc;

/// The longest array that the library has a `Default` for.
const MAX_DEFAULTS: u64 = 32;

impl<'a> Machine<'_, 'a> {
    pub(crate) fn trait_call(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let name = c.path.trait_path.as_deref()?.rsplit("::").next()?.to_string();
        if !c.path.is_std_trait(self.env, &name) {
            return None;
        }
        if let Some(done) = self.cell_trait(st.clone(), c, &name) {
            return Some(done);
        }
        if let Some(done) = self.shared_trait(st.clone(), c, &name) {
            return Some(done);
        }
        match (name.as_str(), c.method()) {
            ("PartialEq", "eq" | "ne") if self.are_plain(c) => {
                let what = format!("whether two values of `{}` are the same", c.of());
                Some(one(st, Value::Bool(self.cx.left_open(1, what).eq_val(1))))
            }
            ("Ord" | "PartialOrd" | "PartialEq", _)
                if matches!(c.path.self_ty, Some(Ty::Ref { .. })) =>
            {
                self.comparison_behind(st, c)
            }
            ("Ord" | "PartialOrd" | "PartialEq", _) => {
                self.default_comparison(&st, c).or_else(|| self.comparison(st, c))
            }
            ("ToOwned", "to_owned") | ("ToString", "to_string")
                if matches!(
                    self.cx.layouts.shape(c.path.self_ty.as_ref()?),
                    Shape::Str | Shape::String | Shape::Slice(_)
                ) =>
            {
                self.seq_method(st, c)
            }
            ("Add", "add") | ("AddAssign", "add_assign") if self.is_text_type(c) => {
                self.added_text(st, c)
            }
            ("ToString", "to_string") => self.written_as_text(st, c),
            ("FromStr", "from_str") => self.read_text(st, c),
            // What `library.mir` asks of an `a..`.
            ("Step", "forward") => {
                let (Value::Word(x, int), Value::Word(by, Int::Usize)) =
                    (self.cx.force(&c.arg(0)), self.cx.force(&c.arg(1)))
                else {
                    return None;
                };
                let w = int.width();
                let far = match w < 64 {
                    true => smt::ult(smt::word(smt::mask(w), 64), by),
                    false => smt::truth(false),
                };
                let to = smt::add(x, smt::truncate(by, w));
                let wrapped = if int.is_signed() { smt::slt(to, x) } else { smt::ult(to, x) };
                let over = smt::or(far, wrapped);
                self.overflow_if(&mut st, over, "attempt to add with overflow");
                Some(one(st, Value::Word(to, int)))
            }
            ("From" | "Into" | "TryFrom" | "TryInto", _) => self.conversion(st, c),
            // `impl<T> Borrow<T> for T`, and there can be no other.
            ("Borrow" | "BorrowMut", _) if c.path.trait_args.first() == c.path.self_ty.as_ref() => {
                Some(one(st, c.arg(0)))
            }
            ("AsRef" | "AsMut", _) if self.is_of_what_is_behind(c) => {
                let to = c.path.trait_args.first()?.label();
                self.redirected(st, c, &format!("<{to}>"))
            }
            ("AsRef" | "AsMut" | "Borrow" | "BorrowMut", _) => self.as_sequence(st, c),
            ("Extend", "extend") => self.extend(st, c),
            ("Write", "write_fmt") if self.is_text_type(c) => self.written_behind(st, c),
            ("Write", "write_str" | "write_char") if self.is_text_type(c) => {
                self.written_at_once(st, c)
            }
            ("Write", "write_fmt") => self.written_to(st, c),
            // What was in it was moved out, as in `let x = *b;`, or is dropped by itself.
            ("Drop", "drop")
                if matches!(self.cx.layouts.shape(c.path.self_ty.as_ref()?), Shape::Box(_)) =>
            {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let v = st.mem.held_target(self.cx, &at);
                st.mem.free_the_box(self.cx, &v);
                Some(one(st, Value::unit()))
            }
            ("Default", "default") => {
                if let Some(v) = self.default_of(&c.call.ret) {
                    return Some(one(st, v));
                }
                self.default_by_parts(st, &c.call.ret, c.call.depth)
            }
            ("Clone", "clone") => self.clone_of(st, c),
            ("Fn" | "FnMut" | "FnOnce", "call" | "call_mut" | "call_once") => {
                let args = match (self.cx.force(&c.arg(1)), c.call.tys.get(1)) {
                    (Value::Record(_, args), Some(Ty::Tuple(tys))) => {
                        Passed { args, tys: tys.clone() }
                    }
                    (Value::Record(_, args), _) => args.into(),
                    _ => return Some(Err(c.refuse("with arguments that are not known"))),
                };
                let (ret, depth) = (c.call.ret.clone(), c.call.depth);
                Some(match c.method() {
                    "call_once" => self.call_once(st, c.arg(0), depth, |m, st, f| {
                        m.invoke(st, f, args, ret, depth)
                    }),
                    _ => self.invoke(st, c.arg(0), args, ret, depth),
                })
            }
            ("Try", "branch") => self.branch(st, c),
            ("FromResidual", "from_residual") => self.take_residual(st, c),
            ("Index" | "IndexMut", "index" | "index_mut") => self.index(st, c),
            // A `ManuallyDrop` is what is in it.
            ("Deref" | "DerefMut", "deref" | "deref_mut")
                if c.path
                    .self_ty
                    .as_ref()
                    .is_some_and(|t| self.cx.layouts.wrapped(t).is_some()) =>
            {
                let at = self.cx.force(&c.arg(0));
                matches!(at, Value::Ref(_)).then(|| one(st, at))
            }
            ("Deref" | "DerefMut", "deref" | "deref_mut") => match self.cx.force(&c.arg(0)) {
                Value::Ref(at) => {
                    let v = match st.mem.read_target(self.cx, &at) {
                        // A `Vec` is its own elements, and a `String` its own bytes.
                        Value::Seq(_) => Value::Ref(at),
                        Value::Boxed(_) => Value::Ref(at.step(Step::Unbox)),
                        _ => return None,
                    };
                    Some(one(st, v))
                }
                _ => None,
            },
            ("IntoIterator" | "Iterator" | "DoubleEndedIterator" | "ExactSizeIterator", _) => {
                self.iterator(st, c)
            }
            ("RangeBounds", _) => self.range_bounds(st, c),
            ("Drop", "drop") => None,
            ("Write", _) => self.formatter(st, c),
            ("Neg", "neg") => {
                let (x, int) = match self.follow(&st, &c.arg(0)) {
                    Value::Word(x, int) => (x, int),
                    Value::Float(x) => return Some(one(st, Value::Float(x.negated()))),
                    _ => return None,
                };
                if !int.is_signed() {
                    return None;
                }
                let w = int.width();
                let min = smt::eq_const(x, 1 << (w - 1));
                self.overflow_if(&mut st, min, "attempt to negate with overflow");
                Some(one(st, Value::Word(smt::sub(smt::word(0, w), x), int)))
            }
            ("Not", "not") => match self.follow(&st, &c.arg(0)) {
                Value::Bool(p) => Some(one(st, Value::Bool(smt::not(p)))),
                Value::Word(x, int) if int != Int::Char => {
                    let v = smt::bxor(x, smt::all_ones(int.width()));
                    Some(one(st, Value::Word(v, int)))
                }
                _ => None,
            },
            (name, _) => {
                self.duration_operator(&st, c, name).or_else(|| self.operator(st, c, name))
            }
        }
    }

    fn conversion(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let arg = self.cx.force(&c.arg(0));
        let source = c.path.trait_args.first().cloned();
        let same = match c.method() {
            "from" => source == c.path.self_ty,
            _ => c.path.self_ty.as_ref() == Some(&c.call.ret),
        };
        if same && matches!(c.method(), "from" | "into") {
            return Some(one(st, arg));
        }
        // A `T: Into<u8>` need not have it by a `From<T>`.
        if self.cx.layouts.is_promised(&c.path) {
            return None;
        }
        // `x.into()` is `T::from(x)`, and the crate may have written that one.
        if let ("into" | "try_into", Some(from)) = (c.method(), &c.path.self_ty) {
            let (tr, m) = match c.method() {
                "into" => ("From", "from"),
                _ => ("TryFrom", "try_from"),
            };
            let to = match c.method() {
                "into" => c.call.ret.clone(),
                _ => source.clone()?,
            };
            let name =
                format!("<{} as std::convert::{tr}<{}>>::{m}", ty_label(&to), ty_label(from));
            let resolved = self.env.resolve(&self.cx.layouts, &name);
            if resolved != Resolved::Elsewhere {
                return Some(self.dispatch(st, &Call { name, ..c.call.clone() }));
            }
        }
        // `NonNull::from(&mut x)`.
        if let (Shape::Pointer { raw: true, to, .. }, Value::Ref(at)) =
            (self.cx.layouts.shape(&c.call.ret), &arg)
        {
            let from = if c.method() == "from" { &source } else { &c.path.self_ty };
            let shared = !matches!(from, Some(Ty::Ref { mutable: true, .. }));
            let v = self.pointer_of(&mut st, at, shared, &to);
            return Some(one(st, v));
        }
        // The number that is in a `NonZero`.
        if let Value::Record(def, _) = &arg {
            if def.number_in().is_some_and(|int| Int::of(&c.call.ret) == Some(int)) {
                let v = self.cx.of_limited(&arg, "get")?;
                return Some(one(st, v));
            }
        }
        if let Some(done) = self.sequence_conversion(st.clone(), c) {
            return Some(done);
        }
        // `Rc::from(x)`.
        if let ("into", Some(of), Some(from)) =
            (c.method(), self.cx.layouts.counted(&c.call.ret), &c.path.self_ty)
        {
            let to = ty_label(&c.call.ret);
            let name = format!("<{to} as std::convert::From<{}>>::from", ty_label(from));
            let call = Call { name, ..c.call.clone() };
            let path = CalleeName::parse(&call.name);
            return (!of.weak).then(|| self.trait_call(st, &StdCall { call: &call, path }))?;
        }
        // `Box::from(x)`, `Some(x)` from `x`.
        let to_box = matches!(self.cx.layouts.shape(&c.call.ret), Shape::Box(held) if source.as_ref() == Some(&held));
        if c.method() == "from" && to_box {
            return Some(one(st, Value::Boxed(Rc::new(arg))));
        }
        if let ("from" | "into", Shape::Enum(def)) =
            (c.method(), self.cx.layouts.shape(&c.call.ret))
        {
            let held = def.variants.get(1)?.payload.fields.first()?;
            if def.name == "std::option::Option" && Some(&held.ty) == source.as_ref() {
                let v = Value::some(&def, smt::truth(true), arg);
                return Some(one(st, v));
            }
            return None;
        }
        st.absorb(self.cx);
        // As a value, the function does not say what it returns: `iter.map(u32::from)`.
        if let ("from", Some(to)) = (c.method(), &c.path.self_ty) {
            let call = Call { ret: to.clone(), ..c.call.clone() };
            return self.number_conversion(st, &StdCall { call: &call, path: c.path.clone() });
        }
        self.number_conversion(st, c)
    }

    /// `T::default()` for a type whose default is the library's.
    pub(crate) fn default_of(&self, ty: &Ty) -> Option<Value> {
        Some(match self.cx.layouts.shape(ty) {
            Shape::Int(int) => Value::int(0, int),
            Shape::Float(real) => Value::Float(Float::constant(0, real)),
            Shape::Bool => Value::Bool(smt::truth(false)),
            Shape::Record(def)
                if def.name.is_empty()
                    || def.is_duration()
                    || def.is_std() && def.fields.is_empty() =>
            {
                let parts = def.fields.iter().map(|f| self.default_of(&f.ty));
                Value::Record(def.clone(), parts.collect::<Option<_>>()?)
            }
            Shape::Enum(def) if def.name == "std::option::Option" => {
                Value::Enum(EnumValue::new(def, 0, Vec::new()))
            }
            Shape::Array(elem, n) => {
                let one = self.default_of(&elem)?;
                Value::Seq(Seq::filled(elem, self.cx.array_len(&n)?, one))
            }
            Shape::Vec(elem) => self.empty(elem),
            Shape::String => self.empty_text(),
            Shape::Box(t) => Value::Boxed(Rc::new(self.default_of(&t)?)),
            // `&[]` and `""`.
            Shape::Pointer { to, .. } if !matches!(ty, Ty::Ptr { .. }) => {
                let empty = match self.cx.layouts.shape(&to) {
                    Shape::Slice(elem) => Value::array(elem, Vec::new()),
                    Shape::Str => Value::array(Ty::U8, Vec::new()),
                    _ => return None,
                };
                Value::Ref(Target::At(Loc::slot(self.cx.outside(empty))))
            }
            _ => return None,
        })
    }

    /// The same for any type, by what the crate wrote for it.
    pub(super) fn default_by(&mut self, st: State, ty: &Ty, depth: u32) -> Model {
        if let Some(v) = self.default_of(ty) {
            return Some(one(st, v));
        }
        let name = format!("<{} as std::default::Default>::default", ty_label(ty));
        if self.env.resolve(&self.cx.layouts, &name) == Resolved::Elsewhere {
            return None;
        }
        let (args, tys) = (Vec::new(), Vec::new());
        Some(self.dispatch(st, &Call { name, args, tys, ret: ty.clone(), depth }))
    }

    /// `default` of a `Box`, an array or a tuple, which is that of each of its parts in order.
    fn default_by_parts(&mut self, st: State, ty: &Ty, depth: u32) -> Model {
        let shape = self.cx.layouts.shape(ty);
        let parts = match &shape {
            Shape::Box(to) => vec![to.clone()],
            // The library has it for no longer ones.
            Shape::Array(elem, n) => {
                let n = constant(self.cx.array_len(n)?).filter(|n| *n <= MAX_DEFAULTS)?;
                vec![elem.clone(); n as usize]
            }
            Shape::Record(def) if def.name.is_empty() => {
                def.fields.iter().map(|f| f.ty.clone()).collect()
            }
            _ => return None,
        };
        let mut all = vec![(st, Vec::new())];
        for ty in &parts {
            let name = format!("<{} as std::default::Default>::default", ty_label(ty));
            let (args, tys) = (Vec::new(), Vec::new());
            let c = Call { name, args, tys, ret: ty.clone(), depth };
            for (st, made) in std::mem::take(&mut all) {
                let ways = match self.default_of(ty) {
                    Some(v) => vec![(st, v)],
                    None => match self.dispatch(st, &c) {
                        Ok(ways) => ways,
                        Err(why) => return Some(Err(why)),
                    },
                };
                all.extend(ways.into_iter().map(|(st, v)| {
                    let made: Vec<Value> = made.iter().cloned().chain([v]).collect();
                    (st, made)
                }));
            }
        }
        let whole = |made: Vec<Value>| match &shape {
            Shape::Box(_) => made.into_iter().next().map(|v| Value::Boxed(Rc::new(v))),
            Shape::Array(elem, _) => Some(Value::array(elem.clone(), made)),
            Shape::Record(def) => Some(Value::Record(def.clone(), made)),
            _ => None,
        };
        let done = all.into_iter().map(|(st, made)| Some((st, whole(made)?)));
        Some(Ok(done.collect::<Option<_>>()?))
    }

    /// A `Vec` that nothing is in, with no buffer.
    pub(crate) fn empty(&self, elem: Ty) -> Value {
        // One that takes no space always fits.
        let room = self.cx.minds_buffers.then(|| match self.cx.size_of(&elem) {
            Some((n, _)) => smt::ite(smt::eq_const(n, 0), usize_word(u64::MAX), usize_word(0)),
            None => self.cx.hidden(64),
        });
        match Value::array(elem, Vec::new()) {
            Value::Seq(s) => Value::Seq(Seq { growable: true, room, ..s }),
            other => other,
        }
    }

    /// `String::new()`
    pub(crate) fn empty_text(&self) -> Value {
        match self.empty(Ty::U8) {
            Value::Seq(s) => Value::Seq(s.into_text()),
            other => other,
        }
    }

    /// Whether a clone of a value of this type is certainly the same value, whatever it owns.
    pub(crate) fn copies(&self, ty: &Ty) -> bool {
        // The clone of what has a place of its own on the heap has another one.
        !(self.cx.heaps.get() > 0 && self.cx.layouts.owns_heap(ty)) && self.clones(ty, &|_| false)
    }

    /// Whether a clone of a value of this type has the same in it, but for the parts of the types
    /// that `other` is true of. An `Rc` is one of those: there is one more then.
    pub(crate) fn clones(&self, ty: &Ty, other: &dyn Fn(&Ty) -> bool) -> bool {
        // What `#[derive(Clone)]` made clones each part.
        let derived = |name: &str| !self.cx.does_itself(name, ("Clone", "clone"));
        let library = |s: &Shape| match s {
            Shape::Record(def) if def.is_shared() => other(&def.ty()),
            Shape::Record(def) => def.name.is_empty() || def.is_std() || derived(&def.name),
            Shape::Enum(def) => def.is_std() || derived(&def.name),
            Shape::Pointer { mutable, .. } | Shape::Iter { mutable, .. } => !mutable,
            Shape::Opaque(name) => other(&Ty::Other(name.clone())),
            _ => true,
        };
        match self.cx.layouts.shape(ty) {
            // What a shared reference points at is not cloned with it.
            Shape::Pointer { mutable, .. } | Shape::Iter { mutable, .. } => !mutable,
            _ => self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &library),
        }
    }

    /// A comparison of references, which is the one of what they point at.
    fn comparison_behind(&mut self, st: State, c: &StdCall<'_>) -> Model {
        // `max` gives back one of the references, and a slice is compared with an array
        // through one.
        let mixed = c.path.trait_args.iter().any(|t| !matches!(t, Ty::Ref { .. }));
        if mixed || matches!(c.method(), "max" | "min" | "clamp") {
            return self.comparison(st, c);
        }
        let behind = |t: &Ty| match t {
            Ty::Ref { to, .. } => Some(ty_label(to)),
            _ => None,
        };
        let args: Option<Vec<String>> = c.path.trait_args.iter().map(behind).collect();
        let args = match args?.join(", ") {
            none if none.is_empty() => none,
            args => format!("<{args}>"),
        };
        self.redirected(st, c, &args)
    }

    /// Whether this is what the library does for a reference to a type of the crate, or to one
    /// that came with the caller: the same as for what is behind it.
    fn is_of_what_is_behind(&self, c: &StdCall<'_>) -> bool {
        let Some(Ty::Ref { to, .. }) = &c.path.self_ty else { return false };
        match self.cx.layouts.shape(to.referent()) {
            Shape::Record(def) => !def.is_std() && !def.name.is_empty(),
            Shape::Enum(def) => !def.is_std(),
            Shape::Opaque(name) => self.is_brought(&Ty::Other(name)),
            _ => false,
        }
    }

    /// The same method for what each of these references is to.
    pub(super) fn redirected(&mut self, st: State, c: &StdCall<'_>, args: &str) -> Model {
        let Some(Ty::Ref { to, .. }) = &c.path.self_ty else { return None };
        let (ty, tr) = (ty_label(to), c.path.trait_path.as_ref()?);
        let name = format!("<{ty} as {tr}{args}>::{}", c.method());
        let one_less = |v: &Value| match self.cx.force(v) {
            Value::Ref(at) => Some(st.mem.read_target(self.cx, &at)),
            _ => None,
        };
        let args = c.call.args.iter().map(one_less).collect::<Option<Vec<_>>>()?;
        let less = |t: &Ty| match t {
            Ty::Ref { to, .. } => (**to).clone(),
            t => t.clone(),
        };
        let tys = c.call.tys.iter().map(less).collect();
        Some(self.dispatch(st, &Call { name, args, tys, ..c.call.clone() }))
    }

    /// Whether two values of a type of the library are compared of which nothing is known here,
    /// and which is no more than what it is made of.
    fn are_plain(&self, c: &StdCall<'_>) -> bool {
        let Some(ty) = c.path.self_ty.as_ref().map(Ty::referent) else { return false };
        let same = c.path.trait_args.first().is_none_or(|t| t.referent() == ty);
        same && self.is_from_outside(ty) && is_plain(ty)
    }

    /// `a < b` and `a != b` on a type of the crate, which the traits define by its
    /// `partial_cmp` and `eq`.
    fn default_comparison(&mut self, st: &State, c: &StdCall<'_>) -> Model {
        let (tr, by, holds): (_, _, &[u32]) = match c.method() {
            "ne" => ("PartialEq", "eq", &[]),
            "lt" => ("PartialOrd", "partial_cmp", &[0]),
            "le" => ("PartialOrd", "partial_cmp", &[0, 1]),
            "gt" => ("PartialOrd", "partial_cmp", &[2]),
            "ge" => ("PartialOrd", "partial_cmp", &[1, 2]),
            _ => return None,
        };
        let ty = ty_label(c.path.self_ty.as_ref()?);
        let args: Vec<String> = c.path.trait_args.iter().map(ty_label).collect();
        let args = if args.is_empty() { String::new() } else { format!("<{}>", args.join(", ")) };
        let name = format!("<{ty} as {tr}{args}>::{by}");
        if !matches!(self.env.resolve(&self.cx.layouts, &name), Resolved::Body(..)) {
            return None;
        }
        let ordering = Ty::Other("std::option::Option<std::cmp::Ordering>".into());
        let ret = if by == "eq" { Ty::Bool } else { ordering };
        let known = |m: &Self, v: Value| match m.cx.force(&v) {
            Value::Bool(p) => Some(smt::not(p)),
            Value::Enum(e) => {
                let Value::Enum(order) = m.cx.force(e.payload.get(&1)?.first()?) else {
                    return None;
                };
                let any = holds.iter().map(|k| order.is(*k));
                let any =
                    any.collect::<Option<Vec<_>>>()?.into_iter().fold(smt::truth(false), smt::or);
                Some(smt::and(e.is(1)?, any))
            }
            _ => None,
        };
        let done = match self.dispatch(st.clone(), &Call { name, ret, ..c.call.clone() }) {
            Ok(done) => done,
            Err(why) => return Some(Err(why)),
        };
        let done = done.into_iter().map(|(st, v)| {
            let p = known(self, v).ok_or_else(|| c.refuse("has a result that is not known"))?;
            Ok((st, Value::Bool(p)))
        });
        Some(done.collect())
    }

    /// `x.clone()`: a copy, for a type made of the library's own parts. A type the
    /// crate declares may do anything in its `clone`.
    fn clone_of(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        let copied = self.clones(ty, &|_| false) || matches!(ty, Ty::Ptr { .. });
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        let v = st.mem.read_target(self.cx, &at);
        match v {
            Value::Unknown if matches!(ty, Ty::Ptr { .. }) => Some(one(st, v)),
            Value::Unknown => None,
            Value::Iter(it) => match self.clone_iter(&st, *it) {
                Some(it) => Some(one(st, Value::Iter(Box::new(it)))),
                None => Some(Err(c.refuse("of an iterator over what may have a clone of its own"))),
            },
            _ if copied => {
                let v = st.mem.whole(self.cx, &v);
                Some(one(st, v))
            }
            Value::Record(ref def, _) if def.is_walker() => match self.clone_walker(&st, &v) {
                Some(v) => Some(one(st, v)),
                None => Some(Err(c.refuse("of an iterator over what may have a clone of its own"))),
            },
            v if self.clones_with(&mut st, ty) => Some(one(st, v)),
            v => self.clone_counting(&mut st, &v, ty, smt::truth(true)).map(|v| one(st, v)),
        }
    }
}
