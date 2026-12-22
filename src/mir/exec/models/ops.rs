//! Calls through a trait of the standard library.

use crate::mir::exec::call::Call;
use crate::mir::exec::layout::{Shape, ty_label, type_name};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::numeric::one;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Contents, EnumValue, Rest, Seq, Step, Value};
use crate::mir::parse::{Int, Ty};
use crate::smt;
use std::collections::BTreeSet;
use std::rc::Rc;

impl<'a> Machine<'a> {
    pub(crate) fn trait_call(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let specs = self.env.specs;
        let name = c.path.trait_path.as_deref()?.rsplit("::").next()?.to_string();
        if !c.path.is_std_trait(specs, &name) {
            return None;
        }
        match (name.as_str(), c.method()) {
            ("Ord" | "PartialOrd" | "PartialEq", _) => self.comparison(st, c),
            ("From" | "Into" | "TryFrom" | "TryInto", _) => self.conversion(st, c),
            ("Default", "default") => {
                let v = self.default_of(&c.call.ret)?;
                Some(one(st, v))
            }
            ("Clone", "clone") => self.clone_of(st, c),
            ("Fn" | "FnMut" | "FnOnce", "call" | "call_mut" | "call_once") => {
                let args = match self.cx.force(&c.arg(1)) {
                    Value::Record(_, args) => args,
                    _ => return Some(Err(c.refuse("with arguments that are not known"))),
                };
                Some(self.invoke(st, c.arg(0), args, c.call.ret.clone(), c.call.depth))
            }
            ("Try", "branch") => self.branch(st, c),
            ("FromResidual", "from_residual") => self.take_residual(st, c),
            ("Index" | "IndexMut", "index" | "index_mut") => self.index(st, c),
            ("Deref" | "DerefMut", "deref" | "deref_mut") => match self.cx.force(&c.arg(0)) {
                Value::Ref(at) => {
                    let v = match st.mem.read_target(&self.cx, &at) {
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
            ("Drop", "drop") => None,
            ("Neg", "neg") => {
                let Value::Word(x, int) = self.follow(&st, &c.arg(0)) else { return None };
                if !int.is_signed() {
                    return None;
                }
                let w = int.width();
                let min = smt::eq_const(x, 1u64 << (w - 1));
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
            (name, _) => self.operator(st, c, name),
        }
    }

    fn conversion(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let arg = self.cx.force(&c.arg(0));
        let source = c.path.trait_args.as_deref().map(Ty::parse);
        let same = match c.method() {
            "from" => source == c.path.self_ty,
            _ => c.path.self_ty.as_ref() == Some(&c.call.ret),
        };
        if same && matches!(c.method(), "from" | "into") {
            return Some(one(st, arg));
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
            if resolved != crate::mir::exec::callee::Resolved::Elsewhere {
                return Some(self.dispatch(st, &Call { name, ..c.call.clone() }));
            }
        }
        // `String::from("..")` copies the text.
        if let (Shape::String, "from" | "into") = (self.cx.layouts.shape(&c.call.ret), c.method()) {
            let Value::Ref(at) = arg else { return None };
            let Value::Seq(s) = st.mem.read_target(&self.cx, &at) else { return None };
            return Some(one(st, Value::Seq(Seq { growable: true, ..s })));
        }
        // `Box::from(x)`, `Some(x)` from `x`.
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
        st.absorb(&self.cx);
        self.number_conversion(st, c)
    }

    /// `T::default()` for a type whose default is the library's.
    pub(crate) fn default_of(&self, ty: &Ty) -> Option<Value> {
        Some(match self.cx.layouts.shape(ty) {
            Shape::Int(int) => Value::int(0, int),
            Shape::Bool => Value::Bool(smt::truth(false)),
            Shape::Record(def) if def.name.is_empty() => {
                let parts = def.fields.iter().map(|f| self.default_of(&f.ty));
                Value::Record(def.clone(), parts.collect::<Option<_>>()?)
            }
            Shape::Enum(def) if def.name == "std::option::Option" => {
                Value::Enum(EnumValue::new(def, 0, Vec::new()))
            }
            Shape::Array(elem, n) => {
                let rest = Rest::Fill(Box::new(self.default_of(&elem)?));
                Value::Seq(Seq {
                    elem,
                    len: usize_word(n),
                    growable: false,
                    text: None,
                    contents: Rc::new(Contents::Base { rest, writes: Vec::new() }),
                })
            }
            Shape::Vec(elem) => Self::empty(elem),
            Shape::String => Self::empty(Ty::U8),
            Shape::Box(t) => Value::Boxed(Box::new(self.default_of(&t)?)),
            _ => return None,
        })
    }

    pub(crate) fn empty(elem: Ty) -> Value {
        match Value::array(elem, Vec::new()) {
            Value::Seq(s) => Value::Seq(Seq { growable: true, ..s }),
            other => other,
        }
    }

    /// `x.clone()`: a copy, for a type made of the library's own parts. A type the
    /// crate declares may do anything in its `clone`.
    fn clone_of(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        let library = |s: &Shape| match s {
            Shape::Record(def) => def.name.is_empty() || def.is_std(),
            Shape::Enum(def) => def.is_std(),
            Shape::Pointer { mutable, .. } => !mutable,
            Shape::Opaque(_) => false,
            _ => true,
        };
        // What a shared reference points at is not cloned with it.
        let copied = match self.cx.layouts.shape(ty) {
            Shape::Pointer { mutable, .. } => !mutable,
            _ => self.holds_only(ty, &mut BTreeSet::new(), &library),
        };
        let std_iter = type_name(ty).is_some_and(|n| {
            crate::mir::exec::layout::std_path(n).is_some() || n.starts_with("std::slice::Iter")
        });
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        let v = st.mem.read_target(&self.cx, &at);
        match v {
            Value::Unknown => None,
            Value::Iter(_) if std_iter => Some(one(st, v)),
            _ if copied => Some(one(st, v)),
            _ => None,
        }
    }
}
