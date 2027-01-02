//! What is known of the types in a contract where it is written.
//!
//! `x.m()` depends on that, and not on the type that a value has. Where all that is known of the
//! type of `x` is which traits it has, the method is that of the trait, whatever the type that
//! stands there has itself.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::Eval;
use crate::mir::exec::{Meant, Shape, Value};
use crate::mir::parse::path::type_head;
use crate::mir::parse::{MirFn, Ty};
use crate::smt::Pred;
use std::collections::BTreeMap;

/// What the words of a contract stand for, besides its variables.
#[derive(Clone, Debug, Default)]
pub(crate) struct Words {
    /// Where the contract is written, by the number of the scope.
    pub(crate) scope: Option<usize>,
    /// The constants that it names, and `f()` for each function that it calls.
    pub(crate) consts: BTreeMap<String, Value>,
    /// When a constant has a value, for one that has none for some sizes.
    pub(crate) compiles: BTreeMap<String, Pred>,
    /// The types of its variables, where the source says them.
    pub(crate) types: BTreeMap<String, Ty>,
    /// Its type parameters, with what each stands for if that is known.
    pub(crate) params: BTreeMap<String, Option<Ty>>,
    /// The names of all type parameters in effect. Each hides a type of the same name.
    pub(crate) hidden: Vec<String>,
    /// The methods that its type parameters have by what is asked of them.
    pub(crate) asked: Vec<ByBound>,
}

/// A method that a type parameter has by one of the crate's traits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ByBound {
    pub(crate) param: String,
    pub(crate) method: String,
    /// The trait, by its number.
    pub(crate) of: usize,
    /// The arguments of the trait, where they are known.
    pub(crate) args: Option<Vec<Ty>>,
}

impl<'a> Eval<'_, 'a> {
    /// The body that `x.m(…)` runs, and `None` where that is for the library to say.
    pub(super) fn body_of(
        &self,
        x: &Expr,
        m: &str,
        args: &[Expr],
        v: &Value,
    ) -> Result<Option<&'a MirFn>, String> {
        let (cx, words) = (self.s.cx, self.s.words);
        if matches!(v, Value::Unknown) {
            return Ok(None);
        }
        let declared = declared(v);
        let own = |ty: &Ty| cx.function(m, Meant::MethodOf(ty, words.scope)).map(Some);
        let of_the_type = || declared.as_ref().map_or(Ok(None), own);
        let written = self.written(x).map(through);
        let param = match &written {
            Some(Ty::Other(p)) => words.params.get_key_value(p),
            _ => None,
        };
        let mut asked: Vec<&ByBound> = words.asked.iter().filter(|a| a.method == m).collect();
        if let Some((p, stands_for)) = param {
            asked.retain(|a| a.param == *p);
            return match asked.as_slice() {
                [] if is_common(m) => of_the_type(),
                [] => Err(format!("nothing that is asked of `{p}` has a method `{m}`")),
                [one] => {
                    let ty = stands_for.clone().or(declared).or_else(|| simple(v));
                    let ty = ty.ok_or_else(|| format!("which type `{p}` is was not found"))?;
                    cx.function(m, Meant::OfATrait(&ty, one)).map(Some)
                }
                _ => Err(format!("more than one trait of `{p}` has a method `{m}`")),
            };
        }
        if written.is_some() || asked.is_empty() {
            return of_the_type();
        }
        // It can be of a parameter. Then what the type has itself is not what is called.
        asked.dedup_by_key(|a| a.of);
        let Some(ty) = declared.clone().or_else(|| simple(v)) else {
            return Err(format!("a contract cannot call the method `{m}` here"));
        };
        let found: Vec<_> =
            asked.iter().filter_map(|a| cx.function(m, Meant::OfATrait(&ty, a)).ok()).collect();
        let Some(&first) = found.first() else { return of_the_type() };
        let other = matches!(own(&ty), Ok(Some(f)) if !std::ptr::eq(f, first))
            || self.of_library(x, m, args).is_ok();
        match found.len() == 1 && !other {
            true => Ok(Some(first)),
            false => Err(format!(
                "`{}` has more than one method `{m}`, and it is not certain which of them is \
                 meant",
                ty.label()
            )),
        }
    }

    /// Refuses `x.m()` where `x` is a pointer that can have a method `m` itself. Rust asks `&S`
    /// before `S`, and a contract has the value that a reference leads to.
    pub(super) fn nothing_before(
        &self,
        x: &Expr,
        m: &str,
        v: &Value,
        body: Option<&MirFn>,
    ) -> Result<(), String> {
        let (cx, words) = (self.s.cx, self.s.words);
        let mut before = Vec::new();
        let mut last = self.written(x);
        let sure = last.is_some();
        while let Some(to) = last.as_ref().and_then(|t| cx.layouts.leads_to(t)) {
            before.extend(last.replace(to));
        }
        // `S::m(&self)` takes a `&S` as it is, and Rust asks for what does that first.
        let as_it_is = match body {
            Some(f) => {
                let refs = |t: &Ty| std::iter::successors(Some(t), |t| behind(t)).count();
                let stands_for = match &last {
                    Some(Ty::Other(p)) => words.params.get(p).and_then(Option::as_ref),
                    _ => None,
                };
                cx.parameters(f).first().map(refs) > Some(stands_for.map_or(1, refs))
            }
            None => !matches!(v, Value::Word(..) | Value::Bool(_) | Value::Float(_)),
        };
        if sure && as_it_is && matches!(before.as_slice(), [Ty::Ref { mutable: false, .. }]) {
            return Ok(());
        }
        let found = match sure {
            true => before.iter().find(|ty| cx.may_have(ty, m)).map(Ty::label),
            false => cx.pointer_with(declared(v).or_else(|| simple(v)).as_ref(), m),
        };
        found.map_or(Ok(()), |ty| {
            Err(format!(
                "`{ty}` can have a method `{m}` too, and Rust asks that before what it leads to"
            ))
        })
    }

    /// Whether an expression is certainly of a type or a reference to it. The clone of a
    /// reference to a reference is a reference.
    pub(super) fn is_or_lends(&self, x: &Expr, ty: &Ty) -> bool {
        let written = self.written(x);
        match (written.as_ref().map(Ty::referent), ty) {
            (Some(Ty::Other(a)), Ty::Other(b)) => {
                self.s.cx.layouts.same_head(type_head(a), type_head(b))
            }
            _ => false,
        }
    }

    /// Whether an expression is certainly of a type that has elements, and no text.
    pub(super) fn is_of_elements(&self, e: &Expr) -> bool {
        let shape = self.written(e).map(|ty| self.s.cx.layouts.shape(&through(ty)));
        matches!(shape, Some(Shape::Slice(_) | Shape::Array(..) | Shape::Vec(_)))
    }

    /// The type of an expression where the contract is written, if that is certain.
    fn written(&self, e: &Expr) -> Option<Ty> {
        let layouts = &self.s.cx.layouts;
        match e {
            Expr::Name(n) => self.s.words.types.get(n).cloned(),
            Expr::Old(e) => self.written(e),
            Expr::Deref(e) => match self.written(e)? {
                Ty::Ref { to, .. } => Some(*to),
                _ => None,
            },
            Expr::Field(e, name) => match layouts.shape(&through(self.written(e)?)) {
                Shape::Record(def) => Some(def.fields.get(def.position(name)?)?.ty.clone()),
                _ => None,
            },
            Expr::Index(e, i) if !matches!(**i, Expr::Range(..)) => {
                match layouts.shape(&through(self.written(e)?)) {
                    Shape::Array(elem, _) | Shape::Slice(elem) => Some(elem),
                    _ => None,
                }
            }
            Expr::Method(e, m, args) if args.is_empty() && m == "unwrap" => {
                match layouts.shape(&through(self.written(e)?)) {
                    Shape::Enum(def) if def.is_std() => {
                        let at = def.position("Some").or(def.position("Ok"))?;
                        def.variants.get(at as usize)?.payload.fields.first().map(|f| f.ty.clone())
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// What a reference leads to.
fn behind(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Ref { to, .. } => Some(to),
        _ => None,
    }
}

/// The type of a value that the crate declares.
pub(super) fn declared(v: &Value) -> Option<Ty> {
    match v {
        Value::Record(def, _) if !def.name.is_empty() && !def.is_std() => Some(def.ty()),
        Value::Enum(x) if !x.def.is_std() => Some(x.def.ty()),
        Value::Tag(def, _) if !def.is_std() => Some(def.ty()),
        _ => None,
    }
}

/// The type behind any number of references.
fn through(mut ty: Ty) -> Ty {
    while let Ty::Ref { to, .. } = ty {
        ty = *to;
    }
    ty
}

/// The type of a value that has no declaration.
fn simple(v: &Value) -> Option<Ty> {
    match v {
        Value::Word(_, int) => Some(int.ty()),
        Value::Float(x) => Some(x.real.ty()),
        Value::Bool(_) => Some(Ty::Bool),
        _ => None,
    }
}

/// Whether a trait of the library that can be asked of any type has a method of this name.
fn is_common(m: &str) -> bool {
    matches!(
        m,
        "clone"
            | "borrow"
            | "to_owned"
            | "eq"
            | "ne"
            | "lt"
            | "le"
            | "gt"
            | "ge"
            | "cmp"
            | "partial_cmp"
            | "min"
            | "max"
            | "clamp"
    )
}
