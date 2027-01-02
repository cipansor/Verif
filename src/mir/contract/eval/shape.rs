//! Structs, enums, tuples and arrays: building them, comparing them and taking them apart.

use crate::mir::contract::ast::{Expr, Pattern};
use crate::mir::contract::eval::number::same_type;
use crate::mir::contract::eval::{Bound, Eval, Known, Term, Truth, USIZE, is_true, show};
use crate::mir::exec::float::{self, Float};
use crate::mir::exec::{
    EnumDef, EnumValue, Index, RecordDef, Shape, Step, Value, compare, constant,
};
use crate::mir::parse::{BinOp, Num, Ty};
use crate::smt::{self, Pred};
use std::rc::Rc;

/// The longest array a clause can write out.
const MAX_ARRAY: u64 = 4096;

impl Eval<'_, '_> {
    /// Whether an expression writes a value out part by part. Such a value has no type of
    /// its own until it meets one.
    pub(super) fn builds(&self, e: &Expr) -> bool {
        match e {
            Expr::Tuple(_)
            | Expr::Array(_)
            | Expr::Repeat(..)
            | Expr::Struct(..)
            | Expr::Str(_) => true,
            Expr::Call(name, _) => self.constructs(name),
            Expr::Name(n) => n == "None" || n.ends_with("::None"),
            Expr::If(_, a, b) => self.builds(a) || self.builds(b),
            Expr::Match(_, arms) => arms.iter().any(|a| self.builds(&a.body)),
            _ => false,
        }
    }

    /// Whether what a path calls makes a value of its arguments, and is no function.
    fn constructs(&self, path: &str) -> bool {
        let shape = |path: &str| self.shape_of(path);
        matches!(path, "Some" | "Ok" | "Err")
            || matches!(shape(path), Some(Shape::Record(_)))
            || path.rsplit_once("::").is_some_and(|(owner, variant)| match shape(owner) {
                Some(Shape::Enum(def)) => def.position(variant).is_some(),
                _ => false,
            })
    }

    /// `a == b` where either of them writes a value out.
    pub(super) fn built_equal(&self, ea: &Expr, eb: &Expr) -> Result<Option<Truth>, String> {
        let (known, built) = match (self.builds(ea), self.builds(eb)) {
            (false, false) => return Ok(None),
            (_, true) => (ea, eb),
            (true, false) => (eb, ea),
        };
        let a = self.known(known, None)?;
        let x = self.settled(&a);
        if x == Value::Unknown {
            return Err(self.not_a(known, &x, "a value"));
        }
        let b = self.like(built, &x)?;
        let same = self.equal(&x, &self.settled(&b))?;
        Ok(Some(Truth::is(same).given(smt::and(a.given, b.given))))
    }

    /// The value an expression writes out, of the types its parts have on their own.
    pub(super) fn build(&self, e: &Expr) -> Result<Known, String> {
        let mut given = smt::truth(true);
        let mut part = |e: &Expr| {
            let k = self.known(e, None)?;
            given = smt::and(given, k.given);
            Ok::<_, String>(self.settled(&k))
        };
        let value = match e {
            Expr::Str(s) => Value::bytes(s.as_bytes(), Some(s)),
            Expr::Tuple(es) => Value::tuple(es.iter().map(part).collect::<Result<_, _>>()?),
            Expr::Array(es) => {
                let Some(first) = es.first() else {
                    return Err("the type of an empty array is not known here".into());
                };
                let typed = es.iter().find_map(|e| self.num_of(&self.term(e, None).ok()?));
                let like = match typed {
                    Some(Num::Int(int)) => Value::int(0, int),
                    Some(Num::Real(real)) => Value::Float(Float::constant(0, real)),
                    None => part(first)?,
                };
                return self.array(es, &like, type_of(&like));
            }
            Expr::Repeat(x, n) => {
                let x = part(x)?;
                let ty = type_of(&x);
                self.repeat(x, n, ty)?
            }
            Expr::Struct(name, _) => {
                let shape = self.shape_of(name);
                let Some(Shape::Record(def)) = shape else {
                    return self.lone_variant(name, e);
                };
                return self.like(e, &self.sample(&def));
            }
            Expr::Call(name, es) => {
                let std = match name.as_str() {
                    "Some" => Some((0, EnumDef::option as fn(Ty) -> Rc<EnumDef>)),
                    "Ok" => Some((0, (|t| EnumDef::result(t, unnamed())) as fn(Ty) -> _)),
                    "Err" => Some((1, (|t| EnumDef::result(unnamed(), t)) as fn(Ty) -> _)),
                    _ => None,
                };
                match (std, &es[..]) {
                    (Some((_, def)), [x]) => {
                        let x = part(x)?;
                        let def = def(type_of(&x));
                        let i = def.position(name).expect("one of the library's variants");
                        Value::Enum(EnumValue::new(def, i, vec![x]))
                    }
                    _ => match self.shape_of(name) {
                        Some(Shape::Record(def)) => return self.like(e, &self.sample(&def)),
                        _ => return self.lone_variant(name, e),
                    },
                }
            }
            e => return self.known(e, None),
        };
        Ok(Known { given, ..Known::plain(value) })
    }

    /// A value of a struct, to say what its parts have to be like.
    fn sample(&self, def: &Rc<RecordDef>) -> Value {
        let parts = def.fields.iter().map(|f| self.s.cx.any(&f.ty, "")).collect();
        Value::Record(def.clone(), parts)
    }

    /// `E::V(x)` with nothing beside it that says what `E` holds.
    fn lone_variant(&self, name: &str, e: &Expr) -> Result<Known, String> {
        let owner = name.rsplit_once("::").map(|(owner, _)| owner);
        let shape = owner.and_then(|o| self.shape_of(o));
        match shape {
            Some(Shape::Enum(def)) => {
                let x = EnumValue { def, tag: None, payload: Default::default() };
                self.like(e, &Value::Enum(x))
            }
            _ if matches!(e, Expr::Struct(..)) => Err(format!("unknown type `{name}`")),
            _ => Err(format!("a contract cannot call `{name}`")),
        }
    }

    /// The value an expression writes out, or names, of the type that `v` has.
    pub(super) fn like(&self, e: &Expr, v: &Value) -> Result<Known, String> {
        let v = self.through(v.clone());
        let other = || {
            let what = match e {
                Expr::Name(n) | Expr::Call(n, _) | Expr::Struct(n, _) => format!("`{n}`"),
                Expr::Str(_) => "a string".into(),
                Expr::Tuple(_) => "a tuple".into(),
                Expr::If(..) | Expr::Match(..) => "a branch".into(),
                _ => "an array".into(),
            };
            format!("{what} does not have the type of the value beside it")
        };
        let cx = self.s.cx;
        match (e, &v) {
            (Expr::If(..) | Expr::Match(..), _) if self.builds(e) => {
                let all = self.branches(e, |e| self.like(e, &v))?.expect("it has branches").0;
                self.merged(all)
            }
            (Expr::Tuple(es), Value::Record(def, _)) => {
                if !def.name.is_empty() || es.len() != def.fields.len() {
                    return Err(other());
                }
                self.record(def, es.iter(), &v)
            }
            (Expr::Struct(name, _) | Expr::Call(name, _), Value::Record(def, _))
                if self.names(name, &def.name) =>
            {
                self.record(def, arguments(e, def)?.into_iter(), &v)
            }
            (Expr::Name(name) | Expr::Struct(name, _) | Expr::Call(name, _), Value::Enum(x)) => {
                let Some(k) = self.variant_of(name, &x.def) else {
                    if self.builds(e) {
                        return Err(other());
                    }
                    return self.known(e, None);
                };
                let def = &x.def.variants[k as usize].payload;
                let sample = Value::Record(def.clone(), self.payload(x, k));
                let parts = self.record(def, arguments(e, def)?.into_iter(), &sample)?;
                let Value::Record(_, fields) = parts.value else { unreachable!("just built") };
                let value = Value::Enum(EnumValue::new(x.def.clone(), k, fields));
                Ok(Known { given: parts.given, ..Known::plain(value) })
            }
            (Expr::Array(es), Value::Seq(s)) => {
                let like = cx.element(s, Index::At(0));
                let like = if like == Value::Unknown { cx.any(&s.elem, "") } else { like };
                self.array(es, &like, s.elem.clone())
            }
            (Expr::Repeat(x, n), Value::Seq(s)) => {
                let x = self.like(x, &cx.any(&s.elem, ""))?;
                let value = self.repeat(self.settled(&x), n, s.elem.clone())?;
                Ok(Known { given: x.given, ..Known::plain(value) })
            }
            (Expr::Str(t), Value::Seq(s)) if s.elem == Ty::U8 => {
                Ok(Known::plain(Value::bytes(t.as_bytes(), Some(t))))
            }
            (_, Value::Word(..) | Value::Float(_)) if !self.builds(e) => {
                let num = self.num_of(&Term::Is(Known::plain(v.clone()))).expect("a number");
                let k = self.known(e, Some(num))?;
                match self.num_of(&Term::Is(k.clone())) {
                    Some(have) => same_type(num, have)?,
                    None => {
                        let what = format!("a `{}`", num.name());
                        return Err(self.not_a(e, &self.settled(&k), &what));
                    }
                };
                Ok(k)
            }
            _ if self.builds(e) => Err(other()),
            _ => self.known(e, None),
        }
    }

    fn record<'e>(
        &self,
        def: &Rc<RecordDef>,
        parts: impl Iterator<Item = &'e Expr>,
        like: &Value,
    ) -> Result<Known, String> {
        let mut given = smt::truth(true);
        let mut fields = Vec::new();
        for (i, e) in parts.enumerate() {
            let k = self.like(e, &self.s.cx.part(like, Step::Field(i as u32)))?;
            given = smt::and(given, k.given);
            fields.push(self.settled(&k));
        }
        Ok(Known { given, ..Known::plain(Value::Record(def.clone(), fields)) })
    }

    fn array(&self, es: &[Expr], like: &Value, elem: Ty) -> Result<Known, String> {
        let mut given = smt::truth(true);
        let mut parts = Vec::new();
        for e in es {
            let k = self.like(e, like)?;
            given = smt::and(given, k.given);
            parts.push(self.settled(&k));
        }
        Ok(Known { given, ..Known::plain(Value::array(elem, parts)) })
    }

    fn repeat(&self, x: Value, n: &Expr, elem: Ty) -> Result<Value, String> {
        let n = self.known(n, USIZE)?.count().filter(|n| *n <= MAX_ARRAY);
        let n = n.ok_or("the length of an array has to be a small constant")?;
        Ok(Value::filled(elem, n, x))
    }

    /// The type that a path in the contract names.
    fn type_meant(&self, path: &str) -> Option<Ty> {
        let words = self.s.words;
        let first = path.split("::").next().unwrap_or(path);
        let is_type = !words.hidden.iter().any(|p| p == first);
        is_type.then(|| self.s.cx.layouts.type_meant(path, words.scope)).flatten()
    }

    fn shape_of(&self, path: &str) -> Option<Shape> {
        self.type_meant(path).map(|ty| self.s.cx.layouts.shape(&ty))
    }

    /// Whether a path in the contract names the type that is called `def` here.
    fn names(&self, path: &str, def: &str) -> bool {
        let is_it = |full: &str| self.s.cx.layouts.names(full, def);
        matches!(self.type_meant(path), Some(Ty::Other(full)) if is_it(&full))
    }

    /// The variant of an enum that a path names.
    pub(super) fn variant_of(&self, path: &str, def: &EnumDef) -> Option<u32> {
        let (owner, variant) = match path.rsplit_once("::") {
            Some((owner, variant)) => (Some(owner), variant),
            None => (None, path),
        };
        let own = match owner {
            Some(owner) => self.names(owner, &def.name),
            // The prelude has these four.
            None => def.is_std() && matches!(variant, "Some" | "None" | "Ok" | "Err"),
        };
        own.then(|| def.position(variant)).flatten()
    }

    /// The enum and the variant that a path names on its own. For a variant that holds
    /// something that is not a value in Rust; here `m == Msg::Data` asks which variant `m`
    /// is, whatever it holds.
    pub(super) fn variant(&self, path: &str) -> Result<Option<(Rc<EnumDef>, u32)>, String> {
        let Some((owner, variant)) = path.rsplit_once("::") else { return Ok(None) };
        let Some(Shape::Enum(def)) = self.shape_of(owner) else {
            return Ok(None);
        };
        let k = def.position(variant);
        let k = k.ok_or_else(|| format!("`{owner}` has no variant `{variant}`"))?;
        Ok(Some((def, k)))
    }

    /// Whether two values are equal.
    pub(super) fn equal(&self, a: &Value, b: &Value) -> Result<Pred, String> {
        let same = self.s.cx.comparing(|| self.equal_parts(a, b));
        same.unwrap_or_else(|| Err("there is too much in these values to compare".into()))
    }

    fn equal_parts(&self, a: &Value, b: &Value) -> Result<Pred, String> {
        let cx = self.s.cx;
        if cx.is_one_input(a, b) {
            return Ok(smt::truth(true));
        }
        let (a, b) = (self.through(a.clone()), self.through(b.clone()));
        let differ = |x: &str, y: &str| Err(format!("a `{x}` and a `{y}` differ"));
        match (&a, &b) {
            (Value::Word(x, t), Value::Word(y, u)) => {
                same_type(Num::Int(*t), Num::Int(*u))?;
                Ok(compare(BinOp::Eq, *x, *y, false))
            }
            (Value::Float(x), Value::Float(y)) => {
                same_type(Num::Real(x.real), Num::Real(y.real))?;
                Ok(float::compare(BinOp::Eq, x, y).expect("it is a comparison"))
            }
            (Value::Bool(p), Value::Bool(q)) => Ok(smt::iff(*p, *q)),
            (Value::Ptr(_), Value::Ptr(_)) => {
                let p = cx.order(self.memory(), &a, &b, BinOp::Eq);
                p.ok_or_else(|| "two raw pointers cannot be compared here".to_string())
            }
            (Value::Record(d, xs), Value::Record(e, ys)) => {
                if d.name != e.name || xs.len() != ys.len() {
                    return differ(&d.name, &e.name);
                }
                match cx.equals_itself(&d.ty(), &a, &b, self.memory())? {
                    Some(same) => Ok(same),
                    None => self.all_equal(xs, ys),
                }
            }
            (Value::Enum(x), Value::Enum(y)) => {
                if x.def.name != y.def.name {
                    return differ(&x.def.name, &y.def.name);
                }
                if let Some(same) = cx.equals_itself(&x.def.ty(), &a, &b, self.memory())? {
                    return Ok(same);
                }
                let unclear = "which variant a value is is not known here";
                let (s, t) = (x.tag.ok_or(unclear)?, y.tag.ok_or(unclear)?);
                let mut same = smt::eq(s, t);
                for k in 0..x.def.variants.len() as u32 {
                    if !x.admits(k) || !y.admits(k) {
                        continue;
                    }
                    // A payload nothing wrote is that of a variant the value is not.
                    let (Some(xs), Some(ys)) = (x.payload.get(&k), y.payload.get(&k)) else {
                        continue;
                    };
                    let is = smt::and(x.is(k).expect("a tag"), y.is(k).expect("a tag"));
                    same = smt::and(same, smt::implies(is, self.all_equal(xs, ys)?));
                }
                Ok(same)
            }
            (Value::Enum(x), Value::Tag(def, tag)) | (Value::Tag(def, tag), Value::Enum(x)) => {
                if x.def.name != def.name {
                    return differ(&x.def.name, &def.name);
                }
                if cx.compares_itself(&def.name) {
                    let k = constant(*tag).map(|k| k as u32);
                    let k = k.ok_or_else(|| format!("`{}` compares itself", def.name))?;
                    let other = Value::Enum(EnumValue::new(def.clone(), k, Vec::new()));
                    return self.equal(&Value::Enum(x.clone()), &other);
                }
                Ok(smt::eq(x.tag.ok_or("which variant a value is is not known here")?, *tag))
            }
            (Value::Tag(d, s), Value::Tag(e, t)) if d.name == e.name => Ok(smt::eq(*s, *t)),
            (Value::Seq(x), Value::Seq(y)) => {
                let (m, n) = (cx.settled(x.len), cx.settled(y.len));
                let same = smt::eq(m, n);
                if smt::truth_of(same) == Some(false) {
                    return Ok(same);
                }
                Ok(smt::and(same, self.starts(x, y, n)?))
            }
            (Value::Unknown, _) | (_, Value::Unknown) => {
                Err("a part of a value that is compared is not known here".into())
            }
            _ => Err("the two sides do not have one type".into()),
        }
    }

    fn all_equal(&self, xs: &[Value], ys: &[Value]) -> Result<Pred, String> {
        xs.iter()
            .zip(ys)
            .try_fold(smt::truth(true), |all, (x, y)| Ok(smt::and(all, self.equal(x, y)?)))
    }

    /// Whether a value fits a pattern, and what the pattern's names stand for where it
    /// does.
    pub(super) fn fits(&self, p: &Pattern, k: &Known) -> Result<(Pred, Bound), String> {
        let yes = smt::truth(true);
        let part = |v: Value| k.part(v);
        match p {
            Pattern::Any | Pattern::Rest => Ok((yes, Vec::new())),
            Pattern::Name(n) if Pattern::binds(n) => Ok((yes, vec![(n.clone(), k.clone())])),
            Pattern::Name(n) => self.fits_value(&Expr::Name(n.clone()), k),
            Pattern::Value(e) => self.fits_value(e, k),
            Pattern::Range(from, to, closed) => {
                let Value::Word(v, int) = self.settled(k) else {
                    return Err("a range fits only a number".into());
                };
                let end = |e: &Expr| {
                    let k = self.like(e, &Value::Word(v, int))?;
                    Ok::<_, String>(k.value.word().expect("a number"))
                };
                let mut fits = yes;
                if let Some(e) = from {
                    fits = compare(BinOp::Ge, v, end(e)?, int.is_signed());
                }
                if let Some(e) = to {
                    let op = if *closed { BinOp::Le } else { BinOp::Lt };
                    fits = smt::and(fits, compare(op, v, end(e)?, int.is_signed()));
                }
                Ok((fits, Vec::new()))
            }
            Pattern::Tuple(ps) => match self.settled(k) {
                Value::Record(def, parts) if def.name.is_empty() => {
                    self.fit_parts(ps, parts.into_iter().map(part).collect())
                }
                _ => Err("a tuple does not fit the value it is matched with".into()),
            },
            Pattern::Variant(name, _) | Pattern::Struct(name, _) => {
                let other = || format!("`{name}` does not fit the value it is matched with");
                let (is, def, parts) = match self.settled(k) {
                    Value::Record(def, parts) if self.names(name, &def.name) => (yes, def, parts),
                    Value::Enum(x) => {
                        let i = self.variant_of(name, &x.def).ok_or_else(other)?;
                        let is = x.is(i).ok_or("which variant a value is is not known here")?;
                        (is, x.def.variants[i as usize].payload.clone(), self.payload(&x, i))
                    }
                    _ => return Err(other()),
                };
                let parts: Vec<Known> = parts.into_iter().map(part).collect();
                let (fits, names) = match p {
                    Pattern::Variant(_, ps) if def.fields.iter().all(|f| f.name.is_none()) => {
                        self.fit_parts(ps, parts)?
                    }
                    Pattern::Struct(_, fields) => {
                        let mut fits = yes;
                        let mut names = Vec::new();
                        let mut left = parts.len();
                        for (field, p) in fields {
                            if *p == Pattern::Rest && field.is_empty() {
                                left = 0;
                                break;
                            }
                            let i = def.position(field);
                            let i = i.ok_or_else(|| format!("`{name}` has no field `{field}`"))?;
                            let (fit, more) = self.fits(p, &parts[i])?;
                            fits = smt::and(fits, fit);
                            names.extend(more);
                            left -= 1;
                        }
                        if left > 0 {
                            return Err(format!("the pattern `{name}` leaves out a field"));
                        }
                        (fits, names)
                    }
                    _ => return Err(other()),
                };
                Ok((smt::and(is, fits), names))
            }
            Pattern::Either(ps) => {
                let mut any = smt::truth(false);
                for p in ps {
                    let (fits, names) = self.fits(p, k)?;
                    if !names.is_empty() {
                        return Err("a pattern with `|` in a contract cannot name a part".into());
                    }
                    any = smt::or(any, fits);
                }
                Ok((any, Vec::new()))
            }
        }
    }

    fn fits_value(&self, e: &Expr, k: &Known) -> Result<(Pred, Bound), String> {
        let v = self.settled(k);
        let same = match &v {
            Value::Bool(p) => match e {
                Expr::Bool(b) => smt::iff(*p, smt::truth(*b)),
                _ => return Err("a `bool` is matched with `true` or `false`".into()),
            },
            // A variant is what it is, whatever `==` says.
            Value::Enum(x) => match e {
                Expr::Name(n) if self.variant_of(n, &x.def).is_some() => {
                    let k = self.variant_of(n, &x.def).expect("it is one");
                    x.is(k).ok_or("which variant a value is is not known here")?
                }
                _ => self.equal(&v, &self.settled(&self.like(e, &v)?))?,
            },
            _ => self.equal(&v, &self.settled(&self.like(e, &v)?))?,
        };
        Ok((same, Vec::new()))
    }

    /// The patterns inside a tuple, of which one can stand for any number of parts.
    fn fit_parts(&self, ps: &[Pattern], parts: Vec<Known>) -> Result<(Pred, Bound), String> {
        let rest = ps.iter().position(|p| *p == Pattern::Rest);
        let patterns = ps.len() - usize::from(rest.is_some());
        if patterns > parts.len() || (rest.is_none() && patterns < parts.len()) {
            return Err(format!("{patterns} patterns do not fit {} parts", parts.len()));
        }
        let skipped = parts.len() - patterns;
        let mut fits = smt::truth(true);
        let mut names = Vec::new();
        for (i, p) in ps.iter().enumerate().filter(|(i, _)| Some(*i) != rest) {
            let at = if rest.is_some_and(|r| i > r) { i - 1 + skipped } else { i };
            let (fit, more) = self.fits(p, &parts[at])?;
            fits = smt::and(fits, fit);
            names.extend(more);
        }
        Ok((fits, names))
    }

    /// What the parameter of a closure stands for.
    pub(super) fn parameter(&self, p: &Pattern, k: &Known) -> Result<Bound, String> {
        let (fits, names) = self.fits(p, k)?;
        match is_true(fits) {
            true => Ok(names),
            false => Err("the parameter of a closure has to fit every value".into()),
        }
    }
}

/// The fields that an expression gives a struct or a variant, in the order it has them.
fn arguments<'e>(e: &'e Expr, def: &RecordDef) -> Result<Vec<&'e Expr>, String> {
    let named = def.fields.iter().any(|f| f.name.is_some());
    match e {
        Expr::Name(_) if def.fields.is_empty() => Ok(Vec::new()),
        Expr::Call(name, es) => match !named && es.len() == def.fields.len() {
            true => Ok(es.iter().collect()),
            false => Err(format!("`{name}` does not take {} values", es.len())),
        },
        Expr::Struct(name, fields) => {
            let mut out = vec![None; def.fields.len()];
            for (field, e) in fields {
                let i = def.position(field);
                let i = i.ok_or_else(|| format!("`{name}` has no field `{field}`"))?;
                if out[i].replace(e).is_some() {
                    return Err(format!("`{field}` is given twice"));
                }
            }
            let all: Option<Vec<&Expr>> = out.into_iter().collect();
            all.ok_or_else(|| format!("a field of `{name}` is missing"))
        }
        e => Err(format!("`{}` needs the values it holds", show(e))),
    }
}

fn unnamed() -> Ty {
    Ty::Other("_".into())
}

/// The type of a value, as far as comparing it needs one.
fn type_of(v: &Value) -> Ty {
    match v {
        Value::Word(_, int) => int.ty(),
        Value::Float(x) => x.real.ty(),
        Value::Bool(_) => Ty::Bool,
        Value::Record(def, _) if !def.name.is_empty() => Ty::Other(def.name.clone()),
        Value::Enum(x) => Ty::Other(x.def.name.clone()),
        _ => unnamed(),
    }
}
