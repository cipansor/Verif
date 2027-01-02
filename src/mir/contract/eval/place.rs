//! Names, fields and elements.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::number::type_constant;
use crate::mir::contract::eval::{Eval, Known, Term, USIZE, show};
use crate::mir::exec::{EnumValue, Index, Seq, Step, Text, Value, constant};
use crate::mir::parse::Int;
use crate::smt::{self, Pred, Var};

impl Eval<'_, '_> {
    pub(super) fn name(&self, n: &str) -> Result<Known, String> {
        if let Some((_, k)) = self.locals.borrow().iter().rev().find(|(m, _)| m == n) {
            return Ok(k.clone());
        }
        if n == "ret" && self.s.ret.is_some() && self.s.names.contains_key(n) {
            return Err("`ret` is both the return value and a parameter here".into());
        }
        if let Some((then, _)) = self.s.entry.filter(|_| self.past.get()) {
            if let Some(v) = then.get(n) {
                return Ok(Known::plain(v.clone()));
            }
            if self.s.names.contains_key(n) {
                return Err(format!("`old({n})` has no meaning: `{n}` is no parameter"));
            }
        }
        if let Some(v) = self.s.names.get(n) {
            return Ok(Known::plain(v.clone()));
        }
        if let Some(why) = self.s.unclear.get(n) {
            return Err(format!("`{n}` {why}"));
        }
        if n == "ret" || n == "result" {
            if self.past.get() {
                return Err("`old(ret)` has no meaning: nothing was returned yet".into());
            }
            let ret = self.s.ret.ok_or("`ret` has a meaning only in an `ensures`")?;
            self.computed.set(true);
            return Ok(Known::plain(ret.clone()));
        }
        // A variant goes before a constant of the same name that the enum has.
        let variant = self.variant(n);
        if let Ok(Some((def, k))) = variant {
            let tag = smt::word(k.into(), def.tag_width());
            return Ok(Known::plain(Value::Tag(def, tag)));
        }
        // One of the crate goes before that of a type: there can be a module `u8`.
        if let Some(v) = self.s.words.consts.get(n) {
            if let Some(compiles) = self.s.words.compiles.get(n) {
                self.need(*compiles, format!("`{n}` to compile"), false);
            }
            let exact = v.word().is_some_and(|x| smt::const_of(x).is_some());
            return Ok(Known { exact, ..Known::plain(v.clone()) });
        }
        if let Some((ty, item)) = n.rsplit_once("::") {
            if let Some(k) = type_constant(ty, item) {
                return Ok(k);
            }
            // With or without the `std::` in front, which a `use` can give.
            if let Some(v) = self.s.cx.float_constant(ty, item) {
                return Ok(Known::plain(v));
            }
        }
        variant?;
        Err(format!("unknown name `{n}`"))
    }

    /// Whether a name is one of a variable here.
    pub(super) fn is_variable(&self, n: &str) -> bool {
        let then = self.s.entry.filter(|_| self.past.get()).is_some_and(|e| e.0.contains_key(n));
        let local = self.locals.borrow().iter().any(|(m, _)| m == n);
        local || then || self.s.names.contains_key(n) || self.s.unclear.contains_key(n)
    }

    /// The sequence that a place is, which has elements where it was declared as one of bytes. What
    /// `as_bytes()` gave is known to be a text, and is none.
    pub(super) fn as_written(&self, e: &Expr, s: Seq) -> Seq {
        if s.is_text() && self.is_of_elements(e) { Seq { text: Text::No, ..s } } else { s }
    }

    pub(super) fn field(&self, e: &Expr, name: &str) -> Result<Known, String> {
        let k = self.place(e)?;
        let base = match k.fields {
            true => self.s.cx.force(&k.value),
            false => self.settled(&k),
        };
        match base {
            Value::Record(ref def, _) => {
                let i = def
                    .position(name)
                    .ok_or_else(|| format!("unknown field `{name}` of `{}`", show(e)))?;
                if self.s.cx.layouts.is_field_passed_over(def, name, self.s.words.scope) {
                    return Err(format!(
                        "the field `{name}` of `{}` is not for everybody, and something else can \
                         be meant here",
                        show(e)
                    ));
                }
                let value = self.s.cx.part(&base, Step::Field(i as u32));
                Ok(Known { value, exact: false, given: k.given, fields: false })
            }
            Value::Enum(x) => {
                let i = x
                    .def
                    .position(name)
                    .ok_or_else(|| format!("unknown field `{name}` of `{}`", show(e)))?;
                let payload = &x.def.variants[i as usize].payload;
                if payload.fields.is_empty() {
                    return Err(format!("the variant `{name}` carries no value"));
                }
                let is = x
                    .is(i)
                    .ok_or_else(|| format!("which variant `{}` is is not known here", show(e)))?;
                let mut parts = self.payload(&x, i);
                let several = parts.len() > 1;
                let value = match several {
                    true => Value::Record(payload.clone(), parts),
                    false => parts.remove(0),
                };
                let given = smt::and(k.given, is);
                Ok(Known { value, exact: false, given, fields: several })
            }
            Value::Unknown => Err(self.not_a(e, &Value::Unknown, "")),
            _ => Err(format!("unknown field `{name}`: `{}` has no fields", show(e))),
        }
    }

    pub(super) fn index(&self, e: &Expr, i: &Expr) -> Result<Known, String> {
        if let Expr::Range(from, to, closed) = i {
            return self.slice(e, i, from.as_deref(), to.as_deref(), *closed);
        }
        let outer = self.computed.replace(false);
        let k = self.place(e)?;
        let seq = match self.settled(&k) {
            Value::Seq(s) => self.as_written(e, s),
            v => return Err(self.not_a(e, &v, "an array, a slice or a `Vec`")),
        };
        if seq.is_text() {
            return Err(format!("`{}` is a text, whose bytes are in `as_bytes()`", show(e)));
        }
        let Term::Is(at) = self.term(i, USIZE)? else { unreachable!("given a type") };
        let at_word = match self.settled(&at) {
            Value::Word(v, Int::Usize) => v,
            Value::Word(_, int) => {
                return Err(format!("a subscript is a `usize`, not a `{}`", int.name()));
            }
            Value::Float(x) => {
                return Err(format!("a subscript is a `usize`, not an `{}`", x.real.name()));
            }
            v => return Err(self.not_a(i, &v, "a number")),
        };
        let len = self.s.cx.settled(seq.len);
        // In Rust it panics past the end. What a sequence was filled with is known there too,
        // so it is not enough that a clause would hold of any element.
        let known = constant(len);
        if constant(at_word).zip(known).is_none_or(|(i, n)| i >= n) {
            let bound = match known {
                Some(n) if constant(at_word).is_none() => n.to_string(),
                _ => format!("{}.len()", show(e)),
            };
            let what = format!("`{} < {bound}`", show(i));
            self.need(smt::ult(at_word, len), what, !self.computed.get());
        }
        self.computed.set(outer || self.computed.get());
        let given = smt::and(k.given, at.given);
        let value = self.s.cx.element(&seq, Index::of(at_word));
        Ok(Known { value, exact: false, given, fields: false })
    }

    /// `s[a..b]`
    fn slice(
        &self,
        e: &Expr,
        range: &Expr,
        from: Option<&Expr>,
        to: Option<&Expr>,
        closed: bool,
    ) -> Result<Known, String> {
        let outer = self.computed.replace(false);
        let k = self.place(e)?;
        let seq = match self.settled(&k) {
            Value::Seq(s) => self.as_written(e, s),
            v => return Err(self.not_a(e, &v, "an array, a slice or a `Vec`")),
        };
        let len = self.s.cx.settled(seq.len);
        let (from, to, given) = self.ends(from, to, closed, len)?;
        let entry = !self.computed.get();
        let fits = smt::and(smt::ule(from, to), smt::ule(to, len));
        if smt::truth_of(fits) == Some(false) {
            return Err(format!("`{}` has no elements `{}`", show(e), show(range)));
        }
        self.need(fits, format!("`{}` to be inside `{}`", show(range), show(e)), entry);
        let whole = self.between_characters(&seq, from, to)?;
        self.need(whole, format!("`{}` to cut no character of `{}`", show(range), show(e)), entry);
        self.computed.set(outer || !entry);
        let part = self.between(&seq, from, to);
        Ok(Known { given: smt::and(k.given, given), ..Known::plain(part) })
    }

    /// Part of a sequence.
    pub(super) fn between(&self, s: &Seq, from: Var, to: Var) -> Value {
        let n = smt::sub(to, from);
        let step = if s.is_text() { Step::cut(from, n) } else { Step::window(from, n) };
        self.s.cx.part(&Value::Seq(s.clone()), step)
    }

    /// Whether a part of a text, where it is inside the text, has only whole characters.
    pub(super) fn between_characters(&self, s: &Seq, from: Var, to: Var) -> Result<Pred, String> {
        if !s.is_text() {
            return Ok(smt::truth(true));
        }
        let whole = |at| self.s.cx.is_boundary(s, at).ok_or("a text that is not known here");
        Ok(smt::and(whole(from)?, whole(to)?))
    }

    /// What a variant holds. A payload nothing wrote belongs to a variant the value is not,
    /// so the clause is not read there, whatever stands in for it.
    pub(super) fn payload(&self, x: &EnumValue, i: u32) -> Vec<Value> {
        let fields = &x.def.variants[i as usize].payload.fields;
        match x.payload.get(&i) {
            Some(parts) => parts.clone(),
            None => fields.iter().map(|f| self.s.cx.any(&f.ty, "")).collect(),
        }
    }
}
