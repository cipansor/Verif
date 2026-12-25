//! Numbers: literals, arithmetic, casts and constants.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::{Eval, Known, show};
use crate::mir::exec::float::{self, Float};
use crate::mir::exec::{EnumValue, Value, binary, convert, discriminant, overflow_pred};
use crate::mir::parse::{BinOp, Int, Num, Ty};
use crate::smt;

/// `literal as T` types the literal itself, through a sign and nothing else. Any
/// other untyped expression under a cast is an `i32`.
pub(super) fn takes_the_cast(e: &Expr) -> bool {
    match e {
        Expr::Int(_, None) | Expr::Float(_, None) => true,
        Expr::Neg(e) | Expr::Not(e) => takes_the_cast(e),
        _ => false,
    }
}

impl Eval<'_, '_> {
    pub(super) fn complement(&self, e: &Expr, k: Known) -> Result<Known, String> {
        match self.settled(&k) {
            Value::Bool(p) => Ok(Known { value: Value::Bool(smt::not(p)), ..k }),
            Value::Word(v, int) if int != Int::Char => {
                let ones = smt::all_ones(int.width());
                Ok(Known { value: Value::Word(smt::bxor(v, ones), int), ..k })
            }
            Value::Float(x) => Err(format!("`!` does not apply to an `{}`", x.real.name())),
            v => Err(self.not_a(e, &v, "a number")),
        }
    }

    pub(super) fn negate(&self, e: &Expr, k: Known) -> Result<Known, String> {
        match self.settled(&k) {
            Value::Word(_, int) if !int.is_signed() => {
                Err(format!("cannot apply unary `-` to a `{}`", int.name()))
            }
            Value::Word(v, int) => {
                let min = smt::eq_const(v, int.min());
                if k.exact && smt::truth_of(min) != Some(false) {
                    return Err(overflows(int));
                }
                let given = smt::and(k.given, smt::not(min));
                let value = Value::Word(smt::sub(smt::word(0, int.width()), v), int);
                Ok(Known { value, given, ..k })
            }
            Value::Float(x) => Ok(Known { value: Value::Float(x.negated()), ..k }),
            v => Err(self.not_a(e, &v, "a number")),
        }
    }

    pub(super) fn cast(&self, e: &Expr, k: Known, to: Num) -> Result<Known, String> {
        let to = match to {
            Num::Int(to) => to,
            Num::Real(to) => {
                let value = match self.settled(&k) {
                    Value::Word(v, from) if from != Int::Char => float::from_int(v, from, to),
                    Value::Float(x) => Value::Float(self.s.cx.resized(&x, to, false)),
                    Value::Word(..) | Value::Bool(_) => {
                        return Err(format!("`{}` cannot be cast to an `{}`", show(e), to.name()));
                    }
                    v => return Err(self.not_a(e, &v, "a number")),
                };
                return Ok(Known { value, ..k });
            }
        };
        match self.settled(&k) {
            Value::Float(x) if to != Int::Char => Ok(Known { value: float::to_int(&x, to), ..k }),
            Value::Word(_, from) if to == Int::Char && !matches!(from, Int::U8 | Int::Char) => {
                Err(format!("only a `u8` can be cast to a `char`, not a `{}`", from.name()))
            }
            Value::Word(v, from) => Ok(Known { value: Value::Word(convert(v, from, to), to), ..k }),
            Value::Bool(p) if to != Int::Char => {
                let w = to.width();
                let v = smt::ite(p, smt::word(1, w), smt::word(0, w));
                Ok(Known { value: Value::Word(v, to), ..k })
            }
            // Its discriminant, which is not cast to anything but an integer.
            Value::Tag(def, tag) | Value::Enum(EnumValue { def, tag: Some(tag), .. })
                if to != Int::Char && def.is_fieldless() =>
            {
                Ok(Known { value: Value::Word(discriminant(&def, tag, to), to), ..k })
            }
            // The address.
            Value::Ptr(at) if to != Int::Char => {
                let v = convert(self.s.cx.number(self.memory(), &at), Int::Usize, to);
                Ok(Known { value: Value::Word(v, to), ..k })
            }
            v => Err(self.not_a(e, &v, "a number")),
        }
    }

    pub(super) fn shift(&self, op: BinOp, a: Known, eb: &Expr) -> Result<Known, String> {
        // A shift by a number that is not known has to be by less than the width.
        let outer = self.computed.replace(false);
        let b = self.known(eb, None);
        let computed = self.computed.replace(outer);
        self.computed.set(outer || computed);
        let b = b?;
        let (Value::Word(_, int), Value::Word(n, by)) = (self.settled(&a), self.settled(&b)) else {
            return Err("a shift needs two numbers".into());
        };
        if int == Int::Char || by == Int::Char {
            return Err("a `char` is not shifted, and nothing is by one".into());
        }
        // Read without its sign, a negative number is too large already.
        let below = smt::ult_const(n, int.width().into());
        if !b.exact {
            self.need(below, format!("`{}` to be less than {}", show(eb), int.width()), !computed);
            let value = binary(op, &self.settled(&a), &self.settled(&b));
            let given = smt::and(a.given, b.given);
            return Ok(Known { given, ..Known::plain(value) });
        }
        if smt::truth_of(below) != Some(true) {
            return Err(format!("a `{}` cannot be shifted by {}", int.name(), show(eb)));
        }
        let value = binary(op, &self.settled(&a), &self.settled(&b));
        Ok(Known { value, ..a })
    }

    pub(super) fn arithmetic(
        &self,
        op: BinOp,
        (ea, a): (&Expr, Known),
        (eb, b): (&Expr, Known),
    ) -> Result<Known, String> {
        let (x, y) = (self.settled(&a), self.settled(&b));
        if let (Value::Bool(p), Value::Bool(q)) = (&x, &y) {
            let value = binary(op, &Value::Bool(*p), &Value::Bool(*q));
            if value == Value::Unknown {
                return Err(format!("`{}` does not apply to a `bool`", op.symbol()));
            }
            return Ok(Known { given: smt::and(a.given, b.given), ..Known::plain(value) });
        }
        if let (Value::Float(f), Value::Float(_)) = (&x, &y) {
            if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) {
                return Err(format!("`{}` does not apply to an `{}`", op.symbol(), f.real.name()));
            }
            let value = self.s.cx.operate(op, &x, &y, false);
            if value == Value::Unknown {
                return Err(format!("the sign of a zero that `{}` can be is open", show(eb)));
            }
            return Ok(Known { given: smt::and(a.given, b.given), ..Known::plain(value) });
        }
        let (Value::Word(_, int), Value::Word(d, _)) = (&x, &y) else {
            let (e, v) = if matches!(x, Value::Word(..)) { (eb, &y) } else { (ea, &x) };
            return Err(self.not_a(e, v, "a number"));
        };
        let int = *int;
        if int == Int::Char {
            return Err(format!("`{}` does not apply to a `char`", op.symbol()));
        }
        let divides = matches!(op, BinOp::Div | BinOp::Rem);
        let (n, w) = (x.word().expect("a number"), int.width());
        let zero = smt::eq_const(*d, 0);
        if divides && b.exact && smt::truth_of(zero) != Some(false) {
            return Err("the clause divides by zero".into());
        }
        let least = smt::and(smt::eq_const(n, int.min()), smt::eq(*d, smt::all_ones(w)));
        if a.exact && b.exact {
            // rustc works it out, and refuses what does not fit.
            let over = match op {
                BinOp::Div | BinOp::Rem if int.is_signed() => least,
                _ => overflow_pred(op, n, *d, int.is_signed()).unwrap_or(smt::truth(false)),
            };
            return match smt::truth_of(over) {
                Some(false) => Ok(Known { value: binary(op, &x, &y), ..a }),
                _ => Err(overflows(int)),
            };
        }
        if divides {
            // Reading the operands again says whether the function computes them.
            let reads = |e: &Expr| {
                let outer = self.computed.replace(false);
                let _ = self.term(e, Some(Num::Int(int)));
                self.computed.replace(outer)
            };
            let entry = !reads(eb);
            if !b.exact {
                self.need(smt::not(zero), format!("`{} != 0`", show(eb)), entry);
            }
            if int.is_signed() && smt::truth_of(least) != Some(false) {
                let what = format!("`{} / {}` not to overflow", show(ea), show(eb));
                self.need(smt::not(least), what, entry && !reads(ea));
            }
        }
        let mut given = smt::and(a.given, b.given);
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            // In Rust the clause would panic there, so it is not true, and not false.
            let over =
                overflow_pred(op, n, *d, int.is_signed()).ok_or("the product is not followed")?;
            given = smt::and(given, smt::not(over));
        }
        Ok(Known { value: binary(op, &x, &y), exact: false, given, fields: false })
    }
}

pub(super) fn same_type(a: Num, b: Num) -> Result<Num, String> {
    if a == b {
        return Ok(a);
    }
    Err(format!("a `{}` and a `{}` cannot be combined", a.name(), b.name()))
}

pub(super) fn same_int(a: Int, b: Int) -> Result<Int, String> {
    same_type(Num::Int(a), Num::Int(b)).map(|_| a)
}

pub(super) fn overflows(int: Int) -> String {
    format!("the arithmetic overflows `{}`", int.name())
}

/// A literal with a point or an exponent, of a known type.
pub(super) fn decimal(x: &str, num: Num) -> Result<Known, String> {
    let Num::Real(real) = num else {
        return Err(format!("the literal `{x}` is not a `{}`", num.name()));
    };
    let bits = real
        .literal(x)
        .ok_or_else(|| format!("the literal `{x}` is out of range for `{}`", real.name()))?;
    Ok(Known::plain(Value::Float(Float::constant(bits, real))))
}

/// A literal of a known type, with the sign written in front of it.
pub(super) fn literal(k: u128, negative: bool, num: Num) -> Result<Known, String> {
    let Num::Int(int) = num else {
        let name = num.name();
        return Err(format!("the literal `{k}` is an integer: as an `{name}` it is `{k}.0`"));
    };
    if int == Int::Char {
        return Err("a number is not a `char`".into());
    }
    if negative && !int.is_signed() {
        return Err(format!("cannot apply unary `-` to a `{}`", int.name()));
    }
    let most = if negative { int.min() } else { int.max() };
    if k > most {
        let sign = if negative { "-" } else { "" };
        return Err(format!("the literal `{sign}{k}` is out of range for `{}`", int.name()));
    }
    let bits = if negative { k.wrapping_neg() & smt::mask(int.width()) } else { k };
    Ok(Known::exact(bits, int))
}

/// `i8::MIN`, `u16::MAX`, `u32::BITS`.
pub(super) fn type_constant(ty: &str, item: &str) -> Option<Known> {
    let int = Int::of(&Ty::parse(ty)).filter(|i| *i != Int::Char)?;
    Some(match item {
        "MIN" => Known::exact(int.min(), int),
        "MAX" => Known::exact(int.max(), int),
        "BITS" => Known::exact(int.width().into(), Int::U32),
        _ => return None,
    })
}
