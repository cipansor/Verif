//! Numbers: literals, arithmetic, casts and constants.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::{Eval, Known, show};
use crate::mir::exec::{Value, binary, convert, overflow_pred};
use crate::mir::parse::{BinOp, Int, Ty};
use crate::smt;

pub(super) fn mask(int: Int) -> u64 {
    if int.width() == 64 { u64::MAX } else { (1 << int.width()) - 1 }
}

/// The bits a number is stored as.
pub(super) fn pattern(k: i128, int: Int) -> u64 {
    k as u64 & mask(int)
}

/// The number a bit pattern stands for.
pub(super) fn number(bits: u64, int: Int) -> i128 {
    let sign = 1u64 << (int.width() - 1);
    if int.is_signed() && bits & sign != 0 {
        i128::from(bits) - (1i128 << int.width())
    } else {
        i128::from(bits)
    }
}

pub(super) fn fits(k: i128, int: Int) -> bool {
    let w = u32::from(int.width());
    match int.is_signed() {
        true => (-(1i128 << (w - 1))..1i128 << (w - 1)).contains(&k),
        false => (0..1i128 << w).contains(&k),
    }
}

/// `literal as T` types the literal itself, through a sign and nothing else. Any
/// other untyped expression under a cast is an `i32`.
pub(super) fn takes_the_cast(e: &Expr) -> bool {
    match e {
        Expr::Int(_, None) => true,
        Expr::Neg(e) | Expr::Not(e) => takes_the_cast(e),
        _ => false,
    }
}

impl Eval<'_, '_> {
    pub(super) fn complement(&self, e: &Expr, k: Known) -> Result<Known, String> {
        match self.settled(&k) {
            Value::Bool(p) => Ok(Known { value: Value::Bool(smt::not(p)), ..k }),
            Value::Word(v, int) if int != Int::Char => Ok(match k.exact {
                Some(x) => Known::exact(number(pattern(!x, int), int), int),
                None => {
                    let ones = smt::all_ones(int.width());
                    Known { value: Value::Word(smt::bxor(v, ones), int), ..k }
                }
            }),
            v => Err(self.not_a(e, &v, "a number")),
        }
    }

    pub(super) fn negate(&self, e: &Expr, k: Known) -> Result<Known, String> {
        match (self.settled(&k), k.exact) {
            (Value::Word(_, int), _) if !int.is_signed() => {
                Err(format!("cannot apply unary `-` to a `{}`", int.name()))
            }
            (Value::Word(_, int), Some(x)) => in_range(-x, int),
            (Value::Word(v, int), None) => {
                let min = smt::eq_const(v, 1 << (int.width() - 1));
                let given = smt::and(k.given, smt::not(min));
                let value = Value::Word(smt::sub(smt::word(0, int.width()), v), int);
                Ok(Known { value, given, ..k })
            }
            (v, _) => Err(self.not_a(e, &v, "a number")),
        }
    }

    pub(super) fn cast(&self, e: &Expr, k: Known, to: Int) -> Result<Known, String> {
        match self.settled(&k) {
            Value::Word(_, from) if to == Int::Char && !matches!(from, Int::U8 | Int::Char) => {
                Err(format!("only a `u8` can be cast to a `char`, not a `{}`", from.name()))
            }
            Value::Word(v, from) => Ok(match k.exact {
                Some(x) => Known::exact(number(pattern(x, to), to), to),
                None => Known { value: Value::Word(convert(v, from, to), to), ..k },
            }),
            Value::Bool(p) if to != Int::Char => {
                let w = to.width();
                let v = smt::ite(p, smt::word(1, w), smt::word(0, w));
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
        let Some(n) = b.exact else {
            // Read without its sign, a negative number is too large already.
            let below = smt::ult_const(n, u64::from(int.width()));
            self.need(below, format!("`{}` to be less than {}", show(eb), int.width()), !computed);
            let value = binary(op, &self.settled(&a), &self.settled(&b));
            let given = smt::and(a.given, b.given);
            return Ok(Known { given, ..Known::plain(value) });
        };
        if !(0..i128::from(int.width())).contains(&n) {
            return Err(format!("a `{}` cannot be shifted by {n}", int.name()));
        }
        if let Some(x) = a.exact {
            let r = if op == BinOp::Shl { x << n } else { x >> n };
            return Ok(Known::exact(number(pattern(r, int), int), int));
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
        let (Value::Word(_, int), Value::Word(d, _)) = (&x, &y) else {
            let (e, v) = if matches!(x, Value::Word(..)) { (eb, &y) } else { (ea, &x) };
            return Err(self.not_a(e, v, "a number"));
        };
        let int = *int;
        if int == Int::Char {
            return Err(format!("`{}` does not apply to a `char`", op.symbol()));
        }
        let divides = matches!(op, BinOp::Div | BinOp::Rem);
        if divides && b.exact == Some(0) {
            return Err("the clause divides by zero".into());
        }
        if let (Some(p), Some(q)) = (a.exact, b.exact) {
            if op == BinOp::Rem && q == -1 && !fits(-p, int) {
                return Err(overflows(int));
            }
            return in_range(
                match op {
                    BinOp::Add => p + q,
                    BinOp::Sub => p - q,
                    BinOp::Mul => p.checked_mul(q).ok_or_else(|| overflows(int))?,
                    BinOp::Div => p / q,
                    BinOp::Rem => p % q,
                    BinOp::BitAnd => p & q,
                    BinOp::BitOr => p | q,
                    _ => p ^ q,
                },
                int,
            );
        }
        if divides {
            // Reading the operands again says whether the function computes them.
            let reads = |e: &Expr| {
                let outer = self.computed.replace(false);
                let _ = self.term(e, Some(int));
                self.computed.replace(outer)
            };
            let entry = !reads(eb);
            if b.exact.is_none() {
                let nonzero = smt::not(smt::eq_const(*d, 0));
                self.need(nonzero, format!("`{} != 0`", show(eb)), entry);
            }
            if int.is_signed() && b.exact.is_none_or(|k| k == -1) {
                let (n, w) = (x.word().expect("a number"), int.width());
                let min = smt::eq_const(n, 1 << (w - 1));
                let over = smt::and(min, smt::eq(*d, smt::all_ones(w)));
                let what = format!("`{} / {}` not to overflow", show(ea), show(eb));
                self.need(smt::not(over), what, entry && !reads(ea));
            }
        }
        let mut given = smt::and(a.given, b.given);
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            // In Rust the clause would panic there, so it is not true, and not false.
            let (x, y) = (x.word().expect("a number"), *d);
            let over =
                overflow_pred(op, x, y, int.is_signed()).ok_or("the product is not followed")?;
            given = smt::and(given, smt::not(over));
        }
        Ok(Known { value: binary(op, &x, &y), exact: None, given, fields: false })
    }
}

pub(super) fn same_type(a: Int, b: Int) -> Result<Int, String> {
    if a == b {
        return Ok(a);
    }
    Err(format!("a `{}` and a `{}` cannot be combined", a.name(), b.name()))
}

pub(super) fn overflows(int: Int) -> String {
    format!("the arithmetic overflows `{}`", int.name())
}

pub(super) fn in_range(k: i128, int: Int) -> Result<Known, String> {
    if fits(k, int) { Ok(Known::exact(k, int)) } else { Err(overflows(int)) }
}

/// A literal of a known type, with the sign written in front of it.
pub(super) fn literal(k: u128, negative: bool, int: Int) -> Result<Known, String> {
    if int == Int::Char {
        return Err("a number is not a `char`".into());
    }
    if negative && !int.is_signed() {
        return Err(format!("cannot apply unary `-` to a `{}`", int.name()));
    }
    let value = i128::try_from(k).ok().map(|k| if negative { -k } else { k });
    match value.filter(|k| fits(*k, int)) {
        Some(k) => Ok(Known::exact(k, int)),
        None => {
            let sign = if negative { "-" } else { "" };
            Err(format!("the literal `{sign}{k}` is out of range for `{}`", int.name()))
        }
    }
}

/// `i8::MIN`, `u16::MAX`, `u32::BITS`.
pub(super) fn type_constant(ty: &str, item: &str) -> Result<Option<Known>, String> {
    let parsed = Ty::parse(ty);
    if matches!(parsed, Ty::U128 | Ty::I128) {
        return Err(format!("`{ty}` is wider than the 64-bit engine can hold"));
    }
    let Some(int) = Int::of(&parsed).filter(|i| *i != Int::Char) else { return Ok(None) };
    let w = u32::from(int.width());
    Ok(match (item, int.is_signed()) {
        ("MIN", true) => Some(Known::exact(-(1i128 << (w - 1)), int)),
        ("MAX", true) => Some(Known::exact((1i128 << (w - 1)) - 1, int)),
        ("MIN", false) => Some(Known::exact(0, int)),
        ("MAX", false) => Some(Known::exact((1i128 << w) - 1, int)),
        ("BITS", _) => Some(Known::exact(i128::from(w), Int::U32)),
        _ => None,
    })
}
