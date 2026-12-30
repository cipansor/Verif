//! Floating point numbers.
//!
//! The arithmetic is that of [`crate::float`]. This adds what Rust leaves open, since a proof
//! has to hold however it turns out:
//!
//! * Which NaN an operation gives. Its sign and its fraction can be any, and two runs of one
//!   operation can give two. Only `-x`, `abs`, `copysign` and `to_bits` can tell.
//! * Which zero `max`, `min` and `clamp` give, where there is one of each sign. Dividing by it
//!   can tell, and so can everything that asks for its sign.
//!
//! The executor makes a variable of each such choice. A clause and a closure that is asked
//! about any item of many are formulas, where one variable would stand for the choices of all
//! the items at once. There it is noted that the choice is not known, and what would tell is
//! refused.

use crate::float::{self as ieee, Rounding};
use crate::mir::exec::arith::binary;
use crate::mir::exec::layout::EnumDef;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::Value;
use crate::mir::parse::path::std_path;
use crate::mir::parse::{BinOp, Int, Real, Ty};
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// A floating point number, as far as it is known.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Float {
    /// Its bits. Where they are a NaN `nan` says which it is.
    pub(crate) bits: Var,
    pub(crate) real: Real,
    nan: Nan,
    /// Whether the sign may be the other one where this is zero.
    either_zero: bool,
}

/// Which NaN a number is where it is one.
#[derive(Clone, Debug, PartialEq)]
enum Nan {
    /// The one that the bits are.
    This,
    /// Any. The number is that of the choice.
    Any(u32, Sign),
    /// Not known.
    Lost,
    /// The first where the condition holds.
    Either(Pred, Rc<Nan>, Rc<Nan>),
}

/// The sign of a NaN of which the rest is open.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Sign {
    Open,
    /// Not the one that was chosen: `-x`.
    Flipped,
    /// Negative where this holds: `x.abs()`, `x.copysign(y)`.
    Is(Pred),
}

impl Nan {
    /// The same NaN with something done to its sign. One that is there in bits has it done to
    /// its bits.
    fn signed(&self, change: &dyn Fn(Sign) -> Sign) -> Nan {
        match self {
            Nan::This => Nan::This,
            Nan::Lost => Nan::Lost,
            Nan::Any(n, sign) => Nan::Any(*n, change(*sign)),
            Nan::Either(c, a, b) => {
                Nan::Either(*c, Rc::new(a.signed(change)), Rc::new(b.signed(change)))
            }
        }
    }
}

impl Float {
    /// The number with exactly these bits.
    pub(crate) fn of(bits: Var, real: Real) -> Float {
        Float { bits, real, nan: Nan::This, either_zero: false }
    }

    pub(crate) fn constant(bits: u128, real: Real) -> Float {
        Float::of(smt::word(bits, real.width()), real)
    }

    /// The first where the condition holds. `None` for two of different types.
    pub(crate) fn either(c: Pred, a: &Float, b: &Float) -> Option<Float> {
        (a.real == b.real).then(|| Float {
            bits: smt::ite(c, a.bits, b.bits),
            real: a.real,
            nan: match a.nan == b.nan {
                true => a.nan.clone(),
                false => Nan::Either(c, Rc::new(a.nan.clone()), Rc::new(b.nan.clone())),
            },
            either_zero: a.either_zero || b.either_zero,
        })
    }

    /// The same with its bits worked out.
    pub(crate) fn settled(self, settle: impl Fn(Var) -> Var) -> Float {
        Float { bits: settle(self.bits), ..self }
    }

    /// Whether it is certain that this is no NaN.
    fn is_a_number(&self) -> bool {
        smt::truth_of(ieee::is_nan(self.bits)) == Some(false)
    }

    /// Whether the sign matters and is not known.
    fn may_be_either_zero(&self) -> bool {
        self.either_zero && smt::truth_of(ieee::is_zero(self.bits)) != Some(false)
    }

    pub(crate) fn negated(&self) -> Float {
        let flip = |sign| match sign {
            Sign::Open => Sign::Flipped,
            Sign::Flipped => Sign::Open,
            Sign::Is(p) => Sign::Is(smt::not(p)),
        };
        Float { bits: ieee::neg(self.bits), nan: self.nan.signed(&flip), ..self.clone() }
    }

    fn with_sign(&self, negative: Pred) -> Float {
        let size = ieee::abs(self.bits);
        Float {
            bits: smt::ite(negative, ieee::neg(size), size),
            nan: self.nan.signed(&|_| Sign::Is(negative)),
            either_zero: false,
            ..*self
        }
    }
}

/// What a method gives.
pub(crate) struct Made {
    pub(crate) value: Value,
    /// When it panics instead.
    pub(crate) panics: Option<Pred>,
}

/// Why a method has no answer here.
const OPEN: &str = "reads the sign or the bits of a number of which Rust leaves them open: \
                    those of a NaN that arithmetic gives, or the sign of a zero that `max`, \
                    `min` or `clamp` gives";

/// How two numbers compare. Nothing is less than a NaN, more than one or equal to one.
pub(crate) fn compare(op: BinOp, x: &Float, y: &Float) -> Option<Pred> {
    let (x, y) = (x.bits, y.bits);
    Some(match op {
        BinOp::Eq => ieee::eq(x, y),
        BinOp::Ne => smt::not(ieee::eq(x, y)),
        BinOp::Lt => ieee::lt(x, y),
        BinOp::Le => ieee::le(x, y),
        BinOp::Gt => ieee::lt(y, x),
        BinOp::Ge => ieee::le(y, x),
        _ => return None,
    })
}

impl Symbols<'_> {
    /// `a op b` on numbers of any type or on `bool`s. A choice that it leaves open is made a
    /// variable where this `chooses`.
    pub(crate) fn operate(&self, op: BinOp, a: &Value, b: &Value, chooses: bool) -> Value {
        match (a, b) {
            (Value::Float(x), Value::Float(y)) if !op.is_comparison() && x.real == y.real => {
                self.compute(op, x, y, chooses).map_or(Value::Unknown, Value::Float)
            }
            _ => binary(op, a, b),
        }
    }

    fn compute(&self, op: BinOp, x: &Float, y: &Float, chooses: bool) -> Option<Float> {
        let bits = match op {
            BinOp::Add => ieee::add(x.bits, y.bits),
            BinOp::Sub => ieee::sub(x.bits, y.bits),
            BinOp::Mul => ieee::mul(x.bits, y.bits),
            // One zero gives an infinity and the other one the other.
            BinOp::Div if y.may_be_either_zero() => return None,
            BinOp::Div => ieee::div(x.bits, y.bits),
            BinOp::Rem => ieee::rem(x.bits, y.bits),
            _ => return None,
        };
        // With another sign of a zero in it the result is the same, or the other zero.
        Some(self.open(bits, x.real, x.either_zero || y.either_zero, chooses))
    }

    /// The result of an operation: if it is a NaN, it is any.
    fn open(&self, bits: Var, real: Real, either_zero: bool, chooses: bool) -> Float {
        let f = Float { either_zero, ..Float::of(bits, real) };
        let nan = match (f.is_a_number(), chooses) {
            (true, _) => Nan::This,
            (_, true) => {
                let mut nans = self.nans.borrow_mut();
                nans.push(None);
                Nan::Any(nans.len() as u32 - 1, Sign::Open)
            }
            _ => Nan::Lost,
        };
        Float { nan, ..f }
    }

    /// `f32::NAN` and `f64::NAN`. Which one that is Rust does not say, but it is one.
    fn nan(&self, real: Real) -> Float {
        let nan = Nan::Any(u32::from(real == Real::F64), Sign::Open);
        Float { nan, ..Float::of(ieee::nan(real.width()), real) }
    }

    /// `x.to_bits()`, where they are known.
    pub(crate) fn exact_bits(&self, f: &Float) -> Option<Var> {
        if f.may_be_either_zero() {
            return None;
        }
        match f.is_a_number() {
            true => Some(f.bits),
            false => self.with_nan(&f.nan, f),
        }
    }

    fn with_nan(&self, nan: &Nan, f: &Float) -> Option<Var> {
        Some(match nan {
            Nan::This => f.bits,
            Nan::Lost => return None,
            Nan::Any(n, sign) => {
                let known = self.nans.borrow()[*n as usize];
                let any = known.unwrap_or_else(|| {
                    // The highest bit is the sign and the ones below it the fraction.
                    let any = self.hidden(f.real.width());
                    self.nans.borrow_mut()[*n as usize] = Some(any);
                    any
                });
                let any = smt::bor(any, ieee::abs(infinity(f.real)));
                // One without a fraction would be an infinity.
                let any =
                    smt::ite(ieee::is_nan(any), any, smt::bor(any, ieee::nan(f.real.width())));
                let any = match sign {
                    Sign::Open => any,
                    Sign::Flipped => ieee::neg(any),
                    Sign::Is(p) => {
                        let plain = ieee::abs(any);
                        smt::ite(*p, ieee::neg(plain), plain)
                    }
                };
                smt::ite(ieee::is_nan(f.bits), any, f.bits)
            }
            Nan::Either(c, a, b) => smt::ite(*c, self.with_nan(a, f)?, self.with_nan(b, f)?),
        })
    }

    /// `x as T` for another floating point type.
    pub(crate) fn resized(&self, f: &Float, to: Real, chooses: bool) -> Float {
        match f.real == to {
            true => f.clone(),
            false => self.open(ieee::convert(f.bits, to.width()), to, f.either_zero, chooses),
        }
    }

    /// The greater of two numbers, or the less. One that is NaN does not count.
    fn extreme_of(&self, x: &Float, y: &Float, max: bool, chooses: bool) -> Float {
        let less = |a: &Float, b: &Float| match max {
            true => ieee::lt(a.bits, b.bits),
            false => ieee::lt(b.bits, a.bits),
        };
        let second = smt::or(ieee::is_nan(x.bits), less(x, y));
        let bits = smt::ite(second, y.bits, x.bits);
        let either = x.either_zero || y.either_zero;
        self.any_zero(bits, x.real, &[x, y], either, chooses)
    }

    /// A number that some others gave, which is either zero where there is one of each sign
    /// among them.
    fn any_zero(
        &self,
        bits: Var,
        real: Real,
        of: &[&Float],
        either_zero: bool,
        chooses: bool,
    ) -> Float {
        let zero = |sign: bool| {
            let is = |f: &&Float| {
                let negative = ieee::is_sign_negative(f.bits);
                let this = if sign { negative } else { smt::not(negative) };
                smt::and(ieee::is_zero(f.bits), this)
            };
            smt::any(&of.iter().map(is).collect::<Vec<_>>())
        };
        let mixed = smt::and(ieee::is_zero(bits), smt::and(zero(true), zero(false)));
        if smt::truth_of(mixed) == Some(false) {
            return self.open(bits, real, either_zero, chooses);
        }
        if !chooses {
            return self.open(bits, real, true, chooses);
        }
        let other = smt::and(mixed, self.hidden(1).eq_val(1));
        self.open(smt::ite(other, ieee::neg(bits), bits), real, either_zero, chooses)
    }

    /// What a method of `f32` or `f64` gives. `None` for one that is not here: those of which
    /// Rust does not say how precise they are, such as `sin` and `powi`, are not.
    pub(crate) fn float_method(
        &self,
        name: &str,
        x: &Float,
        args: &[Value],
        chooses: bool,
    ) -> Option<Result<Made, String>> {
        let real = x.real;
        let made = |value| Some(Ok(Made { value, panics: None }));
        let holds = |p| made(Value::Bool(p));
        let number = |f| made(Value::Float(f));
        let open = || Some(Err(format!("`{name}` {OPEN}")));
        let args: Vec<&Float> = args
            .iter()
            .map(|v| match v {
                Value::Float(y) if y.real == real => Some(y),
                _ => None,
            })
            .collect::<Option<_>>()?;
        let one = || Float::constant(real.literal("1.0").expect("a number"), real);
        let least = || smt::word(least_normal(real), real.width());
        let rounded = |how| self.open(ieee::round(how, x.bits), real, x.either_zero, chooses);
        match (name, &args[..]) {
            ("is_nan", []) => holds(ieee::is_nan(x.bits)),
            ("is_infinite", []) => holds(ieee::is_infinite(x.bits)),
            ("is_finite", []) => holds(ieee::is_finite(x.bits)),
            ("is_normal", []) => {
                let large = ieee::le(least(), ieee::abs(x.bits));
                holds(smt::and(large, ieee::is_finite(x.bits)))
            }
            ("is_subnormal", []) => {
                let small = ieee::lt(ieee::abs(x.bits), least());
                holds(smt::and(small, smt::not(ieee::is_zero(x.bits))))
            }
            ("is_sign_negative" | "is_sign_positive", []) => {
                let Some(bits) = self.exact_bits(x) else { return open() };
                let negative = ieee::is_sign_negative(bits);
                holds(if name.ends_with("negative") { negative } else { smt::not(negative) })
            }
            ("to_bits", []) => match self.exact_bits(x) {
                Some(bits) => made(Value::Word(bits, real.bits())),
                None => open(),
            },
            ("abs", []) => number(x.with_sign(smt::truth(false))),
            ("copysign", [y]) => match self.exact_bits(y) {
                Some(y) => number(x.with_sign(ieee::is_sign_negative(y))),
                None => open(),
            },
            ("signum", []) if x.may_be_either_zero() => open(),
            ("signum", []) => {
                let sign = ieee::copysign(one().bits, x.bits);
                let bits = smt::ite(ieee::is_nan(x.bits), ieee::nan(real.width()), sign);
                number(self.open(bits, real, false, chooses))
            }
            ("recip", []) => match self.compute(BinOp::Div, &one(), x, chooses) {
                Some(f) => number(f),
                None => open(),
            },
            ("sqrt", []) => number(self.open(ieee::sqrt(x.bits), real, x.either_zero, chooses)),
            ("floor", []) => number(rounded(Rounding::Down)),
            ("ceil", []) => number(rounded(Rounding::Up)),
            ("trunc", []) => number(rounded(Rounding::ToZero)),
            ("round", []) => number(rounded(Rounding::Nearest)),
            ("round_ties_even", []) => number(rounded(Rounding::NearestEven)),
            ("fract", []) => {
                let whole = Float { bits: ieee::round(Rounding::ToZero, x.bits), ..x.clone() };
                number(self.compute(BinOp::Sub, x, &whole, chooses)?)
            }
            // What is left is exact, and so is what is added to it but for one rounding.
            ("rem_euclid", [y]) => {
                let left = ieee::rem(x.bits, y.bits);
                let zero = smt::word(0, real.width());
                let up = ieee::add(left, ieee::abs(y.bits));
                let bits = smt::ite(ieee::lt(left, zero), up, left);
                number(self.open(bits, real, x.either_zero, chooses))
            }
            ("next_up", []) => number(next_up(x)),
            ("next_down", []) => number(next_up(&x.negated()).negated()),
            ("max" | "min", [y]) => number(self.extreme_of(x, y, name == "max", chooses)),
            ("partial_cmp", [y]) => {
                let nan = smt::or(ieee::is_nan(x.bits), ieee::is_nan(y.bits));
                let order = Value::ordering(ieee::lt(x.bits, y.bits), ieee::eq(x.bits, y.bits));
                let def = EnumDef::option(Ty::Other("std::cmp::Ordering".into()));
                made(Value::some(&def, smt::not(nan), order))
            }
            ("clamp", [low, high]) => {
                let fits = ieee::le(low.bits, high.bits);
                let bits = smt::ite(ieee::lt(x.bits, low.bits), low.bits, x.bits);
                let bits = smt::ite(ieee::lt(high.bits, bits), high.bits, bits);
                let either = x.either_zero || low.either_zero || high.either_zero;
                let v = self.any_zero(bits, real, &[x, low, high], either, chooses);
                Some(Ok(Made { value: Value::Float(v), panics: Some(smt::not(fits)) }))
            }
            ("total_cmp", [y]) => {
                let both = self.exact_bits(x).zip(self.exact_bits(y));
                let Some((x, y)) = both else { return open() };
                // The bits as a number with a sign, but that those of the negative ones go
                // the other way.
                let place = |v: Var| {
                    let size = ieee::abs(v);
                    smt::ite(ieee::is_sign_negative(v), smt::bxor(v, magnitudes(real)), size)
                };
                let (x, y) = (place(x), place(y));
                made(Value::ordering(smt::slt(x, y), smt::eq(x, y)))
            }
            _ => None,
        }
    }

    /// `f32::MAX`, `core::f32::<impl f32>::MAX`, or `PI` of `std::f64::consts`: the constant
    /// `name` of the type or the module `path`.
    pub(crate) fn float_constant(&self, path: &str, name: &str) -> Option<Value> {
        let path = std_path(path).unwrap_or(path);
        let (ty, rest) = path.split_once("::").unwrap_or((path, ""));
        let real = Real::of(&Ty::parse(ty))?;
        match rest {
            "consts" => mathematical(real, name),
            _ if rest.is_empty() || rest == format!("<impl {ty}>") => self.of_type(real, name),
            _ => None,
        }
    }

    /// A constant of `f32` or `f64` itself.
    fn of_type(&self, real: Real, name: &str) -> Option<Value> {
        macro_rules! of {
            ($($consts:ident)*) => {
                match (name, real) {
                    $((stringify!($consts), Real::F32) => Some(f32::$consts.to_bits().into()),
                    (stringify!($consts), Real::F64) => Some(f64::$consts.to_bits().into()),)*
                    _ => None,
                }
            };
        }
        let known: Option<u128> = of!(MAX MIN EPSILON INFINITY NEG_INFINITY MIN_POSITIVE);
        if let Some(bits) = known {
            return Some(Value::Float(Float::constant(bits, real)));
        }
        let of = |single: i32, double: i32| match real {
            Real::F32 => single,
            Real::F64 => double,
        };
        let (n, int) = match name {
            "NAN" => return Some(Value::Float(self.nan(real))),
            "RADIX" => (2, Int::U32),
            "MANTISSA_DIGITS" => {
                (of(f32::MANTISSA_DIGITS as i32, f64::MANTISSA_DIGITS as i32), Int::U32)
            }
            "DIGITS" => (of(f32::DIGITS as i32, f64::DIGITS as i32), Int::U32),
            "MIN_EXP" => (of(f32::MIN_EXP, f64::MIN_EXP), Int::I32),
            "MAX_EXP" => (of(f32::MAX_EXP, f64::MAX_EXP), Int::I32),
            "MIN_10_EXP" => (of(f32::MIN_10_EXP, f64::MIN_10_EXP), Int::I32),
            "MAX_10_EXP" => (of(f32::MAX_10_EXP, f64::MAX_10_EXP), Int::I32),
            _ => return None,
        };
        Some(Value::int(int.bits(n.into()), int))
    }
}

/// A constant of `std::f32::consts` or `std::f64::consts`.
fn mathematical(real: Real, name: &str) -> Option<Value> {
    macro_rules! of {
        ($($consts:ident)*) => {
            match (name, real) {
                $((stringify!($consts), Real::F32) => {
                    Some(std::f32::consts::$consts.to_bits().into())
                }
                (stringify!($consts), Real::F64) => {
                    Some(std::f64::consts::$consts.to_bits().into())
                })*
                _ => None,
            }
        };
    }
    let bits: Option<u128> = of!(
        PI TAU FRAC_PI_2 FRAC_PI_3 FRAC_PI_4 FRAC_PI_6 FRAC_PI_8 FRAC_1_PI FRAC_2_PI
        FRAC_2_SQRT_PI SQRT_2 FRAC_1_SQRT_2 E LOG2_E LOG2_10 LOG10_E LOG10_2 LN_2 LN_10
    );
    Some(Value::Float(Float::constant(bits?, real)))
}

/// A number as a counterexample has it: as Rust writes it, and by its bits where it is a NaN
/// that is not the usual one.
pub(crate) fn shown(bits: u128, real: Real) -> String {
    let (text, usual) = match real {
        Real::F32 => {
            let x = f32::from_bits(bits as u32);
            (format!("{x:?}"), !x.is_nan() || bits == 0x7fc0_0000)
        }
        Real::F64 => {
            let x = f64::from_bits(bits as u64);
            (format!("{x:?}"), !x.is_nan() || bits == 0x7ff8 << 48)
        }
    };
    if usual { text } else { format!("NaN ({bits:#x})") }
}

/// `x as T` for an integer type: NaN is 0 and what is too large the largest one.
pub(crate) fn to_int(x: &Float, int: Int) -> Value {
    Value::Word(ieee::to_int(x.bits, int.is_signed(), int.width()), int)
}

/// `n as f32` or `n as f64`.
pub(crate) fn from_int(n: Var, int: Int, real: Real) -> Value {
    Value::Float(Float::of(ieee::from_int(n, int.is_signed(), real.width()), real))
}

/// The next number up. The bits of the positive ones are in order, and those of the negative
/// ones the other way round.
fn next_up(x: &Float) -> Float {
    let w = x.real.width();
    let one = smt::word(1, w);
    let next =
        smt::ite(ieee::is_sign_negative(x.bits), smt::sub(x.bits, one), smt::add(x.bits, one));
    let next = smt::ite(ieee::is_zero(x.bits), one, next);
    let stays = smt::or(ieee::is_nan(x.bits), smt::eq(x.bits, infinity(x.real)));
    Float { bits: smt::ite(stays, x.bits, next), either_zero: false, ..x.clone() }
}

fn infinity(real: Real) -> Var {
    match real {
        Real::F32 => smt::word(f32::INFINITY.to_bits().into(), 32),
        Real::F64 => smt::word(f64::INFINITY.to_bits().into(), 64),
    }
}

/// All the bits but the sign.
fn magnitudes(real: Real) -> Var {
    smt::word(smt::mask(real.width() - 1), real.width())
}

/// The bits of `MIN_POSITIVE`.
fn least_normal(real: Real) -> u128 {
    match real {
        Real::F32 => f32::MIN_POSITIVE.to_bits().into(),
        Real::F64 => f64::MIN_POSITIVE.to_bits().into(),
    }
}
