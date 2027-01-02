//! The structs of the library that are numbers of which not each is allowed: a `NonZero`, a
//! `Duration` and the `Layout` of a block of memory.
//!
//! Their fields are private, so nothing but the library writes there. What is made up has to be
//! one of the values that there are.

use crate::mir::exec::layout::{Field, RecordDef};
use crate::mir::exec::sizes::up;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::Value;
use crate::mir::parse::{Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

const NON_ZERO: &str = "std::num::NonZero";
const DURATION: &str = "std::time::Duration";
const LAYOUT: &str = "std::alloc::Layout";
const WIDE_VECTOR: &str = "std::arch::x86_64::__m256";
/// How many of its smaller parts a second has.
pub(crate) const NANOS: u128 = 1_000_000_000;

impl RecordDef {
    pub(super) fn non_zero(of: &Ty) -> Rc<RecordDef> {
        let fields = vec![Field { name: None, ty: of.clone() }];
        Rc::new(RecordDef { name: NON_ZERO.into(), args: vec![of.clone()], fields })
    }

    pub(super) fn duration() -> Rc<RecordDef> {
        let field = |name: &str, ty| Field { name: Some(name.into()), ty };
        let fields = vec![field("secs", Ty::U64), field("nanos", Ty::U32)];
        Rc::new(RecordDef { name: DURATION.into(), args: Vec::new(), fields })
    }

    pub(super) fn layout() -> Rc<RecordDef> {
        let field = |name: &str| Field { name: Some(name.into()), ty: Ty::Usize };
        let fields = vec![field("size"), field("align")];
        Rc::new(RecordDef { name: LAYOUT.into(), args: Vec::new(), fields })
    }

    /// A vector of 256 bits, which is two of 128 with the lower one first. Whether it is an
    /// `__m256i` or an `__m256d` is a letter at the end of its name.
    pub(super) fn wide_vector(name: &str) -> Rc<RecordDef> {
        let letter = name.rsplit_once("__m256").map_or("", |(_, letter)| letter);
        let fields = vec![Field { name: None, ty: Ty::Array(Box::new(Int::U128.ty()), 2) }];
        let name = format!("{WIDE_VECTOR}{letter}");
        Rc::new(RecordDef { name, args: Vec::new(), fields })
    }

    pub(crate) fn is_wide_vector(&self) -> bool {
        self.name.starts_with(WIDE_VECTOR)
    }

    pub(crate) fn is_non_zero(&self) -> bool {
        self.name == NON_ZERO
    }

    pub(crate) fn is_duration(&self) -> bool {
        self.name == DURATION
    }

    pub(crate) fn is_layout(&self) -> bool {
        self.name == LAYOUT
    }

    /// Whether there are patterns of bits that are no value of it.
    pub(crate) fn is_limited(&self) -> bool {
        self.is_non_zero() || self.is_duration() || self.is_layout()
    }

    /// The number in a `NonZero`.
    pub(crate) fn number_in(&self) -> Option<Int> {
        self.fields.first().filter(|_| self.is_non_zero()).and_then(|f| Int::of(&f.ty))
    }
}

/// The parts of a `Duration`: the seconds, and what is left in nanoseconds.
#[derive(Clone, Copy)]
pub(crate) struct Time {
    pub(crate) secs: Var,
    pub(crate) nanos: Var,
}

impl Time {
    pub(crate) fn value(self) -> Value {
        let parts = vec![Value::Word(self.secs, Int::U64), Value::Word(self.nanos, Int::U32)];
        Value::Record(RecordDef::duration(), parts)
    }

    pub(crate) fn is(secs: u128, nanos: u128) -> Time {
        Time { secs: smt::word(secs, 64), nanos: smt::word(nanos, 32) }
    }

    /// All of it in parts of which a second has so many. It is below 2 to the 94th.
    fn all(self, a_second: u128) -> Var {
        let nanos = smt::udiv(self.nanos, smt::word(NANOS / a_second, 32));
        let secs = smt::mul(smt::truncate(self.secs, 128), smt::word(a_second, 128));
        smt::add(secs, smt::truncate(nanos, 128))
    }
}

/// The parts of a `Layout`.
#[derive(Clone, Copy)]
pub(crate) struct Block {
    pub(crate) size: Var,
    pub(crate) align: Var,
}

impl Block {
    pub(crate) fn value(self) -> Value {
        let parts = vec![Value::usize(self.size), Value::usize(self.align)];
        Value::Record(RecordDef::layout(), parts)
    }

    /// Whether there is one like that: it is aligned to a power of two, and all of it, with what
    /// it takes until the next one, is no more than `isize::MAX`.
    pub(crate) fn is_one(self) -> Pred {
        let one = smt::word(1, USIZE_WIDTH);
        let is_none = smt::eq_const(self.align, 0);
        let others = smt::band(self.align, smt::sub(self.align, one));
        let most = smt::sub(smt::word(1 << (USIZE_WIDTH - 1), USIZE_WIDTH), self.align);
        let is_power = smt::and(smt::not(is_none), smt::eq_const(others, 0));
        smt::and(is_power, smt::ule(self.size, most))
    }

    /// The size with what it takes until the next one can begin.
    pub(crate) fn padded(self) -> Block {
        Block { size: up(self.size, self.align), ..self }
    }
}

impl Symbols<'_> {
    pub(crate) fn block_of(&self, v: &Value) -> Option<Block> {
        match self.force(v) {
            Value::Record(def, parts) if def.is_layout() => Some(Block {
                size: self.force(&parts[0]).word()?,
                align: self.force(&parts[1]).word()?,
            }),
            _ => None,
        }
    }

    pub(crate) fn time_of(&self, v: &Value) -> Option<Time> {
        match self.force(v) {
            Value::Record(def, parts) if def.is_duration() => Some(Time {
                secs: self.force(&parts[0]).word()?,
                nanos: self.force(&parts[1]).word()?,
            }),
            _ => None,
        }
    }

    /// Whether the parts make up a value of their type. `None` where one is not known.
    fn is_one(&self, def: &RecordDef, parts: &[Value]) -> Option<Pred> {
        let part = |k: usize| self.force(parts.get(k)?).word();
        Some(match () {
            () if def.is_non_zero() => smt::not(smt::eq_const(part(0)?, 0)),
            () if def.is_duration() => smt::ult_const(part(1)?, NANOS),
            () if def.is_layout() => Block { size: part(0)?, align: part(1)? }.is_one(),
            () => smt::truth(true),
        })
    }

    /// A struct that was made up of these parts.
    pub(crate) fn made_up(&self, def: Rc<RecordDef>, parts: Vec<Value>) -> Value {
        if def.is_non_zero() || def.is_duration() || def.is_layout() {
            if let Some(is) = self.is_one(&def, &parts) {
                self.assume(is);
            }
        }
        Value::Record(def, parts)
    }

    /// What a method of one of these gives that has no other arguments and cannot panic.
    pub(crate) fn of_limited(&self, of: &Value, method: &str) -> Option<Value> {
        if let Value::Record(def, parts) = of {
            if def.is_non_zero() && method == "get" {
                return Some(self.force(&parts[0]));
            }
        }
        if let Some(block) = self.block_of(of) {
            return match method {
                "size" => Some(Value::usize(block.size)),
                "align" => Some(Value::usize(block.align)),
                "pad_to_align" => Some(block.padded().value()),
                _ => None,
            };
        }
        let t = self.time_of(of)?;
        let below = |k: u128| Value::Word(smt::udiv(t.nanos, smt::word(NANOS / k, 32)), Int::U32);
        Some(match method {
            "as_secs" => Value::Word(t.secs, Int::U64),
            "subsec_millis" => below(1_000),
            "subsec_micros" => below(1_000_000),
            "subsec_nanos" => below(NANOS),
            "as_millis" => Value::Word(t.all(1_000), Int::U128),
            "as_micros" => Value::Word(t.all(1_000_000), Int::U128),
            "as_nanos" => Value::Word(t.all(NANOS), Int::U128),
            "is_zero" => Value::Bool(smt::and(smt::eq_const(t.secs, 0), smt::eq_const(t.nanos, 0))),
            _ => return None,
        })
    }

    /// A constant of one of these types.
    pub(crate) fn limited_constant(&self, ty: &Ty, item: &str) -> Option<Value> {
        let crate::mir::exec::layout::Shape::Record(def) = self.layouts.shape(ty) else {
            return None;
        };
        if let Some(int) = def.number_in() {
            let k = match item {
                "MAX" => int.max(),
                "MIN" if int.is_signed() => int.min(),
                "MIN" => 1,
                _ => return None,
            };
            return Some(Value::Record(def, vec![Value::Word(smt::word(k, int.width()), int)]));
        }
        let time = match item {
            _ if !def.is_duration() => return None,
            "ZERO" => Time::is(0, 0),
            "MAX" => Time::is(u64::MAX.into(), NANOS - 1),
            "SECOND" => Time::is(1, 0),
            "MILLISECOND" => Time::is(0, NANOS / 1_000),
            "MICROSECOND" => Time::is(0, NANOS / 1_000_000),
            "NANOSECOND" => Time::is(0, 1),
            _ => return None,
        };
        Some(time.value())
    }
}
