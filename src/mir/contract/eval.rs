//! The meaning of a contract clause in one state.

use crate::mir::contract::ast::Expr;
use crate::mir::exec::{
    Index, Memory, Shape, Step, Symbols, Value, binary, compare, constant, convert,
};
use crate::mir::parse::{BinOp, Int, Ty};
use crate::smt::{self, Pred, Var};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

/// The state a clause is read in.
pub(crate) struct Scope<'s, 'a> {
    pub(crate) cx: &'s Symbols<'a>,
    /// What each name stands for: the arguments as they were passed, or a loop's
    /// variables as they are now.
    pub(crate) names: &'s BTreeMap<String, Value>,
    /// Names that stand for two variables here.
    pub(crate) unclear: &'s BTreeMap<String, String>,
    pub(crate) consts: &'s BTreeMap<String, Value>,
    pub(crate) now: &'s Memory,
    /// What `old(..)` reads: what the names stood for at entry, and the memory then.
    pub(crate) entry: Option<(&'s BTreeMap<String, Value>, &'s Memory)>,
    pub(crate) ret: Option<&'s Value>,
}

/// When a clause is true, and when it is false.
///
/// The two are not opposites. `ret.Ok == 3` says nothing about a value that is an
/// `Err`: it is not true there, and neither is its negation. A clause holds when it
/// is true, so one about a payload also claims the variant that carries it, and
/// `ret.is_err() || ret.Ok == 3` is how to leave the other variant open.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Truth {
    pub(crate) yes: Pred,
    pub(crate) no: Pred,
}

impl Truth {
    pub(crate) fn of(b: bool) -> Truth {
        Truth { yes: smt::truth(b), no: smt::truth(!b) }
    }

    /// `p`, where `given` holds; neither true nor false elsewhere.
    fn given(given: Pred, p: Pred) -> Truth {
        Truth { yes: smt::and(given, p), no: smt::and(given, smt::not(p)) }
    }

    fn not(self) -> Truth {
        Truth { yes: self.no, no: self.yes }
    }

    pub(crate) fn and(self, other: Truth) -> Truth {
        Truth { yes: smt::and(self.yes, other.yes), no: smt::or(self.no, other.no) }
    }

    fn or(self, other: Truth) -> Truth {
        self.not().and(other.not()).not()
    }
}

/// Something that must hold for a clause to mean anything: a subscript inside its
/// sequence, a divisor other than zero.
#[derive(Clone, Debug)]
pub(crate) struct Need {
    pub(crate) cond: Pred,
    /// The condition, as the source would write it.
    pub(crate) what: String,
    /// True when it depends on nothing the function computes, so the precondition
    /// alone has to give it.
    pub(crate) of_entry: bool,
}

/// What an expression evaluates to.
enum Term {
    /// Only untyped literals, whose type the surroundings decide.
    Free,
    Is(Known),
}

#[derive(Clone)]
struct Known {
    value: Value,
    /// The number itself, for an expression rustc evaluates while compiling.
    exact: Option<i128>,
    /// When the value exists at all: the variants whose payloads it goes through.
    given: Pred,
    /// True for the payload of a variant with several fields. As a value it is the
    /// first of them.
    fields: bool,
}

impl Known {
    fn plain(value: Value) -> Known {
        Known { value, exact: None, given: smt::truth(true), fields: false }
    }

    fn exact(k: i128, int: Int) -> Known {
        Known { exact: Some(k), ..Known::plain(Value::int(pattern(k, int), int)) }
    }
}

fn mask(int: Int) -> u64 {
    if int.width() == 64 { u64::MAX } else { (1 << int.width()) - 1 }
}

/// The bits a number is stored as.
fn pattern(k: i128, int: Int) -> u64 {
    k as u64 & mask(int)
}

/// The number a bit pattern stands for.
fn number(bits: u64, int: Int) -> i128 {
    let sign = 1u64 << (int.width() - 1);
    if int.is_signed() && bits & sign != 0 {
        i128::from(bits) - (1i128 << int.width())
    } else {
        i128::from(bits)
    }
}

fn fits(k: i128, int: Int) -> bool {
    let w = u32::from(int.width());
    match int.is_signed() {
        true => (-(1i128 << (w - 1))..1i128 << (w - 1)).contains(&k),
        false => (0..1i128 << w).contains(&k),
    }
}

/// `literal as T` types the literal itself, through a sign and nothing else. Any
/// other untyped expression under a cast is an `i32`.
fn takes_the_cast(e: &Expr) -> bool {
    match e {
        Expr::Int(_, None) => true,
        Expr::Neg(e) | Expr::Not(e) => takes_the_cast(e),
        _ => false,
    }
}

fn same_type(a: Int, b: Int) -> Result<Int, String> {
    if a == b {
        return Ok(a);
    }
    Err(format!("a `{}` and a `{}` cannot be combined", a.name(), b.name()))
}

/// The source text of a simple expression, for a message.
fn show(e: &Expr) -> String {
    match e {
        Expr::Name(n) => n.clone(),
        Expr::Int(k, _) => k.to_string(),
        Expr::Field(e, f) => format!("{}.{f}", show(e)),
        Expr::Index(e, i) => format!("{}[{}]", show(e), show(i)),
        Expr::Old(e) => format!("old({})", show(e)),
        Expr::Deref(e) => format!("*{}", show(e)),
        Expr::Method(e, m, _) => format!("{}.{m}(..)", show(e)),
        Expr::Binary(op, a, b) => format!("{} {} {}", show(a), op.symbol(), show(b)),
        _ => "..".into(),
    }
}

impl<'a> Scope<'_, 'a> {
    /// Whether the clause holds, and what it needs in order to mean something.
    pub(crate) fn truth(&self, e: &Expr) -> Result<(Truth, Vec<Need>), String> {
        let eval = Eval::new(self);
        let t = eval.truth(e)?;
        // An operand is read once for its type and again for its value.
        let mut needs: Vec<Need> = Vec::new();
        for n in eval.needs.into_inner() {
            if !needs.iter().any(|m| m.cond == n.cond && m.of_entry == n.of_entry) {
                needs.push(n);
            }
        }
        Ok((t, needs))
    }

    /// A measure that has to go down.
    pub(crate) fn measure(&self, e: &Expr) -> Result<(Var, Int, Vec<Need>), String> {
        let eval = Eval::new(self);
        let k = eval.known(e, None)?;
        match eval.settled(&k) {
            Value::Word(v, int) if int != Int::Char && is_true(k.given) => {
                Ok((v, int, eval.needs.into_inner()))
            }
            _ => Err("a measure must be an integer".into()),
        }
    }
}

fn is_true(p: Pred) -> bool {
    smt::truth_of(p) == Some(true)
}

struct Eval<'e, 's, 'a> {
    s: &'e Scope<'s, 'a>,
    needs: RefCell<Vec<Need>>,
    /// Inside `old(..)`.
    past: Cell<bool>,
    /// Set once something the function can change has been read.
    computed: Cell<bool>,
    /// The conditions the expression being read is evaluated under.
    under: RefCell<Vec<Pred>>,
}

impl<'e, 's, 'a> Eval<'e, 's, 'a> {
    fn new(s: &'e Scope<'s, 'a>) -> Self {
        Eval {
            s,
            needs: RefCell::default(),
            past: Cell::new(false),
            computed: Cell::new(false),
            under: RefCell::default(),
        }
    }

    fn need(&self, cond: Pred, what: String, of_entry: bool) {
        let cond = self.under.borrow().iter().rev().fold(cond, |c, u| smt::implies(*u, c));
        self.needs.borrow_mut().push(Need { cond, what, of_entry });
    }

    fn under<R>(&self, p: Pred, f: impl FnOnce() -> R) -> R {
        self.under.borrow_mut().push(p);
        let out = f();
        self.under.borrow_mut().pop();
        out
    }

    fn truth(&self, e: &Expr) -> Result<Truth, String> {
        match e {
            Expr::Bool(b) => Ok(Truth::of(*b)),
            Expr::And(a, b) => {
                let a = self.truth(a)?;
                Ok(a.and(self.under(a.yes, || self.truth(b))?))
            }
            Expr::Or(a, b) => {
                let a = self.truth(a)?;
                Ok(a.or(self.under(a.no, || self.truth(b))?))
            }
            Expr::Binary(op, a, b) if op.is_comparison() => self.compare(*op, a, b),
            Expr::Not(inner) => match self.term(inner, None)? {
                Term::Is(k) if matches!(self.settled(&k), Value::Bool(_)) => {
                    Ok(self.truth(inner)?.not())
                }
                _ => Err("the clause is a number, not a condition".into()),
            },
            Expr::Binary(op @ (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor), a, b)
                if self.is_condition(a)? =>
            {
                let (a, b) = (self.truth(a)?, self.truth(b)?);
                Ok(match op {
                    BinOp::BitAnd => a.and(b),
                    BinOp::BitOr => a.or(b),
                    _ => a.and(b.not()).or(a.not().and(b)),
                })
            }
            _ => match self.term(e, None)? {
                Term::Is(k) => match self.settled(&k) {
                    Value::Bool(p) => Ok(Truth::given(k.given, p)),
                    v => Err(self.not_a(e, &v, "a condition")),
                },
                Term::Free => Err("the clause is a number, not a condition".into()),
            },
        }
    }

    /// Whether an expression is a `bool`.
    fn is_condition(&self, e: &Expr) -> Result<bool, String> {
        Ok(match e {
            Expr::Bool(_) | Expr::And(..) | Expr::Or(..) => true,
            Expr::Binary(op, ..) if op.is_comparison() => true,
            Expr::Binary(_, a, _) | Expr::Not(a) => self.is_condition(a)?,
            _ => match self.term(e, None)? {
                Term::Is(k) => matches!(self.settled(&k), Value::Bool(_)),
                Term::Free => false,
            },
        })
    }

    fn compare(&self, op: BinOp, ea: &Expr, eb: &Expr) -> Result<Truth, String> {
        if self.is_condition(ea)? && self.is_condition(eb)? {
            let (a, b) = (self.truth(ea)?, self.truth(eb)?);
            return Ok(match op {
                BinOp::Eq => a.and(b).or(a.not().and(b.not())),
                BinOp::Ne => a.and(b.not()).or(a.not().and(b)),
                BinOp::Lt => a.not().and(b),
                BinOp::Ge => a.or(b.not()),
                BinOp::Gt => a.and(b.not()),
                _ => a.not().or(b),
            });
        }
        let (a, b) = self.same(ea, eb, Some(Int::I32))?.expect("a type was given");
        let given = smt::and(a.given, b.given);
        let p = match (self.settled(&a), self.settled(&b)) {
            (Value::Word(x, t), Value::Word(y, _)) => compare(op, x, y, t.is_signed()),
            (x, y) => {
                let (def, x) = self.variant(ea, &x)?;
                let (other, y) = self.variant(eb, &y)?;
                if def.name != other.name {
                    return Err(format!("a `{}` and a `{}` differ", def.name, other.name));
                }
                match op {
                    BinOp::Eq => smt::eq(x, y),
                    BinOp::Ne => smt::not(smt::eq(x, y)),
                    _ => return Err(format!("`{}` has no order a contract can use", def.name)),
                }
            }
        };
        Ok(Truth::given(given, p))
    }

    /// Which variant an enum is. Two enums compare by variant only where that is all
    /// there is to compare.
    fn variant(
        &self,
        e: &Expr,
        v: &Value,
    ) -> Result<(std::rc::Rc<crate::mir::exec::EnumDef>, Var), String> {
        match v {
            Value::Tag(def, tag) => Ok((def.clone(), *tag)),
            Value::Enum(x) => match x.tag {
                Some(tag) => Ok((x.def.clone(), tag)),
                None => Err(format!("which variant `{}` is is not known here", show(e))),
            },
            _ => Err(self.not_a(e, v, "a number")),
        }
    }

    /// Why a value cannot be used the way a clause uses it.
    fn not_a(&self, e: &Expr, v: &Value, wanted: &str) -> String {
        let name = show(e);
        let whole = matches!(e, Expr::Name(n) if n == "ret");
        match v {
            Value::Unknown if whole => "the return value is unknown on this path".into(),
            Value::Unknown => format!("the value of `{name}` is not known here"),
            Value::Record(..) | Value::Seq(_) | Value::Enum(_) if whole => {
                "the return type is an aggregate, so `ret` has no single value: name a part of \
                 it, such as `ret.0`"
                    .into()
            }
            _ => format!("`{name}` is not {wanted}"),
        }
    }

    /// Two operands of one type. `None` when both are untyped and `default` is too.
    fn same(
        &self,
        ea: &Expr,
        eb: &Expr,
        default: Option<Int>,
    ) -> Result<Option<(Known, Known)>, String> {
        let (a, b) = (self.term(ea, None)?, self.term(eb, None)?);
        let int = |t: &Term| match t {
            Term::Free => None,
            Term::Is(k) => match self.settled(k) {
                Value::Word(_, int) => Some(int),
                _ => None,
            },
        };
        let common = match (int(&a), int(&b)) {
            (Some(x), Some(y)) => Some(same_type(x, y)?),
            (x, y) => x.or(y).or(default),
        };
        let settle = |t: Term, e: &Expr| match (t, common) {
            (Term::Is(k), _) => Ok(Some(k)),
            (Term::Free, Some(int)) => self.known(e, Some(int)).map(Some),
            (Term::Free, None) => Ok(None),
        };
        Ok(settle(a, ea)?.zip(settle(b, eb)?))
    }

    /// An expression whose untyped literals are `int`s, or `i32`s when that is not
    /// given either.
    fn known(&self, e: &Expr, int: Option<Int>) -> Result<Known, String> {
        match self.term(e, int)? {
            Term::Is(k) => Ok(k),
            Term::Free => match self.term(e, Some(Int::I32))? {
                Term::Is(k) => Ok(k),
                Term::Free => unreachable!("a literal with a type is known"),
            },
        }
    }

    /// The value behind references, boxes and a payload's first field.
    fn settled(&self, k: &Known) -> Value {
        let mut v = self.s.cx.force(&k.value);
        if k.fields {
            v = self.s.cx.force(&self.s.cx.part(&v, Step::Field(0)));
        }
        self.through(v)
    }

    fn through(&self, mut v: Value) -> Value {
        loop {
            v = match v {
                Value::Ref(at) => {
                    let entry = self.s.entry.filter(|_| self.past.get()).map(|(_, mem)| mem);
                    self.computed.set(self.computed.get() || entry.is_none());
                    entry.unwrap_or(self.s.now).read_target(self.s.cx, &at)
                }
                Value::Boxed(v) => self.s.cx.force(&v),
                v => return v,
            };
        }
    }

    fn term(&self, e: &Expr, want: Option<Int>) -> Result<Term, String> {
        let k = match e {
            Expr::Int(k, Some(int)) => literal(*k, false, *int)?,
            Expr::Int(k, None) => match want {
                Some(int) => literal(*k, false, int)?,
                None => return Ok(Term::Free),
            },
            Expr::Char(c) => Known::exact(i128::from(u32::from(*c)), Int::Char),
            Expr::Bool(b) => Known::plain(Value::Bool(smt::truth(*b))),
            Expr::Name(n) => self.name(n)?,
            Expr::Field(e, f) => self.field(e, f)?,
            Expr::Index(e, i) => self.index(e, i)?,
            Expr::Deref(inner) => {
                let k = self.place(inner)?;
                match self.s.cx.force(&k.value) {
                    Value::Ref(_) | Value::Boxed(_) => {
                        Known { value: self.settled(&k), fields: false, ..k }
                    }
                    _ => return Err(format!("`{}` is not a reference", show(inner))),
                }
            }
            Expr::Old(inner) => {
                if self.s.entry.is_none() {
                    return Err(
                        "`old(..)` has a meaning only in an `ensures` or an `invariant`".into()
                    );
                }
                let outer = self.past.replace(true);
                let k = self.known(inner, want);
                // The value is taken now: what it points at has to be read from the
                // entry memory too.
                let k = k.map(|k| Known { value: self.settled(&k), fields: false, ..k });
                self.past.set(outer);
                k?
            }
            Expr::Method(e, m, args) => self.method(e, m, args)?,
            Expr::Neg(inner) => match (&**inner, want) {
                (Expr::Int(_, None), None) => return Ok(Term::Free),
                // The sign belongs to the literal: `-128i8` is in range.
                (Expr::Int(k, given), _) => literal(*k, true, given.or(want).expect("matched"))?,
                _ => match self.term(inner, want)? {
                    Term::Free => return Ok(Term::Free),
                    Term::Is(k) => self.negate(inner, k)?,
                },
            },
            Expr::Not(inner) => match self.term(inner, want)? {
                Term::Free => return Ok(Term::Free),
                Term::Is(k) => match self.settled(&k) {
                    Value::Bool(p) => Known { value: Value::Bool(smt::not(p)), ..k },
                    Value::Word(v, int) if int != Int::Char => match k.exact {
                        Some(x) => Known::exact(number(pattern(!x, int), int), int),
                        None => {
                            let ones = smt::all_ones(int.width());
                            Known { value: Value::Word(smt::bxor(v, ones), int), ..k }
                        }
                    },
                    v => return Err(self.not_a(inner, &v, "a number")),
                },
            },
            Expr::Cast(inner, to) => self.cast(inner, *to)?,
            Expr::Binary(op, a, b) if op.is_comparison() => {
                let t = self.compare(*op, a, b)?;
                Known { given: smt::or(t.yes, t.no), ..Known::plain(Value::Bool(t.yes)) }
            }
            Expr::And(..) | Expr::Or(..) => {
                let t = self.truth(e)?;
                Known { given: smt::or(t.yes, t.no), ..Known::plain(Value::Bool(t.yes)) }
            }
            Expr::Binary(op @ (BinOp::Shl | BinOp::Shr), a, b) => {
                let Term::Is(a) = self.term(a, want)? else { return Ok(Term::Free) };
                self.shift(*op, a, b)?
            }
            Expr::Binary(op, a, b) => {
                let Some((x, y)) = self.same(a, b, want)? else { return Ok(Term::Free) };
                self.arithmetic(*op, (a, x), (b, y))?
            }
        };
        Ok(Term::Is(k))
    }

    fn negate(&self, e: &Expr, k: Known) -> Result<Known, String> {
        match (self.settled(&k), k.exact) {
            (Value::Word(_, int), _) if !int.is_signed() => {
                Err(format!("cannot apply unary `-` to a `{}`", int.name()))
            }
            (Value::Word(_, int), Some(x)) => in_range(-x, int),
            (Value::Word(v, int), None) => {
                Ok(Known { value: Value::Word(smt::sub(smt::word(0, int.width()), v), int), ..k })
            }
            (v, _) => Err(self.not_a(e, &v, "a number")),
        }
    }

    fn name(&self, n: &str) -> Result<Known, String> {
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
        if let Some((ty, item)) = n.rsplit_once("::") {
            if let Some(k) = type_constant(ty, item)? {
                return Ok(k);
            }
        }
        if let Some(v) = self.s.consts.get(n) {
            let exact = match v {
                Value::Word(x, int) => constant(*x).map(|b| number(b, *int)),
                _ => None,
            };
            return Ok(Known { exact, ..Known::plain(v.clone()) });
        }
        if let Some((owner, variant)) = n.rsplit_once("::") {
            if let Shape::Enum(def) = self.s.cx.layouts.shape(&Ty::Other(owner.to_string())) {
                let k = def
                    .position(variant)
                    .ok_or_else(|| format!("`{owner}` has no variant `{variant}`"))?;
                let tag = smt::word(u64::from(k), def.tag_width());
                return Ok(Known::plain(Value::Tag(def, tag)));
            }
        }
        Err(format!("unknown name `{n}`"))
    }

    /// An expression that names a place, before any reference is followed.
    fn place(&self, e: &Expr) -> Result<Known, String> {
        self.known(e, None)
    }

    fn field(&self, e: &Expr, name: &str) -> Result<Known, String> {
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
                let value = self.s.cx.part(&base, Step::Field(i as u32));
                Ok(Known { value, exact: None, given: k.given, fields: false })
            }
            Value::Enum(x) => {
                let i = x
                    .def
                    .position(name)
                    .ok_or_else(|| format!("unknown field `{name}` of `{}`", show(e)))?;
                let payload = &x.def.variants[i as usize].payload;
                let first = payload
                    .fields
                    .first()
                    .ok_or_else(|| format!("the variant `{name}` carries no value"))?;
                let is = x
                    .is(i)
                    .ok_or_else(|| format!("which variant `{}` is is not known here", show(e)))?;
                // A payload nothing wrote belongs to a variant the value is not, so
                // the clause is not read there, whatever stands in for it.
                let several = payload.fields.len() > 1;
                let value = match x.payload.get(&i) {
                    Some(fs) if several => Value::Record(payload.clone(), fs.clone()),
                    Some(fs) => fs[0].clone(),
                    None if several => {
                        let any = payload.fields.iter().map(|f| self.s.cx.any(&f.ty, ""));
                        Value::Record(payload.clone(), any.collect())
                    }
                    None => self.s.cx.any(&first.ty, ""),
                };
                let given = smt::and(k.given, is);
                Ok(Known { value, exact: None, given, fields: several })
            }
            Value::Unknown => Err(self.not_a(e, &Value::Unknown, "")),
            _ => Err(format!("unknown field `{name}`: `{}` has no fields", show(e))),
        }
    }

    fn index(&self, e: &Expr, i: &Expr) -> Result<Known, String> {
        let outer = self.computed.replace(false);
        let k = self.place(e)?;
        let seq = match self.settled(&k) {
            Value::Seq(s) => s,
            v => return Err(self.not_a(e, &v, "an array, a slice or a `Vec`")),
        };
        let Term::Is(at) = self.term(i, Some(Int::Usize))? else { unreachable!("given a type") };
        let at_word = match self.settled(&at) {
            Value::Word(v, Int::Usize) => v,
            Value::Word(_, int) => {
                return Err(format!("a subscript is a `usize`, not a `{}`", int.name()));
            }
            v => return Err(self.not_a(i, &v, "a number")),
        };
        let len = self.s.cx.settled(seq.len);
        match (constant(at_word), constant(len)) {
            (Some(i), Some(n)) if i >= n => {
                return Err(format!("`{}` has no element {i}: its length is {n}", show(e)));
            }
            // An element past the end is no value in particular, so a clause that names
            // one holds only if it would hold whatever it were.
            (Some(_), _) => {}
            (None, n) => {
                let bound = n.map_or_else(|| format!("{}.len()", show(e)), |n| n.to_string());
                let what = format!("`{} < {bound}`", show(i));
                self.need(smt::ult(at_word, len), what, !self.computed.get());
            }
        }
        self.computed.set(outer || self.computed.get());
        let given = smt::and(k.given, at.given);
        let value = self.s.cx.element(&seq, Index::of(at_word));
        Ok(Known { value, exact: None, given, fields: false })
    }

    fn method(&self, e: &Expr, m: &str, args: &[Expr]) -> Result<Known, String> {
        let refuse = || format!("a contract cannot call the method `{m}`");
        if let Some(op) = m.strip_prefix("wrapping_") {
            return self.wrapping(e, op, args)?.ok_or_else(refuse);
        }
        if !args.is_empty() {
            return Err(refuse());
        }
        let k = self.place(e)?;
        let value = match (m, self.settled(&k)) {
            ("len", Value::Seq(s)) => Value::usize(self.s.cx.settled(s.len)),
            ("is_empty", Value::Seq(s)) => Value::Bool(smt::eq_const(self.s.cx.settled(s.len), 0)),
            ("is_some" | "is_none" | "is_ok" | "is_err", Value::Enum(x)) => {
                let variant = match m {
                    "is_some" => "Some",
                    "is_none" => "None",
                    "is_ok" => "Ok",
                    _ => "Err",
                };
                let i = x.def.position(variant).ok_or_else(refuse)?;
                let is = x.is(i);
                Value::Bool(
                    is.ok_or_else(|| format!("which variant `{}` is is not known here", show(e)))?,
                )
            }
            (_, Value::Unknown) => return Err(self.not_a(e, &Value::Unknown, "")),
            _ => return Err(refuse()),
        };
        Ok(Known { value, exact: None, given: k.given, fields: false })
    }

    fn wrapping(&self, e: &Expr, op: &str, args: &[Expr]) -> Result<Option<Known>, String> {
        let Term::Is(a) = self.term(e, None)? else {
            return Err(format!("`wrapping_{op}` needs a receiver whose type is written out"));
        };
        let Value::Word(x, int) = self.settled(&a) else {
            return Err(self.not_a(e, &self.settled(&a), "a number"));
        };
        let op = match (op, args) {
            ("neg", []) => {
                let v = smt::sub(smt::word(0, int.width()), x);
                return Ok(Some(Known { value: Value::Word(v, int), exact: None, ..a }));
            }
            ("add", [_]) => BinOp::Add,
            ("sub", [_]) => BinOp::Sub,
            ("mul", [_]) => BinOp::Mul,
            _ => return Ok(None),
        };
        let b = self.known(&args[0], Some(int))?;
        let y = self.settled(&b);
        match &y {
            Value::Word(_, other) => same_type(int, *other)?,
            _ => return Err(self.not_a(&args[0], &y, "a number")),
        };
        let value = binary(op, &Value::Word(x, int), &y);
        Ok(Some(Known { value, given: smt::and(a.given, b.given), exact: None, fields: false }))
    }

    fn cast(&self, e: &Expr, to: Int) -> Result<Known, String> {
        let k = match self.term(e, None)? {
            Term::Is(k) => k,
            Term::Free => {
                let int = match (takes_the_cast(e), to) {
                    (true, Int::Char) => Int::U8,
                    (true, int) => int,
                    (false, _) => Int::I32,
                };
                self.known(e, Some(int))?
            }
        };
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

    fn shift(&self, op: BinOp, a: Known, eb: &Expr) -> Result<Known, String> {
        let b = self.known(eb, None)?;
        let (Value::Word(_, int), Value::Word(..)) = (self.settled(&a), self.settled(&b)) else {
            return Err("a shift needs two numbers".into());
        };
        let Some(n) = b.exact else {
            return Err("a shift amount in a contract must be a constant".into());
        };
        if int == Int::Char || !(0..i128::from(int.width())).contains(&n) {
            return Err(format!("a `{}` cannot be shifted by {n}", int.name()));
        }
        if let Some(x) = a.exact {
            let r = if op == BinOp::Shl { x << n } else { x >> n };
            return Ok(Known::exact(number(pattern(r, int), int), int));
        }
        let value = binary(op, &self.settled(&a), &self.settled(&b));
        Ok(Known { value, ..a })
    }

    fn arithmetic(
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
        let given = smt::and(a.given, b.given);
        Ok(Known { value: binary(op, &x, &y), exact: None, given, fields: false })
    }
}

fn overflows(int: Int) -> String {
    format!("the arithmetic overflows `{}`", int.name())
}

fn in_range(k: i128, int: Int) -> Result<Known, String> {
    if fits(k, int) { Ok(Known::exact(k, int)) } else { Err(overflows(int)) }
}

/// A literal of a known type, with the sign written in front of it.
fn literal(k: u128, negative: bool, int: Int) -> Result<Known, String> {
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
fn type_constant(ty: &str, item: &str) -> Result<Option<Known>, String> {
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
