//! The meaning of a contract clause in one state.

mod call;
mod method;
mod number;
mod place;
mod range;
mod shape;
mod steps;
mod text;
mod types;

pub(crate) use types::{ByBound, Words};

use crate::mir::contract::ast::{Expr, Pattern};
use crate::mir::contract::eval::number::{decimal, literal, same_type, takes_the_cast};
use crate::mir::exec::{Memory, Step, Symbols, Trust, VALUE, Value, compare, constant, float};
use crate::mir::parse::{BinOp, Int, Num, Real};
use crate::smt::{self, Pred, Var};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

/// The state a clause is read in.
#[derive(Clone, Copy)]
pub(crate) struct Scope<'s, 'a> {
    pub(crate) cx: &'s Symbols<'a>,
    /// What each name stands for: the arguments as they were passed, or a loop's
    /// variables as they are now.
    pub(crate) names: &'s BTreeMap<String, Value>,
    /// Names that stand for nothing here, and why.
    pub(crate) unclear: &'s BTreeMap<String, String>,
    pub(crate) words: &'s Words,
    pub(crate) now: &'s Memory,
    /// What `old(..)` reads: what the names stood for at entry, and the memory then.
    pub(crate) entry: Option<(&'s BTreeMap<String, Value>, &'s Memory)>,
    pub(crate) ret: Option<&'s Value>,
    /// What `steps()` is.
    pub(crate) steps: Option<Var>,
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
    /// Whether it is always one of the two.
    pub(super) whole: bool,
}

impl Truth {
    pub(crate) fn of(b: bool) -> Truth {
        Truth { yes: smt::truth(b), no: smt::truth(!b), whole: true }
    }

    pub(crate) fn is(p: Pred) -> Truth {
        Truth { yes: p, no: smt::not(p), whole: true }
    }

    /// This, where `given` holds; neither true nor false elsewhere.
    fn given(self, given: Pred) -> Truth {
        let whole = self.whole && is_true(given);
        Truth { yes: smt::and(given, self.yes), no: smt::and(given, self.no), whole }
    }

    fn not(self) -> Truth {
        Truth { yes: self.no, no: self.yes, whole: self.whole }
    }

    pub(crate) fn and(self, other: Truth) -> Truth {
        let whole = self.whole && other.whole;
        Truth { yes: smt::and(self.yes, other.yes), no: smt::or(self.no, other.no), whole }
    }

    fn or(self, other: Truth) -> Truth {
        self.not().and(other.not()).not()
    }
}

/// What a loop or a recursion makes smaller.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Measure {
    value: Var,
    int: Int,
    /// Where it has a value.
    given: Pred,
}

impl Measure {
    /// When both have a value and the other is less. `None` when they are not of one type.
    pub(crate) fn is_more_than(self, other: Measure) -> Option<Pred> {
        let less = match self.int.is_signed() {
            true => smt::slt(other.value, self.value),
            false => smt::ult(other.value, self.value),
        };
        let given = smt::and(self.given, other.given);
        (self.int == other.int).then(|| smt::and(given, less))
    }

    /// How much less the other one is, where it is less. `None` when they are not of one type.
    pub(crate) fn down_to(self, other: Measure) -> Option<Var> {
        (self.int == other.int).then(|| smt::truncate(smt::sub(self.value, other.value), 128))
    }

    pub(crate) fn is_not_negative(self) -> Pred {
        let zero = smt::word(0, self.int.width());
        if self.int.is_signed() { smt::sge(self.value, zero) } else { smt::truth(true) }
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
    /// Only untyped literals, whose type the surroundings decide. Without any it is this one.
    Free(Num),
    Is(Known),
}

#[derive(Clone)]
struct Known {
    value: Value,
    /// Whether it is a number that rustc works out while it compiles, and refuses where that
    /// does not go well.
    exact: bool,
    /// When the value exists at all: the variants whose payloads it goes through.
    given: Pred,
    /// True for the payload of a variant with several fields. As a value it is the
    /// first of them.
    fields: bool,
}

/// The type of an index.
const USIZE: Option<Num> = Some(Num::Int(Int::Usize));

impl Known {
    fn plain(value: Value) -> Known {
        Known { value, exact: false, given: smt::truth(true), fields: false }
    }

    /// The number with these bits.
    fn exact(bits: u128, int: Int) -> Known {
        Known { exact: true, ..Known::plain(Value::int(bits, int)) }
    }

    /// The number itself, for an expression rustc evaluates while compiling, when it is a
    /// length or an index.
    fn count(&self) -> Option<u64> {
        self.exact.then(|| constant(self.value.word()?)).flatten()
    }

    fn truth(t: Truth) -> Known {
        Known { given: smt::or(t.yes, t.no), ..Known::plain(Value::Bool(t.yes)) }
    }

    /// Another value that exists when this one does.
    fn part(&self, value: Value) -> Known {
        Known { value, exact: false, given: self.given, fields: false }
    }
}

/// The source text of a simple expression, for a message.
pub(crate) fn show(e: &Expr) -> String {
    match e {
        Expr::Name(n) => n.clone(),
        Expr::Int(k, _) => k.to_string(),
        Expr::Float(x, _) => x.clone(),
        Expr::Field(e, f) => format!("{}.{f}", show(e)),
        Expr::Index(e, i) => format!("{}[{}]", show(e), show(i)),
        Expr::Old(e) => format!("old({})", show(e)),
        Expr::Steps => "steps()".into(),
        Expr::Deref(e) => format!("*{}", show(e)),
        Expr::Method(e, m, args) if args.is_empty() => format!("{}.{m}()", show(e)),
        Expr::Method(e, m, _) => format!("{}.{m}(..)", show(e)),
        Expr::Binary(op, a, b) => format!("{} {} {}", show(a), op.symbol(), show(b)),
        Expr::Range(a, b, closed) => {
            let end = |e: &Option<Box<Expr>>| e.as_ref().map_or(String::new(), |e| show(e));
            format!("{}{}{}", end(a), if *closed { "..=" } else { ".." }, end(b))
        }
        _ => "..".into(),
    }
}

impl<'s, 'a> Scope<'s, 'a> {
    /// Whether the clause holds, and what it needs in order to mean something.
    pub(crate) fn truth(&self, e: &Expr) -> Result<(Truth, Vec<Need>), String> {
        let eval = Eval::new(*self);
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
    pub(crate) fn measure(&self, e: &Expr) -> Result<(Measure, Vec<Need>), String> {
        let eval = Eval::new(*self);
        let k = eval.known(e, None)?;
        match eval.settled(&k) {
            Value::Word(value, int) if int != Int::Char => {
                Ok((Measure { value, int, given: k.given }, eval.needs.into_inner()))
            }
            _ => Err("a measure must be an integer".into()),
        }
    }
}

fn is_true(p: Pred) -> bool {
    smt::truth_of(p) == Some(true)
}

struct Eval<'s, 'a> {
    s: Scope<'s, 'a>,
    /// The names that patterns and closures give, innermost last.
    locals: RefCell<Vec<(String, Known)>>,
    needs: RefCell<Vec<Need>>,
    /// Inside `old(..)`.
    past: Cell<bool>,
    /// Set once something the function can change has been read.
    computed: Cell<bool>,
    /// The conditions the expression being read is evaluated under.
    under: RefCell<Vec<Pred>>,
}

/// What each branch gives under the condition that leads to it, and whether one of the
/// conditions always holds.
type Branches<R> = (Vec<(Pred, R)>, bool);

/// The names a pattern gives, with what they stand for.
type Bound = Vec<(String, Known)>;

impl<'s, 'a> Eval<'s, 'a> {
    fn new(s: Scope<'s, 'a>) -> Self {
        Eval {
            s,
            locals: RefCell::default(),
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

    /// Read something with more names in sight.
    fn bound<R>(&self, names: Bound, f: impl FnOnce() -> R) -> R {
        let outer = self.locals.borrow().len();
        self.locals.borrow_mut().extend(names);
        let out = f();
        self.locals.borrow_mut().truncate(outer);
        out
    }

    /// The bodies of an `if` or a `match`, each read under the condition that leads to it.
    /// `None` for any other expression. The conditions rule each other out.
    fn branches<R>(
        &self,
        e: &Expr,
        mut read: impl FnMut(&Expr) -> Result<R, String>,
    ) -> Result<Option<Branches<R>>, String> {
        match e {
            Expr::If(c, a, b) => {
                let c = self.truth(c)?;
                let a = self.under(c.yes, || read(a))?;
                let b = self.under(c.no, || read(b))?;
                Ok(Some((vec![(c.yes, a), (c.no, b)], c.whole)))
            }
            Expr::Match(of, arms) => {
                let of = self.known(of, None)?;
                let mut left = of.given;
                let mut whole = is_true(left);
                let mut out = Vec::new();
                for arm in arms {
                    let (fits, names) = self.fits(&arm.pattern, &of)?;
                    let guard = arm.guard.as_ref();
                    let (when, body, certain) = self.bound(names, || {
                        let guard = guard.map_or(Ok(Truth::of(true)), |g| {
                            self.under(smt::and(left, fits), || self.truth(g))
                        })?;
                        let when = smt::and(fits, guard.yes);
                        let body = self.under(smt::and(left, when), || read(&arm.body))?;
                        Ok::<_, String>((when, body, guard.whole))
                    })?;
                    whole &= certain;
                    out.push((smt::and(left, when), body));
                    left = smt::and(left, smt::not(when));
                }
                if !self.s.cx.certain(smt::not(left)) {
                    return Err("the `match` does not cover every value".into());
                }
                Ok(Some((out, whole)))
            }
            _ => Ok(None),
        }
    }

    fn truth(&self, e: &Expr) -> Result<Truth, String> {
        if let Some((all, whole)) = self.branches(e, |e| self.truth(e))? {
            let whole = whole && all.iter().all(|(_, t)| t.whole);
            let of = |f: fn(&Truth) -> Pred| {
                let none = smt::truth(false);
                all.iter().fold(none, |any, (when, t)| smt::or(any, smt::and(*when, f(t))))
            };
            return Ok(Truth { yes: of(|t| t.yes), no: of(|t| t.no), whole });
        }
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
            Expr::Not(inner) if self.is_condition(inner)? => Ok(self.truth(inner)?.not()),
            Expr::Not(_) => Err("the clause is a number, not a condition".into()),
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
            Expr::Method(of, m, args) if method::is_question(m) => self.question(of, m, args),
            _ => match self.term(e, None)? {
                Term::Is(k) => match self.settled(&k) {
                    Value::Bool(p) => Ok(Truth::is(p).given(k.given)),
                    v => Err(self.not_a(e, &v, "a condition")),
                },
                Term::Free(_) => Err("the clause is a number, not a condition".into()),
            },
        }
    }

    /// Whether an expression is a `bool`.
    fn is_condition(&self, e: &Expr) -> Result<bool, String> {
        Ok(match e {
            Expr::Bool(_) | Expr::And(..) | Expr::Or(..) => true,
            Expr::Binary(op, ..) if op.is_comparison() => true,
            Expr::Binary(_, a, _) | Expr::Not(a) | Expr::If(_, a, _) => self.is_condition(a)?,
            Expr::Method(_, m, _) if method::is_question(m) => true,
            Expr::Match(of, arms) => {
                let Some(arm) = arms.first() else { return Ok(false) };
                let names = self.fits(&arm.pattern, &self.known(of, None)?)?.1;
                self.bound(names, || self.is_condition(&arm.body))?
            }
            _ if self.builds(e) => false,
            _ => match self.term(e, None)? {
                Term::Is(k) => matches!(self.settled(&k), Value::Bool(_)),
                Term::Free(_) => false,
            },
        })
    }

    fn compare(&self, op: BinOp, ea: &Expr, eb: &Expr) -> Result<Truth, String> {
        if steps::adds_up(ea) || steps::adds_up(eb) {
            return self.compare_steps(op, ea, eb);
        }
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
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            if let Some(same) = self.built_equal(ea, eb)? {
                return Ok(if op == BinOp::Eq { same } else { same.not() });
            }
        }
        let (a, b) = self.both(ea, eb, None)?;
        let given = smt::and(a.given, b.given);
        let p = match (self.settled(&a), self.settled(&b)) {
            (Value::Word(x, t), Value::Word(y, _)) => compare(op, x, y, t.is_signed()),
            (Value::Float(x), Value::Float(y)) => {
                float::compare(op, &x, &y).expect("it is a comparison")
            }
            (x @ Value::Ptr(_), y @ Value::Ptr(_)) => {
                let p = self.s.cx.order(self.memory(), &x, &y, op);
                p.ok_or_else(|| format!("`{}` has no order a contract can use", show(ea)))?
            }
            (x, y) => {
                for (e, v) in [(ea, &x), (eb, &y)] {
                    if matches!(v, Value::Unknown | Value::Word(..) | Value::Float(_)) {
                        return Err(self.not_a(e, v, "a value of the other side's type"));
                    }
                }
                match op {
                    BinOp::Eq => self.equal(&x, &y)?,
                    BinOp::Ne => smt::not(self.equal(&x, &y)?),
                    _ => {
                        let p = self.s.cx.order_by(self.memory(), &x, &y, op, Trust::Any);
                        p.ok_or_else(|| format!("`{}` has no order a contract can use", show(ea)))?
                    }
                }
            }
        };
        Ok(Truth::is(p).given(given))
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

    /// Two operands of one type, or what is the type of both where nothing says.
    fn same(
        &self,
        ea: &Expr,
        eb: &Expr,
        want: Option<Num>,
    ) -> Result<Result<(Known, Known), Num>, String> {
        let (a, b) = (self.term(ea, None)?, self.term(eb, None)?);
        let common = match (self.num_of(&a), self.num_of(&b)) {
            (Some(x), Some(y)) => Some(same_type(x, y)?),
            (x, y) => x.or(y).or(want),
        };
        if let (Term::Free(x), Term::Free(y), None) = (&a, &b, common) {
            return same_type(*x, *y).map(Err);
        }
        let settle = |t: Term, e: &Expr| match t {
            Term::Is(k) => Ok(k),
            Term::Free(_) => self.known(e, common),
        };
        Ok(Ok((settle(a, ea)?, settle(b, eb)?)))
    }

    /// Two operands of one type, which nothing else says.
    fn both(&self, a: &Expr, b: &Expr, want: Option<Num>) -> Result<(Known, Known), String> {
        match self.same(a, b, want)? {
            Ok(both) => Ok(both),
            Err(usual) => Ok(self.same(a, b, Some(usual))?.expect("a type was given")),
        }
    }

    fn num_of(&self, t: &Term) -> Option<Num> {
        match t {
            Term::Free(_) => None,
            Term::Is(k) => match self.settled(k) {
                Value::Word(_, int) => Some(Num::Int(int)),
                Value::Float(x) => Some(Num::Real(x.real)),
                _ => None,
            },
        }
    }

    /// An expression whose untyped literals are of a type, or of the one that Rust gives them
    /// when that is not given either.
    fn known(&self, e: &Expr, want: Option<Num>) -> Result<Known, String> {
        match self.term(e, want)? {
            Term::Is(k) => Ok(k),
            Term::Free(usual) => match self.term(e, Some(usual))? {
                Term::Is(k) => Ok(k),
                Term::Free(_) => unreachable!("a literal with a type is known"),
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

    /// The memory that is asked about: the one at entry inside an `old`.
    fn memory(&self) -> &Memory {
        let entry = self.s.entry.filter(|_| self.past.get()).map(|(_, mem)| mem);
        self.computed.set(self.computed.get() || entry.is_none());
        entry.unwrap_or(self.s.now)
    }

    fn through(&self, v: Value) -> Value {
        let mut v = self.s.cx.force(&v);
        while let Some(held) = self.behind(&v) {
            v = self.s.cx.force(&held);
        }
        v
    }

    /// What a reference, a box or an `Rc` leads to.
    fn behind(&self, v: &Value) -> Option<Value> {
        Some(match v {
            Value::Ref(at) => self.memory().read_target(self.s.cx, at),
            Value::Boxed(v) => (**v).clone(),
            Value::Owned(..) => self.memory().opened(self.s.cx, v.clone()),
            Value::Record(def, _) if def.is_shared() => {
                let at = self.s.cx.led_to_by(self.memory(), v)?;
                self.memory().read_target(self.s.cx, &at.step(VALUE))
            }
            _ => return None,
        })
    }

    fn term(&self, e: &Expr, want: Option<Num>) -> Result<Term, String> {
        let k = match e {
            Expr::Int(k, Some(int)) => literal(*k, false, Num::Int(*int))?,
            Expr::Int(k, None) => match want {
                Some(num) => literal(*k, false, num)?,
                None => return Ok(Term::Free(Num::Int(Int::I32))),
            },
            Expr::Float(x, Some(real)) => decimal(x, Num::Real(*real))?,
            Expr::Float(x, None) => match want {
                Some(num) => decimal(x, num)?,
                None => return Ok(Term::Free(Num::Real(Real::F64))),
            },
            Expr::Char(c) => Known::exact(u32::from(*c).into(), Int::Char),
            Expr::Bool(b) => Known::plain(Value::Bool(smt::truth(*b))),
            Expr::Name(n) => self.name(n)?,
            Expr::Field(e, f) => self.field(e, f)?,
            Expr::Index(e, i) => self.index(e, i)?,
            Expr::Deref(inner) => {
                let outer = self.computed.replace(false);
                let k = self.place(inner)?;
                let k = match self.s.cx.force(&k.value) {
                    Value::Ref(_) | Value::Boxed(_) | Value::Owned(..) => {
                        Known { value: self.settled(&k), fields: false, ..k }
                    }
                    Value::Ptr(at) => self.pointed_at(inner, &at, k.given)?,
                    Value::Record(def, _) if def.is_shared() => {
                        Known { value: self.settled(&k), fields: false, ..k }
                    }
                    _ if self.refers(inner) || self.leads_on(inner) => k,
                    _ => return Err(format!("`{}` is not a reference", show(inner))),
                };
                self.computed.set(outer || self.computed.get());
                k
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
            Expr::Steps => return Err("`steps()` can only be compared with a number".into()),
            Expr::Method(_, m, _) if method::is_question(m) => Known::truth(self.truth(e)?),
            Expr::Method(e, m, args) => self.method(e, m, args)?,
            Expr::Neg(inner) => match (&**inner, want) {
                (Expr::Int(_, None), None) => return Ok(Term::Free(Num::Int(Int::I32))),
                // The sign belongs to the literal: `-128i8` is in range.
                (Expr::Int(k, given), _) => {
                    literal(*k, true, given.map(Num::Int).or(want).expect("matched"))?
                }
                _ => match self.term(inner, want)? {
                    Term::Free(usual) => return Ok(Term::Free(usual)),
                    Term::Is(k) => self.negate(inner, k)?,
                },
            },
            Expr::Not(inner) => match self.term(inner, want)? {
                Term::Free(usual) => return Ok(Term::Free(usual)),
                Term::Is(k) => self.complement(inner, k)?,
            },
            Expr::Cast(inner, to) => {
                let k = match self.term(inner, None)? {
                    Term::Is(k) => k,
                    Term::Free(usual) => {
                        let num = match (takes_the_cast(inner), usual, *to) {
                            (true, Num::Int(_), Num::Int(Int::Char)) => Num::Int(Int::U8),
                            (true, Num::Int(_), Num::Int(_)) => *to,
                            (true, Num::Real(_), Num::Real(_)) => *to,
                            _ => usual,
                        };
                        self.known(inner, Some(num))?
                    }
                };
                self.cast(inner, k, *to)?
            }
            Expr::Binary(op, a, b) if op.is_comparison() => Known::truth(self.compare(*op, a, b)?),
            Expr::And(..) | Expr::Or(..) => Known::truth(self.truth(e)?),
            Expr::Binary(op @ (BinOp::Shl | BinOp::Shr), a, b) => {
                let a = match self.term(a, want)? {
                    Term::Is(a) => a,
                    Term::Free(usual) => return Ok(Term::Free(usual)),
                };
                self.shift(*op, a, b)?
            }
            Expr::Binary(op, a, b) => match self.same(a, b, want)? {
                Ok((x, y)) => self.arithmetic(*op, (a, x), (b, y))?,
                Err(usual) => return Ok(Term::Free(usual)),
            },
            Expr::If(..) | Expr::Match(..) => return self.choice(e, want),
            Expr::Call(f, args) if !self.builds(e) => self.call(f, args)?,
            Expr::Str(_)
            | Expr::Tuple(_)
            | Expr::Array(_)
            | Expr::Repeat(..)
            | Expr::Struct(..)
            | Expr::Call(..) => self.build(e)?,
            Expr::Range(..) => return Err("a range is not a value a contract can use".into()),
            Expr::Closure(..) => return Err("a closure is not a value".into()),
        };
        Ok(Term::Is(k))
    }

    /// The value of an `if` or a `match`.
    fn choice(&self, e: &Expr, want: Option<Num>) -> Result<Term, String> {
        let read = |want: Option<Num>| {
            Ok::<_, String>(self.branches(e, |e| self.term(e, want))?.expect("it has branches").0)
        };
        let mut all = read(want)?;
        let free = all.iter().find_map(|(_, t)| match t {
            Term::Free(usual) => Some(*usual),
            Term::Is(_) => None,
        });
        if let (None, Some(usual)) = (want, free) {
            let Some(num) = all.iter().find_map(|(_, t)| self.num_of(t)) else {
                return Ok(Term::Free(usual));
            };
            all = read(Some(num))?;
        }
        let known = |(when, t)| match t {
            Term::Is(k) => Ok((when, k)),
            Term::Free(_) => Err("the clause is not a value".to_string()),
        };
        self.merged(all.into_iter().map(known).collect::<Result<_, _>>()?).map(Term::Is)
    }

    /// Whichever of some values has its condition hold.
    fn merged(&self, all: Vec<(Pred, Known)>) -> Result<Known, String> {
        let mut out: Option<Known> = None;
        for (when, k) in all.into_iter().rev() {
            let k = Known { given: smt::and(when, k.given), exact: false, ..k };
            let k = Known { value: self.settled(&k), fields: false, ..k };
            out = Some(match out {
                None => k,
                Some(rest) => {
                    let num = |k: &Known| self.num_of(&Term::Is(k.clone()));
                    if let (Some(a), Some(b)) = (num(&k), num(&rest)) {
                        same_type(a, b)?;
                    }
                    let value = self.s.cx.select(when, &k.value, &rest.value);
                    if value == Value::Unknown {
                        return Err("the branches do not have values of one type".into());
                    }
                    Known { given: smt::or(k.given, rest.given), ..Known::plain(value) }
                }
            });
        }
        out.ok_or_else(|| "a `match` without arms has no value".into())
    }

    /// Whether an expression can be a reference in Rust where the value it refers to stands
    /// for it here: a name that a pattern or a closure gives, and what a method returns.
    fn refers(&self, e: &Expr) -> bool {
        match e {
            Expr::Name(n) => self.locals.borrow().iter().any(|(m, _)| m == n),
            Expr::Deref(e) | Expr::Field(e, _) => self.refers(e),
            Expr::Method(..) => true,
            _ => false,
        }
    }

    /// Whether there is something behind `*b` too, as for a `b: &Box<u8>`. The value of both is
    /// what is at the end.
    fn leads_on(&self, e: &Expr) -> bool {
        let (mut of, mut left) = (e, 1);
        while let Expr::Deref(inner) = of {
            (of, left) = (inner, left + 1);
        }
        let mut v = self.place(of).ok().filter(|k| !k.fields).map(|k| self.s.cx.force(&k.value));
        while let (Some(at), true) = (&v, left > 0) {
            left -= 1;
            v = match self.behind(at) {
                // One that is on the heap is a box before anybody looks into it.
                Some(held @ Value::Boxed(_)) if matches!(at, Value::Owned(..)) => {
                    self.behind(&held)
                }
                Some(_) if matches!(at, Value::Owned(..)) => None,
                held => held,
            };
            v = v.map(|v| self.s.cx.force(&v));
        }
        v.is_some()
    }

    /// An expression that names a place, before any reference is followed.
    fn place(&self, e: &Expr) -> Result<Known, String> {
        self.known(e, None)
    }
}

/// The one parameter of a closure: `|i, x|` is not `|(i, x)|`.
fn single(params: &[Pattern]) -> Result<&Pattern, String> {
    match params {
        [p] => Ok(p),
        _ => Err(format!("the closure takes one parameter, not {}", params.len())),
    }
}
