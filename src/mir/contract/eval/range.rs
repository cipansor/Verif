//! What a clause says of every number in a range, or of every element of a sequence.

use crate::mir::contract::ast::{Expr, Pattern};
use crate::mir::contract::eval::{Eval, Known, Scope, Term, Truth, is_true, show, single};
use crate::mir::exec::{
    EnumDef, Index, Memory, Property, Range, Seq, Step, Symbols, Value, compare, constant,
};
use crate::mir::parse::{BinOp, Int};
use crate::smt::{self, Pred, Var};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The types that numbers without one can have, the one they have by default first. The
/// others are tried because the way the numbers are used can decide.
const UNTYPED: [Int; 10] = [
    Int::I32,
    Int::Usize,
    Int::U8,
    Int::U16,
    Int::U32,
    Int::U64,
    Int::I8,
    Int::I16,
    Int::I64,
    Int::Isize,
];

/// The item that belongs to a number.
type Item = Rc<dyn Fn(&Eval<'_, '_>, Var) -> Result<Known, String>>;
/// What is asked of a number.
type Question = Rc<dyn Fn(&Eval<'_, '_>, Var) -> Result<Truth, String>>;

/// What an iterator goes through: an item for each number in a range.
struct Walk {
    range: Range,
    /// When there is anything to go through.
    given: Pred,
    item: Item,
    /// Which of the items a `filter` leaves.
    kept: Option<Question>,
}

impl Walk {
    fn over(len: Var, item: Item) -> Walk {
        let range = Range { from: smt::word(0, 64), to: len, closed: false, signed: false };
        Walk { range, given: smt::truth(true), item, kept: None }
    }

    /// How many items there are, when they are counted from zero.
    fn count(&self, what: &str) -> Result<Var, String> {
        let Range { from, to, closed, .. } = self.range;
        match constant(from) == Some(0) && smt::bits(to) == 64 && !closed && self.kept.is_none() {
            true => Ok(to),
            false => Err(format!("a contract cannot call `{what}` on this iterator")),
        }
    }
}

/// All that a clause can mention, kept for a property that is asked about numbers long
/// after the clause was read.
struct Kept {
    names: BTreeMap<String, Value>,
    unclear: BTreeMap<String, String>,
    consts: BTreeMap<String, Value>,
    now: Memory,
    entry: Option<(BTreeMap<String, Value>, Memory)>,
    ret: Option<Value>,
    locals: Vec<(String, Known)>,
    past: bool,
}

impl Kept {
    fn with<R>(&self, cx: &Symbols<'_>, f: impl FnOnce(&Eval<'_, '_>) -> R) -> R {
        let scope = Scope {
            cx,
            names: &self.names,
            unclear: &self.unclear,
            consts: &self.consts,
            now: &self.now,
            entry: self.entry.as_ref().map(|(names, mem)| (names, mem)),
            ret: self.ret.as_ref(),
        };
        let locals = RefCell::new(self.locals.clone());
        f(&Eval { locals, past: Cell::new(self.past), ..Eval::new(scope) })
    }
}

fn least(a: Var, b: Var) -> Var {
    smt::ite(smt::ult(a, b), a, b)
}

/// `a - b`, or zero where that would be less.
fn less(a: Var, b: Var) -> Var {
    smt::ite(smt::ult(a, b), smt::word(0, 64), smt::sub(a, b))
}

/// The methods that turn an iterator into another, or a sequence into one.
fn is_adapter(m: &str) -> bool {
    matches!(
        m,
        "iter"
            | "into_iter"
            | "bytes"
            | "copied"
            | "cloned"
            | "rev"
            | "enumerate"
            | "zip"
            | "skip"
            | "take"
            | "windows"
            | "map"
            | "filter"
    )
}

/// Whether an expression is an iterator.
pub(super) fn iterates(e: &Expr) -> bool {
    match e {
        Expr::Range(..) => true,
        // `Option` has methods called `map` and `copied` too.
        Expr::Method(of, m, _) if matches!(&m[..], "iter" | "bytes" | "windows") => !iterates(of),
        Expr::Method(of, m, _) => is_adapter(m) && iterates(of),
        _ => false,
    }
}

impl Eval<'_, '_> {
    fn keep(&self) -> Kept {
        Kept {
            names: self.s.names.clone(),
            unclear: self.s.unclear.clone(),
            consts: self.s.consts.clone(),
            now: self.s.now.clone(),
            entry: self.s.entry.map(|(names, mem)| (names.clone(), mem.clone())),
            ret: self.s.ret.cloned(),
            locals: self.locals.borrow().clone(),
            past: self.past.get(),
        }
    }

    /// Whether something is true of every number in a range.
    fn every(&self, range: Range, ask: &Question) -> Result<Truth, String> {
        if let Some(all) = range.spelled_out() {
            let mut out = Truth::of(true);
            for i in all {
                out = out.and(self.under(out.yes, || ask(self, i))?);
            }
            return Ok(out);
        }
        let cx = self.s.cx;
        let probe = cx.hidden(smt::bits(range.from));
        let (t, reads) = cx.watch(|| self.under(range.holds(probe), || ask(self, probe)));
        let t = t?;
        let kept = Rc::new(self.keep());
        let quantifier = |of: fn(Truth) -> Pred| {
            let (kept, ask) = (kept.clone(), ask.clone());
            let property: Property =
                Rc::new(move |cx, at| kept.with(cx, |eval| ask(eval, at).map(of)));
            cx.every(range, property, probe, of(t), &reads)
        };
        let yes = quantifier(|t| t.yes);
        Ok(match t.whole {
            true => Truth::is(yes),
            // Somewhere it is false, and somewhere it can be neither.
            false => Truth { yes, no: smt::not(quantifier(|t| smt::not(t.no))), whole: false },
        })
    }

    /// Whether the first `n` elements of two sequences are equal.
    pub(super) fn starts(&self, a: &Seq, b: &Seq, n: Var) -> Result<Pred, String> {
        let (a, b) = (a.clone(), b.clone());
        let ask: Question = Rc::new(move |eval, i| {
            let cx = eval.s.cx;
            let (x, y) = (cx.element(&a, Index::of(i)), cx.element(&b, Index::of(i)));
            Ok(Truth::is(eval.equal(&x, &y)?))
        });
        Ok(self.every(Walk::over(n, Rc::new(|_, _| unreachable!())).range, &ask)?.yes)
    }

    /// `of.all(..)` and the other methods that answer for a whole sequence.
    pub(super) fn whole(&self, of: &Expr, m: &str, args: &[Expr]) -> Result<Truth, String> {
        match (m, args) {
            ("all" | "any", [Expr::Closure(params, body)]) => {
                let p = single(params)?;
                self.typed(of, |walk| {
                    let ask = asks(&walk, p, body);
                    let ask: Question = match (m, walk.kept.clone()) {
                        ("all", None) => ask,
                        ("all", Some(kept)) => Rc::new(move |eval, i| {
                            let kept = kept(eval, i)?;
                            Ok(kept.not().or(eval.under(kept.yes, || ask(eval, i))?))
                        }),
                        (_, None) => Rc::new(move |eval, i| Ok(ask(eval, i)?.not())),
                        (_, Some(kept)) => Rc::new(move |eval, i| {
                            let kept = kept(eval, i)?;
                            Ok(kept.and(eval.under(kept.yes, || ask(eval, i))?).not())
                        }),
                    };
                    let t = self.every(walk.range, &ask)?;
                    Ok(if m == "all" { t } else { t.not() }.given(walk.given))
                })
            }
            ("contains", [x]) => {
                if let Expr::Range(from, to, closed) = of {
                    return self.within(from.as_deref(), to.as_deref(), *closed, x);
                }
                let (k, s) = self.sequence(of)?;
                let like = self.s.cx.any(&s.elem, "");
                let x = self.like(x, &like)?;
                let value = self.settled(&x);
                let len = self.s.cx.settled(s.len);
                let ask: Question = Rc::new(move |eval, i| {
                    let same = eval.equal(&eval.s.cx.element(&s, Index::of(i)), &value)?;
                    Ok(Truth::is(smt::not(same)))
                });
                let range = Range { from: smt::word(0, 64), to: len, closed: false, signed: false };
                Ok(self.every(range, &ask)?.not().given(smt::and(k.given, x.given)))
            }
            ("is_sorted", []) => self.sorted(of),
            ("starts_with" | "ends_with", [p]) => {
                let ((k, a), (l, b)) = (self.sequence(of)?, self.sequence(p)?);
                let cx = self.s.cx;
                let (m_len, n) = (cx.settled(a.len), cx.settled(b.len));
                let fits = smt::ule(n, m_len);
                let a = match m {
                    "starts_with" => a,
                    _ => {
                        let from = less(m_len, n);
                        let end = cx.part(&Value::Seq(a), Step::Window(from, n));
                        let Value::Seq(end) = end else { unreachable!("part of a sequence") };
                        end
                    }
                };
                let t = Truth::is(smt::and(fits, self.starts(&a, &b, n)?));
                Ok(t.given(smt::and(k.given, l.given)))
            }
            _ => Err(format!("a contract cannot call the method `{m}` like this")),
        }
    }

    /// `(a..b).contains(&x)`
    fn within(
        &self,
        from: Option<&Expr>,
        to: Option<&Expr>,
        closed: bool,
        x: &Expr,
    ) -> Result<Truth, String> {
        let mut t = Truth::of(true);
        if let Some(from) = from {
            t = t.and(self.compare(BinOp::Le, from, x)?);
        }
        if let Some(to) = to {
            let op = if closed { BinOp::Le } else { BinOp::Lt };
            t = t.and(self.compare(op, x, to)?);
        }
        Ok(t)
    }

    /// Whether a sequence never goes down.
    ///
    /// That no element is below the one before it, and that none is below any one before
    /// it, are the same thing. The first is easier to show and the second is of more use.
    fn sorted(&self, of: &Expr) -> Result<Truth, String> {
        let (k, s) = self.sequence(of)?;
        let len = self.s.cx.settled(s.len);
        let from = move |from: Var| Range { from, to: len, closed: false, signed: false };
        let up = |s: &Seq, eval: &Eval<'_, '_>, i: Var, j: Var| {
            let at = |i| eval.through(eval.s.cx.element(s, Index::of(i)));
            match (at(i), at(j)) {
                (Value::Word(x, int), Value::Word(y, _)) => {
                    Ok(Truth::is(compare(BinOp::Le, x, y, int.is_signed())))
                }
                _ => Err("only numbers have an order a contract can use".to_string()),
            }
        };
        let next = s.clone();
        let next: Question =
            Rc::new(move |eval, i| up(&next, eval, smt::sub(i, smt::word(1, smt::bits(i))), i));
        let one = smt::word(1, 64);
        let t = self.every(from(one), &next)?;
        if from(one).spelled_out().is_none() {
            let any: Question = Rc::new(move |eval, i| {
                let s = s.clone();
                let later: Question = Rc::new(move |eval, j| up(&s, eval, i, j));
                eval.every(from(smt::add(i, smt::word(1, 64))), &later)
            });
            let all = self.every(from(smt::word(0, 64)), &any)?;
            self.s.cx.assume(smt::implies(t.yes, all.yes));
        }
        Ok(t.given(k.given))
    }

    fn sequence(&self, e: &Expr) -> Result<(Known, Seq), String> {
        let k = self.known(e, None)?;
        match self.settled(&k) {
            Value::Seq(s) => Ok((k, s)),
            v => Err(self.not_a(e, &v, "an array, a slice or a `Vec`")),
        }
    }

    /// Read something that goes through an iterator, whose numbers can lack a type.
    fn typed<R>(&self, e: &Expr, read: impl Fn(Walk) -> Result<R, String>) -> Result<R, String> {
        let mut base = e;
        while let Expr::Method(of, ..) = base {
            base = of;
        }
        let untyped = match base {
            Expr::Range(Some(a), Some(b), _) => {
                matches!((self.term(a, None)?, self.term(b, None)?), (Term::Free, Term::Free))
            }
            _ => false,
        };
        let tries = if untyped { &UNTYPED[..] } else { &UNTYPED[..1] };
        let owed = self.needs.borrow().len();
        let mut why = Vec::new();
        for int in tries {
            match self.walk(e, *int).and_then(&read) {
                Ok(r) => return Ok(r),
                Err(e) => why.push(e),
            }
            self.needs.borrow_mut().truncate(owed);
        }
        // Most ranges are of indices.
        Err(why.swap_remove(usize::from(why.len() > 1)))
    }

    fn walk(&self, e: &Expr, free: Int) -> Result<Walk, String> {
        match e {
            Expr::Range(Some(a), Some(b), closed) => {
                let (a, b) = self.same(a, b, Some(free))?.expect("a type was given");
                let (Value::Word(from, int), Value::Word(to, _)) =
                    (self.settled(&a), self.settled(&b))
                else {
                    return Err(format!("`{}` is not a range of numbers", show(e)));
                };
                let range = Range { from, to, closed: *closed, signed: int.is_signed() };
                let item: Item = Rc::new(move |_, i| Ok(Known::plain(Value::Word(i, int))));
                Ok(Walk { range, given: smt::and(a.given, b.given), item, kept: None })
            }
            Expr::Range(..) => Err("a contract can only go through a range with two ends".into()),
            Expr::Method(of, m, args) if is_adapter(m) => self.adapted(of, m, args, free),
            _ => {
                let (k, s) = self.sequence(e)?;
                let len = self.s.cx.settled(s.len);
                let item: Item =
                    Rc::new(move |eval, i| Ok(Known::plain(eval.s.cx.element(&s, Index::of(i)))));
                Ok(Walk { given: k.given, ..Walk::over(len, item) })
            }
        }
    }

    fn adapted(&self, of: &Expr, m: &str, args: &[Expr], free: Int) -> Result<Walk, String> {
        if m == "windows" {
            return self.windows(of, args);
        }
        let mut walk = self.walk(of, free)?;
        let inner = walk.item.clone();
        let number = |e: &Expr| {
            let k = self.known(e, Some(Int::Usize))?;
            match self.settled(&k) {
                Value::Word(v, Int::Usize) => Ok(v),
                v => Err(self.not_a(e, &v, "a `usize`")),
            }
        };
        match (m, args) {
            ("iter" | "into_iter" | "bytes" | "copied" | "cloned", []) => {}
            ("rev", []) => {
                let Range { from, to, closed, .. } = walk.range;
                let ends = smt::add(from, to);
                let last = if closed { ends } else { smt::sub(ends, smt::word(1, smt::bits(to))) };
                walk.item = Rc::new(move |eval, i| inner(eval, smt::sub(last, i)));
                if let Some(kept) = walk.kept.take() {
                    walk.kept = Some(Rc::new(move |eval, i| kept(eval, smt::sub(last, i))));
                }
            }
            ("enumerate", []) => {
                walk.count(m)?;
                walk.item = Rc::new(move |eval, i| {
                    let k = inner(eval, i)?;
                    let pair = Value::tuple(vec![Value::usize(i), k.value.clone()]);
                    Ok(k.part(pair))
                });
            }
            ("zip", [other]) => {
                let other = self.walk(other, free)?;
                let n = least(walk.count(m)?, other.count(m)?);
                let second = other.item;
                walk.range.to = n;
                walk.given = smt::and(walk.given, other.given);
                walk.item = Rc::new(move |eval, i| {
                    let (a, b) = (inner(eval, i)?, second(eval, i)?);
                    let pair = Value::tuple(vec![a.value, b.value]);
                    Ok(Known { given: smt::and(a.given, b.given), ..Known::plain(pair) })
                });
            }
            ("skip", [n]) => {
                let n = number(n)?;
                walk.range.to = less(walk.count(m)?, n);
                walk.item = Rc::new(move |eval, i| inner(eval, smt::add(i, n)));
            }
            ("take", [n]) => walk.range.to = least(walk.count(m)?, number(n)?),
            ("map", [Expr::Closure(params, body)]) => {
                let (p, body) = (single(params)?.clone(), body.clone());
                walk.item = Rc::new(move |eval, i| {
                    let k = inner(eval, i)?;
                    let names = eval.parameter(&p, &k)?;
                    let out = eval.bound(names, || eval.known(&body, None))?;
                    let given = smt::and(k.given, out.given);
                    Ok(Known { given, ..Known::plain(eval.settled(&out)) })
                });
            }
            ("filter", [Expr::Closure(params, body)]) => {
                let ask = asks(&walk, single(params)?, body);
                walk.kept = Some(match walk.kept.take() {
                    None => ask,
                    Some(before) => Rc::new(move |eval, i| {
                        let before = before(eval, i)?;
                        Ok(before.and(eval.under(before.yes, || ask(eval, i))?))
                    }),
                });
            }
            _ => return Err(format!("a contract cannot call the method `{m}` like this")),
        }
        Ok(walk)
    }

    fn windows(&self, of: &Expr, args: &[Expr]) -> Result<Walk, String> {
        let (k, s) = self.sequence(of)?;
        let [n] = args else { return Err("`windows` takes one number".into()) };
        let n = self.known(n, Some(Int::Usize))?;
        let Some(n) = n.exact.and_then(|n| u64::try_from(n).ok()).filter(|n| *n > 0) else {
            return Err("`windows` in a contract takes a constant other than zero".into());
        };
        let len = self.s.cx.settled(s.len);
        let item: Item = Rc::new(move |eval, i| {
            let window = Step::Window(i, smt::word(n, 64));
            Ok(Known::plain(eval.s.cx.part(&Value::Seq(s.clone()), window)))
        });
        Ok(Walk { given: k.given, ..Walk::over(less(len, smt::word(n - 1, 64)), item) })
    }

    /// `sum`, `count`, `max`, `min` and `position`: the methods that make one value of an
    /// iterator.
    pub(super) fn folded(&self, of: &Expr, m: &str, args: &[Expr]) -> Result<Known, String> {
        self.typed(of, |walk| match (m, args) {
            ("position", [Expr::Closure(params, body)]) => self.position(&walk, params, body),
            ("count", []) if walk.kept.is_none() => {
                Ok(Known { given: walk.given, ..Known::plain(Value::usize(walk.count(m)?)) })
            }
            ("count", []) | ("sum", [] | [Expr::Name(_)]) => self.total(walk, m, args),
            ("max" | "min", []) => self.extreme(&walk, m == "max"),
            _ => Err(format!("a contract cannot call the method `{m}` like this")),
        })
    }

    fn total(&self, walk: Walk, m: &str, args: &[Expr]) -> Result<Known, String> {
        let Some(all) = walk.range.spelled_out() else {
            return Err(format!(
                "a contract can call `{m}` only on an iterator with a fixed, small number of \
                 items"
            ));
        };
        let mut given = walk.given;
        let mut out: Option<(Var, Int)> = (m == "count").then(|| (smt::word(0, 64), Int::Usize));
        for i in all {
            let (add, int) = match m {
                "count" => (smt::word(1, 64), Int::Usize),
                _ => {
                    let k = (walk.item)(self, i)?;
                    given = smt::and(given, k.given);
                    match self.settled(&k) {
                        Value::Word(v, int) if int != Int::Char => (v, int),
                        _ => return Err("only numbers can be added up".into()),
                    }
                }
            };
            let add = match &walk.kept {
                None => add,
                Some(kept) => {
                    let kept = kept(self, i)?;
                    given = smt::and(given, smt::or(kept.yes, kept.no));
                    smt::ite(kept.yes, add, smt::word(0, int.width()))
                }
            };
            out = Some((out.map_or(add, |(v, _)| smt::add(v, add)), int));
        }
        let (v, int) = out.ok_or("the type of an empty `sum` is not known")?;
        if let [Expr::Name(ty)] = args {
            if ty != int.name() {
                return Err(format!("a `sum::<{ty}>()` does not add up `{}`s", int.name()));
            }
        }
        Ok(Known { given, ..Known::plain(Value::Word(v, int)) })
    }

    /// The largest or the smallest item. There is one unless there is no item at all.
    fn extreme(&self, walk: &Walk, largest: bool) -> Result<Known, String> {
        if walk.kept.is_some() {
            return Err("a contract cannot take the largest or the smallest of what a `filter` \
                        leaves"
                .into());
        }
        let cx = self.s.cx;
        let word = |eval: &Eval<'_, '_>, item: &Item, i: Var| {
            let k = item(eval, i)?;
            match eval.settled(&k) {
                Value::Word(v, int) if is_true(k.given) => Ok((v, int)),
                _ => Err("only numbers have an order a contract can use".to_string()),
            }
        };
        let Range { from, closed, .. } = walk.range;
        let some = walk.range.holds(from);
        debug_assert!(!closed || smt::truth_of(some) != Some(false));
        let (_, int) = word(self, &walk.item, from)?;
        let at = cx.hidden(smt::bits(from));
        let (best, _) = word(self, &walk.item, at)?;
        let item = walk.item.clone();
        let op = if largest { BinOp::Le } else { BinOp::Ge };
        let ask: Question = Rc::new(move |eval, i| {
            let (v, _) = word(eval, &item, i)?;
            Ok(Truth::is(compare(op, v, best, int.is_signed())))
        });
        let bound = self.every(walk.range, &ask)?.yes;
        cx.assume(smt::implies(some, smt::and(walk.range.holds(at), bound)));
        let value = Value::some(&EnumDef::option(int.ty()), some, Value::Word(best, int));
        Ok(Known { given: walk.given, ..Known::plain(value) })
    }

    /// The index of the first item that a closure accepts.
    fn position(&self, walk: &Walk, params: &[Pattern], body: &Expr) -> Result<Known, String> {
        let n = walk.count("position")?;
        let ask = asks(walk, single(params)?, body);
        let miss: Question = {
            let ask = ask.clone();
            Rc::new(move |eval, i| Ok(ask(eval, i)?.not()))
        };
        let cx = self.s.cx;
        let none = self.every(walk.range, &miss)?;
        if !none.whole {
            return Err("the closure of `position` has to be true or false of every item".into());
        }
        let some = none.no;
        let at = cx.hidden(64);
        let hit = self.under(smt::and(some, smt::ult(at, n)), || ask(self, at))?;
        let before = self.every(Range { to: at, ..walk.range }, &miss)?;
        let first = smt::all(&[smt::ult(at, n), hit.yes, before.yes]);
        cx.assume(smt::implies(some, first));
        let value = Value::some(&EnumDef::option(Int::Usize.ty()), some, Value::usize(at));
        Ok(Known { given: walk.given, ..Known::plain(value) })
    }
}

/// What a closure says of the item that belongs to a number.
fn asks(walk: &Walk, p: &Pattern, body: &Expr) -> Question {
    let (item, p, body) = (walk.item.clone(), p.clone(), body.clone());
    Rc::new(move |eval, i| {
        let k = item(eval, i)?;
        let names = eval.parameter(&p, &k)?;
        Ok(eval.bound(names, || eval.truth(&body))?.given(k.given))
    })
}
