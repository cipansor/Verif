//! What a clause says of every number in a range, or of every element of a sequence.

use crate::mir::contract::ast::{Expr, Pattern};
use crate::mir::contract::eval::{
    Eval, Known, Scope, Term, Truth, USIZE, Words, is_true, show, single,
};
use crate::mir::exec::{
    EnumDef, Index, Memory, Number, Property, Range, Seq, Step, Symbols, Value, compare, constant,
};
use crate::mir::parse::{BinOp, Int, Num, Ty};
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
    /// Whether the numbers begin where a part of a sequence does in what it is a part of, and
    /// not at zero.
    of_part: bool,
}

impl Walk {
    fn over(len: Var, item: Item) -> Walk {
        let range = Range { from: smt::word(0, 64), to: len, closed: false, signed: false };
        Walk { range, given: smt::truth(true), item, kept: None, of_part: false }
    }

    /// The same items counted from zero, where that is only another way to count.
    fn recounted(self) -> Walk {
        if !self.of_part {
            return self;
        }
        let Walk { range: Range { from, to, .. }, given, item, kept, .. } = self;
        let item: Item = Rc::new(move |eval, i| item(eval, smt::add(from, i)));
        let kept =
            kept.map(|kept| -> Question { Rc::new(move |eval, i| kept(eval, smt::add(from, i))) });
        Walk { given, kept, ..Walk::over(smt::sub(to, from), item) }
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
    words: Words,
    now: Memory,
    entry: Option<(BTreeMap<String, Value>, Memory)>,
    ret: Option<Value>,
    steps: Option<Var>,
    locals: Vec<(String, Known)>,
    past: bool,
}

impl Kept {
    fn with<R>(&self, cx: &Symbols<'_>, f: impl FnOnce(&Eval<'_, '_>) -> R) -> R {
        let scope = Scope {
            cx,
            names: &self.names,
            unclear: &self.unclear,
            words: &self.words,
            now: &self.now,
            entry: self.entry.as_ref().map(|(names, mem)| (names, mem)),
            ret: self.ret.as_ref(),
            steps: self.steps,
        };
        let locals = RefCell::new(self.locals.clone());
        f(&Eval { locals, past: Cell::new(self.past), ..Eval::new(scope) })
    }
}

/// So many numbers from this one on. There are as many: a part ends where what it is of does.
fn counted_from(from: Var, n: Var) -> Range {
    Range { from, to: smt::add(from, n), closed: false, signed: false }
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
            | "chars"
            | "char_indices"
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
        Expr::Method(of, m, _) if !iterates(of) => {
            matches!(&m[..], "iter" | "bytes" | "chars" | "char_indices" | "windows")
        }
        Expr::Method(_, m, _) => is_adapter(m),
        _ => false,
    }
}

impl Eval<'_, '_> {
    fn keep(&self) -> Kept {
        Kept {
            names: self.s.names.clone(),
            unclear: self.s.unclear.clone(),
            words: self.s.words.clone(),
            now: self.s.now.clone(),
            entry: self.s.entry.map(|(names, mem)| (names.clone(), mem.clone())),
            ret: self.s.ret.cloned(),
            steps: self.s.steps,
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
        let probe = cx.probe(smt::bits(range.from));
        let needs = self.needs.borrow().len();
        let ((t, reads), relied) =
            cx.with_facts(|cx| cx.watch(|| self.under(range.holds(probe), || ask(self, probe))));
        // Only what is still to be shown of the probe can rely on anything about it.
        if self.needs.borrow().len() > needs {
            cx.assume(relied);
        }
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
        let (range, a, b) = match (a.whole(), b.whole()) {
            (Some((f, a)), Some((g, b))) if f == g => (counted_from(f, n), a, b),
            _ => (counted_from(smt::word(0, 64), n), a.clone(), b.clone()),
        };
        let ask: Question = Rc::new(move |eval, i| {
            let cx = eval.s.cx;
            let (x, y) = (cx.element(&a, Index::of(i)), cx.element(&b, Index::of(i)));
            Ok(Truth::is(eval.equal(&x, &y)?))
        });
        Ok(self.every(range, &ask)?.yes)
    }

    /// `of.all(..)` and the other methods that answer for a whole sequence.
    pub(super) fn whole(&self, of: &Expr, m: &str, args: &[Expr]) -> Result<Truth, String> {
        if matches!(m, "contains" | "starts_with" | "ends_with") && !matches!(of, Expr::Range(..)) {
            let (k, s) = self.sequence(of)?;
            // Whether it begins with another text is asked byte by byte, however long that is.
            if s.is_text() && (m == "contains" || self.is_a_character(args)?) {
                let found = self.of_text(of, m, args, &k)?;
                return match found.value {
                    Value::Bool(p) => Ok(Truth::is(p).given(found.given)),
                    _ => Err(self.no_method(of, m)),
                };
            }
        }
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
                let (from, s) = s.whole().unwrap_or((smt::word(0, 64), s));
                let ask: Question = Rc::new(move |eval, i| {
                    let same = eval.equal(&eval.s.cx.element(&s, Index::of(i)), &value)?;
                    Ok(Truth::is(smt::not(same)))
                });
                let range = counted_from(from, len);
                Ok(self.every(range, &ask)?.not().given(smt::and(k.given, x.given)))
            }
            ("is_sorted", []) => self.sorted(of),
            ("starts_with" | "ends_with", [p]) => {
                let ((k, a), (l, b)) = (self.sequence(of)?, self.sequence(p)?);
                if b.elem == Ty::Char && a.elem == Ty::U8 {
                    return Err(format!("`{}` is any of several characters, not a text", show(p)));
                }
                let cx = self.s.cx;
                let (m_len, n) = (cx.settled(a.len), cx.settled(b.len));
                let fits = smt::ule(n, m_len);
                let a = match m {
                    "starts_with" => a,
                    _ => {
                        let from = less(m_len, n);
                        let end = cx.part(&Value::Seq(a), Step::window(from, n));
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

    fn is_a_character(&self, args: &[Expr]) -> Result<bool, String> {
        let [p] = args else { return Ok(false) };
        Ok(matches!(self.settled(&self.known(p, None)?), Value::Word(_, Int::Char)))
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
        match self.s.cx.sorted(self.memory(), &s) {
            Some(p) => Ok(Truth::is(p).given(k.given)),
            None => Err("only numbers have an order a contract can use".into()),
        }
    }

    fn sequence(&self, e: &Expr) -> Result<(Known, Seq), String> {
        let k = self.known(e, None)?;
        match self.settled(&k) {
            Value::Seq(s) => Ok((k, self.as_written(e, s))),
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
                matches!((self.term(a, None)?, self.term(b, None)?), (Term::Free(_), Term::Free(_)))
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
                let (a, b) = self.both(a, b, Some(Num::Int(free)))?;
                let (Value::Word(from, int), Value::Word(to, _)) =
                    (self.settled(&a), self.settled(&b))
                else {
                    return Err(format!("`{}` is not a range of numbers", show(e)));
                };
                let range = Range { from, to, closed: *closed, signed: int.is_signed() };
                let item: Item = Rc::new(move |_, i| Ok(Known::plain(Value::Word(i, int))));
                let given = smt::and(a.given, b.given);
                Ok(Walk { range, given, item, kept: None, of_part: false })
            }
            Expr::Range(..) => Err("a contract can only go through a range with two ends".into()),
            Expr::Method(of, m, args) if is_adapter(m) => self.adapted(of, m, args, free),
            _ => {
                let (k, s) = self.sequence(e)?;
                let len = self.s.cx.settled(s.len);
                let part = s.whole();
                let of_part = part.is_some();
                let (from, s) = part.unwrap_or((smt::word(0, 64), s));
                let item: Item =
                    Rc::new(move |eval, i| Ok(Known::plain(eval.s.cx.element(&s, Index::of(i)))));
                let range = counted_from(from, len);
                Ok(Walk { range, given: k.given, of_part, ..Walk::over(len, item) })
            }
        }
    }

    fn adapted(&self, of: &Expr, m: &str, args: &[Expr], free: Int) -> Result<Walk, String> {
        match m {
            "windows" => return self.windows(of, args),
            "chars" | "char_indices" if args.is_empty() => return self.characters(of, m),
            "iter" | "into_iter" if !iterates(of) && self.sequence(of)?.1.is_text() => {
                return Err(format!("`{}` is a text: its bytes are `bytes()`", show(of)));
            }
            _ => {}
        }
        let mut walk = self.walk(of, free)?;
        if matches!(m, "enumerate" | "zip" | "skip" | "take") {
            walk = walk.recounted();
        }
        let inner = walk.item.clone();
        let number = |e: &Expr| {
            let k = self.known(e, USIZE)?;
            match self.settled(&k) {
                Value::Word(v, Int::Usize) => Ok(v),
                v => Err(self.not_a(e, &v, "a `usize`")),
            }
        };
        match (m, args) {
            ("iter" | "into_iter" | "bytes" | "copied", []) => {}
            ("cloned", []) => {
                walk.item = Rc::new(move |eval, i| {
                    let k = inner(eval, i)?;
                    eval.is_its_clone(&k.value, "cloned").map(|()| k)
                });
            }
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
                let other = self.walk(other, free)?.recounted();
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

    /// `s.chars()` and `s.char_indices()`: at each byte of the text where a character begins.
    fn characters(&self, of: &Expr, m: &str) -> Result<Walk, String> {
        let (k, s) = self.sequence(of)?;
        if !s.is_text() {
            return Err(self.no_method(of, m));
        }
        let unknown = || "a text that is not known here".to_string();
        let (len, places) = (self.s.cx.settled(s.len), m == "char_indices");
        let text = s.clone();
        let item: Item = Rc::new(move |eval, i| {
            let c = eval.s.cx.char_at(&text, i).ok_or_else(unknown)?;
            let c = Value::Word(c.value, Int::Char);
            Ok(Known::plain(if places { Value::tuple(vec![Value::usize(i), c]) } else { c }))
        });
        let kept: Question =
            Rc::new(move |eval, i| Ok(Truth::is(eval.s.cx.begins(&s, i).ok_or_else(unknown)?)));
        Ok(Walk { given: k.given, kept: Some(kept), ..Walk::over(len, item) })
    }

    fn windows(&self, of: &Expr, args: &[Expr]) -> Result<Walk, String> {
        let (k, s) = self.sequence(of)?;
        let [n] = args else { return Err("`windows` takes one number".into()) };
        let n = self.known(n, USIZE)?;
        let Some(n) = n.count().filter(|n| *n > 0) else {
            return Err("`windows` in a contract takes a constant other than zero".into());
        };
        let len = self.s.cx.settled(s.len);
        let item: Item = Rc::new(move |eval, i| {
            let window = Step::window(i, smt::word(n.into(), 64));
            Ok(Known::plain(eval.s.cx.part(&Value::Seq(s.clone()), window)))
        });
        Ok(Walk { given: k.given, ..Walk::over(less(len, smt::word((n - 1).into(), 64)), item) })
    }

    /// `sum`, `count`, `max`, `min` and `position`: the methods that make one value of an
    /// iterator.
    pub(super) fn folded(&self, of: &Expr, m: &str, args: &[Expr]) -> Result<Known, String> {
        self.typed(of, |walk| match (m, args) {
            ("position", [Expr::Closure(params, body)]) => {
                self.position(&walk.recounted(), params, body)
            }
            ("count", []) | ("sum", [] | [Expr::Name(_)]) => self.total(walk, m, args),
            ("max" | "min", []) => self.extreme(&walk, m == "max"),
            _ => Err(format!("a contract cannot call the method `{m}` like this")),
        })
    }

    /// How many items there are, or what they add up to. Where that does not fit, or an item
    /// has no value, there is none.
    fn total(&self, walk: Walk, m: &str, args: &[Expr]) -> Result<Known, String> {
        let counts = m == "count";
        let cx = self.s.cx;
        let Range { from, to, closed, .. } = walk.range;
        let w = smt::bits(from);
        // How far it is from the first number to the last, in as many bits as an index has.
        let some = walk.range.holds(from);
        let apart = smt::truncate(smt::sub(to, from), 64);
        let n = match closed {
            _ if w > 64 => return Err(format!("a contract cannot call `{m}` on this range")),
            true if w == 64 => return Err(format!("a contract cannot call `{m}` on this range")),
            true => smt::add(apart, smt::word(1, 64)),
            false => apart,
        };
        let n = smt::ite(some, n, smt::word(0, 64));

        let at = move |k: Var| smt::add(from, smt::truncate(k, w));
        let int = match counts {
            true => Int::Usize,
            false => {
                let probe = cx.hidden(64);
                let first = self.under(smt::ult(probe, n), || (walk.item)(self, at(probe)))?;
                match self.settled(&first) {
                    Value::Word(_, int) if int != Int::Char => int,
                    _ => return Err("only numbers can be added up".into()),
                }
            }
        };
        if let [Expr::Name(ty)] = args {
            if ty != int.name() {
                return Err(format!("a `sum::<{ty}>()` does not add up `{}`s", int.name()));
            }
        }
        let zero = smt::word(0, int.width());
        let kept = Rc::new(self.keep());
        // The number at a position, and when it has none.
        let term = |whole: bool| -> Number {
            let (kept, item, only) = (kept.clone(), walk.item.clone(), walk.kept.clone());
            Rc::new(move |cx, k| {
                let term = |eval: &Eval<'_, '_>| {
                    let i = at(k);
                    let (mut given, mut add) = (smt::truth(true), smt::word(1, 64));
                    if !counts {
                        let k = item(eval, i)?;
                        given = k.given;
                        add = match eval.settled(&k) {
                            Value::Word(v, _) => v,
                            _ => return Err("only numbers can be added up".into()),
                        };
                    }
                    if let Some(only) = &only {
                        let t = only(eval, i)?;
                        given = smt::and(smt::or(t.yes, t.no), smt::implies(t.yes, given));
                        add = smt::ite(t.yes, add, zero);
                    }
                    let lacks = smt::ite(given, smt::word(0, 64), smt::word(1, 64));
                    Ok(if whole { add } else { lacks })
                };
                kept.with(cx, term)
            })
        };
        let (value, over) = cx.sum(n, term(true), int.is_signed())?;
        let (lacking, _) = cx.sum(n, term(false), false)?;
        let given = smt::all(&[walk.given, smt::not(over), lacking.eq_val(0)]);
        Ok(Known { given, ..Known::plain(Value::Word(value, int)) })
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
