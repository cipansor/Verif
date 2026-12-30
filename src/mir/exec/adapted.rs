//! Arbitrary iterators of the library, as a struct has one in a field: what is left of one that
//! somebody made of others, and asked for as many items as they like.
//!
//! Any state that is made up here is one that it can be in, or else a counterexample would be of
//! something that no program can do. Where that is not known, what is made up is a guess.

use crate::mir::exec::layout::{RecordDef, Shape};
use crate::mir::exec::numbered::remaining;
use crate::mir::exec::symbols::{GUESSED, Kind, Show, Symbols};
use crate::mir::exec::text::width_of;
use crate::mir::exec::value::{Chars, Elements, Iter, Loc, Maker, Target, Value};
use crate::mir::exec::walkers::walker_named;
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// How many items a program can ask for one by one before it is over.
const MOST_ASKED: u64 = 1 << 62;

fn size(n: u64) -> Var {
    smt::word(n.into(), USIZE_WIDTH)
}

impl Symbols<'_> {
    /// An arbitrary one of those that are known by what is left of them.
    pub(super) fn any_adapter(&self, name: &str, label: &str, by: Maker) -> Option<Value> {
        let head = type_head(name);
        if self.layouts.declares(head) {
            return None;
        }
        let args = type_args(name);
        let part = |i: usize, field: &str| {
            let v = self.any_at(args.get(i)?, &format!("{label}.{field}"), None, by);
            Iter::of(self.force(&v)).map(Box::new)
        };
        let count = |field: &str| self.any_size(label, field);
        let zero = size(0);
        let it = match std_path(head).unwrap_or(head) {
            "str::Bytes" | "Bytes" => {
                let rest = self.sized(Ty::U8, Kind::Str, label, None, by);
                let Value::Seq(of) = &rest else { return None };
                let len = of.len;
                let of = Elements::Borrowed(Target::At(Loc::slot(self.lent_by(by, rest))));
                Iter::Copied(Box::new(Iter::Elements { of, len, front: zero, back: zero }))
            }
            "str::CharIndices" | "CharIndices" => {
                // Nobody sees what is in front, but for how long it is.
                let whole = self.sized(Ty::U8, Kind::Str, label, None, by);
                let Value::Seq(of) = whole.clone() else { return None };
                let front = count("offset()");
                self.assume(self.is_boundary(&of, front)?);
                let at = Target::At(Loc::slot(self.lent_by(by, whole)));
                Iter::Chars(Chars { at, of, front, back: zero, placed: true })
            }
            _ => match walker_named(head)?.name {
                "Rev" => Iter::Rev(part(0, "iter")?),
                "Copied" => Iter::Copied(part(0, "it")?),
                "Cloned" => {
                    let Ty::Ref { to, .. } = self.layouts.item_of(args.first()?)? else {
                        return None;
                    };
                    let is_plain = match self.layouts.shape(&to) {
                        Shape::Int(_) | Shape::Float(_) | Shape::Bool => true,
                        Shape::Pointer { mutable, raw, .. } => raw || !mutable,
                        _ => false,
                    };
                    Iter::Copied(part(0, "it").filter(|_| is_plain)?)
                }
                "Enumerate" => {
                    let it = part(0, "iter")?;
                    let n = count("count");
                    // Those that it counted and those that are left are no more than a number can
                    // say, for they were in one row, or in two that fit into memory.
                    if self.rows(args.first()?)? > 2 {
                        return None;
                    }
                    self.assume(smt::ule(n, smt::sub(size(u64::MAX), left_in(&it)?)));
                    Iter::Enumerate(it, n)
                }
                // One that takes all of them, or leaves out none, is as good as any other.
                how @ ("Take" | "Skip") => match part(0, "iter")? {
                    it if is_a_row(&it) => *it,
                    it if how == "Take" => Iter::Take(it, count("n")),
                    it => Iter::Skip(it, count("n")),
                },
                "Zip" => Iter::Zip(part(0, "a")?, part(1, "b")?, false),
                "Chain" => Iter::Chain(part(0, "a")?, part(1, "b")?),
                _ => return None,
            },
        };
        Some(Value::Iter(Box::new(it)))
    }

    fn any_size(&self, label: &str, field: &str) -> Var {
        self.var(USIZE_WIDTH, &format!("{label}.{field}"), Show::Int(Int::Usize))
    }

    /// An arbitrary one of those that are run.
    pub(super) fn any_walker(&self, def: &Rc<RecordDef>, label: &str, by: Maker) -> Value {
        let name = def.name.rsplit("::").next().unwrap_or_default();
        let over = def.args.first();
        let is_known = match name {
            // Each of its parts can be anything, whatever the others are.
            "Map" | "Filter" | "FilterMap" | "Inspect" | "MapWhile" | "TakeWhile" | "SkipWhile"
            | "Scan" | "Rev" | "Copied" | "Cloned" | "Take" | "Skip" | "Zip" | "Chain" | "Fuse"
            | "Repeat" | "RepeatWith" | "Successors" => true,
            // It is kept as one less than it is.
            "StepBy" => true,
            // It counts one for each time that the other one is asked, unless that can leave out
            // some.
            "Enumerate" => {
                over.is_some_and(|ty| !self.layouts.overrides(ty, &["nth", "advance_by"]))
            }
            "Peekable" => over.is_some_and(|ty| self.gives_any(ty)),
            _ => false,
        };
        let label = &match is_known || label.contains(GUESSED) {
            true => label.to_string(),
            false => {
                self.begins_to_guess();
                format!("{GUESSED}{label}")
            }
        };
        let fields = def.fields.iter().enumerate();
        let fields = fields
            .map(|(i, f)| self.any_at(&f.ty, &format!("{label}.{}", called(name, i)), None, by));
        let fields: Vec<Value> = fields.collect();
        let number = |i: usize| match self.force(&fields[i]) {
            Value::Word(n, _) => Some(n),
            _ => None,
        };
        match name {
            "StepBy" => {
                let Some(n) = number(1) else { return Value::Unknown };
                self.assume(smt::ult(n, size(u64::MAX)));
            }
            "Enumerate" => {
                let Some(n) = number(1) else { return Value::Unknown };
                self.assume(smt::ule(n, size(MOST_ASKED)));
            }
            // It saw the end, and nothing comes after that, or what was given last.
            "Peekable" if is_known && over.is_some_and(|ty| self.layouts.is_fused(ty)) => {
                match self.has_seen(&fields[0], &fields[1]) {
                    Some(so) => self.assume(so),
                    None => return Value::Unknown,
                }
            }
            _ => {}
        }
        Value::Record(def.clone(), fields)
    }

    /// What there is to say of an iterator by what a `peekable` has seen of it.
    fn has_seen(&self, it: &Value, seen: &Value) -> Option<Pred> {
        let it = Iter::of(self.force(it))?;
        let Value::Enum(seen) = self.force(seen) else { return None };
        let some = seen.def.position("Some")?;
        let Value::Enum(item) = self.force(seen.payload.get(&some)?.first()?) else { return None };
        let (none, one) = (item.def.position("None")?, item.def.position("Some")?);
        let gave = item.payload.get(&one)?.first()?;
        let of = |is: u32, so: Pred| Some(smt::implies(smt::and(seen.is(some)?, item.is(is)?), so));
        Some(smt::and(of(none, is_spent(&it)?)?, of(one, self.gave_last(&it, gave, false)?)?))
    }

    /// Whether an item can be what an iterator gave last from the front, or from the `back`, if it
    /// was only asked at the other end since then.
    fn gave_last(&self, it: &Iter, item: &Value, back: bool) -> Option<Pred> {
        let of = |i: &Iter, item: &Value| self.gave_last(i, item, back);
        let two = || match self.force(item) {
            Value::Record(_, parts) => <[Value; 2]>::try_from(parts).ok(),
            _ => None,
        };
        let number = |v: &Value| match self.force(v) {
            Value::Word(n, _) => Some(n),
            _ => None,
        };
        Some(match it {
            Iter::Elements { .. } => smt::truth(true),
            Iter::Chars(c) if !c.placed => smt::truth(true),
            Iter::Chars(c) => {
                let [at, char] = two()?;
                let (at, char) = (number(&at)?, number(&char)?);
                let width = width_of(char);
                match back {
                    true => smt::eq(at, c.end(self)),
                    false => {
                        let fits = smt::ule(width, c.front);
                        smt::and(fits, smt::eq(at, smt::sub(c.front, width)))
                    }
                }
            }
            Iter::Copied(i) => of(i, item)?,
            Iter::Rev(i) => self.gave_last(i, item, !back)?,
            Iter::Enumerate(i, n) => {
                let [at, item] = two()?;
                let at = number(&at)?;
                let here = match back {
                    true => smt::eq(at, smt::add(*n, remaining(i)?)),
                    false => smt::and(smt::ult(at, *n), smt::eq(smt::add(at, size(1)), *n)),
                };
                smt::and(here, of(i, &item)?)
            }
            // It left out those behind the last that it takes.
            Iter::Take(i, n) if back => smt::and(of(i, item)?, smt::ule(remaining(i)?, *n)),
            Iter::Take(i, n) => smt::and(of(i, item)?, smt::ult(*n, size(u64::MAX))),
            Iter::Skip(i, n) if back => smt::and(of(i, item)?, smt::ule(*n, remaining(i)?)),
            Iter::Skip(i, n) => smt::and(of(i, item)?, smt::eq_const(*n, 0)),
            Iter::Zip(a, b, _) => {
                let [x, y] = two()?;
                let even = match back {
                    true => smt::eq(remaining(a)?, remaining(b)?),
                    false => smt::truth(true),
                };
                smt::all(&[of(a, &x)?, of(b, &y)?, even])
            }
            Iter::Chain(a, b) => {
                let (first, then) = if back { (b, a) } else { (a, b) };
                smt::or(of(first, item)?, smt::and(is_spent(first)?, of(then, item)?))
            }
            _ => return None,
        })
    }

    /// Over how many rows an iterator goes one after the other, where one of elements that take no
    /// room counts for two: there can be as many of them as a number can say.
    fn rows(&self, ty: &Ty) -> Option<usize> {
        let Ty::Other(name) = ty else { return None };
        let args = type_args(name);
        let of = |i: usize| self.rows(args.get(i)?);
        let head = type_head(name);
        Some(match std_path(head).unwrap_or(head) {
            "str::Chars" | "Chars" | "str::Bytes" | "Bytes" | "str::CharIndices"
            | "CharIndices" => 1,
            "slice::Iter" | "slice::IterMut" | "vec::IntoIter" => {
                match self.layouts.size(args.first()?) {
                    Some((1.., _)) => 1,
                    _ => 2,
                }
            }
            _ => match walker_named(head)?.name {
                "Rev" | "Copied" | "Cloned" | "Enumerate" | "Take" | "Skip" | "Zip" => of(0)?,
                "Chain" => of(0)? + of(1)?,
                _ => return None,
            },
        })
    }

    /// Whether an iterator can have given any item of its type, as far as
    /// [`gave_last`](Self::gave_last) does not say otherwise.
    fn gives_any(&self, ty: &Ty) -> bool {
        let Ty::Other(name) = ty else { return false };
        let head = type_head(name);
        if self.layouts.declares(head) {
            return false;
        }
        match std_path(head).unwrap_or(head) {
            "slice::Iter" | "slice::IterMut" | "vec::IntoIter" | "str::Chars" | "Chars"
            | "str::Bytes" | "Bytes" | "str::CharIndices" | "CharIndices" => true,
            _ => {
                let through =
                    ["Rev", "Copied", "Cloned", "Take", "Skip", "Enumerate", "Zip", "Chain"];
                walker_named(head).is_some_and(|w| {
                    through.contains(&w.name)
                        && type_args(name).iter().take(w.over).all(|ty| self.gives_any(ty))
                })
            }
        }
    }
}

/// What the library calls a field of one of these.
fn called(name: &str, field: usize) -> &'static str {
    match (name, field) {
        ("Zip" | "Chain", 0) => "a",
        ("Zip" | "Chain", _) => "b",
        ("Copied" | "Cloned", _) => "it",
        ("Repeat", _) => "element",
        ("Successors", 0) => "next",
        ("Cycle", 0) => "orig",
        ("Peekable", 1) => "peeked",
        ("Enumerate", 1) => "count",
        ("Take" | "Skip", 1) => "n",
        ("TakeWhile" | "SkipWhile", 1) => "flag",
        ("StepBy", 1) => "step_minus_one",
        ("StepBy", _) if field > 1 => "first_take",
        ("Scan", 1) => "state",
        ("FlatMap" | "Flatten", 1) => "frontiter",
        ("FlatMap" | "Flatten", 2) => "backiter",
        (_, 0) => "iter",
        _ => "f",
    }
}

/// Whether an iterator goes over elements that are in a row, and is at any of them at once.
fn is_a_row(it: &Iter) -> bool {
    match it {
        // What it owns it drops, and that takes time for all of them.
        Iter::Elements { of, .. } => matches!(of, Elements::Borrowed(_) | Elements::Parts { .. }),
        Iter::Copied(it) | Iter::Rev(it) => is_a_row(it),
        _ => false,
    }
}

/// No less than how many items an iterator still gives that is over one row.
fn left_in(it: &Iter) -> Option<Var> {
    match it {
        Iter::Elements { .. } => remaining(it),
        Iter::Chars(c) => Some(smt::sub(smt::sub(c.of.len, c.front), c.back)),
        Iter::Copied(it) | Iter::Rev(it) | Iter::Enumerate(it, _) => left_in(it),
        Iter::Take(it, _) | Iter::Skip(it, _) | Iter::Zip(it, _, _) => left_in(it),
        Iter::Chain(a, b) => Some(smt::add(left_in(a)?, left_in(b)?)),
        _ => None,
    }
}

/// Whether an iterator gave nothing when it was asked.
fn is_spent(it: &Iter) -> Option<Pred> {
    match it {
        Iter::Elements { .. } | Iter::Chars(_) => Some(smt::eq_const(left_in(it)?, 0)),
        Iter::Copied(it) | Iter::Rev(it) | Iter::Enumerate(it, _) => is_spent(it),
        Iter::Take(it, n) => Some(smt::or(is_spent(it)?, smt::eq_const(*n, 0))),
        // It has left out those that it does by the time that it gives nothing.
        Iter::Skip(it, _) => is_spent(it),
        Iter::Zip(a, b, _) => Some(smt::or(is_spent(a)?, is_spent(b)?)),
        Iter::Chain(a, b) => Some(smt::and(is_spent(a)?, is_spent(b)?)),
        _ => None,
    }
}
