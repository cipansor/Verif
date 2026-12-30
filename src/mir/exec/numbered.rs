//! How many items an iterator has left, as far as it can say so itself: its `len`, and its
//! `size_hint`.

use crate::mir::exec::arith::compare;
use crate::mir::exec::later::less;
use crate::mir::exec::layout::{EnumDef, Layouts};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Iter, Value};
use crate::mir::exec::walkers::walker_named;
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{BinOp, Ty};
use crate::smt::{self, Pred, Var};

impl Symbols<'_> {
    /// How many items there are, for one that says so itself, and whether that is a `usize`.
    pub(super) fn exactly(&self, mem: &Memory, it: &Iter) -> Option<(Var, Pred)> {
        let of = |i: &Iter| self.exactly(mem, i);
        let fits = smt::truth(true);
        Some(match it {
            Iter::Range(v) => {
                let (start, end, int, last) = self.ends_of(v)?;
                if int.width() > 64 {
                    return None;
                }
                match last {
                    // One more than fits, where all numbers of 64 bits are in it.
                    Some(left) if int.width() == 64 => {
                        let some = compare(BinOp::Le, start, end, int.is_signed());
                        let more = smt::add(smt::sub(end, start), usize_word(1));
                        let some = smt::and(left, some);
                        let all = smt::and(some, smt::eq_const(more, 0));
                        (smt::ite(some, more, usize_word(0)), smt::not(all))
                    }
                    _ => (self.positions(it, mem)?, fits),
                }
            }
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => of(i)?,
            Iter::Zip(a, b, _) => {
                let ((a, x), (b, y)) = (of(a)?, of(b)?);
                if smt::truth_of(smt::and(x, y)) != Some(true) {
                    return None;
                }
                (smt::ite(smt::ult(a, b), a, b), fits)
            }
            Iter::Chain(a, b) => {
                let ((a, x), (b, y)) = (of(a)?, of(b)?);
                let sum = smt::add(a, b);
                (sum, smt::and(smt::and(x, y), smt::ule(a, sum)))
            }
            Iter::Skip(i, n) | Iter::Take(i, n) => {
                let (all, fits) = of(i)?;
                if smt::truth_of(fits) != Some(true) {
                    return None;
                }
                let left = less(all, *n);
                (if matches!(it, Iter::Skip(..)) { left } else { smt::sub(all, left) }, fits)
            }
            Iter::Queue(q) if q.items.is_empty() => (usize_word(0), fits),
            _ => (remaining(it)?, fits),
        })
    }

    /// What `size_hint` says: how many items there are at least, and at most where that is known,
    /// which the condition in the middle says.
    pub(crate) fn between(&self, mem: &Memory, it: &Iter) -> Option<(Var, Pred, Var)> {
        if let Some((n, fits)) = self.exactly(mem, it) {
            return Some((smt::ite(fits, n, usize_word(u64::MAX)), fits, n));
        }
        let of = |i: &Iter| self.between(mem, i);
        let (none, yes) = (usize_word(0), smt::truth(true));
        let least = |a, b| smt::ite(smt::ult(a, b), a, b);
        Some(match it {
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => of(i)?,
            Iter::Filter(i, _) | Iter::FilterMap(i, _) | Iter::SkipWhile(i, ..) => {
                let (_, known, most) = of(i)?;
                (none, known, most)
            }
            Iter::TakeWhile(i, _, over) => {
                let (_, known, most) = of(i)?;
                (none, smt::or(*over, known), smt::ite(*over, none, most))
            }
            Iter::Skip(i, n) => {
                let (low, known, most) = of(i)?;
                (less(low, *n), known, less(most, *n))
            }
            Iter::Take(i, n) => {
                let (low, known, most) = of(i)?;
                (least(low, *n), yes, smt::ite(known, least(most, *n), *n))
            }
            Iter::Zip(a, b, _) => {
                let ((a, x, m), (b, y, n)) = (of(a)?, of(b)?);
                let most = smt::ite(smt::and(x, y), least(m, n), smt::ite(x, m, n));
                (least(a, b), smt::or(x, y), most)
            }
            Iter::Chain(a, b) => {
                let ((a, x, m), (b, y, n)) = (of(a)?, of(b)?);
                let (low, most) = (smt::add(a, b), smt::add(m, n));
                let low = smt::ite(smt::ult(low, a), usize_word(u64::MAX), low);
                (low, smt::all(&[x, y, smt::ule(m, most)]), most)
            }
            // Each has up to four bytes.
            Iter::Chars(c) => {
                let bytes = smt::sub(smt::sub(c.of.len, c.front), c.back);
                (smt::udiv(smt::add(bytes, usize_word(3)), usize_word(4)), yes, bytes)
            }
            _ => return None,
        })
    }

    /// What `size_hint` says of an iterator, for a contract.
    pub(crate) fn size_hint_of(&self, mem: &Memory, v: &Value) -> Option<Value> {
        let (least, known, most) = match self.force(v) {
            Value::Iter(it) => self.between(mem, &it)?,
            Value::Record(def, parts) if def.name == "std::iter::Peekable" => {
                let of = Iter::of(self.force(&parts[0]))?;
                let (least, known, most) = self.between(mem, &of)?;
                let (seen, end) = (self.force(&parts[1]), self.saw_the_end(&parts[1])?);
                let Value::Enum(seen) = seen else { return None };
                let seen = seen.is(seen.def.position("Some")?)?;
                let (none, last) = (usize_word(0), usize_word(u64::MAX));
                let and_one = |n: Var, last: Var| {
                    let more = smt::ite(smt::eq(n, last), last, smt::add(n, usize_word(1)));
                    smt::ite(end, none, smt::ite(seen, more, n))
                };
                let fits = smt::or(smt::not(seen), smt::not(smt::eq(most, last)));
                (and_one(least, last), smt::or(end, smt::and(known, fits)), and_one(most, last))
            }
            _ => return None,
        };
        let most = Value::some(&EnumDef::option(Ty::Usize), known, Value::usize(most));
        Some(Value::tuple(vec![Value::usize(least), most]))
    }

    /// The `len` of an iterator that has one, for a contract.
    pub(crate) fn len_of(&self, mem: &Memory, v: &Value) -> Option<Value> {
        fn has_one(it: &Iter) -> bool {
            match it {
                Iter::Elements { .. } => true,
                Iter::Copied(i) | Iter::Rev(i) | Iter::Enumerate(i, _) | Iter::Map(i, _) => {
                    has_one(i)
                }
                Iter::Take(i, _) | Iter::Skip(i, _) => has_one(i),
                Iter::Zip(a, b, _) => has_one(a) && has_one(b),
                _ => false,
            }
        }
        let of = match self.force(v) {
            Value::Record(def, parts) if def.name == "std::iter::Peekable" => {
                Iter::of(self.force(&parts[0]))?
            }
            v => Iter::of(v)?,
        };
        let Value::Record(_, ends) = self.size_hint_of(mem, v).filter(|_| has_one(&of))? else {
            return None;
        };
        ends.first().cloned()
    }

    /// Whether what a `peekable` has seen is that there is nothing more.
    pub(super) fn saw_the_end(&self, seen: &Value) -> Option<Pred> {
        let Value::Enum(seen) = self.force(seen) else { return None };
        let some = seen.def.position("Some")?;
        let saw = seen.is(some)?;
        if smt::truth_of(saw) == Some(false) {
            return Some(saw);
        }
        let Value::Enum(item) = self.force(seen.payload.get(&some)?.first()?) else { return None };
        Some(smt::and(saw, item.is(item.def.position("None")?)?))
    }
}

/// How many items are left, where reaching them runs nothing.
pub(super) fn remaining(it: &Iter) -> Option<Var> {
    match it {
        Iter::Elements { len, front, back, .. } => Some(less(*len, smt::add(*front, *back))),
        Iter::Copied(inner) | Iter::Enumerate(inner, _) | Iter::Rev(inner) => remaining(inner),
        Iter::Zip(a, _, true) => remaining(a),
        Iter::Zip(a, b, _) => {
            let (a, b) = (remaining(a)?, remaining(b)?);
            Some(smt::ite(smt::ult(a, b), a, b))
        }
        Iter::Chain(a, b) => Some(smt::add(remaining(a)?, remaining(b)?)),
        Iter::Skip(inner, n) => Some(less(remaining(inner)?, *n)),
        Iter::Take(inner, n) => {
            let left = remaining(inner)?;
            Some(smt::sub(left, less(left, *n)))
        }
        _ => None,
    }
}

/// What a contract can ask an iterator of the library for how many items there are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tells {
    /// Its `len`.
    All,
    /// The `len` of its `as_str`: each has at least one byte.
    Text,
    /// What its `size_hint` says that there are at most.
    Most,
}

impl Layouts<'_> {
    /// How an iterator says how many items there are, if a contract can ask it that.
    pub(crate) fn tells(&self, ty: &Ty) -> Option<Tells> {
        let Ty::Other(name) = ty else { return None };
        let head = type_head(name);
        if self.declares(head) {
            return None;
        }
        let args = type_args(name);
        let of = |i: usize| self.tells(args.get(i)?);
        Some(match std_path(head).unwrap_or(head) {
            "slice::Iter" | "slice::IterMut" | "vec::IntoIter" | "array::IntoIter"
            | "str::Bytes" | "Bytes" => Tells::All,
            "str::Chars" | "Chars" | "str::CharIndices" | "CharIndices" => Tells::Text,
            _ => match walker_named(head)?.name {
                "Rev" | "Copied" | "Cloned" | "Enumerate" if of(0)? == Tells::All => Tells::All,
                "Rev" | "Copied" | "Cloned" | "Enumerate" => of(0).map(|_| Tells::Most)?,
                "Take" | "Skip" if of(0)? == Tells::All => Tells::All,
                "Zip" if of(0)? == Tells::All && of(1)? == Tells::All => Tells::All,
                "Peekable" => of(0).map(|_| Tells::Most)?,
                _ => return None,
            },
        })
    }
}
