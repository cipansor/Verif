//! How many steps a call of the library is counted as.
//!
//! One for each element that it goes over, those that it might not get to included: `contains`
//! can stop at the first, and is counted as if it went to the last. What takes a time that does
//! not depend on its input is counted as nothing. A function that is not listed here takes a
//! time that is not known, and no bound holds of it.

use crate::mir::exec::call::Call;
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::cfg::{Cfg, successors};
use crate::mir::exec::destructor::{CLOSURE, is_function};
use crate::mir::exec::layout::{RecordDef, Shape, ty_label, type_name};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::vector::is_vector_function;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::steps::{narrow, number, plus, times};
use crate::mir::exec::value::{Index, Iter, Piece, Target, Value, constant};
use crate::mir::parse::path::{std_path, tail, type_args, type_head};
use crate::mir::parse::{Block, Callee, Len, MirFn, Place, Rvalue, Stmt, Term, Ty};
use crate::smt::{self, Var};
use std::collections::BTreeMap;

/// A search by halves asks this often at most, for the longest slice there is.
const HALVES: u64 = 64;

/// The most elements of a slice that is sorted.
const MAX_SORTED: u64 = 64;

/// The most elements of which it is asked one by one what it takes to drop them.
const MAX_DROPPED: u64 = 8;

/// How deep functions that an iterator calls are looked into, and types that are dropped.
pub(super) const MAX_DEPTH: u32 = 8;

/// The methods of an `Option` that drop nothing of what is in it. Those of a `Result` drop at most
/// its error.
const HANDS_ON_SOME: [&str; 11] = [
    "map_or",
    "map_or_else",
    "is_some_and",
    "is_ok_and",
    "is_none_or",
    "unwrap_or",
    "unwrap_or_else",
    "ok_or",
    "ok_or_else",
    "or",
    "or_else",
];

/// And those that do so with the error too.
const HANDS_ON_EITHER: [&str; 4] = ["map_or_else", "unwrap_or_else", "map_err", "or_else"];

/// The traits of what can be called.
const FUNCTIONS: [&str; 3] = ["Fn", "FnMut", "FnOnce"];

/// The most blocks of a function that an iterator calls.
const MAX_BLOCKS: usize = 512;

/// What a call takes.
#[derive(Clone, Debug, PartialEq)]
enum Work {
    /// The same for every input.
    Nothing,
    /// What the functions take that it calls, and they are counted while they run.
    Calls,
    /// So many steps.
    Is(Var),
    /// What an iterator goes over while it looks for the next item, and what it calls.
    /// With how many items `nth` leaves out before.
    Next(Box<Iter>, Option<Var>),
}

/// What dropping a value of a type takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Glue {
    Nothing,
    /// The same for every value.
    Constant,
    Long,
}

impl<'a> Machine<'_, 'a> {
    /// [`Machine::model`], and what it takes.
    pub(crate) fn counted_model(&mut self, st: State, call: &Call) -> Model {
        if self.counting(&st).is_none() {
            return self.model(st, call);
        }
        let c = StdCall { call, path: CalleeName::parse(&call.name) };
        let work = self.work(&st, &c);
        // The closures that are called once are run, and counted there. The others were
        // counted with the call, and not all of their runs are seen.
        let runs = matches!(work, Some(Work::Calls | Work::Nothing) | None);
        self.quiet += u32::from(!runs);
        let done = self.model(st.clone(), call);
        self.quiet -= u32::from(!runs);
        let done = done?.map(|mut ways| {
            for (now, _) in &mut ways {
                match &work {
                    Some(Work::Nothing | Work::Calls) => {}
                    Some(Work::Is(n)) => self.takes(now, *n),
                    Some(Work::Next(it, before)) => {
                        let n = self.next_takes(&st, now, it, *before, &c.arg(0));
                        let n = n.map(|(n, is_known)| match is_known {
                            true => n,
                            false => self.no_more_than(number(0), n, not_known(call)),
                        });
                        self.takes_or_not_known(now, n, call);
                    }
                    None => self.takes_or_not_known(now, None, call),
                }
            }
            ways
        });
        Some(done)
    }

    pub(super) fn takes_or_not_known(&mut self, st: &mut State, n: Option<Var>, call: &Call) {
        match n {
            Some(n) => self.takes(st, n),
            None => {
                self.takes_unknown(st, not_known(call));
            }
        }
    }

    fn work(&self, st: &State, c: &StdCall<'_>) -> Option<Work> {
        if let Some(tr) = &c.path.trait_path {
            let name = tr.rsplit("::").next()?;
            return match c.path.is_std_trait(self.env, name) {
                true => self.trait_work(st, c, name),
                false => None,
            };
        }
        let module = std_path(&c.path.qualifier).unwrap_or(&c.path.qualifier);
        match (module, c.method()) {
            ("vec" | "", "from_elem" | "from_elem_global") => {
                let each = self.clone_takes(c.path.generics.first()?)?;
                return Some(Work::Is(times(c.arg(1).word()?, each + 1)));
            }
            ("mem", "drop") => {
                let ty = c.path.generics.first()?;
                return self.drop_work(st, &c.arg(0), ty, 0).map(Work::Is);
            }
            (
                "mem" | "",
                "size_of" | "align_of" | "needs_drop" | "zeroed" | "forget" | "replace" | "take"
                | "swap",
            )
            | ("iter" | "", "once" | "repeat_n")
            | ("convert", "identity")
            | ("hint" | "", "black_box" | "spin_loop" | "assert_unchecked")
            | ("char" | "", "from_digit")
            | ("alloc", "exchange_malloc")
            | ("boxed", _) => return Some(Work::Nothing),
            ("cmp", "min" | "max") => {
                return self.is_plain(&c.call.ret, 0).then_some(Work::Nothing);
            }
            ("array", "from_fn") => {
                let Shape::Array(_, n) = self.cx.layouts.shape(&c.call.ret) else { return None };
                return self.for_each_of(st, self.cx.array_len(&n)?, Some(&c.arg(0)));
            }
            (m, "copy" | "copy_nonoverlapping") if m == "ptr" || m == "intrinsics" => {
                return Some(Work::Is(c.arg(2).word()?));
            }
            ("ptr", m) => return (!moves_many(m)).then_some(Work::Nothing),
            (
                "slice" | "str",
                "from_raw_parts" | "from_raw_parts_mut" | "from_ref" | "from_mut",
            ) => {
                return Some(Work::Nothing);
            }
            ("str" | "", "from_utf8_unchecked" | "from_utf8_unchecked_mut" | "must_use") => {
                return Some(Work::Nothing);
            }
            ("str" | "", "from_utf8" | "from_utf8_mut") => {
                return self.len_of(st, &c.arg(0)).map(Work::Is);
            }
            ("fmt" | "", "format") => {
                let Value::Message(m) = self.follow(st, &c.arg(0)) else { return None };
                // The library prints all of it, also what `#[derive]` made a `fmt` for.
                let pieces = m.pieces.as_ref().filter(|_| m.is_plain())?;
                let value = |piece: &Piece| match piece {
                    Piece::Text(v) => v.clone(),
                    Piece::Run(p) => p.at.clone(),
                };
                let all: Vec<Value> = pieces.iter().map(value).collect();
                return self.written_takes(st, &all, 0).map(Work::Is);
            }
            _ => {}
        }
        if type_name(&c.call.ret).is_some_and(|t| t.contains("fmt::") && t.contains("Argument"))
            || is_vector_function(c)
        {
            return Some(Work::Nothing);
        }
        let ty = c.path.self_ty.as_ref()?;
        if self.cx.layouts.wrapped(ty).is_some() {
            return (!moves_many(c.method())).then_some(Work::Nothing);
        }
        if self.cx.layouts.atomic(ty).is_some() {
            return Some(Work::Nothing);
        }
        if let Some(of) = self.cx.layouts.counted(ty) {
            return match c.method() {
                // The old one is dropped, or cloned.
                "make_mut" | "unwrap_or_clone" => (self.is_plain(&of.of, 0)
                    && self.glue(&of.of, 0) != Glue::Long)
                    .then_some(Work::Nothing),
                _ => Some(Work::Nothing),
            };
        }
        if let Some(of) = self.cx.layouts.cell(ty) {
            return match c.method() {
                // What was there is dropped.
                "set" if self.glue(&of.of, 0) == Glue::Long => None,
                // It is given a function, or makes a value of its own.
                "update" | "replace_with" | "take" => Some(Work::Calls),
                _ => Some(Work::Nothing),
            };
        }
        if self.cx.layouts.guard(ty).is_some() {
            return Some(Work::Calls);
        }
        match self.cx.layouts.shape(ty) {
            Shape::Pointer { raw: true, .. } => match c.method() {
                "copy_from" | "copy_from_nonoverlapping" | "copy_to" | "copy_to_nonoverlapping" => {
                    Some(Work::Is(c.arg(2).word()?))
                }
                m => (!moves_many(m)).then_some(Work::Nothing),
            },
            Shape::Int(_) | Shape::Bool | Shape::Float(_) => {
                c.path.impl_in.as_deref()?;
                if c.method() == "from_str_radix" {
                    return self.len_of(st, &c.arg(0)).map(Work::Is);
                }
                // `then(f)`.
                Some(if c.method() == "then" { Work::Calls } else { Work::Nothing })
            }
            Shape::Slice(elem) | Shape::Vec(elem) => self.seq_work(st, c, &elem),
            Shape::Array(elem, n) if c.method() == "map" => {
                self.is_plain(&elem, 0).then_some(())?;
                self.for_each_of(st, self.cx.array_len(&n)?, Some(&c.arg(1)))
            }
            Shape::Array(elem, _) => self.seq_work(st, c, &elem),
            Shape::Str | Shape::String => match self.text_work(st, c) {
                Some(work) => work,
                None => self.seq_work(st, c, &Ty::U8),
            },
            // What is left of the text that it goes over.
            Shape::Iter { .. } => (c.method() == "as_slice").then_some(Work::Nothing),
            Shape::Chars => (c.method() == "as_str").then_some(Work::Nothing),
            Shape::Box(_) => Some(Work::Nothing),
            Shape::Enum(def) if def.is_std() => match c.method() {
                "cloned" => {
                    let held = type_args(&ty_label(ty));
                    self.is_plain(held.first()?.referent(), 0).then_some(Work::Nothing)
                }
                // What is given up is dropped by the function itself.
                "is_some"
                | "is_none"
                | "is_ok"
                | "is_err"
                | "as_ref"
                | "as_mut"
                | "as_deref"
                | "iter"
                | "iter_mut"
                | "take"
                | "replace"
                | "unwrap"
                | "expect"
                | "map"
                | "and_then"
                | "unwrap_unchecked"
                | "unwrap_err_unchecked" => Some(Work::Calls),
                m => {
                    let is_long = |ty: &Ty| self.glue(ty, 0) == Glue::Long;
                    let held = type_args(&ty_label(ty));
                    let hands_on = if def.name == "std::option::Option" {
                        HANDS_ON_SOME.contains(&m)
                    } else {
                        HANDS_ON_EITHER.contains(&m)
                            || HANDS_ON_SOME.contains(&m) && !held.get(1).is_none_or(is_long)
                    };
                    (hands_on || !is_long(ty)).then_some(Work::Calls)
                }
            },
            Shape::Record(def) if def.is_std() => {
                self.is_plain(&def.fields.first()?.ty, 0).then_some(Work::Nothing)
            }
            _ => None,
        }
    }

    fn trait_work(&self, st: &State, c: &StdCall<'_>, name: &str) -> Option<Work> {
        let ty = c.path.self_ty.as_ref()?;
        let held = ty.referent();
        let long = |ty: &Ty| {
            use Shape::{Array, Slice, Str, String, Vec};
            matches!(
                self.cx.layouts.shape(ty),
                Vec(_) | Slice(_) | Str | String | Array(_, Len::Param(_))
            )
        };
        match (name, c.method()) {
            // There is one more, and what it is of is not cloned.
            ("Clone", "clone") if self.cx.layouts.counted(ty).is_some() => Some(Work::Nothing),
            ("Ord" | "PartialOrd" | "PartialEq", _) => {
                if self.is_plain(held, 0) {
                    return Some(Work::Nothing);
                }
                let by = asked_by(name)?;
                if !long(held) {
                    return self.compared_takes(held, by, 0).map(|n| Work::Is(number(n)));
                }
                let (a, b) = (self.len_of(st, &c.arg(0))?, self.len_of(st, &c.arg(1))?);
                let each = self.compared_takes(&self.element(held)?, by, 0)?;
                let less = smt::ite(smt::ult(a, b), a, b);
                Some(Work::Is(times(less, each + 1)))
            }
            ("ToOwned" | "ToString", _) if long(held) => {
                self.each_clone(self.len_of(st, &c.arg(0))?, &self.element(held)?)
            }
            ("FromStr", "from_str") => match self.is_plain(ty, 0) {
                true => Some(Work::Is(self.len_of(st, &c.arg(0))?)),
                false => Some(Work::Calls),
            },
            ("Clone", "clone") if long(held) => {
                self.each_clone(self.len_of(st, &c.arg(0))?, &self.element(held)?)
            }
            ("Clone" | "ToOwned", "clone" | "to_owned") => {
                let of_iter = matches!(self.follow(st, &c.arg(0)), Value::Iter(_));
                (of_iter || self.is_plain(held, 0)).then_some(Work::Nothing)
            }
            ("From" | "Into" | "TryFrom" | "TryInto", _) => {
                let (from, to) = match c.method() {
                    "from" | "try_from" => (c.path.trait_args.first()?, ty),
                    "into" => (ty, &c.call.ret),
                    _ => (ty, c.path.trait_args.first()?),
                };
                match (self.element(to), from) {
                    // What is owned is taken as it is, but for the room it has too much.
                    (Some(elem), Ty::Ref { to: held, .. }) if long(held) => {
                        self.each_clone(self.len_of(st, &c.arg(0))?, &elem)
                    }
                    (Some(_), from) if long(from) => Some(Work::Is(self.len_of(st, &c.arg(0))?)),
                    // One that the crate has is run.
                    _ => Some(Work::Calls),
                }
            }
            ("Extend", "extend") => {
                let from = self.iter_over(st, self.cx.force(&c.arg(1)))?;
                self.each_item(st, &self.as_iter(from)?)
            }
            ("Add" | "AddAssign", _) if matches!(self.cx.layouts.shape(ty), Shape::String) => {
                Some(Work::Is(self.len_of(st, &c.arg(1))?))
            }
            (
                "AsRef" | "AsMut" | "Borrow" | "BorrowMut" | "Deref" | "DerefMut" | "Index"
                | "IndexMut" | "Default" | "Try" | "Neg" | "Not",
                _,
            ) => Some(Work::Nothing),
            ("FromResidual", _) => Some(Work::Calls),
            ("Fn" | "FnMut" | "FnOnce", _) => Some(Work::Calls),
            ("IntoIterator" | "Iterator" | "DoubleEndedIterator" | "ExactSizeIterator", _) => {
                self.iterator_work(st, c)
            }
            ("Drop", _) => None,
            _ => self.is_plain(held, 0).then_some(Work::Nothing),
        }
    }

    fn iterator_work(&self, st: &State, c: &StdCall<'_>) -> Option<Work> {
        let this = self.cx.force(&c.arg(0));
        let it = |m: &Self| match this.clone() {
            Value::Ref(at) => match m.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => Some(*it),
                v => m.as_iter(v),
            },
            v => m.as_iter(v),
        };
        match c.method() {
            "into_iter" | "copied" | "enumerate" | "rev" | "map" | "filter" | "filter_map"
            | "zip" | "chain" | "by_ref" | "skip" | "take" | "step_by" | "skip_while"
            | "take_while" | "len" | "is_empty" | "size_hint" => Some(Work::Nothing),
            "cloned" => {
                let args = type_args(&ty_label(c.path.self_ty.as_ref()?));
                self.is_plain(args.last()?.referent(), 0).then_some(Work::Nothing)
            }
            "next" | "next_back" => Some(Work::Next(Box::new(it(self)?), None)),
            "nth" => Some(Work::Next(Box::new(it(self)?), Some(c.arg(1).word()?))),
            "all" | "any" | "count" | "find" | "fold" | "for_each" | "last" | "max" | "min"
            | "max_by" | "max_by_key" | "min_by" | "min_by_key" | "position" | "product"
            | "sum" | "collect" => {
                let it = it(self)?;
                let plain = !matches!(c.method(), "max" | "min") || {
                    let ty = type_args(&ty_label(&c.call.ret)).first().cloned();
                    ty.is_some_and(|t| self.is_plain(&t, 0))
                };
                let own = match c.method() {
                    "count" | "last" | "max" | "min" | "product" | "sum" | "collect" => 0,
                    "fold" => self.one_call(st, &c.arg(2))?,
                    // Each is compared once, and has its key made once.
                    _ => self.one_call(st, &c.arg(1))?,
                };
                let each = 1 + own + self.closures_take(st, &it)?;
                let n = narrow(self.positions_left(st, &it)?);
                plain.then(|| Work::Is(times(n, each)))
            }
            _ => None,
        }
    }

    /// One step for each item of an iterator, and what its closures take.
    fn each_item(&self, st: &State, it: &Iter) -> Option<Work> {
        let each = 1 + self.closures_take(st, it)?;
        Some(Work::Is(times(narrow(self.positions_left(st, it)?), each)))
    }

    /// What it took to get the next item, or the most that it can have taken, and which.
    fn next_takes(
        &self,
        before: &State,
        now: &State,
        it: &Iter,
        nth: Option<Var>,
        at: &Value,
    ) -> Option<(Var, bool)> {
        let each = self.closures_take(before, it)?;
        if !looks_for(before, it, self) {
            let n = nth.map(|n| times(plus(n, number(1)), each + 1));
            return Some((n.unwrap_or(number(each)), true));
        }
        let first = self.positions_left(before, it)?;
        let left = match self.follow(now, at) {
            Value::Iter(it) => self.positions_left(now, &it),
            v => self.as_iter(v).and_then(|it| self.positions_left(now, &it)),
        };
        let over = left.map_or(first, |left| smt::sub(first, left));
        Some((times(narrow(over), each + 1), left.is_some()))
    }

    /// What is only there for a text, or takes another time than for a slice. The inner `None`
    /// is where that is not known.
    fn text_work(&self, st: &State, c: &StdCall<'_>) -> Option<Option<Work>> {
        let len = |i: usize| self.len_of(st, &c.arg(i));
        let all = |n: Option<Var>| n.map(Work::Is);
        let behind = |more: Option<Var>| {
            let (n, at) = (len(0)?, c.arg(1).word()?);
            let moved = smt::ite(smt::ule(at, n), smt::sub(n, at), number(0));
            Some(Work::Is(plus(moved, more?)))
        };
        Some(match c.method() {
            "chars"
            | "char_indices"
            | "is_char_boundary"
            | "lines"
            | "split_whitespace"
            | "split_ascii_whitespace"
            | "from_utf8_unchecked"
            | "into_string" => Some(Work::Nothing),
            // The pattern is looked at, and the text only when parts are asked for.
            "split" | "rsplit" | "split_inclusive" | "split_terminator" | "rsplit_terminator"
            | "matches" | "rmatches" | "match_indices" | "rmatch_indices" => {
                all(self.pattern_takes(st, &c.arg(1)).map(|(once, _)| once))
            }
            "splitn" | "rsplitn" => all(self.pattern_takes(st, &c.arg(2)).map(|(once, _)| once)),
            "find" | "rfind" | "contains" | "split_once" | "rsplit_once" | "trim_matches"
            | "trim_start_matches" | "trim_end_matches" | "trim_left_matches"
            | "trim_right_matches" => self
                .pattern_takes(st, &c.arg(1))
                .zip(len(0))
                .map(|((once, each), n)| Work::Is(plus(times(n, each), once))),
            "starts_with" | "ends_with" | "strip_prefix" | "strip_suffix" => {
                let is_text = matches!(self.follow(st, &c.arg(1)), Value::Seq(s) if s.is_text());
                let takes = self.pattern_takes(st, &c.arg(1));
                all(takes.map(|(once, each)| if is_text { once } else { number(each) }))
            }
            "trim"
            | "trim_start"
            | "trim_end"
            | "trim_left"
            | "trim_right"
            | "is_ascii"
            | "make_ascii_lowercase"
            | "make_ascii_uppercase"
            | "to_ascii_lowercase"
            | "to_ascii_uppercase"
            | "from_utf8" => all(len(0)),
            "eq_ignore_ascii_case" => {
                all(len(0).zip(len(1)).map(|(a, b)| smt::ite(smt::ult(a, b), a, b)))
            }
            "parse" => match c.path.generics.first() {
                Some(ty) if self.is_plain(ty, 0) => all(len(0)),
                _ => Some(Work::Calls),
            },
            "insert_str" => behind(len(2)),
            "retain" => {
                let each = self.one_call(st, &c.arg(1));
                all(len(0).zip(each).map(|(n, each)| times(n, each + 1)))
            }
            _ => return None,
        })
    }

    /// What it takes to look for a pattern: once, and for each place in the text.
    fn pattern_takes(&self, st: &State, pattern: &Value) -> Option<(Var, u64)> {
        match self.follow(st, pattern) {
            Value::Word(..) => Some((number(0), 1)),
            Value::Seq(s) if s.is_text() => Some((self.cx.settled(s.len), 1)),
            // Any of these characters.
            Value::Seq(s) => Some((number(0), constant(self.cx.settled(s.len))?.max(1))),
            f @ (Value::Fn(_) | Value::Closure(..)) => {
                Some((number(0), self.one_call(st, &f)?.checked_add(1)?))
            }
            _ => None,
        }
    }

    fn seq_work(&self, st: &State, c: &StdCall<'_>, elem: &Ty) -> Option<Work> {
        let len = |i: usize| self.len_of(st, &c.arg(i));
        let plain = self.is_plain(elem, 0);
        let glue = self.glue(elem, 0);
        // What it takes to drop some of the elements.
        let dropped = |n: Option<Var>| match glue {
            Glue::Nothing => Some(Work::Nothing),
            Glue::Constant => Some(Work::Is(n?)),
            Glue::Long => None,
        };
        let from = |i: usize| {
            let (n, at) = (len(0)?, c.arg(i).word()?);
            Some(Work::Is(smt::ite(smt::ule(at, n), smt::sub(n, at), number(0))))
        };
        match c.method() {
            "new"
            | "new_uninit"
            | "with_capacity"
            | "len"
            | "is_empty"
            | "iter"
            | "iter_mut"
            | "as_slice"
            | "as_mut_slice"
            | "as_str"
            | "as_bytes"
            | "as_ref"
            | "as_ptr"
            | "as_mut_ptr"
            | "as_ptr_range"
            | "as_mut_ptr_range"
            | "capacity"
            | "first"
            | "first_mut"
            | "last"
            | "last_mut"
            | "get"
            | "get_mut"
            | "get_unchecked"
            | "get_unchecked_mut"
            | "split_at"
            | "split_at_mut"
            | "split_at_checked"
            | "split_at_mut_checked"
            | "split_first"
            | "split_first_mut"
            | "split_last"
            | "split_last_mut"
            | "first_chunk"
            | "first_chunk_mut"
            | "last_chunk"
            | "last_chunk_mut"
            | "split_first_chunk"
            | "split_first_chunk_mut"
            | "split_last_chunk"
            | "split_last_chunk_mut"
            | "chunks"
            | "chunks_mut"
            | "chunks_exact"
            | "chunks_exact_mut"
            | "windows"
            | "bytes"
            | "push"
            | "pop"
            | "swap"
            | "swap_remove"
            | "into_bytes"
            | "into_vec"
            | "from_raw_parts"
            | "set_len"
            | "leak"
            | "each_ref"
            | "each_mut" => Some(Work::Nothing),
            "reserve" | "reserve_exact" | "shrink_to_fit" | "into_boxed_slice"
            | "into_boxed_str" | "reverse" | "rotate_left" | "rotate_right" | "copy_within"
            | "swap_with_slice" => Some(Work::Is(len(0)?)),
            "contains" | "is_sorted" if plain => Some(Work::Is(len(0)?)),
            "starts_with" | "ends_with" | "strip_prefix" | "strip_suffix" if plain => {
                Some(Work::Is(len(1)?))
            }
            "to_vec" | "to_owned" | "to_string" => self.each_clone(len(0)?, elem),
            "extend_from_slice" | "push_str" => self.each_clone(len(1)?, elem),
            "fill" | "copy_from_slice" | "clone_from_slice" if plain => Some(Work::Is(len(0)?)),
            "append" => Some(Work::Is(len(1)?)),
            "repeat" if plain => {
                let n = c.arg(1).word()?;
                let all = smt::mul(smt::truncate(len(0)?, 128), smt::truncate(n, 128));
                Some(Work::Is(narrow(all)))
            }
            "insert" | "remove" => from(1),
            // What `retain` in `library.mir` does with each once.
            "taken_out" => Some(Work::Nothing),
            "split_off" => from(1),
            // Those behind it are moved to where it begins, and what is not asked for is
            // dropped.
            "drain" if glue != Glue::Long => Some(Work::Is(len(0)?)),
            "clear" | "truncate" => dropped(len(0)),
            "resize" if plain => {
                let (now, then) = (len(0)?, c.arg(1).word()?);
                Some(Work::Is(smt::ite(smt::ult(now, then), smt::sub(then, now), number(0))))
            }
            // Only of so few elements that the order of each two is asked for.
            m if m.starts_with("sort") => {
                let n = constant(len(0)?).filter(|n| *n <= MAX_SORTED)?;
                let each = match m {
                    "sort" | "sort_unstable" => {
                        plain.then_some(0).or_else(|| self.compare_takes(elem))?
                    }
                    _ => 2 * self.one_call(st, &c.arg(1))?,
                };
                Some(Work::Is(number(n * n * (each + 1))))
            }
            "retain" if glue != Glue::Long => self.for_each_of(st, len(0)?, Some(&c.arg(1))),
            "binary_search" if plain => Some(Work::Is(number(HALVES))),
            "binary_search_by" | "binary_search_by_key" | "partition_point" => {
                let f = c.arg(if c.method() == "binary_search_by_key" { 2 } else { 1 });
                Some(Work::Is(number(HALVES * (1 + self.one_call(st, &f)?))))
            }
            _ => None,
        }
    }

    /// One step for each of so many, and what `f` takes, which is called with each.
    fn for_each_of(&self, st: &State, n: Var, f: Option<&Value>) -> Option<Work> {
        let one = f.map_or(Some(0), |f| self.one_call(st, f))?;
        Some(Work::Is(times(n, one + 1)))
    }

    fn each_clone(&self, n: Var, elem: &Ty) -> Option<Work> {
        Some(Work::Is(times(n, self.clone_takes(elem)? + 1)))
    }

    /// The most that cloning a value of this type takes.
    fn clone_takes(&self, ty: &Ty) -> Option<u64> {
        if self.is_plain(ty, 0) {
            return Some(0);
        }
        self.one_named(&format!("<{} as std::clone::Clone>::clone", ty_label(ty)), None, 0)
    }

    /// The most that a comparison of two values of this type takes.
    fn compare_takes(&self, ty: &Ty) -> Option<u64> {
        self.one_named(&format!("<{} as std::cmp::Ord>::cmp", ty_label(ty)), None, 0)
    }

    /// The most that the library's comparison of two values takes, by a method that is asked of
    /// each value of the crate's types in them.
    fn compared_takes(&self, ty: &Ty, by: (&str, &str), depth: u32) -> Option<u64> {
        if self.is_plain(ty, 0) {
            return Some(0);
        }
        if depth > MAX_DEPTH {
            return None;
        }
        let each = |t: &Ty| self.compared_takes(t, by, depth + 1);
        let all = |def: &RecordDef| {
            let mut fields = def.fields.iter();
            fields.try_fold(0u64, |all, f| all.checked_add(each(&f.ty)?))
        };
        match self.cx.layouts.shape(ty) {
            Shape::Pointer { to, raw: false, .. } | Shape::Box(to) => each(&to),
            Shape::Array(t, Len::Is(n)) => each(&t)?.checked_add(1)?.checked_mul(n),
            Shape::Record(def) if def.name.is_empty() || def.is_std() => all(&def),
            Shape::Enum(def) if def.is_std() => {
                let mut variants = def.variants.iter();
                variants.try_fold(0u64, |most, v| Some(most.max(all(&v.payload)?)))
            }
            Shape::Record(def) if def.is_shared() => each(def.args.first()?),
            Shape::Record(_) | Shape::Enum(_) => self.one_named(
                &format!("<{} as std::cmp::{}>::{}", ty_label(ty), by.0, by.1),
                None,
                depth + 1,
            ),
            _ => None,
        }
    }

    /// How many elements a sequence has, behind whatever it stands behind.
    fn len_of(&self, st: &State, v: &Value) -> Option<Var> {
        match self.follow(st, v) {
            Value::Seq(s) => Some(self.cx.settled(s.len)),
            Value::Boxed(held) => self.len_of(st, &held),
            _ => None,
        }
    }

    /// The type of the elements of a sequence, behind whatever it stands behind.
    fn element(&self, ty: &Ty) -> Option<Ty> {
        match self.cx.layouts.shape(ty.referent()) {
            Shape::Vec(t) | Shape::Slice(t) | Shape::Array(t, _) => Some(t),
            Shape::Str | Shape::String => Some(Ty::U8),
            Shape::Box(t) => self.element(&t),
            _ => None,
        }
    }

    /// What it takes to write some values: as many steps as the texts in them are long. A number
    /// has only so many digits, and a type only so many names.
    fn written_takes(&self, st: &State, all: &[Value], depth: u32) -> Option<Var> {
        if depth > MAX_DEPTH {
            return None;
        }
        let mut sum = number(0);
        for v in all {
            let n = match self.follow(st, v) {
                Value::Word(..) | Value::Bool(_) | Value::Float(_) => continue,
                Value::Seq(s) if s.is_text() => self.cx.settled(s.len),
                Value::Record(_, fields) => self.written_takes(st, &fields, depth + 1)?,
                Value::Enum(e) => {
                    let mut n = number(0);
                    for (i, variant) in (0..).zip(&e.def.variants) {
                        if variant.payload.fields.is_empty() || !e.admits(i) {
                            continue;
                        }
                        let is = e.is(i)?;
                        let of = self.written_takes(st, e.payload.get(&i)?, depth + 1)?;
                        n = smt::ite(is, of, n);
                    }
                    n
                }
                _ => return None,
            };
            sum = plus(sum, n);
        }
        Some(sum)
    }

    /// Whether the size of all that a value of this type leads to is fixed by the type, and
    /// the library compares and copies it.
    fn is_plain(&self, ty: &Ty, depth: u32) -> bool {
        if depth > MAX_DEPTH {
            return false;
        }
        match self.cx.layouts.shape(ty) {
            Shape::Int(_) | Shape::Float(_) | Shape::Bool | Shape::Pointer { raw: true, .. } => {
                true
            }
            Shape::Pointer { to, .. } => self.is_plain(&to, depth + 1),
            Shape::Array(t, Len::Is(_)) => self.is_plain(&t, depth + 1),
            Shape::Record(def) if def.name.is_empty() || def.is_std() => {
                def.fields.iter().all(|f| self.is_plain(&f.ty, depth + 1))
            }
            Shape::Enum(def) if def.is_std() => {
                let mut held = def.variants.iter().flat_map(|v| &v.payload.fields);
                held.all(|f| self.is_plain(&f.ty, depth + 1))
            }
            Shape::Opaque(_) => {
                let of = self.cx.layouts.cell(ty);
                of.is_some_and(|of| self.is_plain(&of.of, depth + 1))
            }
            _ => false,
        }
    }

    /// How many positions an iterator has left at most, in 128 bits: each item that it gives
    /// takes one or more of them.
    pub(crate) fn positions_left(&self, st: &State, it: &Iter) -> Option<Var> {
        let wide = |v: Var| smt::truncate(v, 128);
        let less = |a: Var, b: Var| smt::ite(smt::ult(a, b), a, b);
        Some(match it {
            Iter::Elements { len, front, back, .. } => {
                let left = smt::sub(smt::sub(*len, *front), *back);
                // One that was asked for more than it had is behind its end.
                let is_behind = smt::ult(*len, smt::add(*front, *back));
                match st.mem.steps() {
                    Some(_) => wide(smt::ite(is_behind, number(0), left)),
                    None => wide(left),
                }
            }
            Iter::Range(v) => self.numbers_left(v)?,
            // A character has one byte or more.
            Iter::Chars(c) => wide(smt::sub(c.end(self.cx), c.front)),
            Iter::Pieces(p) => {
                // One more is given behind the last match.
                let one = smt::ite(p.done, smt::word(0, 128), smt::word(1, 128));
                smt::add(wide(smt::sub(p.end(self.cx), p.front)), one)
            }
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.positions_left(st, &it)?,
                v => self.numbers_left(&v)?,
            },
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => {
                self.positions_left(st, i)?
            }
            Iter::Filter(i, _) | Iter::FilterMap(i, _) | Iter::Skip(i, _) => {
                self.positions_left(st, i)?
            }
            Iter::StepBy(i, ..) | Iter::TakeWhile(i, ..) | Iter::SkipWhile(i, ..) => {
                self.positions_left(st, i)?
            }
            Iter::Kept(i, _) | Iter::Front(i, _) | Iter::Past(i, _) => {
                self.positions_left(st, i)?
            }
            Iter::Take(i, n) => match self.positions_left(st, i) {
                // Behind a filter it can go over more of them than it gives.
                Some(left) if looks_for(st, i, self) => left,
                Some(left) => less(left, wide(*n)),
                None => wide(*n),
            },
            Iter::Zip(a, _, true) => self.positions_left(st, a)?,
            // One of them can go over many before the other one is asked again.
            Iter::Zip(a, b, _) if looks_for(st, a, self) || looks_for(st, b, self) => {
                smt::add(self.positions_left(st, a)?, self.positions_left(st, b)?)
            }
            Iter::Zip(a, b, _) => match (self.positions_left(st, a), self.positions_left(st, b)) {
                (Some(a), Some(b)) => less(a, b),
                (a, b) => a.or(b)?,
            },
            Iter::Chain(a, b) => smt::add(self.positions_left(st, a)?, self.positions_left(st, b)?),
            Iter::Queue(q) if q.items.is_empty() => smt::word(0, 128),
            Iter::Queue(q) => {
                let gone = q.gone.as_ref()?;
                smt::sub(smt::sub(gone.all, gone.front), gone.back)
            }
            Iter::Lost => return None,
        })
    }

    fn numbers_left(&self, v: &Value) -> Option<Var> {
        use crate::mir::exec::compare;
        use crate::mir::parse::BinOp;
        let (start, end, int, last) = self.cx.ends_of(v)?;
        if int.width() > 64 {
            return None;
        }
        let wide = |v: Var| match int.is_signed() {
            true => smt::sign_extend(v, 128),
            false => smt::truncate(v, 128),
        };
        let less = |op| compare(op, start, end, int.is_signed());
        let n = smt::sub(wide(end), wide(start));
        let (some, n) = match last {
            None => (less(BinOp::Lt), n),
            Some(to_come) => (smt::and(to_come, less(BinOp::Le)), smt::add(n, smt::word(1, 128))),
        };
        Some(smt::ite(some, n, smt::word(0, 128)))
    }

    /// What one position takes in the closures of an iterator.
    pub(crate) fn closures_take(&self, st: &State, it: &Iter) -> Option<u64> {
        Some(match it {
            Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) | Iter::Lost => 0,
            Iter::Queue(q) if q.items.is_empty() => 0,
            Iter::Queue(q) => q.gone.as_ref()?.each,
            Iter::Pieces(p) => self.pattern_takes(st, &p.sought)?.1 - 1,
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.closures_take(st, &it)?,
                _ => 0,
            },
            Iter::Map(i, f)
            | Iter::Filter(i, f)
            | Iter::FilterMap(i, f)
            | Iter::TakeWhile(i, f, _)
            | Iter::SkipWhile(i, f, _) => self.closures_take(st, i)? + self.one_call(st, f)?,
            Iter::Copied(i)
            | Iter::Enumerate(i, _)
            | Iter::Rev(i)
            | Iter::Skip(i, _)
            | Iter::Take(i, _)
            | Iter::StepBy(i, ..)
            | Iter::Front(i, _)
            | Iter::Past(i, _) => self.closures_take(st, i)?,
            // The closure that left some out is not here any more.
            Iter::Kept(..) => return None,
            Iter::Zip(a, b, _) | Iter::Chain(a, b) => {
                self.closures_take(st, a)? + self.closures_take(st, b)?
            }
        })
    }

    /// The most steps that one call of a function value takes. `None` where that depends on
    /// more than the function.
    fn one_call(&self, st: &State, f: &Value) -> Option<u64> {
        match self.follow(st, f) {
            Value::Fn(name) => self.one_named(&name, None, 0),
            Value::Closure(ty, _) => self.one_body(self.env.closure_body(&ty).ok()?, 0),
            _ => None,
        }
    }

    fn one_named(&self, name: &str, tys: Option<&[Option<Ty>]>, depth: u32) -> Option<u64> {
        match self.env.resolve(&self.cx.layouts, name) {
            Resolved::Body(i, bound) => self.one_body(self.env.instance(i, bound), depth + 1),
            Resolved::Unsure(_) => None,
            Resolved::Elsewhere => {
                let call = Call {
                    name: name.to_string(),
                    args: Vec::new(),
                    ret: Ty::Other("_".into()),
                    depth: 0,
                    tys: Vec::new(),
                };
                let path = CalleeName::parse(name);
                let of = path.trait_path.as_deref().map(tail).and_then(asked_by);
                if let (Some(by), Some(ty)) = (of, &path.self_ty) {
                    // One of them is dropped.
                    let gives = matches!(path.method.as_str(), "max" | "min" | "clamp");
                    if gives && self.glue(ty, 0) == Glue::Long {
                        return None;
                    }
                    return self.compared_takes(ty.referent(), by, depth + 1);
                }
                if self.may_throw_long(&call, tys) {
                    return None;
                }
                // A function that is called by its trait, and not by its name.
                let is_call = path
                    .trait_path
                    .as_deref()
                    .is_some_and(|t| FUNCTIONS.contains(&tail(type_head(t))));
                if let (true, Some(of)) = (is_call, &path.self_ty) {
                    return self.one_of_type(of, path.method != "call_once", depth + 1);
                }
                let of = path.self_ty.as_ref().map(|ty| self.cx.layouts.shape(ty));
                let calls_each_once = match of {
                    Some(Shape::Enum(def)) => def.is_std() && path.trait_path.is_none(),
                    Some(Shape::Bool) => true,
                    _ => false,
                };
                let nowhere = State::new(smt::truth(true), Default::default());
                match self.work(&nowhere, &StdCall { call: &call, path: path.clone() })? {
                    Work::Nothing => Some(0),
                    // It has seen nothing of what it is given.
                    Work::Is(n) => constant(n),
                    Work::Calls if calls_each_once && !call.name.ends_with("_default") => {
                        let mut each = path.generics.iter().filter(|ty| self.may_be_called(ty));
                        each.try_fold(0u64, |all, ty| {
                            all.checked_add(self.one_of_type(ty, false, depth + 1)?)
                        })
                    }
                    _ => None,
                }
            }
        }
    }

    /// The same for a closure, or for the type that one function has for itself. One that is not
    /// only `lent` is dropped by who calls it.
    fn one_of_type(&self, ty: &Ty, lent: bool, depth: u32) -> Option<u64> {
        let of = ty.referent();
        let name = ty_label(of);
        if name.starts_with(CLOSURE) {
            let is_light = lent || ty.is_ref() || self.glue(of, 0) != Glue::Long;
            return self.one_body(self.env.closure_body(&name).ok().filter(|_| is_light)?, depth);
        }
        let (_, item) = name.split_once(" {").filter(|_| of.is_function_item())?;
        self.one_named(item.strip_suffix('}')?, None, depth)
    }

    /// Whether a value of this type may be a function.
    fn may_be_called(&self, ty: &Ty) -> bool {
        match self.cx.layouts.shape(ty) {
            Shape::Opaque(_) => true,
            Shape::Box(to) | Shape::Pointer { to, .. } => self.may_be_called(&to),
            _ => false,
        }
    }

    /// The most steps on a way through a function with no loop, and one for its call.
    fn one_body(&self, f: &MirFn, depth: u32) -> Option<u64> {
        let blocks: BTreeMap<usize, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
        if depth > MAX_DEPTH || blocks.len() > MAX_BLOCKS || !Cfg::new(f).headers().is_empty() {
            return None;
        }
        let mut done: BTreeMap<usize, u64> = BTreeMap::new();
        let mut open = vec![f.blocks.first()?.id];
        while let Some(&at) = open.last() {
            let block = blocks.get(&at)?;
            let next = successors(&block.term);
            let ahead: Vec<usize> =
                next.iter().copied().filter(|b| !done.contains_key(b)).collect();
            if !ahead.is_empty() {
                // With a loop that heads no block it would never end.
                if open.len() > blocks.len() {
                    return None;
                }
                open.push(ahead[0]);
                continue;
            }
            open.pop();
            let own = self.one_block(f, block, depth)?;
            let rest = next.iter().map(|b| done[b]).max().unwrap_or(0);
            done.insert(at, own.checked_add(rest)?);
        }
        done.get(&f.blocks.first()?.id)?.checked_add(1).filter(|n| *n < 1 << 32)
    }

    fn one_block(&self, f: &MirFn, b: &Block, depth: u32) -> Option<u64> {
        self.closures_made(f, b);
        for s in &b.stmts {
            if matches!(s, Stmt::Assign(_, Rvalue::Repeat(_, Len::Param(_)))) {
                return None;
            }
        }
        match &b.term {
            Term::Call { diverges: true, .. } => Some(0),
            Term::Call { callee: Callee::Name(name), args, .. } => {
                self.one_named(name, Some(&self.types_given(f, args)), depth)
            }
            Term::Call { .. } => None,
            Term::Drop { place, .. } => {
                let ty = f.ty_of(place.local).filter(|_| place.proj.is_empty())?;
                (self.glue(ty, 0) != Glue::Long).then_some(0)
            }
            _ => Some(0),
        }
    }

    /// What is dropped at a place takes its time too.
    pub(crate) fn drop_takes(&mut self, frame: &Frame<'a>, st: &mut State, place: &Place) {
        let Some(ty) = self.place_ty(frame, place) else { return };
        let v = self.read_place(frame, st, place);
        match self.drop_work(st, &v, &ty, 0) {
            Some(n) => self.takes(st, n),
            None => {
                let why = format!("how many steps the drop of a `{}` takes is not known", {
                    ty_label(&ty)
                });
                self.takes_unknown(st, why);
            }
        }
    }

    /// The steps that dropping a value takes, but for those of the crate's own `drop`, which
    /// is run.
    pub(super) fn drop_work(&self, st: &State, v: &Value, ty: &Ty, depth: u32) -> Option<Var> {
        if self.glue(ty, 0) != Glue::Long {
            return Some(number(0));
        }
        if depth > MAX_DEPTH {
            return None;
        }
        let all = |parts: &[Value], tys: &[Ty]| {
            let mut sum = number(0);
            for (v, ty) in parts.iter().zip(tys) {
                sum = plus(sum, self.drop_work(st, v, ty, depth + 1)?);
            }
            Some(sum)
        };
        match (self.cx.layouts.shape(ty), self.cx.force(v)) {
            // It is for the last one to drop what is in it, and that is not known here.
            (Shape::Record(def), _) if def.is_shared() => None,
            (Shape::Vec(t) | Shape::Slice(t) | Shape::Array(t, _), Value::Seq(s)) => {
                let len = self.cx.settled(s.len);
                if self.glue(&t, 0) != Glue::Long {
                    return Some(len);
                }
                // What all of them take together is only known where they are a few.
                let few = constant(len).filter(|n| *n <= MAX_DROPPED)?;
                let mut sum = number(few);
                for i in 0..few {
                    let v = self.cx.element(&s, Index::At(i));
                    sum = plus(sum, self.drop_work(st, &v, &t, depth + 1)?);
                }
                Some(sum)
            }
            (Shape::Box(t), Value::Boxed(held)) => self.drop_work(st, &held, &t, depth + 1),
            (Shape::Record(def), Value::Record(_, parts)) => {
                let tys: Vec<Ty> = def.fields.iter().map(|f| f.ty.clone()).collect();
                all(&parts, &tys)
            }
            (Shape::Enum(def), Value::Enum(e)) => {
                let mut sum = number(0);
                for (k, variant) in def.variants.iter().enumerate() {
                    let tys: Vec<Ty> =
                        variant.payload.fields.iter().map(|f| f.ty.clone()).collect();
                    if tys.iter().all(|t| self.glue(t, 0) != Glue::Long) {
                        continue;
                    }
                    let n = all(e.payload.get(&(k as u32))?, &tys)?;
                    sum = smt::ite(e.is(k as u32)?, n, sum);
                }
                Some(sum)
            }
            (_, Value::Closure(name, held)) => self.closure_drop(st, &name, &held),
            (_, Value::Iter(it)) => self.iter_drop(st, &it),
            _ => None,
        }
    }

    pub(super) fn glue(&self, ty: &Ty, depth: u32) -> Glue {
        if self.cx.layouts.wrapped(ty).is_some() {
            return Glue::Nothing;
        }
        if depth > MAX_DEPTH {
            return Glue::Long;
        }
        if self.cx.layouts.guard(ty).is_some() {
            return Glue::Constant;
        }
        if let Some(of) = self.cx.layouts.cell(ty) {
            return self.glue(&of.of, depth + 1);
        }
        let of = |t: &Ty| self.glue(t, depth + 1);
        let own = |name: &str| match self.needs_drop_of_its_own(name) {
            Ok(false) => Glue::Nothing,
            _ => Glue::Long,
        };
        match self.cx.layouts.shape(ty) {
            Shape::Int(_) | Shape::Float(_) | Shape::Bool | Shape::Str => Glue::Nothing,
            Shape::Pointer { .. } | Shape::Iter { .. } | Shape::Chars => Glue::Nothing,
            Shape::String => Glue::Constant,
            Shape::Vec(t) => match of(&t) {
                Glue::Nothing => Glue::Constant,
                _ => Glue::Long,
            },
            Shape::Slice(t) | Shape::Array(t, Len::Param(_)) => match of(&t) {
                Glue::Nothing => Glue::Nothing,
                _ => Glue::Long,
            },
            Shape::Array(t, Len::Is(_)) => of(&t),
            Shape::Box(t) => of(&t).max(Glue::Constant),
            // What a `Weak` leads to is dropped by another one.
            Shape::Record(def) if def.is_shared() => match self.cx.layouts.counted(ty) {
                Some(shared) if !shared.weak => of(&shared.of).max(Glue::Constant),
                _ => Glue::Constant,
            },
            Shape::Record(def) => {
                let own = if def.name.is_empty() { Glue::Nothing } else { own(&def.name) };
                def.fields.iter().map(|f| of(&f.ty)).fold(own, Glue::max)
            }
            Shape::Enum(def) => {
                let held = def.variants.iter().flat_map(|v| &v.payload.fields);
                held.map(|f| of(&f.ty)).fold(own(&def.name), Glue::max)
            }
            Shape::Opaque(name) if is_function(&name) => Glue::Nothing,
            Shape::Opaque(name) if name.starts_with(CLOSURE) => match self.captured(&name) {
                Some(held) => held.iter().map(of).fold(Glue::Nothing, Glue::max),
                None => Glue::Long,
            },
            // An error of the library has nothing to give back.
            Shape::Opaque(_) => match self.owned_by_std(ty) {
                Some(held) if held.is_empty() => Glue::Nothing,
                Some(held) if held.iter().all(|t| of(t) == Glue::Nothing) => Glue::Constant,
                _ => Glue::Long,
            },
        }
    }
}

/// Whether what an iterator goes over for the next item depends on what is there.
fn looks_for(st: &State, it: &Iter, m: &Machine<'_, '_>) -> bool {
    match it {
        Iter::Filter(..) | Iter::FilterMap(..) | Iter::SkipWhile(..) | Iter::Skip(..) => true,
        Iter::Kept(..) | Iter::Past(..) | Iter::Queue(_) | Iter::Lost => true,
        Iter::Pieces(_) => true,
        Iter::At(at) => match m.follow(st, &Value::Ref(Target::clone(at))) {
            Value::Iter(it) => looks_for(st, &it, m),
            _ => false,
        },
        Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) => false,
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => {
            looks_for(st, i, m)
        }
        Iter::Take(i, _) | Iter::TakeWhile(i, ..) | Iter::Front(i, _) => looks_for(st, i, m),
        // Those between are asked for one by one, and thrown away.
        Iter::StepBy(i, ..) => looks_for(st, i, m) || !jumps(i, m),
        Iter::Zip(a, b, _) | Iter::Chain(a, b) => looks_for(st, a, m) || looks_for(st, b, m),
    }
}

fn not_known(call: &Call) -> String {
    format!("how many steps `{}` takes is not known", call.name)
}

/// Whether an iterator gets behind any number of items at once. It has to drop those that it owns.
fn jumps(it: &Iter, m: &Machine<'_, '_>) -> bool {
    match it {
        Iter::Elements { .. } => m.owns(it) == Glue::Nothing,
        Iter::Range(_) => true,
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Take(i, _) => jumps(i, m),
        Iter::Skip(i, _) | Iter::StepBy(i, ..) => jumps(i, m),
        _ => false,
    }
}

/// Whether a function on a raw pointer can go over more than one value.
fn moves_many(method: &str) -> bool {
    method.starts_with("copy") || method.contains("drop") || method == "write_bytes"
}

/// The method by which a comparison of the library asks for that of a part.
fn asked_by(tr: &str) -> Option<(&'static str, &'static str)> {
    Some(match tr {
        "PartialEq" => ("PartialEq", "eq"),
        "PartialOrd" => ("PartialOrd", "partial_cmp"),
        "Ord" => ("Ord", "cmp"),
        _ => return None,
    })
}
