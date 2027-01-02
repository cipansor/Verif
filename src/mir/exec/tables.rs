//! `HashMap`, `BTreeMap` and the sets of both, of which only the types are known.
//!
//! What is in one is not followed. Somebody who is not here keeps it: what is put in has to be as
//! its type says, what comes out is any value that is, and whether a key is there can be either.
//! So nothing that hangs on it is shown, and nothing found to be wrong because of it.
//!
//! What is shown is that the library can do its work. It hashes keys and compares them, and for
//! that it runs the code that the crate has for the hasher and for the keys, in an order and as
//! often as it likes. So that code is run for any key, and has to come back from it.

use crate::mir::exec::brought::{Lasts, Visit};
use crate::mir::exec::call::{Call, Passed, Returns};
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::destructor::Runs;
use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::State;
use crate::mir::exec::steps::number;
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::value::{Loc, Target, Value};
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Ty, USIZE_WIDTH};
use crate::smt;
use std::collections::BTreeSet;

const HASH: (&str, &str) = ("Hash", "hash");
const SAME: (&str, &str) = ("PartialEq", "eq");
const ORDER: (&str, &str) = ("Ord", "cmp");

/// The methods of a `Hasher` that take a number, of which the first ones fall back on `write`. The
/// others fall back on one of these.
const WRITES: [(&str, Ty); 13] = [
    ("write_u8", Ty::U8),
    ("write_u16", Ty::U16),
    ("write_u32", Ty::U32),
    ("write_u64", Ty::U64),
    ("write_u128", Ty::U128),
    ("write_usize", Ty::Usize),
    ("write_i8", Ty::I8),
    ("write_i16", Ty::I16),
    ("write_i32", Ty::I32),
    ("write_i64", Ty::I64),
    ("write_i128", Ty::I128),
    ("write_isize", Ty::Isize),
    ("write_length_prefix", Ty::Usize),
];
const UNSIGNED: usize = 6;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Map,
    Set,
    /// What `entry` of a map gives.
    Entry,
}

/// One of these types.
struct Table {
    kind: Kind,
    key: Ty,
    value: Option<Ty>,
    /// Whether the keys are in order. Then nobody hashes them.
    is_sorted: bool,
    /// What makes the hashers, where it is not the one of the library.
    by: Option<Ty>,
}

/// What a method does besides what its type says.
#[derive(Clone, Copy, Default)]
struct Does {
    /// It hashes a key and compares it with others.
    asks: bool,
    /// It drops a key or a value.
    drops_key: bool,
    drops_value: bool,
    /// Which argument says how many there has to be room for.
    room: Option<usize>,
    /// It puts in what a function gives, or `Default`.
    makes: bool,
}

impl Does {
    fn of(kind: Kind, method: &str) -> Option<Does> {
        let nothing = Does::default();
        let asks = Does { asks: true, ..nothing };
        Some(match (kind, method) {
            (Kind::Entry, "or_insert") => Does { drops_value: true, ..nothing },
            (Kind::Entry, "or_insert_with" | "or_default") => Does { makes: true, ..nothing },
            (Kind::Entry, _) => return None,
            (_, "new" | "default" | "with_hasher" | "len" | "is_empty" | "capacity") => nothing,
            (_, "from") => Does { drops_key: true, drops_value: true, ..asks },
            (_, "pop_first" | "pop_last") => nothing,
            (Kind::Map, "first_key_value" | "last_key_value") => nothing,
            (Kind::Set, "first" | "last") => nothing,
            (_, "with_capacity" | "with_capacity_and_hasher") => Does { room: Some(0), ..nothing },
            // All that are there are hashed again.
            (_, "reserve") => Does { room: Some(1), ..asks },
            (_, "shrink_to_fit") => asks,
            (_, "clear") => Does { drops_key: true, drops_value: true, ..nothing },
            (_, "get") => asks,
            (_, "insert" | "remove") => Does { drops_key: true, ..asks },
            (Kind::Map, "get_mut" | "contains_key" | "get_key_value" | "remove_entry") => asks,
            (Kind::Map, "entry") => Does { drops_key: true, ..asks },
            (Kind::Set, "contains" | "take" | "replace") => asks,
            _ => return None,
        })
    }
}

/// Who hashes the keys.
enum Hasher {
    Library,
    /// A type of the crate, which a `BuildHasherDefault` makes.
    Ours(Ty),
    /// One that came with a type, and how the report calls it.
    Brought(String),
}

/// The path of a type of the library below its crate.
fn path_of(ty: &Ty) -> Option<&str> {
    let Ty::Other(name) = ty else { return None };
    std_path(type_head(name))
}

impl<'a> Machine<'_, 'a> {
    /// Whether a type is one of these.
    pub(super) fn is_table(&self, ty: &Ty) -> bool {
        self.table(ty).is_some()
    }

    /// What there is in one of these, if what makes its hashers is of the library.
    pub(super) fn held_in_table(&self, ty: &Ty) -> Option<Vec<Ty>> {
        let of = self.table(ty).filter(|of| of.kind != Kind::Entry)?;
        let is_plain = of.by.as_ref().is_none_or(|by| self.is_made_by_library(by));
        is_plain.then(|| std::iter::once(of.key).chain(of.value).collect())
    }

    fn table(&self, ty: &Ty) -> Option<Table> {
        let Ty::Other(name) = ty else { return None };
        if self.cx.layouts.declares(type_head(name)) {
            return None;
        }
        let (kind, is_sorted) = match path_of(ty)? {
            "collections::HashMap" | "collections::hash_map::HashMap" => (Kind::Map, false),
            "collections::HashSet" | "collections::hash_set::HashSet" => (Kind::Set, false),
            "collections::hash_map::Entry" => (Kind::Entry, false),
            "collections::BTreeMap" | "collections::btree_map::BTreeMap" => (Kind::Map, true),
            "collections::BTreeSet" | "collections::btree_set::BTreeSet" => (Kind::Set, true),
            "collections::btree_map::Entry" => (Kind::Entry, true),
            _ => return None,
        };
        let args = type_args(name);
        let mut args = args.into_iter().filter(|ty| !ty_label(ty).starts_with('\''));
        let key = args.next()?;
        let value = if kind == Kind::Set { None } else { Some(args.next()?) };
        // After those of one that is in order there can only be an allocator, which nobody has.
        let by = args.next();
        (!is_sorted || by.is_none()).then_some(Table { kind, key, value, is_sorted, by })
    }

    /// Answer a call of a function of one of these. `None` for any other, and where it runs code
    /// that cannot be shown to come back.
    pub(super) fn table_function(
        &mut self,
        st: &State,
        c: &Call,
    ) -> Option<Result<Returns, Stuck>> {
        if self.owed.is_some() || self.exact {
            return None;
        }
        let path = CalleeName::parse(&c.name);
        let of = self.table(path.self_ty.as_ref()?)?;
        let is_of = |name: &str| path.is_std_trait(self.env, name);
        if path.trait_path.is_some() && !is_of("Default") {
            // From an array, of which there are as many as fit into memory.
            let is_array = matches!(path.trait_args.as_slice(), [Ty::Array(..)]);
            if !(is_array && is_of("From") && path.method == "from") {
                return None;
            }
        }
        // Of an `Entry` it is not known which table it is of, and so not when what it lends is gone.
        if of.kind == Kind::Entry && self.cx.lets_loose {
            return None;
        }
        let does = Does::of(of.kind, &path.method)?;
        // An empty table has a maker of hashers that is made as its type says.
        let makes_maker = path.trait_path.is_some() && of.kind != Kind::Entry && !of.is_sorted;
        if makes_maker && of.by.as_ref().is_some_and(|by| !self.is_made_by_library(by)) {
            return None;
        }
        // What is looked for can be of a type that the key is borrowed as.
        let asked = path.generics.first().filter(|_| of.kind != Kind::Entry).unwrap_or(&of.key);
        if does.asks && !self.is_borrowed_as(&of.key, asked) {
            return None;
        }
        let drops = [(does.drops_key, Some(&of.key)), (does.drops_value, of.value.as_ref())];
        let dropped = drops.into_iter().filter_map(|(drops, ty)| ty.filter(|_| drops));
        let mut st = st.clone();
        if !dropped.into_iter().all(|ty| self.drops_unseen(&mut st, &Value::Unknown, ty)) {
            return None;
        }
        if does.asks {
            let surely = matches!(path.method.as_str(), "insert" | "replace" | "entry");
            match self.keys_run(&mut st, c, &of, (asked, surely))? {
                Ok(()) => {}
                Err(why) => return Some(Err(why)),
            }
        }
        if let Some(i) = does.room {
            self.may_lack_room(&mut st, c, &of, i);
        }
        if does.makes {
            return self.puts_in_what_is_made(st, c, &of, &path);
        }
        let skip = usize::from(of.kind == Kind::Entry);
        Some(self.ask_library(st, c, (&c.args[skip..], &c.tys[skip..])))
    }

    /// Drop some values of a type that are not in sight, which `of` leads to. Where that does more
    /// than to count what is shared, and runs code of the crate, it is not known.
    pub(super) fn drops_unseen(&mut self, st: &mut State, of: &Value, ty: &Ty) -> bool {
        if self.drops_quietly(st, ty) {
            return true;
        }
        let only_counts = self.drops_more_than_counts(ty) == Ok(false);
        if only_counts {
            self.counts_change(st, std::slice::from_ref(of), smt::truth(true));
        }
        only_counts
    }

    /// Whether `K: Borrow<Q>` is for certain what the library says of these two.
    fn is_borrowed_as(&self, key: &Ty, asked: &Ty) -> bool {
        let same = |a: &Ty, b: &Ty| ty_label(a) == ty_label(b);
        if same(key, asked) {
            return true;
        }
        match (self.cx.layouts.shape(key), self.cx.layouts.shape(asked)) {
            (Shape::String, Shape::Str) => true,
            (Shape::Vec(a) | Shape::Array(a, _), Shape::Slice(b)) => same(&a, &b),
            (Shape::Box(to) | Shape::Pointer { to, raw: false, .. }, _) => same(&to, asked),
            _ => self.cx.layouts.counted(key).is_some_and(|of| !of.weak && same(&of.of, asked)),
        }
    }

    /// Who hashes the keys of a table. `None` where that is not known.
    fn hasher_of(&self, of: &Table) -> Option<Hasher> {
        let Some(by) = &of.by else { return Some(Hasher::Library) };
        if self.is_brought(by) {
            return Some(Hasher::Brought(format!("the `BuildHasher` of `{}`", ty_label(by))));
        }
        let Ty::Other(name) = by else { return None };
        if self.cx.layouts.declares(type_head(name)) {
            return None;
        }
        match path_of(by)? {
            "hash::RandomState" | "collections::hash_map::RandomState" => Some(Hasher::Library),
            "hash::BuildHasherDefault" => {
                let hasher = type_args(name).into_iter().next()?;
                if self.is_brought(&hasher) {
                    let name = format!("the `Hasher` of `{}`", ty_label(&hasher));
                    return Some(Hasher::Brought(name));
                }
                if self.is_hasher_of_library(&hasher) {
                    return Some(Hasher::Library);
                }
                // The library drops each that it makes.
                let is_quiet = matches!(self.dropped(&hasher), Ok(Runs::Nothing));
                is_quiet.then_some(Hasher::Ours(hasher))
            }
            _ => None,
        }
    }

    /// Whether the `Default` of a maker of hashers runs nothing that is not of the library.
    fn is_made_by_library(&self, by: &Ty) -> bool {
        const THESE: [&str; 3] =
            ["hash::RandomState", "collections::hash_map::RandomState", "hash::BuildHasherDefault"];
        path_of(by).is_some_and(|path| THESE.contains(&path))
            && !self.cx.layouts.declares(type_head(&ty_label(by)))
    }

    /// Whether a type is a `Hasher` of the library. What it makes of something is never known.
    pub(super) fn is_hasher_of_library(&self, ty: &Ty) -> bool {
        const THESE: [&str; 2] = ["hash::DefaultHasher", "collections::hash_map::DefaultHasher"];
        let declares = |ty: &Ty| self.cx.layouts.declares(type_head(&ty_label(ty)));
        path_of(ty).is_some_and(|path| THESE.contains(&path)) && !declares(ty)
    }

    /// Run what hashes and compares keys, for any of them. `None` where that is not possible.
    fn keys_run(
        &mut self,
        st: &mut State,
        c: &Call,
        of: &Table,
        (asked, surely): (&Ty, bool),
    ) -> Option<Result<(), Stuck>> {
        // Of those that are in order it is not known whether what the crate says is an order.
        let (by, by_what) = match of.is_sorted {
            true if self.parts_run(asked, ORDER, 0) == Runs::Something => return None,
            true => (Hasher::Library, ORDER),
            false => (self.hasher_of(of)?, SAME),
        };
        let hashes = if of.is_sorted { Runs::Nothing } else { self.parts_run(asked, HASH, 0) };
        let compares = self.parts_run(asked, by_what, 0);
        let mut brought = Vec::new();
        for (runs, what) in [(hashes, HASH), (compares, by_what)] {
            if runs == Runs::Brought {
                brought.push(self.name_of_own(asked, what));
            }
        }
        let hasher = match by {
            // What is not here would call what is.
            Hasher::Ours(_) if hashes == Runs::Brought => return None,
            Hasher::Brought(_) if hashes == Runs::Something => return None,
            Hasher::Brought(name) => {
                brought.push(name);
                None
            }
            Hasher::Library if hashes != Runs::Something => None,
            Hasher::Library => Some((Ty::Other("std::hash::DefaultHasher".into()), false)),
            Hasher::Ours(ty) => Some((ty, true)),
        };
        if hasher.is_some() || compares == Runs::Something {
            let hasher = hasher.as_ref().map(|(ty, is_ours)| (ty, *is_ours));
            let compares = compares == Runs::Something;
            let mut aside = st.clone();
            if !surely {
                // Nothing is hashed for a table with nothing in it.
                self.cx.begins_to_guess();
                let has_some = self.cx.given(&Ty::Bool, &format!("{GUESSED}there are some"));
                let Value::Bool(has_some) = self.cx.force(&has_some) else { return None };
                aside.assume(has_some);
            }
            if let Err(why) = self.run_for_any_key(aside, c, asked, hasher, compares) {
                return Some(Err(why));
            }
            // It was run aside. What it can reach that others can see is as somebody left it.
            self.changes_inside(st, Some((&[], &[])));
            self.others_run(st, &[], false);
        }
        let (args, tys) = (c.args.as_slice(), c.tys.as_slice());
        for name in &brought {
            let label = format!("{GUESSED}{}(..)", Self::short_name(&c.name));
            let (ret, lasts) = (&Ty::Unit, Lasts::Steps(Some(number(0))));
            let visit = Visit { name, label, args, tys, ret, lasts, is_of_library: false };
            *st = match self.visit(st.clone(), &visit) {
                Ok(mut done) => done.pop()?.0,
                Err(why) => return Some(Err(why)),
            };
        }
        Some(Ok(()))
    }

    /// Hash any key with a new hasher, and compare any two.
    fn run_for_any_key(
        &mut self,
        mut st: State,
        c: &Call,
        key: &Ty,
        hasher: Option<(&Ty, bool)>,
        compares: bool,
    ) -> Result<(), Stuck> {
        let lent = |ty: &Ty, mutable| Ty::Ref { to: Box::new(ty.clone()), mutable };
        let call = |name: String, args, tys, ret| Call { name, args, tys, ret, depth: c.depth };
        self.cx.begins_to_guess();
        let any = |this: &Self, st: &mut State| {
            let v = this.cx.given(&lent(key, false), &format!("{GUESSED}a key"));
            st.absorb(this.cx);
            v
        };
        if let Some((by, is_ours)) = hasher {
            let of = ty_label(by);
            let made = match is_ours {
                true => {
                    let name = format!("<{of} as std::default::Default>::default");
                    self.dispatch(st.clone(), &call(name, vec![], vec![], by.clone()))?
                }
                false => vec![(st.clone(), Value::Unknown)],
            };
            for (mut st, hasher) in made {
                let at = Value::Ref(Target::At(Loc::slot(self.cx.outside(hasher))));
                let name = format!("<{} as std::hash::Hash>::hash::<{of}>", ty_label(key));
                let args = vec![any(self, &mut st), at.clone()];
                let tys = vec![lent(key, false), lent(by, true)];
                let hashed = self.dispatch(st, &call(name, args, tys, Ty::Unit))?;
                for (st, _) in hashed.into_iter().filter(|_| is_ours) {
                    let name = format!("<{of} as std::hash::Hasher>::finish");
                    let tys = vec![lent(by, false)];
                    self.dispatch(st, &call(name, vec![at.clone()], tys, Ty::U64))?;
                }
            }
        }
        if compares {
            let (a, b) = (any(self, &mut st), any(self, &mut st));
            let tys = vec![lent(key, false), lent(key, false)];
            let name = format!("<{} as std::cmp::PartialEq>::eq", ty_label(key));
            let args = vec![a.clone(), b.clone()];
            for (st, says) in self.dispatch(st, &call(name, args, tys, Ty::Bool))? {
                // Where two that are equal have another hash, or one is not equal to itself, the
                // library can do anything, and says that this includes a panic.
                let same = self.cx.is_same_data(&st.mem, &a, &b);
                let is_law = match (self.cx.force(&says), same) {
                    (Value::Bool(says), Some(same)) => {
                        self.never(smt::and(st.path, smt::not(smt::iff(says, same))))
                    }
                    _ => false,
                };
                if !is_law {
                    let key = ty_label(key);
                    self.unknown(format!("whether two of `{key}` that are equal are the same"));
                }
            }
        }
        Ok(())
    }

    /// The library hashes a value with a `Hasher` of the crate, of which nothing but that runs.
    /// It calls the methods for what there is in the value, and here it can be with anything.
    pub(super) fn hashed_by_ours(
        &mut self,
        st: &State,
        c: &Call,
        (ty, by): (&Ty, &Ty),
    ) -> Option<Result<Returns, Stuck>> {
        let calls = self.writes_to_ours(c, (ty, by))?;
        let mut st = st.clone();
        let who = format!("the `Hash` of `{}`", ty_label(ty));
        let done = self.call_often(&mut st, (&c.args[1..], &c.tys[1..]), &calls, &who);
        Some(done.map(|_| vec![(st, Value::unit())]))
    }

    /// The calls of it that there can be.
    pub(super) fn writes_to_ours(&self, c: &Call, (ty, by): (&Ty, &Ty)) -> Option<Vec<Call>> {
        let is_here = |name: &str| {
            let found = self.env.resolve(&self.cx.layouts, name);
            matches!(found, Resolved::Body(..))
        };
        let name = |method: &str| format!("<{} as std::hash::Hasher>::{method}", ty_label(by));
        let bytes = Ty::Ref { to: Box::new(Ty::Slice(Box::new(Ty::U8))), mutable: false };
        let text = Ty::Ref { to: Box::new(Ty::Other("str".into())), mutable: false };
        // Without its own, each that takes an unsigned number calls `write` with its bytes.
        let has_all = WRITES[..UNSIGNED].iter().all(|(method, _)| is_here(&name(method)));
        let mut methods: Vec<(&str, Ty)> = WRITES.to_vec();
        if !has_all || !self.is_made_of_numbers(ty, 0) {
            methods.extend([("write", bytes), ("write_str", text)]);
            // It is the one that everybody has to have.
            if !is_here(&name("write")) {
                return None;
            }
        }
        let methods = methods.into_iter().filter(|(method, _)| is_here(&name(method)));
        let calls = methods.map(|(method, ty)| Call {
            name: name(method),
            args: vec![c.args[1].clone(), Value::Unknown],
            tys: vec![c.tys[1].clone(), ty],
            ret: Ty::Unit,
            depth: c.depth,
        });
        Some(calls.collect())
    }

    /// Whether to hash a value takes nothing but numbers, one after another.
    fn is_made_of_numbers(&self, ty: &Ty, depth: u32) -> bool {
        const MAX_DEPTH: u32 = 6;
        depth <= MAX_DEPTH
            && self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| match s {
                Shape::Int(_) | Shape::Bool => true,
                Shape::Record(def) => !def.is_std() || def.name.is_empty(),
                Shape::Enum(_) => true,
                Shape::Pointer { to, raw: false, .. } => self.is_made_of_numbers(to, depth + 1),
                _ => false,
            })
    }

    /// There has to be room for as many as an argument says.
    ///
    /// For `n` of them the library takes the next power of two after `n * 8 / 7`, which is at most
    /// `n * 16 / 7`, and at least a few. Each of these has a byte more than what it is for. How it
    /// lays them out is not documented, so where they come close to all that there is, it is not
    /// known.
    fn may_lack_room(&mut self, st: &mut State, c: &Call, of: &Table, i: usize) {
        let parts = || std::iter::once(&of.key).chain(&of.value);
        let sizes: Option<Vec<_>> = parts().map(|ty| self.cx.layouts.size(ty)).collect();
        let most = match sizes {
            Some(sizes) => {
                const FEW: u128 = 16;
                let each = |(size, align): &(u64, u64)| u128::from(*size) + u128::from(*align);
                let each = sizes.iter().map(each).sum::<u128>() + 1;
                let places = (i64::MAX as u128 - (1 << 32)) / each;
                vec![smt::word(places.saturating_sub(FEW) * 7 / 16, USIZE_WIDTH)]
            }
            // None is larger than 4 GiB, and none has to be at a multiple of more than half of it.
            None => {
                let of_them = parts().map(|ty| smt::lshr(self.cx.most_of(ty), 4));
                of_them.chain([smt::word(1 << 28, USIZE_WIDTH)]).collect()
            }
        };
        st.absorb(self.cx);
        let enough = match c.args.get(i).map(|v| self.cx.force(v)) {
            Some(Value::Word(n, _)) => {
                most.iter().fold(smt::truth(true), |all, m| smt::and(all, smt::ule(n, *m)))
            }
            _ => smt::truth(false),
        };
        if !self.never(smt::and(st.path, smt::not(enough))) {
            self.unknown(format!("whether `{}` finds room for that many", c.name));
        }
    }

    /// `or_insert_with` and `or_default`, which make a value where there is none.
    fn puts_in_what_is_made(
        &mut self,
        st: State,
        c: &Call,
        of: &Table,
        path: &CalleeName,
    ) -> Option<Result<Returns, Stuck>> {
        let value = of.value.clone()?;
        let given = c.args.get(1).cloned().zip(c.tys.get(1).cloned());
        if let Some((_, ty)) = &given {
            // It goes with what it has where it is not called.
            if !matches!(self.dropped(ty), Ok(Runs::Nothing)) {
                return None;
            }
        }
        let is_missing = self.cx.given(&Ty::Bool, &format!("{GUESSED}there is none"));
        let Value::Bool(is_missing) = self.cx.force(&is_missing) else { return None };
        let (mut made, mut there) = (st.clone(), st);
        made.assume(is_missing);
        there.assume(smt::not(is_missing));
        let made = match given {
            Some((f, _)) if path.method == "or_insert_with" => {
                let none = Passed { args: Vec::new(), tys: Vec::new() };
                self.invoke(made, f, none, value.clone(), c.depth)
            }
            _ => {
                let name = format!("<{} as std::default::Default>::default", ty_label(&value));
                let (args, tys, ret) = (Vec::new(), Vec::new(), value.clone());
                self.dispatch(made, &Call { name, args, tys, ret, depth: c.depth })
            }
        };
        let run = |this: &mut Self| -> Result<Returns, Stuck> {
            let mut done = this.ask_library(there, c, (&[], &[]))?;
            for (st, v) in made? {
                let (args, tys) = ([v], [value.clone()]);
                done.extend(this.ask_library(st, c, (&args, &tys))?);
            }
            Ok(done)
        };
        Some(run(self))
    }
}
