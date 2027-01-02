//! What is true of every value of a struct, by the `invariant:` written over it.
//!
//! Every function of the crate keeps it: it holds of what the function returns, of what is
//! behind each `&mut` that it got, and it stays true whatever is written afterwards through a
//! `&mut` that the function gives out. No field that it is about may be `pub`, so nobody else
//! can break it. In return it holds of what a function is given, however deep it is in there,
//! and is taken to where the value is first looked at ([`Symbols::force`]).
//!
//! In the middle of a function it can be broken: a call is run with the value as it is there.
//! A function that is only called there says `breaks: Stack`, and neither gets the invariant
//! nor owes it. It must not be one that somebody else can call.

use crate::mir::contract::{Clause, Expr, Need, Scope, Truth, Words, show};
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::closed::Written;
use crate::mir::exec::copies::{Owning, Typed};
use crate::mir::exec::layout::{Layouts, RecordDef, Shape, ty_label};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::{Freed, Memory};
use crate::mir::exec::obligation::ObligationKind;
use crate::mir::exec::root::{Promises, Root, Whose, each_of};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{Kind, Symbols};
use crate::mir::exec::unfollowed::is_keeper;
use crate::mir::exec::value::{
    Elements, Index, Iter, Loc, Maker, Owner, Seq, Slot, Target, Value, constant,
};
use crate::mir::link::Linked;
use crate::mir::parse::path::{std_path, tail, type_args, type_head};
use crate::mir::parse::{Int, Len, MirFn, Ty, USIZE_WIDTH};
use crate::mir::spec::krate::{By, StructDef};
use crate::smt::{self, Pred, Var};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// How many values in one another are taken to keep the invariant of their type while that of
/// the outermost is read. One of a list can ask for that of the next.
const MAX_NESTED: u32 = 3;
/// How far into what a function leaves behind is looked.
const MAX_LOOK: usize = 24;
/// The longest array whose elements are looked at one by one.
const MAX_EACH: u64 = 4;

/// The invariant of a struct, read.
#[derive(Debug)]
pub(crate) struct Promise {
    /// The struct, as a report calls it.
    pub(crate) of: String,
    /// Its whole path, and whose word this is.
    path: String,
    by: By,
    /// Whether the function has to keep it.
    owed: bool,
    clauses: Vec<Clause>,
    words: Words,
}

/// A clause as it is written, when it is true, and what it needs to mean something.
type Said = (String, Truth, Vec<Need>);

impl<'a> Symbols<'a> {
    /// The invariant of a struct with these parameters. `Err` says why it cannot be used.
    fn promise(&self, def: &RecordDef) -> Option<Result<Rc<Promise>, String>> {
        let item = self.layouts.with_invariant(&def.name)?;
        let key = ty_label(&def.ty());
        if let Some(known) = self.promises.borrow().get(&key) {
            return Some(known.clone());
        }
        let name = tail(&item.path);
        let read = self.read_promise(item, def).map(Rc::new);
        let read = read.map_err(|why| format!("the invariant of `{name}`: {why}"));
        self.promises.borrow_mut().insert(key, read.clone());
        Some(read)
    }

    fn read_promise(&self, item: &StructDef, def: &RecordDef) -> Result<Promise, String> {
        let clauses = clauses_over(item)?;
        if let Some(why) = self.layouts.made_elsewhere(item) {
            return Err(why);
        }
        let (env, overflow_checks) = self.code.ok_or("there is no code")?;
        let root = Root::new(None, Promises::default(), Memory::default());
        let mut m = Machine::new(env, self, root, None, overflow_checks);
        let known = BTreeSet::from(["self".to_string()]);
        let all: Vec<&Clause> = clauses.iter().collect();
        let place = Written::over_a_struct(item);
        let mut words = m.words(&all, &known, place, Whose::Another)?;
        for (param, arg) in item.params.iter().zip(&def.args) {
            let Some(int) = param.constant.as_ref().and_then(Int::of) else { continue };
            let value = match Len::parse(&ty_label(arg)) {
                Some(Len::Is(n)) => Some(Value::int(n.into(), int)),
                Some(len) if int == Int::Usize => self.array_len(&len).map(Value::usize),
                _ => None,
            };
            if let (Some(of), Some(value)) = (words.consts.get_mut(&param.name), value) {
                *of = value;
            }
        }
        for name in all.iter().flat_map(|c| c.expr.names()) {
            let Some(own) = name.strip_prefix("Self::") else { continue };
            let mut call = CalleeName::parse(own);
            call.self_ty = Some(def.ty());
            let found = env.associated(&self.layouts, &call);
            let found = found.map_err(|()| format!("`{name}` could not be told from another"))?;
            if let Some(found) = found {
                let (value, compiles) = m.defined(found);
                words.consts.insert(name.to_string(), value);
                words.compiles.extend(compiles.map(|p| (name.to_string(), p)));
            }
        }
        let (of, path, by) = (tail(&item.path).to_string(), item.path.clone(), item.by);
        Ok(Promise { of, path, by, owed: self.layouts.is_owed(item), clauses, words })
    }

    /// Whether the function says that it breaks the invariant of this struct.
    fn is_broken(&self, def: &RecordDef) -> bool {
        let of = |s: &StructDef| self.breaks.contains(&s.path);
        !self.breaks.is_empty() && self.layouts.with_invariant(&def.name).is_some_and(of)
    }

    /// What the invariant says of a value.
    fn said_of(&self, p: &Promise, v: &Value, mem: &Memory) -> Result<Vec<Said>, String> {
        let names = BTreeMap::from([("self".to_string(), v.clone())]);
        let none = BTreeMap::new();
        let scope = Scope {
            cx: self,
            names: &names,
            unclear: &none,
            words: &p.words,
            now: mem,
            entry: None,
            ret: None,
            steps: None,
        };
        let outer = self.stays.replace(true);
        let said = each_of(scope, &p.clauses);
        self.stays.set(outer);
        said.map_err(|e| format!("the invariant of `{}`: {e}", p.of))
    }

    /// When the value at a place has the invariant of its type. `None` when that has none, or
    /// one that could not be read of this value.
    pub(super) fn keeps_its_own(&self, mem: &Memory, at: &Loc) -> Option<Pred> {
        let v = mem.held(self, at);
        let Value::Record(def, _) = &v else { return None };
        let promise = self.promise(def).filter(|_| !self.is_broken(def))?.ok()?;
        let said = self.said_of(&promise, &v, mem).ok()?;
        let one = |(_, truth, needs): Said| {
            needs.iter().fold(truth.yes, |all, need| smt::and(all, need.cond))
        };
        Some(said.into_iter().map(one).fold(smt::truth(true), smt::and))
    }

    /// Whether there was an input whose invariant was not taken up, so that one that fails need
    /// not be one that there is.
    pub(super) fn left_some_out(&self) -> bool {
        self.not_relied.get()
    }

    /// Take the invariant of an input to hold, now that it is looked at.
    pub(super) fn rely_on(&self, made: &Value, by: Maker) {
        let Value::Record(def, _) = made else { return };
        let Some(promise) = self.promise(def).filter(|_| !self.is_broken(def)) else { return };
        if self.nested.get() >= MAX_NESTED {
            self.not_relied.set(true);
            return;
        }
        self.nested.set(self.nested.get() + 1);
        let there = by.there.unwrap_or(smt::truth(true));
        let says = promise.as_ref().map_or(By::Contract, |p| p.by);
        match promise.and_then(|p| self.rely(&p, made, there)) {
            Ok(()) => {}
            Err(why) if by.alone && says == By::Contract => {
                self.trouble.borrow_mut().get_or_insert(why);
            }
            // Where a `&mut` in it leads is not known, and it may be about that.
            Err(_) => self.not_relied.set(true),
        }
        self.nested.set(self.nested.get() - 1);
    }

    fn rely(&self, p: &Promise, made: &Value, there: Pred) -> Result<(), String> {
        let mut all = smt::truth(true);
        for (_, truth, needs) in self.said_of(p, made, &Memory::default())? {
            for need in needs {
                if !self.certain(smt::implies(there, need.cond)) {
                    return Err(format!(
                        "the invariant of `{}` does not imply {}, and a clause means nothing \
                         without it",
                        p.of, need.what
                    ));
                }
            }
            self.assume(smt::implies(there, truth.yes));
            all = smt::and(all, truth.yes);
        }
        self.relied.borrow_mut().entry(p.path.clone()).or_insert(all);
        Ok(())
    }

    /// Any value that a caller can put where this one is.
    fn put_by_caller(&self, old: &Value, ty: &Ty, when: Pred) -> Value {
        let by = Maker::KEEPER.when(when);
        let label = "what is put there later";
        match (self.layouts.shape(ty), self.force(old)) {
            // A reference to a slice cannot be made to have another length.
            (Shape::Slice(_), Value::Seq(s)) => {
                self.sequence(s.elem.clone(), s.len, Kind::Fixed, label, None, by)
            }
            (Shape::Str, Value::Seq(s)) => {
                self.sequence(s.elem.clone(), s.len, Kind::Str, label, None, by)
            }
            _ => self.any_at(ty, label, None, by),
        }
    }
}

/// The clauses over a struct, or why they are of no use.
pub(crate) fn clauses_over(item: &StructDef) -> Result<Vec<Clause>, String> {
    let Some((contract, _)) = &item.invariant else { return Ok(Vec::new()) };
    let clauses = Clause::read_all(&contract.invariants)?;
    for c in &clauses {
        let mut why = None;
        let mut direct = 0;
        let mut all = 0;
        c.expr.visit(&mut |e| match e {
            Expr::Call(f, _) if f == "valid" => {
                why = Some("where a raw pointer leads cannot be said there".to_string());
            }
            Expr::Old(_) => why = Some("a value has no `old(..)`".into()),
            Expr::Steps => why = Some("a value takes no steps".into()),
            Expr::Name(n) if n == "ret" || n == "result" => {
                why = Some("a value returns nothing: it is `self`".into());
            }
            Expr::Name(n) if n == "self" => all += 1,
            Expr::Field(of, f) if matches!(&**of, Expr::Name(n) if n == "self") => {
                direct += 1;
                if item.open.contains(f) {
                    why = Some(format!(
                        "`{}` is `pub`, so that code outside the crate can set it to anything",
                        show(e)
                    ));
                }
            }
            _ => {}
        });
        if let Some(f) = item.open.first().filter(|_| all > direct) {
            why.get_or_insert(format!(
                "it is about all of the struct, whose field `{f}` is `pub`, so that code outside \
                 the crate can set it to anything"
            ));
        }
        if let Some(why) = why {
            return Err(c.blame(why));
        }
    }
    Ok(clauses)
}

/// Why the invariant over a struct cannot be read, of whatever value.
pub(crate) fn unreadable(env: &Linked<'_>, item: &StructDef) -> Option<String> {
    if let Err(why) = clauses_over(item) {
        return Some(why);
    }
    let mut cx = Symbols::new(Layouts::of(env), 1);
    cx.code = Some((env, true));
    for p in item.params.iter().filter(|p| p.constant == Some(Ty::Usize)) {
        cx.counts.borrow_mut().insert(p.name.clone(), cx.hidden(USIZE_WIDTH));
    }
    let args: Vec<&str> = item.params.iter().map(|p| p.name.as_str()).collect();
    let ty = match args.as_slice() {
        [] => Ty::parse(&item.path),
        args => Ty::parse(&format!("{}<{}>", item.path, args.join(", "))),
    };
    let Shape::Record(def) = cx.layouts.shape(&ty) else {
        return Some("which fields it has is not known".into());
    };
    if let Some(Err(why)) = cx.promise(&def) {
        return Some(why);
    }
    // What a type parameter can do is said where there is a type.
    if item.params.iter().all(|p| p.constant.is_some()) {
        cx.force(&cx.any_at(&ty, "self", None, Maker::CALLER));
    }
    cx.trouble.take()
}

/// A value with an invariant that a function leaves behind.
struct Left {
    /// The steps that lead to it.
    path: Vec<usize>,
    when: Pred,
    value: Value,
    promise: Rc<Promise>,
    /// Whether it is behind a pointer, so that somebody else owns it.
    lent: bool,
}

/// Something that can still be written when the function has returned.
struct Leak {
    path: Vec<usize>,
    when: Pred,
    at: Target,
    ty: Ty,
    /// Whether only the crate can get there, through a field that is not `pub`.
    hidden: bool,
}

/// What a function leaves behind, as far as it was looked at.
struct Walk<'s> {
    st: &'s State,
    /// The steps to where it is.
    path: Vec<usize>,
    /// The index that stands for any one, for each row that was gone into.
    any: BTreeMap<Vec<usize>, Var>,
    left: Vec<Left>,
    leaks: Vec<Leak>,
    /// Values that cannot be seen and can have an invariant, by their types.
    unseen: Vec<(Pred, String)>,
    /// The same for what can lead into one that can be seen.
    unknown: Vec<(Pred, String)>,
    /// Whether it is about every invariant, and not only about those that the function owes.
    every: bool,
}

impl<'s> Walk<'s> {
    fn new(st: &'s State, any: BTreeMap<Vec<usize>, Var>) -> Walk<'s> {
        let (path, left, leaks) = (Vec::new(), Vec::new(), Vec::new());
        let (unseen, unknown, every) = (Vec::new(), Vec::new(), false);
        Walk { st, path, any, left, leaks, unseen, unknown, every }
    }
}

/// How something was come by.
#[derive(Clone, Copy)]
struct Way {
    when: Pred,
    /// Whether it was passed by value, so that nobody has it any more.
    moved: bool,
    /// Whether it is behind a `&`, through which nothing is written.
    shared: bool,
    hidden: bool,
    /// Whether it is behind any pointer.
    lent: bool,
}

impl Way {
    /// The way to what somebody has.
    fn own() -> Way {
        let when = smt::truth(true);
        Way { when, moved: false, shared: false, hidden: false, lent: false }
    }
}

impl<'a> Machine<'_, 'a> {
    /// `Err` when an invariant that was asked for could not be used, or no value has it, and
    /// what was found with it says nothing.
    pub(super) fn sound_invariants(&self) -> Result<(), String> {
        if let Some(why) = self.cx.trouble.borrow().clone() {
            return Err(why);
        }
        for (of, says) in &*self.cx.relied.borrow() {
            if self.never(*says) {
                return Err(format!("no value has the invariant of `{}`", tail(of)));
            }
        }
        Ok(())
    }

    /// Show the invariant of each value that a callee is given which relies on it.
    pub(super) fn passes_invariants(
        &mut self,
        st: &State,
        args: &[Value],
        params: &[(String, Ty)],
    ) -> Result<(), String> {
        if !self.cx.layouts.have_invariants() {
            return Ok(());
        }
        // The callee relies on what was found too.
        let mut w = Walk { every: true, ..Walk::new(st, BTreeMap::new()) };
        let way = Way::own();
        for (i, (v, (_, ty))) in args.iter().zip(params).enumerate() {
            self.look(&mut w, i, v, ty, way);
        }
        if let Some((_, ty)) = w.unseen.first() {
            return Err(format!("whether each value in `{ty}` has its invariant is not known"));
        }
        let left = w.left;
        let mut st = st.clone();
        st.absorb(self.cx);
        for one in left {
            let mut st = st.clone();
            st.assume(one.when);
            self.shows(&mut st, &one, &one.value, false)?;
        }
        Ok(())
    }

    /// What the structs in a value own as their invariants say it. What is in a `MaybeUninit`
    /// is dropped by nobody, but a method of the struct takes what is `written` to be there.
    pub(super) fn claimed_in(&self, st: &State, (v, ty): &Typed) -> Vec<Owning> {
        let Some(ty) = ty.as_ref().filter(|_| self.cx.layouts.have_invariants()) else {
            return Vec::new();
        };
        let mut w = Walk { every: true, ..Walk::new(st, BTreeMap::new()) };
        self.look(&mut w, 0, v, ty, Way::own());
        let mut out = Vec::new();
        for one in w.left.iter().filter(|one| !one.lent) {
            let outer = self.cx.claimed.replace(Some(Vec::new()));
            // One that cannot be read is reported where it has to be shown.
            let _ = self.cx.said_of(&one.promise, &one.value, &st.mem);
            let said = self.cx.claimed.replace(outer).unwrap_or_default();
            let mut own: Vec<(Value, Pred)> = Vec::new();
            for (v, when) in said {
                let when = smt::and(one.when, when);
                // Two clauses can be about the same.
                if !own.iter().any(|had| self.has_all_of(st, had, (&v, when))) {
                    let now = (v, when);
                    own.retain(|(v, when)| !self.has_all_of(st, &now, (v, *when)));
                    own.push(now);
                }
            }
            out.extend(own.into_iter().map(|(v, when)| {
                let ty = match &v {
                    Value::Seq(s) => Some(Ty::Slice(Box::new(self.cx.layouts.bare(&s.elem)))),
                    _ => None,
                };
                (v, ty, Freed { surely: smt::truth(false), maybe: when })
            }));
        }
        out
    }

    /// Whether what a clause says is written is part of what another one says.
    fn has_all_of(&self, st: &State, (all, p): &(Value, Pred), (part, q): (&Value, Pred)) -> bool {
        let within = match (all, part) {
            (Value::Seq(a), Value::Seq(b)) => {
                let whole = |s: &Seq| s.whole().unwrap_or((smt::word(0, 64), s.clone()));
                let ((from, of_a), (by, of_b)) = (whole(a), whole(b));
                if of_a.contents != of_b.contents {
                    return false;
                }
                let off = smt::sub(by, from);
                smt::and(smt::ule(off, a.len), smt::ule(b.len, smt::sub(a.len, off)))
            }
            _ => smt::truth(all == part),
        };
        self.always(smt::and(st.path, q), smt::and(*p, within))
    }

    /// Find out which clauses of a guess hold of what a function of the crate is given. It is run
    /// with the value as it is there, but for others it is said what is true of every one.
    pub(super) fn gives(&mut self, st: &State, body: usize, f: &MirFn, args: &[Value]) {
        if !self.mode.keeps || self.owed.is_some() || self.out_of_budget() {
            return;
        }
        let mut w = Walk::new(st, BTreeMap::new());
        let way = Way { shared: true, ..Way::own() };
        for (i, (v, l)) in args.iter().zip(&f.arg_locals).enumerate() {
            if let Some(ty) = f.ty_of(*l) {
                self.look(&mut w, i, v, ty, way);
            }
        }
        let (left, unseen) = (w.left, w.unseen);
        if left.is_empty() && unseen.is_empty() {
            return;
        }
        let mut st = st.clone();
        st.absorb(self.cx);
        let before = std::mem::take(&mut self.report.broken);
        for (when, _) in unseen {
            if !self.never(smt::and(st.path, when)) {
                // It could be any value at all.
                let guess = self.cx.layouts.guess().map(clauses_over);
                let clauses = guess.and_then(|read| read.ok()).unwrap_or_default();
                self.report.broken.extend(clauses.into_iter().map(|c| c.text));
            }
        }
        for one in left.iter().filter(|one| one.promise.by == By::Guess) {
            let mut st = st.clone();
            st.assume(one.when);
            let said = self.cx.said_of(&one.promise, &one.value, &st.mem);
            self.finds(&mut st, &one.promise, said);
        }
        let broken = std::mem::replace(&mut self.report.broken, before);
        if !broken.is_empty() {
            self.report.misgiven.entry(body).or_default().extend(broken);
        }
    }

    /// Show that everything that the function leaves behind has the invariant of its type.
    pub(super) fn keeps_invariants(&mut self, st: &State) {
        if !self.cx.layouts.have_invariants() || self.out_of_budget() {
            return;
        }
        let all = self.left_behind(st, BTreeMap::new());
        // It is the function that promises them, not the statement that ran last.
        self.trace.clear();
        for (when, ty) in &all.unseen {
            if !self.never(smt::and(st.path, *when)) {
                return self.unknown(format!("whether each value in `{ty}` keeps its invariant"));
            }
        }
        if let Some((_, ty)) = all.unknown.first().filter(|_| self.handles_one()) {
            return self.unknown(format!(
                "whether something with an invariant can be changed through `{ty}`, which the \
                 function gives out"
            ));
        }
        if let Err(why) = self.keeps_each(st, all) {
            self.unknown(why);
        }
    }

    fn keeps_each(&mut self, st: &State, all: Walk<'_>) -> Result<(), String> {
        // What is known of the inputs that were looked at.
        let mut st = st.clone();
        st.absorb(self.cx);
        let st = &st;
        for one in &all.left {
            if self.out_of_budget() {
                return Ok(());
            }
            let mut st = st.clone();
            st.assume(one.when);
            self.shows(&mut st, one, &one.value, false)?;
        }
        if all.leaks.is_empty() {
            return Ok(());
        }
        // Each of them again, whatever is written afterwards through what is given out. One that
        // nothing was written to so far is among them now, if it is written to there.
        let every: Vec<&Leak> = all.leaks.iter().collect();
        let mut written = self.with_leaks(st, &every)?;
        let after = self.left_behind(&written, all.any.clone()).left;
        written.absorb(self.cx);
        for one in after {
            if self.out_of_budget() {
                return Ok(());
            }
            // What is reached through the value itself is its own as long as it is there.
            let others = |l: &&Leak| !l.path.starts_with(&one.path);
            let leaks: Vec<&Leak> = all.leaks.iter().filter(others).collect();
            let hidden = leaks.iter().any(|l| l.hidden);
            let (mut st, one) = if leaks.len() == all.leaks.len() {
                (written.clone(), one)
            } else {
                let mut st = self.with_leaks(st, &leaks)?;
                let again = self.left_behind(&st, all.any.clone()).left;
                st.absorb(self.cx);
                match again.into_iter().find(|l| l.path == one.path) {
                    Some(same) => (st, same),
                    // Nothing was written to it, and it is as it was.
                    None => continue,
                }
            };
            st.assume(one.when);
            self.shows(&mut st, &one, &one.value, hidden)?;
        }
        Ok(())
    }

    /// What there is when a caller has written something through each of these.
    fn with_leaks(&self, st: &State, leaks: &[&Leak]) -> Result<State, String> {
        let mut st = st.clone();
        for l in leaks {
            let old = st.mem.held_target(self.cx, &l.at);
            let new = self.cx.select(l.when, &self.cx.put_by_caller(&old, &l.ty, l.when), &old);
            st.mem.write_target(self.cx, &l.at, new).map_err(
                |_| "what is written through a reference that it gives out could not be followed",
            )?;
        }
        Ok(st)
    }

    /// Show the invariant of a value, or that it is `hidden` whether it can be broken.
    fn shows(&mut self, st: &mut State, one: &Left, v: &Value, hidden: bool) -> Result<(), String> {
        let of = &one.promise.of;
        let said = self.cx.said_of(&one.promise, v, &st.mem);
        if one.promise.by == By::Guess {
            self.finds(st, &one.promise, said);
            return Ok(());
        }
        let said = said?;
        st.absorb(self.cx);
        for (clause, truth, needs) in said {
            self.meaningful(st.path, &needs)?;
            if one.promise.by == By::Search && !self.always(st.path, truth.yes) {
                return Err(format!(
                    "whether `{clause}` is true of the `{of}` that is given, as it was found to be \
                     of every one"
                ));
            }
            if hidden && !self.always(st.path, truth.yes) {
                return Err(format!(
                    "whether the invariant `{clause}` of `{of}` can be broken through a reference \
                     that the function gives out in a private field"
                ));
            }
            let kind = ObligationKind::TypeInvariant { of: of.clone() };
            self.oblige_clause(kind, clause, st.path, truth);
            st.assume(truth.yes);
        }
        Ok(())
    }

    /// Find out which clauses of a guess hold here. One that need not is of no use to those
    /// after it.
    fn finds(&mut self, st: &mut State, guess: &Promise, said: Result<Vec<Said>, String>) {
        st.absorb(self.cx);
        for (n, clause) in guess.clauses.iter().enumerate() {
            let said = said.as_ref().ok().and_then(|s| s.get(n));
            let holds = |(_, truth, needs): &Said| {
                needs.iter().all(|need| self.always(st.path, need.cond))
                    && self.always(st.path, truth.yes)
            };
            match said.filter(|s| !self.report.broken.contains(&clause.text) && holds(s)) {
                Some((_, truth, _)) => st.assume(truth.yes),
                None => {
                    self.report.broken.insert(clause.text.clone());
                }
            }
        }
    }

    /// Find out what is still true of what others can see when a panic at this point is caught.
    ///
    /// They have what the function was given behind a `&mut`, and what is dropped on the way out
    /// has its destructor run. Only a guess is looked at like that. An invariant that is written
    /// is relied on where every function that can break it is shown not to panic.
    pub(super) fn seen_after_a_panic(&mut self, st: &State, when: Pred) {
        if !self.mode.keeps || self.owed.is_some() || self.out_of_budget() {
            return;
        }
        let mut st = st.clone();
        st.path = when;
        let all = self.left_behind_by_a_panic(&st);
        if all.left.is_empty() && all.unseen.is_empty() || self.never(when) {
            return;
        }
        for (when, ty) in &all.unseen {
            if !self.never(smt::and(st.path, *when)) {
                return self.unknown(format!(
                    "whether each value in `{ty}` keeps its invariant when there is a panic"
                ));
            }
        }
        let left = all.left;
        st.absorb(self.cx);
        for one in left {
            let mut st = st.clone();
            st.assume(one.when);
            if let Err(why) = self.shows(&mut st, &one, &one.value, false) {
                return self.unknown(why);
            }
        }
    }

    fn left_behind_by_a_panic<'s>(&self, st: &'s State) -> Walk<'s> {
        let mut w = Walk::new(st, BTreeMap::new());
        self.look_at_arguments(&mut w);
        // The destructor of a value that the function has in its hands runs too.
        if !self.env.some_destructor(&|ty| self.cx.layouts.owes_invariant(ty)) {
            return w;
        }
        let way = Way::own();
        let calls = self.active.iter().copied().chain([0]);
        for (n, (call, f)) in calls.filter_map(|c| Some((c, *self.frames.get(&c)?))).enumerate() {
            for (local, ty) in f.locals.iter().filter(|(_, ty)| self.cx.layouts.owes_invariant(ty))
            {
                let slot = Slot::Local { call, local: *local };
                if ty.is_ref() || !st.mem.holds(&slot) {
                    continue;
                }
                let v = st.mem.read(self.cx, &Loc::slot(slot));
                w.path.push(n + 1);
                self.look(&mut w, *local as usize, &v, ty, way);
                w.path.pop();
            }
        }
        w
    }

    /// Everything that is there for others when the function returns.
    fn left_behind<'s>(&self, st: &'s State, any: BTreeMap<Vec<usize>, Var>) -> Walk<'s> {
        let mut w = Walk::new(st, any);
        let Some(f) = self.root.f else { return w };
        let way = Way::own();
        let ret = st.mem.read(self.cx, &Loc::slot(Slot::Local { call: 0, local: 0 }));
        self.look(&mut w, 0, &ret, &f.ret_ty, way);
        self.look_at_arguments(&mut w);
        w
    }

    /// Look at what the function was given and somebody else still has.
    fn look_at_arguments(&self, w: &mut Walk<'_>) {
        let Some(f) = self.root.f else { return };
        let way = Way { moved: true, ..Way::own() };
        for (i, (name, l)) in self.root.param_names.iter().zip(&f.arg_locals).enumerate() {
            if let (Some(v), Some(ty)) = (self.root.args.get(name), f.ty_of(*l)) {
                self.look(w, i + 1, v, ty, way);
            }
        }
        // A value that is being dropped is gone afterwards, and what is in it is not.
        if self.env.is_drop(f) {
            w.left.retain(|l| l.path != [1, 0]);
        }
    }

    /// Look at the `n`th part of what was looked at last.
    fn look(&self, w: &mut Walk<'_>, n: usize, v: &Value, ty: &Ty, way: Way) {
        w.path.push(n);
        self.look_at(w, v, ty, way);
        w.path.pop();
    }

    fn look_at(&self, w: &mut Walk<'_>, v: &Value, ty: &Ty, way: Way) {
        let layouts = &self.cx.layouts;
        let may_have = match w.every {
            true => layouts.has_invariant(ty),
            false => layouts.owes_invariant(ty),
        };
        let leads = !way.shared && layouts.can_write_through(ty);
        if !(may_have || leads) || smt::truth_of(way.when) == Some(false) {
            return;
        }
        if let Value::Lazy(l) = v {
            // An input that is as it was, and nothing can have changed what it leads to.
            let untouched = l.cell.get().is_none_or(|(v, _)| self.cx.is_unknown(v));
            if l.by.kept && (untouched || !layouts.can_write_through(ty)) {
                return;
            }
        }
        let missing = |w: &mut Walk<'_>| {
            let to = if may_have { &mut w.unseen } else { &mut w.unknown };
            to.push((way.when, ty_label(ty)));
        };
        if w.path.len() > MAX_LOOK {
            return missing(w);
        }
        let v = w.st.mem.opened(self.cx, self.cx.force(v));
        // What was not written is no value that could have one.
        if let (true, Some(held)) = (layouts.is_uninit(ty), layouts.wrapped(ty)) {
            let (written, v) = match v {
                Value::Held(written, v) => (smt::not(written.no), *v),
                v => (smt::truth(true), v),
            };
            return self.look_at(w, &v, &held, Way { when: smt::and(way.when, written), ..way });
        }
        match (layouts.shape(ty), v) {
            (Shape::Pointer { raw: true, .. }, Value::Unknown) if !may_have => {}
            (Shape::Pointer { to, raw: true, .. }, Value::Ptr(at)) => {
                for (n, (case, loc)) in at.cases().into_iter().enumerate() {
                    let address = self.cx.number_of(loc.slot);
                    if address.is_some_and(|a| self.cx.is_unsaid(a)) && may_have {
                        missing(w);
                    }
                    if address.is_some() || self.cx.is_frozen(loc.slot) {
                        continue;
                    }
                    let (at, ty) = match loc.cursor() {
                        Some((row, _)) => (row, Ty::Slice(Box::new(to.clone()))),
                        None => (loc.clone(), to.clone()),
                    };
                    let when = smt::and(way.when, case);
                    // Only `unsafe` code can write there, and the crate may have some.
                    let (path, to) = (w.path.clone(), Target::At(at.clone()));
                    w.leaks.push(Leak { path, when, at: to, ty: ty.clone(), hidden: true });
                    let held = w.st.mem.held(self.cx, &at);
                    self.look(w, n, &held, &ty, Way { when, moved: false, lent: true, ..way });
                }
            }
            // Nobody can write behind a `&` that was passed, not even with a `&mut` there.
            (Shape::Pointer { mutable: false, .. }, _) if way.moved => {}
            (Shape::Pointer { to, mutable, .. }, Value::Ref(at)) => {
                if mutable && !way.moved && !way.shared {
                    let (path, when, hidden) = (w.path.clone(), way.when, way.hidden);
                    w.leaks.push(Leak { path, when, at: at.clone(), ty: to.clone(), hidden });
                }
                let held = w.st.mem.held_target(self.cx, &at);
                let way = Way { moved: false, shared: way.shared || !mutable, lent: true, ..way };
                self.look(w, 0, &held, &to, way);
            }
            // The types are those of the place. What was made in the body need not know its own.
            (Shape::Record(of), Value::Record(def, fields)) if of.name == def.name => {
                match self.cx.promise(&of).filter(|_| !way.moved && !self.cx.is_broken(&of)) {
                    Some(Ok(p)) if !p.owed && !w.every => {}
                    Some(Ok(promise)) => {
                        let value = Value::Record(def, fields.clone());
                        let (path, when, lent) = (w.path.clone(), way.when, way.lent);
                        w.left.push(Left { path, when, value, promise, lent });
                    }
                    Some(Err(why)) => {
                        self.cx.trouble.borrow_mut().get_or_insert(why);
                    }
                    None => {}
                }
                for (n, (v, f)) in fields.iter().zip(&of.fields).enumerate() {
                    let private = layouts.is_private(&of.name, f.name.as_deref(), n);
                    self.look(w, n, v, &f.ty, Way { hidden: way.hidden || private, ..way });
                }
            }
            (Shape::Enum(of), Value::Enum(e)) if of.name == e.def.name => {
                for (i, variant) in of.variants.iter().enumerate() {
                    let at = i as u32;
                    let Some(fields) = e.payload.get(&at).filter(|_| e.admits(at)) else {
                        continue;
                    };
                    let is = e.is(at).unwrap_or(smt::truth(true));
                    let way = Way { when: smt::and(way.when, is), ..way };
                    for (k, (v, f)) in fields.iter().zip(&variant.payload.fields).enumerate() {
                        self.look(w, i << 16 | k, v, &f.ty, way);
                    }
                }
            }
            (Shape::Box(to), Value::Boxed(v)) => self.look(w, 0, &v, &to, way),
            (Shape::Array(elem, _) | Shape::Slice(elem) | Shape::Vec(elem), Value::Seq(s)) => {
                self.look_in_row(w, &s, &elem, way);
            }
            (Shape::Iter { elem, mutable }, Value::Iter(it)) => match *it {
                Iter::Elements { of: Elements::Borrowed(at), .. } => {
                    let to = Ty::Ref { to: Box::new(Ty::Slice(Box::new(elem))), mutable };
                    self.look(w, 0, &Value::Ref(at), &to, way);
                }
                _ => missing(w),
            },
            (Shape::Chars, _) => {}
            // What it does with a value is what everybody outside of the crate can do.
            (Shape::Opaque(_), Value::Brought(_) | Value::Owned(_, Owner::Own)) => {}
            // All that was put in there had its invariant, and who changes it there keeps it.
            (Shape::Opaque(_), Value::Unknown) if self.is_table(ty) || is_keeper(layouts, ty) => {}
            // Whoever calls a function of the crate finds the invariants kept.
            (Shape::Opaque(_), Value::Fn(name)) if self.is_checked(&name) => {}
            (Shape::Opaque(name), v) => {
                let code = matches!(v, Value::Closure(..) | Value::Fn(_));
                if may_have || code || !self.leads_nowhere(&name) {
                    missing(w);
                }
            }
            _ => missing(w),
        }
    }

    /// Whether a function is one of the crate that is checked on its own. The one that a tuple
    /// struct is makes any value of it.
    fn is_checked(&self, name: &str) -> bool {
        match self.env.resolve(&self.cx.layouts, name) {
            Resolved::Body(i, _) => {
                let made = self.cx.layouts.with_invariant(&self.env.at(i).name);
                made.is_none_or(|s| !self.cx.layouts.is_owed(s))
            }
            _ => false,
        }
    }

    /// Whether nothing can be written through a value of a type that is not modelled.
    ///
    /// A type parameter is what the caller made it, and one of the library that has no
    /// parameters borrows nothing. An iterator over others leads where they do.
    fn leads_nowhere(&self, name: &str) -> bool {
        const SHARED: [&str; 9] = [
            "Chars",
            "CharIndices",
            "Bytes",
            "Lines",
            "SplitWhitespace",
            "Chunks",
            "Windows",
            "Keys",
            "Values",
        ];
        const OVER: [&str; 11] = [
            "Copied",
            "Cloned",
            "Enumerate",
            "Rev",
            "Skip",
            "Take",
            "StepBy",
            "Chain",
            "Zip",
            "Peekable",
            "Fuse",
        ];
        let head = type_head(name);
        if self.cx.layouts.declares(head) || name.starts_with(['&', '*', '(', '{', '[', '<']) {
            return false;
        }
        let through = |ty: &Ty| match self.cx.layouts.shape(ty) {
            Shape::Opaque(name) => self.leads_nowhere(&name),
            _ => !self.cx.layouts.can_write_through(ty),
        };
        match name.contains('<') {
            true if SHARED.contains(&tail(head)) => true,
            // Who has one can only have its `write_str` run, which is checked on its own. To make
            // one that leads to a field is a call that is not modelled.
            true if std_path(head) == Some("fmt::Formatter") => true,
            // It has a `str` or a slice, or the `String` or the `Vec` that is made of one. What is
            // made of another type is said by that.
            true if std_path(head) == Some("borrow::Cow") => {
                let of: Vec<Ty> = type_args(name);
                matches!(of.as_slice(), [of] if match self.cx.layouts.shape(of) {
                    Shape::Str => true,
                    Shape::Slice(elem) => through(&elem),
                    _ => false,
                })
            }
            true => OVER.contains(&tail(head)) && type_args(name).iter().all(through),
            false => !name.contains(' '),
        }
    }

    /// Whether the function, or a closure in it, has something with an invariant in its hands.
    fn handles_one(&self) -> bool {
        let Some(f) = self.root.f else { return false };
        let mut all = self.env.closures_in(f).chain([f]).flat_map(|f| f.locals.values());
        all.any(|ty| self.cx.layouts.owes_invariant(ty))
    }

    /// Look at each element, or at any one where there are many.
    fn look_in_row(&self, w: &mut Walk<'_>, s: &Seq, elem: &Ty, way: Way) {
        let len = self.cx.settled(s.len);
        if let Some(n) = constant(len).filter(|n| *n <= MAX_EACH) {
            for k in 0..n {
                let v = self.cx.element(s, Index::At(k));
                self.look(w, k as usize, &v, elem, way);
            }
            return;
        }
        let path = w.path.clone();
        let k = *w.any.entry(path).or_insert_with(|| self.cx.hidden(USIZE_WIDTH));
        let v = self.cx.element(s, Index::of(k));
        let way = Way { when: smt::and(way.when, smt::ult(k, len)), ..way };
        self.look(w, 0, &v, elem, way);
    }
}
