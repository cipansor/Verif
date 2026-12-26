//! What there can be in a `static` that only the crate itself writes to.
//!
//! A program that picks its code when it runs for the first time keeps a pointer to what it
//! picked, `static FN: AtomicPtr<()> = AtomicPtr::new(detect as *mut ())`, or a number for it.
//! What is read there can be what it began with, and whatever a body of the crate stores, as
//! nobody else can name a `static` without a `pub`. So each body that has a store in it is run
//! by itself, for all that it can be given, to see which function or number that is and what the
//! processor has where the store is reached. It has nothing less later on.
//!
//! Where one body does anything else with the `static`, or what it stores is not a function by
//! its name or one number on each path, nothing is said of it.

use crate::mir::exec::attempts::Mode;
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::cfg::successors;
use crate::mir::exec::closed::Subject;
use crate::mir::exec::layout::Layouts;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::models::StdCall;
use crate::mir::exec::root::{Root, RunOptions, run_fn};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Loc, Target, Value};
use crate::mir::link::{Held, Linked, What};
use crate::mir::parse::path::{is_path_suffix, tail};
use crate::mir::parse::{Callee, Const, ConstItem, MirFn, Operand, Place, Proj};
use crate::mir::parse::{Rvalue, Stmt, Term, Ty};
use crate::mir::spec::krate::{Item, Scope, Sight};
use crate::smt::{self, Pred};
use std::collections::{BTreeMap, BTreeSet};

/// What a body stored, and what the processor certainly has there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Stored {
    what: Option<Put>,
    has: BTreeSet<String>,
}

/// A function by its name, or a number.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Put {
    Function(String),
    Number(u128),
}

/// How much there can be in one `static`. A counter that is stored round by round has more.
const MOST: usize = 16;

/// What could lead to a `static` without naming it as Rust does.
const BEHIND_ITS_BACK: [&str; 4] = ["no_mangle", "export_name", "asm!", "static mut"];

/// All that there can be in each `static` that only the crate writes to, by its name. The time is
/// for all of them together.
pub(crate) fn find_held(env: &Linked<'_>, options: RunOptions) -> BTreeMap<String, Vec<Held>> {
    let layouts = Layouts::new(&env.specs.krate);
    let mut out = BTreeMap::new();
    for (number, item) in env.prog.statics.iter().enumerate() {
        let ConstItem::Body(f) = &item.item else { continue };
        let is_atomic = layouts.atomic(&f.ret_ty).is_some();
        if !is_atomic || !is_ours_alone(env, &item.name) {
            continue;
        }
        let all = Uses { env, layouts: &layouts, of: f, number }.all(options);
        out.extend(all.map(|all| (item.name.clone(), all)));
    }
    out
}

/// Whether only the bodies that are in the dump can get at a `static`.
fn is_ours_alone(env: &Linked<'_>, name: &str) -> bool {
    let krate = &env.specs.krate;
    let last = tail(name);
    // The dump prints the end of a path.
    let is_in = |s: &&Scope| match s.path.as_str() {
        "" => name == last,
        within => {
            is_path_suffix(&format!("{within}::{last}"), name)
                || format!("{within}::{last}") == name
        }
    };
    let named = krate.scopes.iter().filter(is_in).filter_map(|s| s.names.get(last)).flatten();
    let mut alike = named.filter(|n| matches!(n.item, Item::Static)).peekable();
    // One that a macro makes which was not expanded has a body of its own.
    let bodies = env.prog.statics.iter().filter(|s| s.name == name).count();
    bodies == 1
        && alike.peek().is_some()
        && alike.all(|n| n.sight != Sight::Everyone)
        && !krate.not_seen.files
        && !BEHIND_ITS_BACK.iter().any(|w| krate.text.contains(w))
        && env.prog.unread.is_empty()
}

/// What the bodies of a crate do with one `static`.
struct Uses<'e, 'a> {
    env: &'e Linked<'a>,
    layouts: &'e Layouts<'a>,
    of: &'e MirFn,
    number: usize,
}

impl Uses<'_, '_> {
    fn all(&self, options: RunOptions) -> Option<Vec<Held>> {
        let env = self.env;
        let mut constants = env.prog.consts.iter().filter_map(|c| match &c.item {
            ConstItem::Value(c) => Some(c),
            ConstItem::Body(_) => None,
        });
        if constants.any(|c| self.is_it(c) != Some(false)) {
            return None;
        }
        let mut storing = Vec::new();
        for (n, f) in env.bodies() {
            if self.stores(f)? {
                storing.push(n);
            }
        }
        let mut found = vec![smt::with_fresh(|| self.first(options))?];
        for n in storing {
            // What the parameters stand for can decide what is stored.
            let subject = Subject::of(env, n);
            if !subject.params.is_empty() {
                return None;
            }
            let mode = Mode { watches: Some(self.number), ..Mode::default() };
            let run = || run_fn(env, &subject, None, options, mode);
            let report = smt::with_fresh(run).ok()?;
            if !report.unknown_paths.is_empty() {
                return None;
            }
            for Stored { what, has } in report.stored {
                let what = what?;
                match found.iter_mut().find(|(known, _)| *known == what) {
                    Some((_, known)) => known.retain(|x| has.contains(x)),
                    None => found.push((what, has)),
                }
            }
            if found.len() > MOST {
                return None;
            }
        }
        let held = |(what, has): (Put, BTreeSet<String>)| {
            let what = match what {
                Put::Function(f) => What::Function(f.clone(), self.pointer_to(&f)?),
                Put::Number(n) => What::Number(n),
            };
            Some(Held { what, has: has.into_iter().collect() })
        };
        found.into_iter().map(held).collect()
    }

    /// What is there before anything is stored.
    fn first(&self, options: RunOptions) -> Option<(Put, BTreeSet<String>)> {
        let cx = Symbols::new(Layouts::new(&self.env.specs.krate), 1);
        let root = Root::new(None, Default::default(), Memory::default());
        let mut m = Machine::new(self.env, &cx, root, options.clock, options.overflow_checks);
        let (v, _) = m.run_constant(self.env.at(self.env.number_of_static(self.number)))?;
        let Value::Record(_, parts) = v else { return None };
        let [v] = parts.as_slice() else { return None };
        Some((m.put(v)?, BTreeSet::new()))
    }

    /// The type of the pointers that are made of a function, where they are all of one.
    fn pointer_to(&self, name: &str) -> Option<Ty> {
        let is = |f: &str| f == name || self.env.name_of_path(f).is_some_and(|f| f == name);
        let made = |s: &Stmt| match s {
            Stmt::Assign(_, Rvalue::Cast(Operand::Const(Const::Other(f)), ty, kind))
                if kind.contains("ReifyFnPointer") && is(f) =>
            {
                Some(ty.clone())
            }
            _ => None,
        };
        let stmts = self.env.bodies().flat_map(|(_, f)| &f.blocks).flat_map(|b| &b.stmts);
        let mut all = stmts.filter_map(made);
        let first = all.next()?;
        all.all(|ty| ty == first).then_some(first)
    }

    /// Whether a constant is the address of the `static`. `None` where that is not known.
    fn is_it(&self, c: &Const) -> Option<bool> {
        let Const::Other(text) = c else { return Some(false) };
        if !text.starts_with("{alloc") && !text.contains("<static(") {
            return Some(false);
        }
        Some(std::ptr::eq(self.env.prog.static_at(text)?, self.of))
    }

    /// Whether a body stores something there, once and without coming by again. `None` where it
    /// does anything else than that and to load what is there.
    fn stores(&self, f: &MirFn) -> Option<bool> {
        // The locals that have its address.
        let mut has = BTreeSet::new();
        let plain = |p: &Place| p.proj.is_empty().then_some(p.local);
        loop {
            let before = has.len();
            for s in f.blocks.iter().flat_map(|b| &b.stmts) {
                let Stmt::Assign(to, v) = s else { continue };
                let is_one = match v {
                    Rvalue::Use(Operand::Const(c)) => self.is_it(c)?,
                    Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
                        plain(p).is_some_and(|l| has.contains(&l))
                    }
                    Rvalue::Ref(p) => p.proj == [Proj::Deref] && has.contains(&p.local),
                    _ => false,
                };
                if is_one {
                    has.insert(plain(to)?);
                }
            }
            if has.len() == before {
                break;
            }
        }
        // It goes back to who called.
        if has.contains(&0) {
            return None;
        }
        let is_one = |o: &Operand| match o {
            Operand::Const(c) => self.is_it(c),
            Operand::Copy(p) | Operand::Move(p) => Some(has.contains(&p.local)),
        };
        let names = |p: &&Place| has.contains(&p.local);
        // What was not read can be anything, where the address is at hand or in it.
        let hides = |text: &str| {
            let said = ["{alloc", "<static("].iter().any(|w| text.contains(w));
            said || !has.is_empty() && !matches!(text.trim_end_matches(';'), "" | "resume")
        };
        let mut stores = None;
        for b in &f.blocks {
            for s in &b.stmts {
                let (operands, text) = match s {
                    // Its address again, as it was found above.
                    Stmt::Assign(_, Rvalue::Use(o)) if is_one(o)? => continue,
                    Stmt::Assign(_, Rvalue::Ref(p)) if names(&p) && p.proj == [Proj::Deref] => {
                        continue;
                    }
                    Stmt::Assign(_, Rvalue::Unknown(text)) | Stmt::Unknown(text) => {
                        (Vec::new(), text.as_str())
                    }
                    Stmt::Assign(_, v) => (v.operands(), ""),
                    _ => (Vec::new(), ""),
                };
                for o in operands {
                    if is_one(o)? {
                        return None;
                    }
                }
                if hides(text) || s.places().iter().any(names) {
                    return None;
                }
            }
            let (callee, args) = match &b.term {
                Term::Unknown(text) if hides(text) => return None,
                Term::Call { callee: Callee::Name(name), args, .. } => (Some(name), &args[..]),
                Term::Call { args, .. } => (None, &args[..]),
                _ => (None, &[][..]),
            };
            let given = args.iter().map(is_one).collect::<Option<Vec<bool>>>()?;
            let does = match given.iter().position(|is| *is) {
                None => None,
                Some(0) if !given[1..].contains(&true) => Some(self.does(callee?)?),
                Some(_) => return None,
            };
            let named = b.term.places().iter().filter(|p| names(p)).count();
            if named > usize::from(does.is_some()) {
                return None;
            }
            if does == Some(Does::Store) && stores.replace(b.id).is_some() {
                return None;
            }
        }
        match stores {
            Some(b) if comes_back(f, b) => None,
            stores => Some(stores.is_some()),
        }
    }

    fn does(&self, name: &str) -> Option<Does> {
        let path = CalleeName::parse(name);
        self.layouts.atomic(path.self_ty.as_ref()?)?;
        match path.method.as_str() {
            "load" => Some(Does::Load),
            "store" => Some(Does::Store),
            _ => None,
        }
    }
}

/// What a method does to an atomic.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Does {
    Load,
    Store,
}

/// Whether a block can be run again after it was.
fn comes_back(f: &MirFn, block: usize) -> bool {
    let next = |b: usize| f.block(b).map_or(Vec::new(), |b| successors(&b.term));
    let (mut left, mut seen) = (next(block), BTreeSet::new());
    while let Some(b) = left.pop() {
        if b == block {
            return true;
        }
        if seen.insert(b) {
            left.extend(next(b));
        }
    }
    false
}

impl Machine<'_, '_> {
    /// A function or a number that is certain here.
    fn put(&self, v: &Value) -> Option<Put> {
        match self.cx.force(v) {
            Value::Fn(f) => Some(Put::Function(f.to_string())),
            Value::Word(v, _) => smt::const_of(self.cx.settled(v)).map(Put::Number),
            Value::Bool(p) => {
                let bit = smt::ite(p, smt::word(1, 1), smt::word(0, 1));
                smt::const_of(self.cx.settled(bit)).map(Put::Number)
            }
            _ => None,
        }
    }

    /// The name of the `static` that a reference certainly leads to.
    fn static_at(&self, at: &Target) -> Option<String> {
        match at {
            Target::At(Loc { slot, path, .. }) if path.is_empty() => {
                self.statics.get(slot).cloned()
            }
            _ => None,
        }
    }

    /// Whether something is stored in the `static` that is watched, with which the path ends.
    pub(crate) fn is_watched(&mut self, st: &State, c: &StdCall<'_>, at: &Target) -> bool {
        let watched = self.mode.watches.map(|n| &self.env.prog.statics[n].name);
        // What a function stores that is called on the way is found where that is run.
        let here = watched.is_some() && self.trace.len() == 1;
        if c.method() != "store" || !here || watched != self.static_at(at).as_ref() {
            return false;
        }
        let what = self.put(&c.arg(1));
        let has = match &what {
            Some(Put::Function(f)) => self.has_for(st, f),
            Some(Put::Number(_)) => self.has_found(st),
            None => BTreeSet::new(),
        };
        self.report.stored.push(Stored { what, has });
        true
    }

    /// What there can be in the `static` that a reference leads to.
    fn held_at(&self, at: &Target) -> Option<(String, Vec<Held>)> {
        let name = self.static_at(at)?;
        let held = self.env.held.get()?.get(&name)?.clone();
        Some((name, held))
    }

    /// Assume that something is there only on a processor that has what it was stored for.
    fn assume_has(&self, st: &mut State, when: Pred, one: &Held) {
        for feature in &one.has {
            let Value::Bool(there) = self.is_detected(feature) else { continue };
            st.assume(smt::implies(when, there));
        }
    }

    /// Assume that a number which was read in a `static` is one that can be there.
    pub(crate) fn assume_held(&self, st: &mut State, at: &Target, now: &Value) {
        let Some((_, held)) = self.held_at(at) else { return };
        let mut any = smt::truth(false);
        for one in &held {
            let is = match (&one.what, self.cx.force(now)) {
                (What::Number(n), Value::Word(v, _)) => smt::eq_const(v, *n),
                (What::Number(n), Value::Bool(p)) => smt::iff(p, smt::truth(*n == 1)),
                _ => return,
            };
            self.assume_has(st, is, one);
            any = smt::or(any, is);
        }
        st.assume(any);
    }

    /// The `load` and the `store` of a pointer in a `static`.
    pub(crate) fn held_pointer(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: &Target,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        if c.method() == "store" {
            self.at_start = false;
            return Ok(vec![(st, Value::unit())]);
        }
        let Some((name, held)) = self.held_at(at) else {
            return Err(c.refuse("of a pointer, and nothing here says what it can lead to"));
        };
        let which = self.cx.hidden(16);
        if self.at_start {
            let other = smt::and(st.path, smt::not(smt::eq_const(which, 0)));
            self.unsaid.push((other, format!("what `{name}` has by then")));
        }
        let mut out = Vec::new();
        for (i, one) in held.iter().enumerate() {
            let What::Function(f, _) = &one.what else {
                return Err(c.refuse("of a pointer that is a number"));
            };
            let mut st = st.clone();
            st.assume(smt::eq_const(which, i as u128));
            self.assume_has(&mut st, smt::truth(true), one);
            out.push((st, Value::Fn(f.as_str().into())));
        }
        st.absorb(self.cx);
        Ok(out)
    }
}
