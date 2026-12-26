//! Which functions the pointer in a `static` can lead to.
//!
//! A program that picks its code when it runs for the first time keeps a pointer to what it
//! picked: `static FN: AtomicPtr<()> = AtomicPtr::new(detect as *mut ())`. A pointer that is
//! read there can be the one it began with, and whatever a body of the crate stores, as nobody
//! else can name a `static` without a `pub`. So each body that has a store in it is run by
//! itself, for all that it can be given, to see which function that is and what the processor
//! has where the store is reached. It has nothing less later on.
//!
//! Where one body does anything else with the `static`, or what it stores is not a function by
//! its name, nothing is said of it.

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
use crate::mir::link::{Held, Linked};
use crate::mir::parse::path::{is_path_suffix, tail};
use crate::mir::parse::{Callee, Const, ConstItem, MirFn, Operand, Place, Proj};
use crate::mir::parse::{Rvalue, Stmt, Term, Ty};
use crate::mir::spec::krate::{Item, Scope, Sight};
use crate::smt;
use std::collections::{BTreeMap, BTreeSet};

/// What a body stored: the name of a function, and what the processor has there of all that it
/// asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Stored {
    f: Option<String>,
    has: BTreeSet<String>,
}

/// What could lead to a `static` without naming it as Rust does.
const BEHIND_ITS_BACK: [&str; 4] = ["no_mangle", "export_name", "asm!", "static mut"];

/// The functions that each `static` can lead to which holds a pointer, by its name.
pub(crate) fn find_held(
    env: &Linked<'_>,
    options: &dyn Fn() -> RunOptions,
) -> BTreeMap<String, Vec<Held>> {
    let layouts = Layouts::new(&env.specs.krate);
    let mut out = BTreeMap::new();
    for (number, item) in env.prog.statics.iter().enumerate() {
        let ConstItem::Body(f) = &item.item else { continue };
        let of_a_pointer = matches!(layouts.atomic(&f.ret_ty), Some(Ty::Ptr { .. }));
        if !of_a_pointer || !is_ours_alone(env, &item.name) {
            continue;
        }
        let all = Uses { env, layouts: &layouts, of: f, number }.functions(options);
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
    fn functions(&self, options: &dyn Fn() -> RunOptions) -> Option<Vec<Held>> {
        let env = self.env;
        let mut constants = env.prog.consts.iter().filter_map(|c| match &c.item {
            ConstItem::Value(c) => Some(c),
            ConstItem::Body(_) => None,
        });
        if constants.any(|c| self.is_it(c) != Some(false)) {
            return None;
        }
        let mut found = vec![smt::with_fresh(|| self.first(options()))?];
        for (n, f) in env.bodies() {
            if !self.stores(f)? {
                continue;
            }
            // What the parameters stand for can decide what is stored.
            let subject = Subject::of(env, n);
            if !subject.params.is_empty() {
                return None;
            }
            let mode = Mode { watches: Some(self.number), ..Mode::default() };
            let run = || run_fn(env, &subject, None, options(), mode);
            let report = smt::with_fresh(run).ok()?;
            if !report.unknown_paths.is_empty() {
                return None;
            }
            for Stored { f, has } in report.stored {
                let f = f?;
                match found.iter_mut().find(|(g, _)| *g == f) {
                    Some((_, known)) => known.retain(|x| has.contains(x)),
                    None => found.push((f, has)),
                }
            }
        }
        let held = |(f, has): (String, BTreeSet<String>)| {
            let ty = self.pointer_to(&f)?;
            Some(Held { f, ty, has: has.into_iter().collect() })
        };
        found.into_iter().map(held).collect()
    }

    /// The function that is there before anything is stored.
    fn first(&self, options: RunOptions) -> Option<(String, BTreeSet<String>)> {
        let cx = Symbols::new(Layouts::new(&self.env.specs.krate), 1);
        let root = Root::new(None, Default::default(), Memory::default());
        let mut m = Machine::new(self.env, &cx, root, options.clock, options.overflow_checks);
        let (v, _) = m.run_constant(self.env.at(self.env.number_of_static(self.number)))?;
        let Value::Record(_, parts) = v else { return None };
        match parts.as_slice() {
            [Value::Fn(name)] => Some((name.to_string(), BTreeSet::new())),
            _ => None,
        }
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
    /// The `load` and the `store` of a pointer in a `static`.
    pub(crate) fn held_pointer(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: &Target,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        let name = match at {
            Target::At(Loc { slot, path, .. }) if path.is_empty() => {
                self.statics.get(slot).cloned()
            }
            _ => None,
        };
        let stored = c.method() == "store";
        if stored {
            let watched = self.mode.watches.map(|n| &self.env.prog.statics[n].name);
            // What a function stores that is called on the way is found where that is run.
            if watched.is_some() && watched == name.as_ref() && self.trace.len() == 1 {
                let f = match self.cx.force(&c.arg(1)) {
                    Value::Fn(f) => Some(f.to_string()),
                    _ => None,
                };
                let has = f.as_ref().map_or(BTreeSet::new(), |f| self.has_for(&st, f));
                self.report.stored.push(Stored { f, has });
                return Ok(Vec::new());
            }
            self.at_start = false;
            return Ok(vec![(st, Value::unit())]);
        }
        let held = name.as_ref().and_then(|name| self.env.held.get()?.get(name));
        let (Some(name), Some(held)) = (name, held) else {
            return Err(c.refuse("of a pointer, and nothing here says what it can lead to"));
        };
        let which = self.cx.hidden(16);
        if self.at_start {
            let other = smt::and(st.path, smt::not(smt::eq_const(which, 0)));
            self.unsaid.push((other, format!("what `{name}` has by then")));
        }
        let mut out = Vec::new();
        for (i, one) in held.iter().enumerate() {
            let mut st = st.clone();
            st.assume(smt::eq_const(which, i as u128));
            for feature in &one.has {
                let Value::Bool(there) = self.is_detected(feature) else { continue };
                st.assume(there);
            }
            out.push((st, Value::Fn(one.f.as_str().into())));
        }
        st.absorb(self.cx);
        Ok(out)
    }
}
