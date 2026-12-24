//! Proving a loop by its invariant instead of running it.
//!
//! The invariant is shown to hold on entry. Then one arbitrary iteration is run from
//! a state where everything the loop can change is arbitrary and only the invariant
//! is known, and the invariant is shown to hold again at its end. What leaves the
//! loop leaves it from that same arbitrary state, so it stands for every iteration.
//!
//! What the loop can change is found by running it: any place whose value after an
//! iteration is not the one it started with is made arbitrary too, and the iteration
//! is run again, until no other place changes. A write reaches memory the same way
//! whether an assignment, a callee, a closure or `Vec::push` made it, so none can be
//! missed by not being listed here.

use crate::mir::contract::{Clause, Measure, Truth};
use crate::mir::exec::budget::path_budget;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::obligation::ObligationKind;
use crate::mir::exec::root::{Names, Promises};
use crate::mir::exec::state::{Flow, Frame, Region, State};
use crate::mir::exec::value::{Iter, Loc, Slot, Step, Target, Value};
use crate::mir::parse::{At, Int, LocalIdx, MirFn, Operand, Stmt, Term};
use crate::mir::spec::FnContract;
use crate::mir::spec::krate::{Generic, LoopDef, ScopeId, SourceFn};
use crate::smt::{self, Pred, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// How often an iteration is run again because it changed one more place.
const MAX_ROUNDS: usize = 16;

/// What each variable in sight stands for: `None` when that is nothing known here.
type Visible = BTreeMap<String, Option<Operand>>;

/// What the source says of one loop.
#[derive(Debug)]
pub(crate) struct LoopContract {
    /// What holds at its head. Empty for a loop that is run instead.
    pub(crate) invariants: Vec<Clause>,
    variant: Option<Clause>,
    /// How many times to go round it when it is run.
    pub(crate) unwind: Option<u32>,
    /// The constants the clauses name.
    consts: BTreeMap<String, Value>,
    /// The variables that can be named above the loop. `None` when the dump has no scopes.
    names: Option<Visible>,
    /// For a `for` loop over a range or an `enumerate()`: what its variable is called, and
    /// the iterator that it comes from.
    counter: Option<(String, LocalIdx)>,
}

/// The loops of a body that have a contract, by header.
pub(crate) type LoopContracts = BTreeMap<usize, Rc<LoopContract>>;

/// The loops of a body that have a contract, and what `old(..)` reads in them.
#[derive(Debug, Default)]
pub(crate) struct Loops {
    pub(crate) contracts: LoopContracts,
    /// The arguments by name, and the memory, when the body was entered.
    pub(crate) args: BTreeMap<String, Value>,
    pub(crate) entry: Memory,
}

/// True when making `outer` arbitrary makes `inner` arbitrary.
fn covers(outer: &Loc, inner: &Loc) -> bool {
    outer.slot == inner.slot && inner.path.starts_with(&outer.path)
}

fn add(places: &mut Vec<Loc>, new: Loc) {
    if !places.iter().any(|p| covers(p, &new)) {
        places.retain(|p| !covers(&new, p));
        places.push(new);
    }
}

impl<'a> Machine<'_, 'a> {
    /// The contracts of the loops in a body: what is written over each loop, and the
    /// `invariant:` of the function, which is about its first one.
    ///
    /// A contract whose loop is not certain is an error. Left out, it would read as one
    /// that was checked.
    pub(crate) fn loop_contracts(
        &mut self,
        frame: &Frame<'a>,
        own: Option<(&Promises, &SourceFn)>,
    ) -> Result<LoopContracts, String> {
        let mut out = LoopContracts::new();
        let headers = frame.cfg.headers();
        let source = self.env.origin(frame.f).and_then(|i| self.env.source(i));
        for (s, l) in source.iter().flat_map(|s| s.loops.iter().map(move |l| (s, l))) {
            let refused =
                |why: &str| format!("the contract over the loop at line {}: {why}", l.at.pos.line);
            if let Some((line, text)) = l.contract.unknown.first() {
                return Err(format!("line {line}: {text}"));
            }
            let mut hits = headers.iter().filter(|h| {
                let blocks = frame.cfg.body(**h).filter_map(|b| frame.f.block(b));
                self.env.make_up(blocks.flat_map(|b| b.at.iter().copied()), s, l)
            });
            let (Some(&header), None) = (hits.next(), hits.next()) else {
                return Err(refused(
                    "the compiled function has no loop that is certainly this one (it may never \
                     repeat, be in a closure, or come from a macro)",
                ));
            };
            let promises = Promises::read(&l.contract).map_err(|e| refused(&e))?;
            if !promises.invariants.is_empty() && promises.unwind.is_some() {
                return Err(refused("a loop with an `invariant:` is not unwound"));
            }
            let c = self.loop_contract(frame, promises, (l.scope, &[]), header, Some(l))?;
            if out.insert(header, c).is_some() {
                return Err(refused("another contract is about the same loop"));
            }
        }
        if let Some((promises, s)) = own.filter(|(p, _)| !p.invariants.is_empty()) {
            let Some(&header) = headers.first() else {
                return Err(
                    "an `invariant:` was declared but no loop was found to attach it to".into()
                );
            };
            let place = (s.scope, s.generics.as_slice());
            let c = self.loop_contract(frame, promises.clone(), place, header, None)?;
            if out.insert(header, c).is_some() {
                return Err("both the function and its first loop have an `invariant:`".into());
            }
        }
        for n in out.values().filter_map(|c| c.unwind) {
            self.block_budget = self.block_budget.max(path_budget(Some(n)));
        }
        Ok(out)
    }

    fn loop_contract(
        &mut self,
        frame: &Frame<'a>,
        p: Promises,
        place: (ScopeId, &[Generic]),
        header: usize,
        written: Option<&LoopDef>,
    ) -> Result<Rc<LoopContract>, String> {
        let clauses: Vec<&Clause> = p.invariants.iter().chain(&p.variant).collect();
        let f = frame.f;
        let bound = f.debug_bindings.iter().map(|b| &b.name);
        let known: BTreeSet<String> = f.local_names.values().chain(bound).cloned().collect();
        let consts = self.contract_consts(&clauses, &known, place, frame.call == 0)?;
        let Promises { invariants, variant, unwind, .. } = p;
        let (names, counter) = self.names_at(frame, header, written);
        Ok(Rc::new(LoopContract { invariants, variant, unwind, consts, names, counter }))
    }

    /// The variables that a contract over a loop can name, and the variable of a `for`.
    fn names_at(
        &self,
        frame: &Frame<'a>,
        header: usize,
        written: Option<&LoopDef>,
    ) -> (Option<Visible>, Option<(String, LocalIdx)>) {
        let f = frame.f;
        let blocks = frame.cfg.body(header).filter_map(|b| f.block(b));
        let scopes = blocks.flat_map(|b| b.at.iter()).filter(|at| at.line > 0).map(|at| at.scope);
        // The innermost scope around all of the loop.
        let common = scopes.map(|s| f.scopes_around(s)).reduce(|a, b| {
            let first = a.iter().position(|s| b.contains(s)).unwrap_or(a.len());
            a[first..].to_vec()
        });
        let Some(around) = common else { return (None, None) };
        let inside = |at: At| written.is_some_and(|l| self.env.within(at, l));
        let mut names = Visible::new();
        let mut iter = None;
        // From the outermost in, so that a name hides what it hides in the source.
        for b in
            around.iter().rev().flat_map(|s| f.debug_bindings.iter().filter(|b| b.at.scope == *s))
        {
            if inside(b.at) {
                let local = b.value.as_ref().and_then(Operand::as_local);
                iter = local.filter(|_| b.name == "iter").or(iter);
                continue;
            }
            names.insert(b.name.clone(), b.value.clone());
        }
        let counter = written.and_then(|l| l.counter.clone()).zip(iter);
        (Some(names), counter)
    }

    /// The contracts of the loops in a function that is run where it is called.
    pub(crate) fn callee_loops(&mut self, frame: &Frame<'a>) -> Result<LoopContracts, String> {
        if frame.cfg.headers().is_empty() || self.exact {
            return Ok(LoopContracts::new());
        }
        let key: *const MirFn = frame.f;
        if let Some(known) = self.called_loops.get(&key) {
            return Ok(known.clone());
        }
        let source = self.env.origin(frame.f).and_then(|i| self.env.source(i));
        let own = source.and_then(|s| Some((s.contract.as_ref()?, s)));
        let own = own.filter(|(c, _)| !c.invariants.is_empty());
        let own = own.map(|(c, s)| {
            let (invariants, variant) = (c.invariants.clone(), c.variant.clone());
            Promises::read(&FnContract { invariants, variant, ..FnContract::default() })
                .map(|p| (p, s))
        });
        let out = own
            .transpose()
            .and_then(|own| self.loop_contracts(frame, own.as_ref().map(|(p, s)| (p, *s))));
        let out = out.map_err(|e| format!("call to `{}`: {e}", frame.f.name))?;
        self.called_loops.insert(key, out.clone());
        Ok(out)
    }

    pub(crate) fn cut_loop(
        &mut self,
        frame: &Frame<'a>,
        header: usize,
        contract: &LoopContract,
        flow: Flow,
        region: &mut Region,
    ) {
        if let Err(why) = self.try_cut(frame, header, contract, flow, region) {
            self.unknown(why);
        }
    }

    fn try_cut(
        &mut self,
        frame: &Frame<'a>,
        header: usize,
        contract: &LoopContract,
        flow: Flow,
        region: &mut Region,
    ) -> Result<(), String> {
        let here = self.trace.clone();
        let before = flow.state.clone();
        let iter = contract.counter.as_ref().map(|(_, iter)| frame.local(*iter));
        let start = iter.map(|iter| before.mem.read(self.cx, &iter));
        let start = start.as_ref();
        let kind = ObligationKind::LoopInvariantInit;
        self.invariant_holds(kind, frame, contract, start, before.clone())?;

        let mut changed = self.assigned_in(frame, header, &before);
        // Those that are another value afterwards, and not only the same one changed.
        let mut replaced: Vec<Loc> = Vec::new();
        let mut freed: Vec<Slot> = Vec::new();
        let marks = (self.report.obligations.len(), self.report.unknown_paths.len());
        for _ in 0..MAX_ROUNDS {
            self.report.obligations.truncate(marks.0);
            self.report.unknown_paths.truncate(marks.1);
            let mut head = flow.state.clone();
            for slot in &freed {
                head.mem.forget_heap(*slot);
            }
            for loc in &changed {
                let now = head.mem.held(self.cx, loc);
                let of_iter = |(_, iter): &&(String, _)| loc.slot == frame.local(*iter).slot;
                let label = match contract.counter.as_ref().filter(of_iter) {
                    Some((name, _)) if frame.call == 0 => name.clone(),
                    _ => self.place_name(frame, loc),
                };
                // What it owns can be somewhere else by then, or freed.
                let any = head.mem.whole(self.cx, &now);
                head.mem.free(self.cx, &now, false);
                let any = self.cx.havoc(&any, &label, replaced.contains(loc));
                if head.mem.write(self.cx, loc, any, || Value::Unknown).is_err() {
                    return Err(format!("`{label}` changes in the loop and cannot be followed"));
                }
            }
            for loc in &changed {
                let any = head.mem.held(self.cx, loc);
                head.assume(self.cx.bounded(&head.mem, &any));
            }
            head.absorb(self.cx);
            for (_, holds) in self.invariant(frame, contract, start, &mut head)? {
                head.assume(holds.yes);
            }
            let measure = self.loop_measure(frame, contract, &mut head)?;

            let first = Flow {
                block: header,
                state: head.clone(),
                at: flow.at,
                trips: flow.trips.clone(),
                unchecked: true,
            };
            let mut inner = Region { work: vec![first], within: Some(header), ..Region::default() };
            self.run(frame, &mut inner);
            if self.out_of_budget() {
                return Ok(());
            }
            let mut settled = true;
            for st in &inner.came_back {
                let gone: Vec<Slot> =
                    head.mem.heap().filter(|s| st.mem.is_freed(*s).is_some()).collect();
                settled &= gone.is_empty();
                freed.extend(gone);
                for loc in st.mem.changes_since(self.cx, &head.mem) {
                    if !changed.iter().any(|p| covers(p, &loc)) {
                        add(&mut changed, whole_elements(loc));
                        settled = false;
                    }
                }
                for loc in &changed {
                    let any = head.mem.read(self.cx, loc);
                    let now = st.mem.whole(self.cx, &st.mem.held(self.cx, loc));
                    if !replaced.contains(loc) && !self.cx.stands_for(&any, &now) {
                        replaced.push(loc.clone());
                        settled = false;
                    }
                }
            }
            if !settled {
                continue;
            }
            self.trace.clone_from(&here);
            for st in inner.came_back {
                self.iteration_ends(frame, contract, start, st, measure)?;
            }
            for st in inner.returned {
                self.returned(st);
            }
            for flow in inner.left.into_iter().rev() {
                self.enter(frame, header, flow.block, flow, region);
            }
            return Ok(());
        }
        self.report.obligations.truncate(marks.0);
        self.report.unknown_paths.truncate(marks.1);
        Err("what the loop changes could not be settled".into())
    }

    /// At the end of an iteration: the invariant holds again, and the measure went
    /// down.
    fn iteration_ends(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        start: Option<&Value>,
        mut st: State,
        measure: Option<Measure>,
    ) -> Result<(), String> {
        let kind = ObligationKind::LoopInvariantPreserve;
        self.invariant_holds(kind, frame, contract, start, st.clone())?;
        let Some(before) = measure else { return Ok(()) };
        let Some(after) = self.loop_measure(frame, contract, &mut st)? else {
            return Ok(());
        };
        let less = before
            .is_more_than(after)
            .ok_or("the loop `variant:` measure changed type across an iteration")?;
        let verdict = self.prove(st.path, less);
        self.oblige(ObligationKind::LoopVariant, verdict);
        Ok(())
    }

    /// Check each clause of an invariant in a state.
    fn invariant_holds(
        &mut self,
        kind: ObligationKind,
        frame: &Frame<'a>,
        contract: &LoopContract,
        start: Option<&Value>,
        mut st: State,
    ) -> Result<(), String> {
        for (clause, holds) in self.invariant(frame, contract, start, &mut st)? {
            self.oblige_clause(kind.clone(), clause, st.path, holds);
        }
        Ok(())
    }

    /// When each clause of an invariant is true in a state.
    fn invariant(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        start: Option<&Value>,
        st: &mut State,
    ) -> Result<Vec<(String, Truth)>, String> {
        let progress = self.progress(frame, contract, start, st);
        let (values, unclear) = self.variables(frame, contract, st, progress);
        let entry = Some((&frame.loops.args, &frame.loops.entry));
        let names = Names { values: &values, unclear: &unclear, consts: &contract.consts, entry };
        let clauses = self
            .each_clause(&contract.invariants, names, &st.mem, None)
            .map_err(|e| format!("unreadable `invariant`: {e}"))?;
        st.absorb(self.cx);
        let known = smt::and(st.path, progress);
        let mut out = Vec::new();
        if smt::truth_of(progress) != Some(true) {
            out.push(("the loop's own progress".to_string(), Truth::is(progress)));
        }
        for (clause, truth, needs) in clauses {
            self.meaningful(known, &needs)?;
            out.push((clause, truth));
        }
        Ok(out)
    }

    fn loop_measure(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        st: &mut State,
    ) -> Result<Option<Measure>, String> {
        let Some(clause) = &contract.variant else { return Ok(None) };
        let (values, unclear) = self.variables(frame, contract, st, smt::truth(true));
        let entry = Some((&frame.loops.args, &frame.loops.entry));
        let names = Names { values: &values, unclear: &unclear, consts: &contract.consts, entry };
        let (measure, needs) = self
            .scope(names, &st.mem, None)
            .measure(&clause.expr)
            .map_err(|e| format!("unreadable `variant`: {}", clause.blame(e)))?;
        st.absorb(self.cx);
        self.meaningful(st.path, &needs)?;
        Ok(Some(measure))
    }

    /// The variables that hold a value here, by source name, and the names that stand for
    /// none, with the reason. `also` is known on this path besides its own condition.
    fn variables(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        st: &mut State,
        also: Pred,
    ) -> (BTreeMap<String, Value>, BTreeMap<String, String>) {
        const TWO: &str = "stands for more than one variable here";
        let mut values = BTreeMap::new();
        let mut unclear = BTreeMap::new();
        let f = frame.f;
        // Without scopes, every name of the body is as good as another.
        let all = || f.debug_bindings.iter().map(|b| (b.name.clone(), b.value.clone())).collect();
        let named: Vec<(String, Option<Operand>)> = match &contract.names {
            Some(names) => names.iter().map(|(n, v)| (n.clone(), v.clone())).collect(),
            None => all(),
        };
        let mut seen: BTreeMap<String, Option<Operand>> = BTreeMap::new();
        for (name, value) in named {
            let here = match &value {
                Some(Operand::Copy(p) | Operand::Move(p)) => {
                    st.mem.holds(&frame.local(p.local).slot)
                }
                _ => true,
            };
            if !here || seen.get(&name) == Some(&value) {
                continue;
            }
            if seen.insert(name.clone(), value.clone()).is_some() {
                values.remove(&name);
                unclear.insert(name, TWO.to_string());
                continue;
            }
            let value = match value {
                Some(Operand::Copy(p) | Operand::Move(p)) => self.read_place(frame, st, &p),
                Some(Operand::Const(c)) => self.constant(&c),
                None => Value::Unknown,
            };
            values.insert(name, value);
        }
        if let Some((name, iter)) = &contract.counter {
            let next = self.next_count(st, also, &frame.local(*iter));
            let next = match values.remove(name) {
                Some(_) => Err(TWO.to_string()),
                None => next,
            };
            match next {
                Ok(next) => drop(values.insert(name.clone(), next)),
                Err(why) => drop(unclear.insert(name.clone(), why)),
            }
        }
        (values, unclear)
    }

    /// The number the next iteration of a `for` gets, which after the last one is the
    /// number that would follow. `Err` says why it has none.
    fn next_count(&self, st: &mut State, also: Pred, iter: &Loc) -> Result<Value, String> {
        let iter = st.mem.read(self.cx, iter);
        st.absorb(self.cx);
        let no = || "is the variable of the loop, and this iterator does not count".to_string();
        let word = |v: &Value| match self.cx.force(v) {
            Value::Word(v, int) => Ok((v, int)),
            _ => Err(no()),
        };
        match self.cx.force(&iter) {
            Value::Record(def, parts) => {
                let (start, int) = word(parts.first().ok_or_else(no)?)?;
                let next = match def.name.as_str() {
                    "std::ops::Range" => start,
                    "std::ops::RangeInclusive" => {
                        let Value::Bool(done) = self.cx.force(&parts[2]) else { return Err(no()) };
                        let last = smt::eq_const(start, int.max() as u64);
                        let past = smt::and(smt::and(st.path, also), smt::and(done, last));
                        if self.find(past) != Verdict::Unsat {
                            return Err(
                                "is one past the end after the last iteration, and that is \
                                        not known to fit its type"
                                    .into(),
                            );
                        }
                        smt::ite(done, smt::add(start, smt::word(1, int.width())), start)
                    }
                    _ => return Err(no()),
                };
                Ok(Value::Word(next, int))
            }
            Value::Iter(it) => match *it {
                Iter::Enumerate(_, n) => Ok(Value::Word(n, Int::Usize)),
                _ => Err(no()),
            },
            _ => Err(no()),
        }
    }

    /// What is true at the head of every `for` loop: its iterator moved on from where it
    /// started, and not past its end. It is checked like the invariant it is part of.
    fn progress(
        &self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        start: Option<&Value>,
        st: &mut State,
    ) -> Pred {
        let known = contract.counter.as_ref().zip(start).and_then(|((_, iter), start)| {
            self.moved_on(start, &st.mem.read(self.cx, &frame.local(*iter)))
        });
        st.absorb(self.cx);
        known.unwrap_or(smt::truth(true))
    }

    fn moved_on(&self, from: &Value, to: &Value) -> Option<Pred> {
        match (self.cx.force(from), self.cx.force(to)) {
            (Value::Record(def, a), Value::Record(_, b)) => {
                let word = |v: &Value| match self.cx.force(v) {
                    Value::Word(v, int) => Some((v, int)),
                    _ => None,
                };
                let ((first, int), (now, _), (end, _)) = (word(&a[0])?, word(&b[0])?, word(&b[1])?);
                let le = |x, y| if int.is_signed() { smt::sle(x, y) } else { smt::ule(x, y) };
                let (after, still) = (le(first, now), smt::eq(first, now));
                let on = match def.name.as_str() {
                    "std::ops::Range" => smt::or(le(now, end), still),
                    "std::ops::RangeInclusive" => {
                        let Value::Bool(done) = self.cx.force(&b[2]) else { return None };
                        let going = smt::and(smt::not(done), smt::or(le(now, end), still));
                        smt::or(going, smt::and(done, smt::eq(now, end)))
                    }
                    _ => return None,
                };
                Some(smt::and(after, on))
            }
            (Value::Iter(a), Value::Iter(b)) => {
                let (Iter::Enumerate(a, n), Iter::Enumerate(b, m)) = (*a, *b) else { return None };
                let under = |it: Iter| match it {
                    Iter::Copied(it) => *it,
                    it => it,
                };
                let (
                    Iter::Elements { front: from, back: cut, .. },
                    Iter::Elements { front: to, len, back, .. },
                ) = (under(*a), under(*b))
                else {
                    return None;
                };
                let in_step = smt::eq(smt::sub(m, n), smt::sub(to, from));
                let bounded = smt::and(smt::ule(from, to), smt::ule(to, smt::sub(len, back)));
                Some(smt::and(smt::and(in_step, smt::eq(back, cut)), bounded))
            }
            _ => None,
        }
    }

    /// The places the loop's own assignments name, among those that exist before it.
    fn assigned_in(&self, frame: &Frame<'a>, header: usize, before: &State) -> Vec<Loc> {
        let mut out = Vec::new();
        for id in frame.cfg.body(header) {
            let Some(block) = frame.f.block(id) else { continue };
            let assigned = block.stmts.iter().filter_map(|s| match s {
                Stmt::Assign(dest, _) => Some(dest),
                _ => None,
            });
            let called = match &block.term {
                Term::Call { dest, .. } => Some(dest),
                _ => None,
            };
            for dest in assigned.chain(called) {
                if !before.mem.holds(&frame.local(dest.local).slot) {
                    continue;
                }
                if let Some(Target::At(loc)) = self.locate(frame, before, dest) {
                    add(&mut out, whole_elements(loc));
                }
            }
        }
        out
    }

    /// The source name of a place, for a counterexample.
    fn place_name(&self, frame: &Frame<'a>, loc: &Loc) -> String {
        match loc.slot {
            Slot::Local { call: 0, local } if frame.f.local_names.contains_key(&local) => {
                frame.f.name_of(local)
            }
            _ => String::new(),
        }
    }
}

/// A place up to the first subscript. Which element a loop writes changes from one
/// iteration to the next, so the whole sequence is what it changes.
fn whole_elements(loc: Loc) -> Loc {
    let end = loc
        .path
        .iter()
        .position(|s| {
            matches!(
                s,
                Step::Elem(_)
                    | Step::Window(..)
                    | Step::Cursor(_)
                    | Step::Payload(_)
                    | Step::Recast
            )
        })
        .unwrap_or(loc.path.len());
    Loc { slot: loc.slot, path: loc.path[..end].to_vec() }
}
