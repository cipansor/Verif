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

use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::obligation::ObligationKind;
use crate::mir::exec::root::Names;
use crate::mir::exec::state::{Flow, Frame, Region, State};
use crate::mir::exec::value::{Loc, Slot, Step, Target, Value};
use crate::mir::parse::{Int, Stmt, Term};
use crate::smt::{self, Var};
use std::collections::{BTreeMap, BTreeSet};

/// How often an iteration is run again because it changed one more place.
const MAX_ROUNDS: usize = 16;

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

impl<'a> Machine<'a> {
    pub(crate) fn cut_loop(
        &mut self,
        frame: &Frame<'a>,
        header: usize,
        flow: Flow,
        region: &mut Region,
    ) {
        if let Err(why) = self.try_cut(frame, header, flow, region) {
            self.unknown(why);
        }
    }

    fn try_cut(
        &mut self,
        frame: &Frame<'a>,
        header: usize,
        flow: Flow,
        region: &mut Region,
    ) -> Result<(), String> {
        let mut before = flow.state.clone();
        let holds = self.invariant(frame, &mut before)?;
        let verdict = self.prove(before.path, holds);
        self.oblige(ObligationKind::LoopInvariantInit, verdict);

        let mut changed = self.assigned_in(frame, header, &before);
        let marks = (self.report.obligations.len(), self.report.unknown_paths.len());
        for _ in 0..MAX_ROUNDS {
            self.report.obligations.truncate(marks.0);
            self.report.unknown_paths.truncate(marks.1);
            let mut head = flow.state.clone();
            for loc in &changed {
                let now = head.mem.read(&self.cx, loc);
                let label = self.place_name(frame, loc);
                let any = self.cx.havoc(&now, &label);
                if head.mem.write(&self.cx, loc, any, || Value::Unknown).is_err() {
                    return Err(format!("`{label}` changes in the loop and cannot be followed"));
                }
            }
            head.absorb(&self.cx);
            let holds = self.invariant(frame, &mut head)?;
            head.assume(holds);
            let measure = self.loop_measure(frame, &mut head)?;

            let start = Flow {
                block: header,
                state: head.clone(),
                trips: BTreeMap::new(),
                unchecked: true,
            };
            let mut inner = Region { work: vec![start], within: Some(header), ..Region::default() };
            self.run(frame, &mut inner);
            if self.out_of_budget() {
                return Ok(());
            }
            let mut settled = true;
            for st in &inner.came_back {
                for loc in st.mem.changes_since(&self.cx, &head.mem) {
                    if !changed.iter().any(|p| covers(p, &loc)) {
                        add(&mut changed, whole_elements(loc));
                        settled = false;
                    }
                }
            }
            if !settled {
                continue;
            }
            for st in inner.came_back {
                self.iteration_ends(frame, st, measure)?;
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
        mut st: State,
        measure: Option<(Var, Int)>,
    ) -> Result<(), String> {
        let holds = self.invariant(frame, &mut st)?;
        let verdict = self.prove(st.path, holds);
        self.oblige(ObligationKind::LoopInvariantPreserve, verdict);
        let Some((before, int)) = measure else { return Ok(()) };
        let Some((after, now)) = self.loop_measure(frame, &mut st)? else { return Ok(()) };
        if now != int {
            return Err("the loop `variant:` measure changed type across an iteration".into());
        }
        let less = if int.is_signed() { smt::slt(after, before) } else { smt::ult(after, before) };
        let verdict = self.prove(st.path, less);
        self.oblige(ObligationKind::LoopVariant, verdict);
        Ok(())
    }

    fn invariant(&mut self, frame: &Frame<'a>, st: &mut State) -> Result<smt::Pred, String> {
        let clause = self.root.promises.invariant.clone().expect("a loop is cut at an invariant");
        let (values, ambiguous) = self.variables(frame, &st.mem);
        let names = Names { values: &values, ambiguous: &ambiguous, consts: &self.root.consts };
        let (t, needs) = self
            .holds(std::slice::from_ref(&clause), names, &st.mem, None, None)
            .map_err(|e| format!("unreadable `invariant`: {e}"))?;
        st.absorb(&self.cx);
        self.meaningful(st.path, &needs)?;
        Ok(t.yes)
    }

    fn loop_measure(
        &mut self,
        frame: &Frame<'a>,
        st: &mut State,
    ) -> Result<Option<(Var, Int)>, String> {
        let Some(clause) = self.root.promises.variant.clone() else { return Ok(None) };
        let (values, ambiguous) = self.variables(frame, &st.mem);
        let scope = self.scope(&values, &ambiguous, &self.root.consts, &st.mem, None, None);
        let (v, int, needs) = scope
            .measure(&clause.expr)
            .map_err(|e| format!("unreadable `variant`: {}", clause.blame(e)))?;
        st.absorb(&self.cx);
        self.meaningful(st.path, &needs)?;
        Ok(Some((v, int)))
    }

    /// The variables that hold a value here, by source name. A name two of them share
    /// is left out and listed apart.
    fn variables(
        &self,
        frame: &Frame<'a>,
        mem: &Memory,
    ) -> (BTreeMap<String, Value>, BTreeSet<String>) {
        let mut values = BTreeMap::new();
        let mut ambiguous = BTreeSet::new();
        let bindings = frame.f.debug_bindings.iter().filter_map(|(n, l)| Some((n, (*l)?)));
        let named = frame.f.local_names.iter().map(|(l, n)| (n, *l)).chain(bindings);
        let mut seen: BTreeMap<&String, u32> = BTreeMap::new();
        for (name, local) in named {
            let loc = frame.local(local);
            if !mem.holds(&loc.slot) || seen.get(name) == Some(&local) {
                continue;
            }
            if seen.insert(name, local).is_some() {
                ambiguous.insert(name.clone());
                values.remove(name);
            } else {
                values.insert(name.clone(), mem.read(&self.cx, &loc));
            }
        }
        (values, ambiguous)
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
            matches!(s, Step::Elem(_) | Step::Window(..) | Step::Payload(_) | Step::Recast)
        })
        .unwrap_or(loc.path.len());
    Loc { slot: loc.slot, path: loc.path[..end].to_vec() }
}
