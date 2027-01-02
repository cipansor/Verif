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

use crate::mir::contract::{Clause, Measure, Truth, Words};
use crate::mir::exec::budget::path_budget;
use crate::mir::exec::closed::Written;
use crate::mir::exec::later::Asked;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::obligation::ObligationKind;
use crate::mir::exec::root::{Names, Promises, Whose};
use crate::mir::exec::span::Keeps;
use crate::mir::exec::state::{Flow, Frame, Region, State};
use crate::mir::exec::value::{Iter, Loc, Slot, Step, Target, Value};
use crate::mir::link::Linked;
use crate::mir::parse::Ty;
use crate::mir::parse::{At, Int, LocalIdx, MirFn, Operand, Stmt, Term};
use crate::mir::spec::FnContract;
use crate::mir::spec::krate::{LoopDef, SourceFn};
use crate::smt::{self, Pred, Verdict};
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// How often an iteration is run again because it changed one more place.
const MAX_ROUNDS: usize = 16;
/// The same for one whose invariant is guessed.
const MAX_TRIES: usize = 40;

/// What each name in sight stands for: `None` when that is nothing known here. It is more than
/// one thing where which of them is meant is not certain.
type Visible = BTreeMap<String, Vec<Option<Operand>>>;

/// What the source says of one loop.
#[derive(Debug, Default)]
pub(crate) struct LoopContract {
    /// What holds at its head. Empty for a loop that is run instead.
    pub(crate) invariants: Vec<Clause>,
    variant: Option<Clause>,
    /// How many times to go round it when it is run.
    pub(crate) unwind: Option<u32>,
    /// What the words of the clauses stand for.
    words: Words,
    /// The variables that can be named above the loop. `None` when the dump has no scopes.
    names: Option<Visible>,
    /// For a `for` loop over a range or an `enumerate()`: what its variable is called, and
    /// the iterator that it comes from.
    pub(crate) counter: Option<(String, LocalIdx)>,
    /// Whether nobody wrote it: a loop is cut that has none, to see whether it needs one.
    pub(crate) inferred: bool,
}

impl LoopContract {
    /// Whether it says how many steps there were.
    fn counts_steps(&self) -> bool {
        self.invariants.iter().any(|c| c.expr.counts_steps())
    }

    /// Whether one round stands for all, and not each for itself.
    pub(crate) fn cuts(&self) -> bool {
        self.inferred || !self.invariants.is_empty()
    }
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
        if self.mode.size.is_some() {
            return Ok(out);
        }
        let headers = frame.cfg.headers();
        let source = self.env.origin(frame.f).and_then(|i| self.env.source(i));
        for (s, l) in source.iter().flat_map(|s| s.loops.iter().map(move |l| (s, l))) {
            let refused =
                |why: &str| format!("the contract over the loop at line {}: {why}", l.at.pos.line);
            if let Some((line, text)) = l.contract.unknown.first() {
                return Err(format!("line {line}: {text}"));
            }
            let blocks = |h: usize| frame.cfg.body(h).filter_map(|b| frame.f.block(b));
            let goes_back = |h: usize| {
                let mut back = blocks(h).filter(|b| matches!(b.term, Term::Goto(to) if to == h));
                back.any(|b| b.at.last().is_some_and(|at| self.env.is_at(*at, l)))
            };
            let mut hits = headers.to_vec();
            // What a macro was given is where it is called, and what it adds to that can be said to
            // be anywhere between the two.
            if !Linked::is_of_a_macro(s, l) {
                let at = |h: usize| blocks(h).flat_map(|b| b.at.iter().copied());
                hits.retain(|h| self.env.make_up(at(*h), s, l));
            }
            if hits.len() > 1 || Linked::is_of_a_macro(s, l) {
                hits.retain(|h| goes_back(*h));
            }
            // A macro that the function calls again has its loop there again, one after the other
            // in the body too.
            let alike = s.loops.iter().filter(|o| (o.at, o.end) == (l.at, l.end));
            let nth = alike.clone().position(|o| std::ptr::eq(o, l));
            let Some(header) = nth.filter(|_| hits.len() == alike.count()).map(|n| hits[n]) else {
                return Err(refused(
                    "the compiled function has no loop that is certainly this one (it may never \
                     repeat, be in a closure, or come from a macro)",
                ));
            };
            let promises = Promises::read(&l.contract).map_err(|e| refused(&e))?;
            if !promises.invariants.is_empty() && promises.unwind.is_some() {
                return Err(refused("a loop with an `invariant:` is not unwound"));
            }
            let c =
                self.loop_contract(frame, promises, Written::over_a_loop(s, l), header, Some(l))?;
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
            let place = Written::for_a_function(s);
            let c = self.loop_contract(frame, promises.clone(), place, header, None)?;
            if out.insert(header, c).is_some() {
                return Err("both the function and its first loop have an `invariant:`".into());
            }
        }
        let guesses = self.mode.cuts && self.root.promises.unwind.is_none();
        for &header in headers.iter().filter(|_| guesses) {
            let Entry::Vacant(place) = out.entry(header) else { continue };
            let (names, counter) = self.names_at(frame, header, None);
            place.insert(Rc::new(LoopContract {
                names,
                counter,
                inferred: true,
                ..LoopContract::default()
            }));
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
        place: Written<'_>,
        header: usize,
        written: Option<&LoopDef>,
    ) -> Result<Rc<LoopContract>, String> {
        let clauses: Vec<&Clause> = p.invariants.iter().chain(&p.variant).collect();
        let f = frame.f;
        let bound = f.debug_bindings.iter().map(|b| &b.name);
        let known: BTreeSet<String> = f.local_names.values().chain(bound).cloned().collect();
        let whose = if frame.call == 0 { Whose::Mine } else { Whose::Another };
        let mut words = self.words(&clauses, &known, place, whose)?;
        let bound: BTreeSet<&str> = clauses.iter().flat_map(|c| c.expr.bound()).collect();
        let (names, counter) = self.names_at(frame, header, written);
        for (name, of) in names.iter().flatten() {
            let ty = match of.as_slice() {
                [Some(one)] => one.as_local().and_then(|l| f.ty_of(l)),
                _ => None,
            };
            match ty.filter(|_| !bound.contains(name.as_str())) {
                Some(ty) => _ = words.types.insert(name.clone(), ty.clone()),
                None => _ = words.types.remove(name),
            }
        }
        let Promises { invariants, variant, unwind, .. } = p;
        let inferred = false;
        let c = LoopContract { invariants, variant, unwind, words, names, counter, inferred };
        Ok(Rc::new(c))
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
        // A variable of a macro does not hide one of the same name that the macro was given.
        let source = self.env.origin(f).and_then(|i| self.env.source(i));
        let hides = !written.zip(source).is_some_and(|(l, s)| Linked::is_of_a_macro(s, l));
        let mut names = Visible::new();
        let (mut iter, mut last) = (None, None);
        // From the outermost in, so that a name hides what it hides in the source.
        for b in
            around.iter().rev().flat_map(|s| f.debug_bindings.iter().filter(|b| b.at.scope == *s))
        {
            let local = b.value.as_ref().and_then(Operand::as_local);
            if inside(b.at) {
                iter = local.filter(|_| b.name == "iter").or(iter);
                continue;
            }
            if written.is_none() {
                last = local.filter(|_| b.name == "iter").or(last);
            }
            let known = names.entry(b.name.clone()).or_default();
            if hides {
                known.clear();
            }
            known.push(b.value.clone());
        }
        let counter = written.and_then(|l| l.counter.clone()).zip(iter);
        // Where the loop is not known it can be the one of the loop around it, which is as it
        // was after each round of this one.
        let around = last.filter(|_| self.mode.cuts).map(|iter| (String::new(), iter));
        (Some(names), counter.or(around))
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
        let inside = self.given_up.inside();
        let outside = std::mem::replace(&mut self.given_up, inside);
        if let Err(why) = self.try_cut(frame, header, contract, flow, region) {
            self.unknown(why);
        }
        let inside = std::mem::replace(&mut self.given_up, outside);
        self.given_up.outside(inside);
    }

    fn try_cut(
        &mut self,
        frame: &Frame<'a>,
        header: usize,
        contract: &LoopContract,
        mut flow: Flow,
        region: &mut Region,
    ) -> Result<(), String> {
        let here = self.trace.clone();
        let mut before = flow.state.clone();
        let iter = contract.counter.as_ref().map(|(_, iter)| frame.local(*iter));
        let start = iter.map(|iter| before.mem.read(self.cx, &iter));
        let start = start.as_ref();
        let kind = ObligationKind::LoopInvariantInit;
        self.invariant_holds(kind, frame, contract, start, before.clone())?;

        self.at_start = false;
        let mut changed = self.assigned_in(frame, header, &before);
        // Where the invariant does not say how many steps there were, each round counts its own.
        let counted = self.counting(&before).is_some();
        let own = counted && contract.counts_steps();
        if own {
            changed.push(Loc::slot(Slot::Steps));
        }
        // Those that are another value afterwards, and not only the same one changed.
        let mut replaced: Vec<Loc> = Vec::new();
        // Those with a `&mut` in them that leads somewhere else after a round.
        let lent = self.cx.begins_to_lend();
        // Those of them of which it is not known where they lead after one.
        let mut strayed: Vec<Loc> = Vec::new();
        // The iterators that are not only asked for one item after the other.
        let mut turned: Vec<(Loc, Asked)> = Vec::new();
        let asked = |turned: &[(Loc, Asked)], loc: &Loc| {
            turned.iter().find(|(l, _)| l == loc).map_or(Asked::InFront, |(_, asked)| *asked)
        };
        // Which cells may have been written where they are another one, at the head of any round.
        let mut shaken = None;
        // Those in which something need not have been written, and was before.
        let mut emptied: Vec<Loc> = Vec::new();
        // Those with a reference in them to what need not be there any more.
        let mut loose: Vec<Loc> = Vec::new();
        // Where the references in the others lead that can be gone at some time.
        let mut led: Vec<(Loc, BTreeSet<Slot>)> = Vec::new();
        // And which of these something can be taken out of through any of them.
        let mut writes: BTreeSet<Slot> = BTreeSet::new();
        let mut freed: Vec<Slot> = Vec::new();
        // The owners whose content was given a place of its own in front of the loop.
        let mut tried: Vec<Loc> = Vec::new();
        // Those that something may leave in a round, and how many places were given before.
        let given = self.cx.places_given();
        let mut left: BTreeSet<Slot> = BTreeSet::new();
        // What was copied in a round, and what of it can have two owners after one.
        let mut copied = Default::default();
        // Whether code that came from elsewhere is given something in a round that it can keep.
        let mut keeps = false;
        // Those of a `Vec` where what is behind it may be overwritten.
        let mut overwritten: Vec<Slot> = Vec::new();
        let marks = (self.report.obligations.len(), self.report.unknown_paths.len());
        let mut guesses = self.guesses_at(&here, header);
        let guessed = contract.inferred || self.cx.layouts.have_invariants();
        let tries = if guessed { MAX_TRIES } else { MAX_ROUNDS };
        for _ in 0..tries {
            let moving = self.lent_in(frame, (lent, &strayed), &before.mem, &changed);
            for (loc, ty) in self.cx.lenders(lent) {
                add(&mut changed, loc.clone());
                let whole = changed.iter().filter(|p| ty.is_some() && covers(p, &loc));
                let new: Vec<Loc> = whole.filter(|p| !replaced.contains(p)).cloned().collect();
                replaced.extend(new);
            }
            self.report.obligations.truncate(marks.0);
            self.report.unknown_paths.truncate(marks.1);
            let mut head = flow.state.clone();
            head.mem.shaken = shaken.clone().unwrap_or(head.mem.shaken);
            let cells = self.cx.given_out_by_now();
            for slot in &freed {
                head.mem.forget_heap(*slot);
            }
            left.iter().for_each(|slot| head.mem.leaves(*slot));
            if keeps {
                Rc::make_mut(&mut head.mem.kept).insert(self.cx.any_source());
            }
            overwritten.iter().for_each(|slot| head.mem.overwrite_spare(*slot));
            self.copied_before(&mut head, &copied);
            let around = self.cx.source.take();
            let made = self.cx.sources.borrow().len();
            for loc in &changed {
                let now = head.mem.held(self.cx, loc);
                let of_iter = |(_, iter): &&(String, _)| loc.slot == frame.local(*iter).slot;
                let label = match contract.counter.as_ref().filter(of_iter) {
                    Some((name, _)) if frame.call == 0 => name.clone(),
                    _ => self.place_name(frame, &before.mem, loc),
                };
                // What it owns can be somewhere else by then, or freed.
                let any = head.mem.whole(self.cx, &now);
                // An iterator keeps the closures that it has.
                if !matches!(now, Value::Iter(_)) {
                    let ty = self.type_at(frame, &head.mem, loc);
                    head.mem.free(self.cx, &now, ty.as_ref(), smt::truth(true), false);
                }
                let keeps = match replaced.contains(loc) {
                    true => Keeps::Nothing,
                    false => Keeps::Shape(&head.mem),
                };
                let ty = self.type_of(frame, lent, &head.mem, loc);
                let room = head.mem.room(loc.slot).filter(|_| loc.path.is_empty());
                let later = match &any {
                    Value::Iter(it) if !replaced.contains(loc) => match asked(&turned, loc) {
                        Asked::InFront => self.cx.some_later(it, &label, &head.mem),
                        Asked::AtBothEnds => self.cx.some_inner(it, &head.mem),
                        Asked::Anyhow => None,
                    },
                    _ => None,
                };
                // It leads at least to where it led before the first round.
                if self.cx.lets_loose && !led.iter().any(|(l, _)| l == loc) {
                    let first = before.mem.held(self.cx, loc);
                    let first = self.led_to_in_a_round((&before, &before), &first, ty.as_ref());
                    led.extend(first.filter(|f| !f.is_empty()).map(|first| (loc.clone(), first)));
                }
                let places = led.iter().find(|(l, _)| l == loc).map(|(_, places)| places);
                let source = places
                    .and_then(|places| self.cx.new_source(&head.mem, (places, &writes), true));
                self.cx.source.set(source);
                let any = match (&any, room.filter(|_| replaced.contains(loc)), later) {
                    (_, _, Some(it)) => Value::Iter(Box::new(it)),
                    (Value::Seq(s), Some(room), _) => self.cx.any_within(s, room, &label),
                    _ => match (self.cx.havoc(&any, ty.as_ref(), &label, keeps), &ty) {
                        // A part of the same slice says more.
                        (Value::Ref(at), _) => Value::Ref(at),
                        (_, Some(ty)) if moving.contains(loc) => self.cx.lent(lent, ty, &label),
                        (any, _) => any,
                    },
                };
                let any = match emptied.contains(loc) {
                    true => self.cx.opened_up(&any, &label),
                    false => any,
                };
                let any = match loose.contains(loc) {
                    true => {
                        self.cx.loosened.set(true);
                        Value::Unknown
                    }
                    false => any,
                };
                if head.mem.write(self.cx, loc, any, || Value::Unknown).is_err() {
                    let what = match label.is_empty() {
                        true => "something without a name".to_string(),
                        false => format!("`{label}`"),
                    };
                    return Err(format!("{what} changes in the loop and cannot be followed"));
                }
            }
            self.cx.source.set(around);
            self.cx.are_as_in(&head.mem, made);
            for loc in &changed {
                let any = head.mem.held(self.cx, loc);
                head.assume(self.cx.bounded(&head.mem, &any));
            }
            if counted && !own {
                head.mem.set_steps(smt::word(0, 64));
            }
            head.absorb(self.cx);
            for (_, holds) in self.invariant(frame, contract, start, &mut head)? {
                head.assume(holds.yes);
            }
            if contract.inferred {
                let bounds = self.bounds_in(frame.f);
                self.guess(&mut guesses, frame, (&before, &head), &changed, &bounds);
            }
            self.guess_invariants(&mut guesses, &before, &changed);
            let guessed = self.guessed(&guesses, &before, &mut head);
            head.absorb(self.cx);
            head.assume(guessed);
            // The first round is one of those that it stands for.
            if self.is_dead(head.path) && !self.is_dead(before.path) {
                return Err("what is known at the head of a loop is not true of its first round, \
                            so nothing follows from it"
                    .into());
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
            if self.out_of_budget() || self.has_failed() {
                return Ok(());
            }
            // A `Vec` to whose elements a pointer is made in the loop has them at a place of
            // their own from then on. That it had one before is the same, and then what the loop
            // writes there is no change of the `Vec`.
            let mut placed: Vec<Loc> = inner
                .came_back
                .iter()
                .flat_map(|st| st.mem.placed_since(self.cx, &head.mem))
                .collect();
            // The same goes for one that a reference leads into which a round leaves.
            if self.cx.lets_loose {
                for st in &inner.came_back {
                    for loc in &changed {
                        let of_a_round = self.leads_to_new_ones((&before, st), loc);
                        let owners = st.mem.placed_in(self.cx, &before.mem, &of_a_round);
                        placed.extend(owners.into_iter().filter(|loc| !tried.contains(loc)));
                    }
                }
                tried.extend(placed.iter().cloned());
            }
            if !placed.is_empty() {
                for loc in placed {
                    flow.state.mem.pointed(self.cx, &Target::At(loc.clone()), true);
                    changed.retain(|l| *l != loc);
                    replaced.retain(|l| *l != loc);
                }
                before = flow.state.clone();
                guesses = self.guesses_at(&here, header);
                continue;
            }
            let mut settled = true;
            for st in &inner.came_back {
                let gone = |s: &Slot| st.mem.freed(*s) != head.mem.freed(*s);
                let gone: Vec<Slot> = head.mem.heap().filter(gone).collect();
                settled &= gone.is_empty();
                freed.extend(gone);
                for slot in st.mem.left_since(&head.mem) {
                    // No reference that is there at the head leads to one that a round made.
                    let is_new = match slot {
                        Slot::Outside(n) => n >= given,
                        Slot::Local { .. } | Slot::Heap(_) => before.mem.there(slot).is_none(),
                        _ => false,
                    };
                    settled &= is_new || !left.insert(slot);
                }
                if !st.mem.is_shaken_as(self.cx, &head.mem) || self.cx.given_out_since(&cells) {
                    let mut now = head.mem.clone();
                    now.shaken = shaken.clone().unwrap_or(now.shaken);
                    shaken = Some(Memory::both_shaken(self.cx, &now, &st.mem, true));
                    settled = false;
                }
                if !keeps && st.mem.kept != head.mem.kept {
                    keeps = true;
                    settled = false;
                }
                let lost = head.mem.spare_lost_in(&st.mem);
                settled &= lost.is_empty();
                overwritten.extend(lost);
                for loc in moving.iter().filter(|loc| !strayed.contains(loc)).collect::<Vec<_>>() {
                    let new = self.lends(frame, lent, &st.mem, loc);
                    settled &= new == Some(false);
                    if new.is_none() {
                        strayed.push(loc.clone());
                    }
                }
                for loc in st.mem.changes_since(self.cx, &head.mem, Some(cells.0)) {
                    // What a `&mut` of this loop leads to is another place in the next round.
                    let is_lent = self.cx.lent_at.borrow().get(&loc.slot) == Some(&lent);
                    if is_lent || loc.slot == Slot::Steps && !own {
                        continue;
                    }
                    if !changed.iter().any(|p| covers(p, &loc)) {
                        add(&mut changed, whole_elements(loc));
                        settled = false;
                    }
                }
            }
            for loc in &changed {
                let Value::Iter(start) = self.cx.force(&before.mem.held(self.cx, loc)) else {
                    continue;
                };
                let was = asked(&turned, loc);
                let mut how = was;
                while !self.is_later(&before, &start, &start, how) {
                    how = how.or_else();
                }
                for st in &mut inner.came_back {
                    let Value::Iter(now) = self.cx.force(&st.mem.held(self.cx, loc)) else {
                        continue;
                    };
                    if self.is_later(st, &start, &now, how) {
                        continue;
                    }
                    let now = self.cx.at_most_ended(&now);
                    while !self.is_later(st, &start, &now, how) {
                        how = how.or_else();
                    }
                    let now = Value::Iter(Box::new(now));
                    let _ = st.mem.write(self.cx, loc, now, || Value::Unknown);
                }
                if how != was {
                    turned.retain(|(l, _)| l != loc);
                    turned.push((loc.clone(), how));
                    settled = false;
                }
            }
            // What the head does not have is not to be told apart before it either.
            let mut first = before.clone();
            overwritten.iter().for_each(|slot| first.mem.overwrite_spare(*slot));
            let mut behind = BTreeSet::new();
            for st in std::iter::once(&first).chain(&inner.came_back) {
                settled &= !self.has_copied(st, &mut copied, (&overwritten, &mut behind));
            }
            overwritten.extend(behind);
            for st in std::iter::once(&before).chain(&inner.came_back) {
                for loc in &changed {
                    let any = head.mem.read(self.cx, loc);
                    let now = st.mem.whole(self.cx, &st.mem.held(self.cx, loc));
                    if !replaced.contains(loc) && !self.is_covered(&any, st, &now) {
                        replaced.push(loc.clone());
                        settled = false;
                    }
                    let ty = self.type_at(frame, &head.mem, loc);
                    if !loose.contains(loc) && self.may_be_loose(st, &now, ty.as_ref()) {
                        loose.push(loc.clone());
                        settled = false;
                    }
                    if self.cx.lets_loose && !loose.contains(loc) {
                        let new = self.led_to_in_a_round((&before, st), &now, ty.as_ref());
                        if let Some(new) = &new {
                            for slot in self.cx.writable(&st.mem, (&now, ty.as_ref()), new) {
                                settled &= !writes.insert(slot);
                            }
                        }
                        match (new, led.iter_mut().find(|(l, _)| l == loc)) {
                            (None, _) => {
                                loose.push(loc.clone());
                                settled = false;
                            }
                            (Some(new), Some((_, had))) if !new.is_subset(had) => {
                                had.extend(new);
                                settled = false;
                            }
                            (Some(new), None) if !new.is_empty() => {
                                led.push((loc.clone(), new));
                                settled = false;
                            }
                            _ => {}
                        }
                    }
                    if !emptied.contains(loc)
                        && self.cx.layouts.has_uninit()
                        && !self.is_always_written(frame, &head.mem, loc)
                        && self.cx.is_emptier(&any, &now)
                    {
                        emptied.push(loc.clone());
                        settled = false;
                    }
                }
            }
            if !settled || !self.kept(&mut guesses, &before, &inner.came_back) {
                if self.out_of_budget() {
                    return Ok(());
                }
                if contract.inferred {
                    self.tie(&mut guesses, (&before, &head), &changed, &inner.came_back);
                }
                self.given_up.again();
                continue;
            }
            self.give_up(&here, header, guesses);
            self.trace.clone_from(&here);
            let taken = self.rounds_take(
                frame,
                contract,
                (&before, &head),
                (&changed, measure),
                &inner.came_back,
                own,
            )?;
            for st in inner.came_back {
                self.iteration_ends(frame, contract, start, st, measure)?;
            }
            for mut st in inner.returned {
                self.leaves_after(&mut st, taken.as_ref(), own);
                region.returned.push(st);
            }
            for mut flow in inner.left.into_iter().rev() {
                self.leaves_after(&mut flow.state, taken.as_ref(), own);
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
        let ask = |m: &Self, path| m.prove(path, less);
        let verdict = self.whatever_the_layout(st.path, smt::not(less), ask);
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
        // They are counted from where the function began. A loop that says nothing of them
        // counts its own.
        let now = self.counting(st).filter(|_| contract.counts_steps());
        let first = frame.loops.entry.steps().unwrap_or(smt::word(0, 64));
        let steps = now.map(|now| smt::sub(now, first));
        if let Some(now) = now {
            st.assume(smt::ule(first, now));
        }
        let words = &contract.words;
        let names = Names { values: &values, unclear: &unclear, words, entry, steps };
        // Where they are not counted what is said of them is of no use.
        let said = contract.invariants.iter();
        let said = said.filter(|c| steps.is_some() || !c.expr.counts_steps());
        let said: Vec<Clause> = said.cloned().collect();
        let clauses = self
            .each_clause(&said, names, &st.mem, None)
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

    pub(crate) fn loop_measure(
        &mut self,
        frame: &Frame<'a>,
        contract: &LoopContract,
        st: &mut State,
    ) -> Result<Option<Measure>, String> {
        let Some(clause) = &contract.variant else { return Ok(None) };
        let (values, unclear) = self.variables(frame, contract, st, smt::truth(true));
        let entry = Some((&frame.loops.args, &frame.loops.entry));
        let words = &contract.words;
        let names = Names { values: &values, unclear: &unclear, words, entry, steps: None };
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
            Some(names) => {
                let each = names.iter().flat_map(|(n, of)| of.iter().map(move |v| (n, v)));
                each.map(|(n, v)| (n.clone(), v.clone())).collect()
            }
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
                        let last = smt::eq_const(start, int.max());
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
            (Value::Record(def, a), Value::Record(_, b))
                if matches!(&*def.name, "std::ops::Range" | "std::ops::RangeInclusive") =>
            {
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

    /// Whether a place always has a value, by its type.
    fn is_always_written(&self, frame: &Frame<'a>, mem: &Memory, loc: &Loc) -> bool {
        let of_its_own = matches!(loc.slot, Slot::Local { .. });
        of_its_own
            && !self.cx.lent_open.borrow().contains(&loc.slot)
            && self.type_at(frame, mem, loc).is_some_and(|ty| !self.cx.layouts.can_be_empty_in(&ty))
    }

    /// The type of a variable, or of a field, where that is said.
    pub(super) fn type_at(&self, frame: &Frame<'a>, mem: &Memory, loc: &Loc) -> Option<Ty> {
        match (loc.slot, loc.path.split_last()) {
            (Slot::Local { call, local }, None) if call == frame.call => {
                frame.f.locals.get(&local).cloned()
            }
            (_, Some((Step::Field(i), of))) => match mem.held(self.cx, &loc.before(of.len())) {
                Value::Record(def, _) => def.fields.get(*i as usize).map(|f| f.ty.clone()),
                Value::Closure(f, _) => self.captured(&f)?.get(*i as usize).cloned(),
                _ => None,
            },
            // What a variable of this call leads to.
            (Slot::Outside(_), None) => frame.f.locals.iter().find_map(|(local, ty)| {
                let Ty::Ref { to, .. } = ty else { return None };
                let at = Loc::slot(Slot::Local { call: frame.call, local: *local });
                let is_it = mem.holds(&at.slot)
                    && matches!(self.cx.force(&mem.held(self.cx, &at)), Value::Ref(Target::At(at)) if at == *loc);
                is_it.then(|| (**to).clone())
            }),
            (Slot::Cell(_), None) => self.cx.type_in(loc.slot),
            (Slot::Lent(_), None) => Some(Ty::Usize),
            _ => None,
        }
    }

    /// The source name of a place, for a counterexample.
    fn place_name(&self, frame: &Frame<'a>, mem: &Memory, loc: &Loc) -> String {
        match loc.slot {
            // What is in a cell goes by the name of the cell.
            Slot::Cell(_) if frame.call == 0 && self.cx.is_all_of_a_cell(loc) => {
                let label = self.cx.cell_label(loc.slot);
                if !label.is_empty() {
                    return format!("what is in `{label}` by then");
                }
                let is_it = |local: &&u32| {
                    let has = mem.held(self.cx, &frame.local(**local));
                    matches!(has, Value::Cell(Target::At(at)) if at == Loc::slot(loc.slot))
                };
                let of = frame.f.local_names.keys().find(is_it);
                of.map_or_else(String::new, |of| frame.f.name_of(*of))
            }
            Slot::Local { call: 0, local } if frame.f.local_names.contains_key(&local) => {
                frame.f.name_of(local)
            }
            _ => String::new(),
        }
    }
}

/// A place up to the first subscript. Which element a loop writes changes from one
/// iteration to the next, so the whole sequence is what it changes.
pub(super) fn whole_elements(loc: Loc) -> Loc {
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
                    | Step::Seen(_)
            )
        })
        .unwrap_or(loc.path.len());
    loc.before(end)
}
