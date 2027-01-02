//! One function against its contract.

use crate::mir::contract::{Clause, Need, Scope, Truth, Words};
use crate::mir::exec::attempts::Mode;
use crate::mir::exec::budget::TimeBudget;
use crate::mir::exec::closed::{Subject, Written};
use crate::mir::exec::copies::LEFT;
use crate::mir::exec::float::Float;
use crate::mir::exec::induction::{Facts, Size};
use crate::mir::exec::layout::{Layouts, Shape};
use crate::mir::exec::loops::Loops;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::obligation::{MirReport, ObligationKind};
use crate::mir::exec::panics::May;
use crate::mir::exec::state::{Frame, Region, State};
use crate::mir::exec::symbols::{Show, Symbols};
use crate::mir::exec::value::{Loc, Maker, Slot, Value};
use crate::mir::link::{Bindings, Claim, Linked};
use crate::mir::parse::{Int, MirFn, Ty};
use crate::mir::spec::FnContract;
use crate::mir::spec::krate::SourceFn;
use crate::smt::{self, Pred, Var, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// What a function promises, read.
#[derive(Clone, Debug, Default)]
pub(crate) struct Promises {
    pub(crate) requires: Vec<Clause>,
    pub(crate) ensures: Vec<Clause>,
    /// What holds at the head of the function's loop.
    pub(crate) invariants: Vec<Clause>,
    pub(crate) variant: Option<Clause>,
    pub(crate) decreases: Option<Clause>,
    pub(crate) unwind: Option<u32>,
    /// When the function may panic.
    pub(crate) panics_if: Vec<Clause>,
}

impl Promises {
    /// Read a contract, or say why it cannot be checked.
    pub(crate) fn read(c: &FnContract) -> Result<Promises, String> {
        let one = |texts: &[String], what: &str| -> Result<Option<Clause>, String> {
            match texts {
                [] => Ok(None),
                [t] => Clause::read(t).map(Some).map_err(|e| format!("unreadable `{what}`: {e}")),
                _ => Err("several `decreases:` clauses, and there is no way to say which measure \
                          the recursion counts down"
                    .into()),
            }
        };
        let all = |texts: &[String], what: &str| {
            Clause::read_all(texts).map_err(|e| format!("unreadable `{what}`: {e}"))
        };
        let variant: Vec<String> = c.variant.iter().cloned().collect();
        let p = Promises {
            requires: all(&c.requires, "requires")?,
            ensures: all(&c.ensures, "ensures")?,
            invariants: all(&c.invariants, "invariant")?,
            variant: one(&variant, "variant")?,
            decreases: one(&c.decreases, "decreases")?,
            unwind: c.unwind,
            panics_if: all(&c.panics_if, "panics_if")?,
        };
        if p.variant.is_some() && p.invariants.is_empty() {
            return Err("a `variant:` was declared with no `invariant:`; the measure needs the \
                        loop the invariant locates"
                .into());
        }
        if p.decreases.is_some() && !p.panics_if.is_empty() {
            return Err("a `panics_if:` was declared with a `decreases:`; when a call in the \
                        function to itself panics is not known"
                .into());
        }
        Ok(p)
    }

    fn clauses(&self) -> impl Iterator<Item = &Clause> {
        let all = self.requires.iter().chain(&self.ensures).chain(&self.decreases);
        all.chain(&self.panics_if)
    }
}

/// The function being verified.
pub(crate) struct Root<'a> {
    /// `None` for a function of the library.
    pub(crate) f: Option<&'a MirFn>,
    pub(crate) promises: Promises,
    /// The arguments as they were passed, under the contract's names for them.
    pub(crate) args: BTreeMap<String, Value>,
    /// Those names, in the order of the parameters.
    pub(crate) param_names: Vec<String>,
    /// Its const parameters. They are inputs like the arguments: any value of the type.
    pub(crate) params: BTreeMap<String, Value>,
    /// What its type parameters stand for, where it is run for one choice of them.
    pub(crate) bindings: Bindings,
    /// Its source.
    pub(crate) source: Option<&'a SourceFn>,
    /// Names of those that are not in its source.
    named: BTreeSet<String>,
    /// What the words of its contract stand for.
    pub(crate) words: Words,
    pub(crate) entry: Memory,
    /// Its `decreases:` measure at entry.
    pub(crate) measure: Option<Size>,
    /// When its contract lets it panic.
    pub(super) may_panic: Option<May>,
    /// What is known of the functions that call themselves, where that is used.
    pub(crate) facts: Option<Facts>,
}

impl<'a> Root<'a> {
    pub(crate) fn new(f: Option<&'a MirFn>, promises: Promises, entry: Memory) -> Root<'a> {
        Root {
            f,
            promises,
            args: BTreeMap::new(),
            param_names: Vec::new(),
            params: BTreeMap::new(),
            words: Words::default(),
            entry,
            measure: None,
            may_panic: None,
            bindings: Bindings::new(),
            source: None,
            named: BTreeSet::new(),
            facts: None,
        }
    }
}

/// Which function a contract is about.
#[derive(Clone, Copy)]
pub(crate) enum Whose<'w> {
    /// The one that is verified, whose own parameters have a value.
    Mine,
    /// That one, by the contract that a trait has for it, with what the parameters of the
    /// trait stand for.
    Inherited(&'w SourceFn, &'w Bindings),
    /// Another one.
    Another,
}

/// What a clause is read against.
#[derive(Clone, Copy)]
pub(crate) struct Names<'n> {
    pub(crate) values: &'n BTreeMap<String, Value>,
    /// Names that stand for nothing here, and why.
    pub(crate) unclear: &'n BTreeMap<String, String>,
    pub(crate) words: &'n Words,
    /// The names and the memory that `old(..)` reads.
    pub(crate) entry: Option<(&'n BTreeMap<String, Value>, &'n Memory)>,
    /// What `steps()` is, where it is something.
    pub(crate) steps: Option<Var>,
}

/// The time a run may take, and the build it is about.
#[derive(Clone, Copy, Debug)]
pub struct RunOptions {
    pub clock: Option<TimeBudget>,
    /// False when the build has its overflow checks off.
    pub overflow_checks: bool,
}

impl RunOptions {
    /// The same for a run that starts now.
    pub(crate) fn again(self) -> RunOptions {
        RunOptions { clock: self.clock.map(|c| c.again()), ..self }
    }
}

/// Run a function against its contract in one of the ways there are. `Err` says why the
/// contract cannot be checked at all.
pub(crate) fn run_fn(
    env: &Linked<'_>,
    of: &Subject<'_>,
    claim: Option<&Claim<'_>>,
    options: RunOptions,
    mode: Mode,
) -> Result<MirReport, String> {
    let promises = claim.map(|c| Promises::read(c.contract)).transpose()?.unwrap_or_default();
    let f = of.f;
    let mut root = Root::new(Some(f), promises, Memory::default());
    (root.bindings, root.source) = (of.bindings.clone(), of.source);
    (root.named, root.facts) = (of.named.clone(), of.facts.clone());
    let first_free = f.arg_locals.iter().max().map_or(1, |l| l + 1);
    let mut cx = Symbols::new(Layouts::of(env), first_free);
    cx.layouts.guesses = mode.keeps;
    cx.code = Some((env, options.overflow_checks));
    cx.minds_buffers = env.minds_buffers;
    cx.lets_loose = env.lets_loose;
    cx.lets_keep = env.lets_loose && env.lets_keep();
    if let Some(p) = of.params.iter().find(|p| cx.layouts.is_ambiguous(p)) {
        return Err(format!(
            "its type parameter `{p}` has the name of a type, and the MIR does not say which \
             of the two is meant; another name for the parameter is all that it needs"
        ));
    }
    cx.type_params = of.params.clone();
    cx.copied = of.source.map(|s| env.copied_params(s)).unwrap_or_default();
    cx.layouts.promised = env.promised(of);
    if let Some(claim) = claim {
        cx.breaks = env.broken(claim)?;
    }
    cx.breaks.extend(of.source.into_iter().flat_map(|s| s.loosens.iter().cloned()));
    if f.name.contains("{closure#") {
        // It is run where it is called. What it has in its hands can be broken there.
        cx.caller = Maker::NOBODY;
    }
    let mut m = Machine::new(env, &cx, root, options.clock, options.overflow_checks);
    m.mode = mode;
    m.verify(of, claim)?;
    m.sound_invariants()?;
    m.report.relied.extend(cx.relied.take().into_keys());
    m.report.one_step_each.extend(m.one_each.take());
    Ok(m.report)
}

/// Each clause with its text, when it is true, and what it needs where the ones before it are
/// true.
pub(crate) fn each_of(
    scope: Scope<'_, '_>,
    clauses: &[Clause],
) -> Result<Vec<(String, Truth, Vec<Need>)>, String> {
    let mut before = smt::truth(true);
    let one = |c: &Clause| {
        let (t, mut needs) = scope.truth(&c.expr).map_err(|e| c.blame(e))?;
        needs.iter_mut().for_each(|n| n.cond = smt::implies(before, n.cond));
        before = smt::and(before, t.yes);
        Ok((c.text.clone(), t, needs))
    };
    clauses.iter().map(one).collect()
}

impl<'a> Machine<'_, 'a> {
    fn verify(&mut self, of: &Subject<'a>, claim: Option<&Claim<'_>>) -> Result<(), String> {
        let f = of.f;
        if self.out_of_budget() {
            return Ok(());
        }
        let inherited = claim.filter(|c| c.inherited);
        // A closure is given what the function has that it is in.
        let outside = !f.name.contains("{closure#");
        let by = Maker { outside, ..self.cx.caller };
        let mut locals = Vec::new();
        for (i, &l) in f.arg_locals.iter().enumerate() {
            // A trait's contract calls the parameters what the trait does. The two lists
            // are one, position by position.
            let name = match inherited {
                Some(c) => {
                    let params = c.source.params.as_ref().filter(|p| p.len() == f.arg_locals.len());
                    let params = params.ok_or_else(|| {
                        format!("the parameters of `{}` could not be read", c.source.path)
                    })?;
                    params[i].name.clone().unwrap_or(format!("_{l}"))
                }
                None => f.name_of(l),
            };
            let ty = f.ty_of(l).cloned().unwrap_or(Ty::Other("?".into()));
            let value = match self.cx.layouts.shape(&ty) {
                Shape::Int(int) => {
                    self.cx.word(self.cx.argument(l, int.width(), &name, Show::Int(int)), int)
                }
                Shape::Float(real) => {
                    let v = self.cx.argument(l, real.width(), &name, Show::Real(real));
                    Value::Float(Float::of(v, real))
                }
                Shape::Bool => Value::Bool(self.cx.argument(l, 1, &name, Show::Bool).eq_val(1)),
                _ => self.cx.any_at(&ty, &name, None, by),
            };
            locals.push((l, value.clone()));
            self.root.param_names.push(name.clone());
            if self.root.args.insert(name.clone(), value).is_some() {
                return Err(format!("two parameters are both called `{name}`"));
            }
        }
        if inherited.is_none() {
            // `let k = i;` of a `Copy` argument makes no local: the dump records `k` as
            // another name of `i`.
            for (alias, l) in f.alias_locals() {
                if let Some((_, v)) = locals.iter().find(|(m, _)| *m == l) {
                    self.root.args.entry(alias).or_insert_with(|| v.clone());
                }
            }
        }
        for (name, ty) in &of.consts {
            let value = match self.env.is_constant_too(name) {
                false => self.cx.handed(ty, name),
                true => Value::Unknown,
            };
            if let Value::Word(n, Int::Usize) = self.cx.force(&value) {
                self.cx.counts.borrow_mut().insert(name.to_string(), n);
            }
            self.root.params.insert(name.to_string(), value);
        }
        locals.iter().for_each(|(_, v)| self.cx.finds_cells(v, 0));
        // The type of what is returned has a size too, and that is known before it is.
        let types = locals.iter().filter_map(|(l, _)| f.ty_of(*l)).map(|t| (t, true));
        let room = types.chain([(&f.ret_ty, false)]).map(|(t, there)| self.cx.has_room(t, there));
        let room = room.fold(smt::truth(true), smt::and);
        let promises = self.root.promises.clone();
        let clauses: Vec<&Clause> = promises.clauses().collect();
        let known: BTreeSet<String> = self
            .root
            .args
            .keys()
            .cloned()
            .chain(f.local_names.values().cloned())
            .chain(["ret".to_string(), "result".to_string()])
            .collect();
        if let Some(c) = claim {
            let place = Written::for_a_function(c.source);
            let bindings;
            let whose = match of.source {
                Some(s) if std::ptr::eq(s, c.source) => Whose::Mine,
                Some(s) if c.inherited => {
                    bindings = self.env.in_an_impl(c.source, s);
                    Whose::Inherited(c.source, &bindings)
                }
                _ => Whose::Another,
            };
            self.root.words = self.words(&clauses, &known, place, whose)?;
        }

        self.make_given(&promises.requires).map_err(|e| format!("unreadable `requires`: {e}"))?;

        // The precondition. A subscript or a division in it has to be meaningful
        // wherever the precondition itself holds.
        let mem = Memory::default();
        let mut st = State::new(room, mem.clone());
        let mut said = promises.ensures.iter().chain(&promises.invariants);
        let loops = claim.iter().flat_map(|c| &c.source.loops);
        let mut in_loops = loops.flat_map(|l| l.contract.clauses());
        if said.any(|c| c.expr.counts_steps()) || in_loops.any(|t| t.contains("steps")) {
            st.mem.set_steps(smt::word(0, 64));
        }
        let pre = self.at_entry(&promises.requires, None);
        let (pre, mut needs) = pre.map_err(|e| format!("unreadable `requires`: {e}"))?;
        st.assume(pre.yes);
        if let Some(size) = self.mode.size {
            for v in self.root.args.values().chain(self.root.params.values()) {
                let n = match self.follow(&st, v) {
                    Value::Seq(s) => s.len,
                    Value::Word(n, int) if size.numbers && int != Int::Char => n,
                    _ => continue,
                };
                st.assume(smt::eq_const(n, size.len.into()));
            }
        }
        st.absorb(self.cx);

        // Read the other clauses once against arbitrary values of the right types,
        // so one that cannot be read is refused even if no path gets to it.
        if !promises.ensures.is_empty() {
            let ret = self.cx.any(&f.ret_ty, "ret");
            let post = self.at_entry(&promises.ensures, Some(&ret));
            let (_, more) = post.map_err(|e| format!("unreadable `ensures`: {e}"))?;
            let before = needs.len();
            needs.extend(more.into_iter().filter(|n| n.of_entry));
            if needs.len() == before {
                // What is true of a value that no path returned is of no use.
                self.cx.take_facts();
            }
        }
        if !promises.panics_if.is_empty() {
            let one = |c: &Clause| self.at_entry(std::slice::from_ref(c), None);
            let all = promises.panics_if.iter().map(one).collect::<Result<Vec<_>, _>>();
            let all = all.map_err(|e| format!("unreadable `panics_if`: {e}"))?;
            let mut when = smt::truth(false);
            for (truth, more) in all {
                when = smt::or(when, truth.yes);
                needs.extend(more);
            }
            self.root.may_panic = self.own_name().map(|name| (name, when));
        }
        if let Some(c) = &promises.decreases {
            let whole = self.named_whole(&c.expr, &mem);
            self.root.measure = match whole {
                Some(whole) => Some(whole),
                None => {
                    let none = BTreeMap::new();
                    let m = self.scope(self.root_names(&none, None), &mem, None).measure(&c.expr);
                    let (measure, more) =
                        m.map_err(|e| format!("unreadable `decreases`: {}", c.blame(e)))?;
                    needs.extend(more);
                    Some(Size::Number(measure))
                }
            };
        }
        st.absorb(self.cx);

        self.cx.pin(&smt::pinned_vars(st.path));
        smt::usually(st.path);

        for need in needs {
            if self.out_of_budget() {
                return Ok(());
            }
            if !self.always(st.path, need.cond) {
                return Err(format!(
                    "the precondition does not imply {}, and a clause means nothing without it",
                    need.what
                ));
            }
        }
        if self.out_of_budget() {
            return Ok(());
        }
        if !promises.requires.is_empty() && self.never(st.path) {
            self.oblige(ObligationKind::VacuousPrecondition, Verdict::Unsat);
            return Ok(());
        }
        if f.arg_locals.iter().any(|l| f.ty_of(*l).is_some_and(|t| self.cx.layouts.has_no_value(t)))
        {
            // Nobody can call it.
            return Ok(());
        }
        let Some(entry) = f.blocks.first().map(|b| b.id) else {
            self.unknown("function has no basic blocks");
            return Ok(());
        };
        self.confirm(f)?;
        self.frames.insert(0, f);
        let mut frame = Frame { f, call: 0, depth: 0, cfg: self.cfg(f), loops: Rc::default() };
        for (l, value) in locals {
            let _ = st.mem.write(self.cx, &frame.local(l), value, || Value::Unknown);
        }
        self.root.entry = st.mem.clone();
        let own = claim.map(|c| (&promises, c.source));
        let contracts = self.loop_contracts(&frame, own)?;
        let args = self.root.args.clone();
        frame.loops = Rc::new(Loops { contracts, args, entry: st.mem.clone() });
        let mut region = Region::body(entry, st);
        while self.run_some(&frame, &mut region) {
            // Each as it comes: there may be no time left when the last one does.
            std::mem::take(&mut region.returned).into_iter().for_each(|st| self.returned(st));
        }
        if let (false, Some(name)) = (promises.panics_if.is_empty(), self.report.brought.first()) {
            let why = format!(
                "`panics_if:` says for which input the function panics, and not when {name} does"
            );
            self.trace.clear();
            self.unknown(why);
        }
        if self.cx.thawed.get() {
            self.trace.clear();
            self.unknown("something is written where a `&` or a given `*const` leads");
        }
        if self.cx.left_empty.get() {
            self.trace.clear();
            self.unknown(
                "something that need not have been written is put where a value has to be",
            );
        }
        Ok(())
    }

    /// Check the postcondition on a path that returned.
    fn returned(&mut self, mut st: State) {
        self.report.returned_paths += 1;
        self.nothing_dangles(&st);
        self.keeps_invariants(&st);
        if self.root.promises.ensures.is_empty() || self.out_of_budget() || self.mode.keeps {
            return;
        }
        let ret = Loc::slot(Slot::Local { call: 0, local: 0 });
        let ret = st.mem.read(self.cx, &ret);
        st.absorb(self.cx);
        let asked: Vec<Value> = self.root.args.values().chain([&ret]).cloned().collect();
        self.look_in_all(&mut st, &asked);
        let entry = self.root.entry.clone();
        let none = BTreeMap::new();
        let names = Names { steps: st.mem.steps(), ..self.root_names(&none, Some(&entry)) };
        let clauses = self.each_clause(&self.root.promises.ensures, names, &st.mem, Some(&ret));
        // It is the function that promises them, not the statement that ran last.
        self.trace.clear();
        let clauses = match clauses {
            Err(e) => return self.unknown(format!("unreadable `ensures`: {e}")),
            Ok(clauses) => clauses,
        };
        st.absorb(self.cx);
        for (clause, post, needs) in clauses {
            match self.meaningful(st.path, &needs) {
                Err(why) => self.unknown(why),
                Ok(()) => {
                    self.oblige_clause(ObligationKind::Postcondition, clause, st.path, post);
                }
            }
        }
    }

    /// Show that what a function gives back, and what it leaves in what it was given, is
    /// there still. Only `unsafe` code can do otherwise.
    fn nothing_dangles(&mut self, st: &State) {
        if !self.cx.lets_loose || self.out_of_budget() {
            return;
        }
        let ret = st.mem.held(self.cx, &Loc::slot(Slot::Local { call: 0, local: 0 }));
        let ty = self.root.f.map(|f| f.ret_ty.clone());
        self.returns_none_loose(st, &ret, ty.as_ref(), Some(0));
        self.leaves_none_loose(st, 0);
        self.kept_none_loose(st, Some(0));
        let mut all = vec![(ret, ty)];
        // Who calls an `unsafe` function has to know what it does with what it is given.
        let has = match self.root.source.is_some_and(|s| s.is_unsafe) {
            true => Vec::new(),
            false => self.given_values(),
        };
        for (v, ty) in has {
            let Value::Ref(at) = self.cx.force(&v) else { continue };
            let (v, ty) = (st.mem.held_target(self.cx, &at), ty.map(|ty| ty.referent().clone()));
            // What is dropped is not looked at any more, but for what is dropped with it.
            match self.root.f.is_some_and(|f| self.env.is_drop(f)) {
                true => self.not_freed(st, &v, ty.as_ref(), "what is dropped was freed already"),
                false => all.push((v, ty)),
            }
        }
        self.hands_over(st, &all, &[], &LEFT);
    }

    /// The arguments with their types.
    fn given_values(&self) -> Vec<(Value, Option<Ty>)> {
        let named =
            self.root.param_names.iter().zip(self.root.f.map_or(&[][..], |f| &f.arg_locals));
        let ty = |name: &String| {
            let (_, local) = named.clone().find(|(n, _)| *n == name)?;
            self.root.f.and_then(|f| f.ty_of(*local)).cloned()
        };
        self.root.args.iter().map(|(name, v)| (v.clone(), ty(name))).collect()
    }

    /// The contract's clauses at entry, with `ret` standing for `ret` when given.
    fn at_entry(
        &self,
        clauses: &[Clause],
        ret: Option<&Value>,
    ) -> Result<(Truth, Vec<Need>), String> {
        let mem = Memory::default();
        let none = BTreeMap::new();
        let steps = ret.map(|_| self.cx.hidden(64));
        let names = Names { steps, ..self.root_names(&none, ret.map(|_| &mem)) };
        self.holds(clauses, names, &mem, ret)
    }

    /// The names in the contract of the function being verified.
    fn root_names<'n>(
        &'n self,
        none: &'n BTreeMap<String, String>,
        entry: Option<&'n Memory>,
    ) -> Names<'n> {
        let values = &self.root.args;
        let entry = entry.map(|mem| (values, mem));
        Names { values, unclear: none, words: &self.root.words, entry, steps: None }
    }

    pub(crate) fn scope<'s>(
        &'s self,
        names: Names<'s>,
        now: &'s Memory,
        ret: Option<&'s Value>,
    ) -> Scope<'s, 'a> {
        let Names { values: names, unclear, words, entry, steps } = names;
        Scope { cx: self.cx, names, unclear, words, now, entry, ret, steps }
    }

    /// When every one of these clauses is true, and what they need to mean anything.
    pub(crate) fn holds(
        &self,
        clauses: &[Clause],
        names: Names<'_>,
        now: &Memory,
        ret: Option<&Value>,
    ) -> Result<(Truth, Vec<Need>), String> {
        let mut all = Truth::of(true);
        let mut needs = Vec::new();
        for (_, t, more) in self.each_clause(clauses, names, now, ret)? {
            all = all.and(t);
            needs.extend(more);
        }
        Ok((all, needs))
    }

    /// [`Machine::holds`], for each clause and with its text. A clause is read where the
    /// ones before it are true: they are owed on their own.
    pub(crate) fn each_clause(
        &self,
        clauses: &[Clause],
        names: Names<'_>,
        now: &Memory,
        ret: Option<&Value>,
    ) -> Result<Vec<(String, Truth, Vec<Need>)>, String> {
        each_of(self.scope(names, now, ret), clauses)
    }

    /// Whether what a clause needs holds on a path.
    pub(crate) fn meaningful(&self, path: Pred, needs: &[Need]) -> Result<(), Stuck> {
        for need in needs {
            if !self.always(path, need.cond) {
                return Err(format!(
                    "{} does not follow on this path, and a clause means nothing without it",
                    need.what
                ));
            }
        }
        Ok(())
    }

    /// What the words of these clauses stand for where they are written.
    pub(crate) fn words(
        &mut self,
        clauses: &[&Clause],
        known: &BTreeSet<String>,
        by: Written<'_>,
        whose: Whose<'_>,
    ) -> Result<Words, String> {
        let Written { scope, generics, .. } = by;
        let mine = matches!(whose, Whose::Mine);
        let chosen = self.root.bindings.clone();
        let of = match whose {
            Whose::Mine => self.root.source.map(|f| (f, &chosen)),
            Whose::Inherited(f, bindings) => Some((f, bindings)),
            Whose::Another => None,
        };
        let called: BTreeSet<&str> = clauses.iter().flat_map(|c| c.expr.methods()).collect();
        let bound = clauses.iter().flat_map(|c| c.expr.bound());
        let mut words = self.env.typed(&by, &called, of.map(|of| of.1));
        bound.for_each(|n| drop(words.types.remove(n)));
        words.scope = Some(scope);
        let all = self.env.specs.krate.generics(scope).into_iter().chain(generics);
        let all = all.chain(by.function.iter().flat_map(|f| &f.generics));
        words.hidden = all.filter(|g| g.constant.is_none()).map(|g| g.name.clone()).collect();
        let out = &mut words.consts;
        for name in clauses.iter().flat_map(|c| c.expr.calls()) {
            if let Some(f) = self.env.contract_fn(&self.cx.layouts, scope, name, of) {
                out.insert(format!("{name}()"), Value::Fn(f.into()));
            }
        }
        for name in clauses.iter().flat_map(|c| c.expr.names()) {
            if known.contains(name) || out.contains_key(name) {
                continue;
            }
            // A parameter hides a constant of its name.
            let params = &self.env.specs.krate.const_params(scope);
            let own = generics.iter().any(|g| g.name == name) || self.root.named.contains(name);
            if own || params.iter().any(|(n, _)| *n == name) {
                let value = self.root.params.get(name).filter(|_| mine);
                out.insert(name.to_string(), value.cloned().unwrap_or(Value::Unknown));
                continue;
            }
            match self.env.contract_const(&self.cx.layouts, scope, name, of) {
                Ok(Some(c)) => {
                    let (value, compiles) = self.defined(c);
                    out.insert(name.to_string(), value);
                    words.compiles.extend(compiles.map(|p| (name.to_string(), p)));
                }
                Ok(None) => {
                    let path = self.env.imported(scope, name);
                    let value = path.and_then(|p| self.library_constant(&p));
                    let brought = |m: &mut Self| m.brought_by_name(scope, name).filter(|_| mine);
                    out.extend(value.or_else(|| brought(self)).map(|v| (name.to_string(), v)));
                }
                Err(()) => {
                    return Err(format!("the constant `{name}` could not be told from another"));
                }
            }
        }
        Ok(words)
    }
}
