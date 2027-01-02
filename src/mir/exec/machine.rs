//! The symbolic executor: run every path of a body, collecting what must hold.

use crate::mir::contract::Truth;
use crate::mir::exec::attempts::Mode;
use crate::mir::exec::budget::{DEFAULT_UNWIND, ROUNDS_PER_BLOCK, TimeBudget, path_budget};
use crate::mir::exec::cfg::Cfg;
use crate::mir::exec::infer::{Bounds, GivenUp};
use crate::mir::exec::loops::{LoopContract, LoopContracts, Loops};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::obligation::{MirReport, Obligation, ObligationKind, Unexplored};
use crate::mir::exec::panics::{May, Saying};
use crate::mir::exec::pointer::UNSAID;
use crate::mir::exec::root::Root;
use crate::mir::exec::state::{Flow, Frame, Region, State};
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::untouched::Fields;
use crate::mir::exec::value::{Iter, Loc, Slot, Target, Value, constant};
use crate::mir::link::{Linked, library};
use crate::mir::parse::{At, Block, Int, Len, MirFn, Rvalue, Stmt, Term};
use crate::smt::until::Effort;
use crate::smt::{self, Pred, Verdict};
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// What is said of a function whose paths are more than are followed.
pub(crate) const TOO_MANY_PATHS: &str = "path budget exhausted";
/// And of a loop without a contract that goes round more often than it is run.
pub(crate) const TOO_MANY_ROUNDS: &str = "loop unwound past";
/// In front of what a closure does that is run by itself, where that is no panic.
pub(super) const UNDEFINED: &str = "undefined behaviour: ";

/// The most rounds of a loop that is run with an input of a known size.
const MAX_ROUNDS: u32 = 200;
/// How many rounds more a loop is run that goes over something with no more items than that.
const MORE_ROUNDS: u32 = 32;

/// One verification run.
pub(crate) struct Machine<'m, 'a> {
    pub(crate) env: &'a Linked<'a>,
    pub(crate) cx: &'m Symbols<'a>,
    pub(crate) report: MirReport,
    /// The function being verified and its contract.
    pub(crate) root: Root<'a>,
    /// False when the build being verified has its overflow checks off, so a method
    /// of `core` that would panic in a debug build wraps instead.
    pub(crate) overflow_checks: bool,
    /// Constants evaluated so far. `None` while one is being evaluated.
    pub(crate) constants: BTreeMap<String, Option<Value>>,
    /// What calls methods of a value any number of times, with anything.
    pub(crate) often: BTreeSet<String>,
    /// The functions of the library that were called of which what they give is not followed.
    pub(crate) unfollowed: BTreeSet<String>,
    /// When a constant has a value, for those that need not have one. `None` where that is not
    /// known.
    pub(crate) compiles: BTreeMap<String, Option<Pred>>,
    /// Those of them that were read since [`Self::as_compiled`].
    pub(crate) compiled: Vec<(String, Option<Pred>)>,
    /// The bodies whose fields are what the source says.
    confirmed: BTreeSet<*const MirFn>,
    cfgs: BTreeMap<*const MirFn, Rc<Cfg>>,
    /// The bodies that were run so far, by the number of the call.
    pub(super) frames: BTreeMap<u32, &'a MirFn>,
    /// The contracts of the loops in the bodies called so far.
    pub(crate) called_loops: BTreeMap<*const MirFn, LoopContracts>,
    /// The constants that numbers of a body may stay inside of.
    pub(super) bounds: BTreeMap<*const MirFn, Bounds>,
    /// Which fields a function can change of what an argument leads to, where that was asked.
    pub(super) changed: RefCell<BTreeMap<(*const MirFn, usize), Option<Fields>>>,
    /// True while a constant is worked out. A loop on the way is run to its end then,
    /// whatever contract it has: an invariant says less than the value.
    pub(crate) exact: bool,
    /// Whether that is one of the source, and not what a contract calls.
    pub(super) in_a_constant: bool,
    clock: Option<TimeBudget>,
    blocks_run: usize,
    /// How many blocks the function has, with those of what it calls once for each call.
    blocks: usize,
    /// The calls that were counted: what was called, and where.
    entered: BTreeSet<(*const MirFn, Option<At>)>,
    pub(crate) block_budget: usize,
    /// Set once a budget ran out. What was not explored is reported, not assumed.
    pub(super) halted: bool,
    /// Where in the report the first of what is sought is.
    failed: Option<usize>,
    /// Set for a run that a contract asked for: when it panics, and how. Nothing is to be
    /// shown there, only told.
    pub(crate) owed: Option<Vec<(Pred, String)>>,
    /// The same for what is not known to be defined, where somebody else can show that it is.
    pub(crate) unclear: Option<Vec<(Pred, String)>>,
    /// Where the run is in each of the bodies it is in, outermost first.
    pub(crate) trace: Vec<At>,
    /// The calls that it is in, and the number of the first one that it can have made.
    pub(crate) active: Vec<u32>,
    pub(crate) first_call: u32,
    /// When a result came out that the library says nothing of, or a number of steps that is
    /// only the most there can be, and which.
    pub(crate) unsaid: Vec<(Pred, Stuck)>,
    /// When a `fmt` that came with a type gave an error, and the type.
    pub(crate) not_printed: Vec<(Pred, String)>,
    /// Each `static` that is made of atomics, by where it is.
    pub(crate) statics: BTreeMap<Slot, String>,
    /// Whether these still have what they were given at the start, if nobody else writes there.
    pub(crate) at_start: bool,
    /// How many values are being dropped that are in an `Rc`, one in the other.
    pub(super) shared_depth: u32,
    /// The type whose layout the last question was about, where that kept it open.
    layout: Option<String>,
    /// How many calls it is in whose steps are counted as a whole.
    pub(crate) quiet: u32,
    /// The closures whose bodies got all that they hold, by type, and where they were called.
    pub(crate) spent: Vec<(String, Pred)>,
    /// The code that is not here of which a call was counted as one step.
    pub(crate) one_each: RefCell<BTreeSet<String>>,
    /// How often a function can panic that says when it does.
    pub(super) times_it_may: usize,
    /// What those say that were run, and `None` for the others.
    pub(super) say_when: BTreeMap<*const MirFn, Option<Rc<Saying>>>,
    /// Those that are being run, by the call.
    pub(super) may_panic: BTreeMap<u32, May>,
    pub(crate) mode: Mode,
    pub(crate) given_up: GivenUp,
    /// Whether what is being run can do nothing undefined by itself, where that is asked for.
    pub(crate) careful: bool,
}

/// A path that cannot go on, with what stopped it. The report names it, and a report
/// that names one is not a proof.
pub(crate) type Stuck = String;

/// A place in the report.
pub(crate) struct Mark {
    obligations: usize,
    unknown: usize,
    owed: usize,
    unclear: usize,
    times_it_may: usize,
}

impl<'m, 'a> Machine<'m, 'a> {
    pub(crate) fn new(
        env: &'a Linked<'a>,
        cx: &'m Symbols<'a>,
        root: Root<'a>,
        clock: Option<TimeBudget>,
        overflow_checks: bool,
    ) -> Machine<'m, 'a> {
        let report = MirReport {
            function: root.f.map(|f| f.name.clone()).unwrap_or_default(),
            ..Default::default()
        };
        Machine {
            env,
            cx,
            report,
            overflow_checks,
            constants: BTreeMap::new(),
            often: BTreeSet::new(),
            unfollowed: BTreeSet::new(),
            compiles: BTreeMap::new(),
            compiled: Vec::new(),
            confirmed: Default::default(),
            cfgs: BTreeMap::new(),
            frames: BTreeMap::new(),
            called_loops: BTreeMap::new(),
            bounds: BTreeMap::new(),
            changed: RefCell::default(),
            exact: false,
            in_a_constant: false,
            clock,
            blocks_run: 0,
            blocks: root.f.map_or(0, |f| f.blocks.len()),
            entered: BTreeSet::new(),
            block_budget: path_budget(root.promises.unwind),
            root,
            halted: false,
            failed: None,
            owed: None,
            unclear: None,
            trace: Vec::new(),
            active: Vec::new(),
            first_call: cx.calls_made(),
            unsaid: Vec::new(),
            not_printed: Vec::new(),
            statics: BTreeMap::new(),
            at_start: true,
            shared_depth: 0,
            layout: None,
            quiet: 0,
            spent: Vec::new(),
            one_each: RefCell::default(),
            times_it_may: 0,
            say_when: BTreeMap::new(),
            may_panic: BTreeMap::new(),
            mode: Mode::default(),
            given_up: GivenUp::default(),
            careful: false,
        }
    }

    /// Whether what Rust leaves open is chosen here. A formula cannot: it is asked about any
    /// number of elements, each with a choice of its own.
    pub(crate) fn chooses(&self) -> bool {
        self.owed.is_none()
    }

    pub(crate) fn unknown(&mut self, why: impl Into<String>) {
        let at = self.here();
        self.report.unknown_paths.push(Unexplored { why: why.into(), at });
    }

    /// Where the run is: the statement, then the calls it is in, innermost first.
    fn here(&self) -> Vec<At> {
        self.trace.iter().rev().filter(|at| at.line > 0).copied().collect()
    }

    pub(crate) fn oblige(&mut self, kind: ObligationKind, verdict: Verdict) {
        self.report_obligation(kind, None, verdict, None);
    }

    /// Require a clause of a contract to be true wherever `path` is.
    pub(crate) fn oblige_clause(
        &mut self,
        kind: ObligationKind,
        clause: String,
        path: Pred,
        truth: Truth,
    ) {
        let ask = |m: &Self, path| m.prove(path, truth.yes);
        let verdict = self.whatever_the_layout(path, smt::not(truth.yes), ask);
        self.report_obligation(kind, Some(clause), verdict, Some(truth.no));
    }

    /// What `ask` finds out about something on a path that is wrong when `wrong` holds. Where
    /// that is about the size of a type which rustc lays out as it likes, no input chooses it.
    /// It is wrong then if one input makes it so with every size that rustc may give it now, and
    /// open if only another size would.
    pub(crate) fn whatever_the_layout(
        &mut self,
        path: Pred,
        wrong: Pred,
        ask: impl Fn(&Self, Pred) -> Verdict,
    ) -> Verdict {
        let mut verdict = ask(self, path);
        if !matches!(verdict, Verdict::Counterexample(_)) {
            return verdict;
        }
        let Some((ty, now)) = self.cx.depends_on_layout(smt::and(path, wrong)) else {
            return verdict;
        };
        let mut same = smt::truth(true);
        let mut is_wrong = !now.is_empty();
        for now in now {
            verdict = ask(self, smt::and(path, smt::and(now, same)));
            let Verdict::Counterexample(input) = &verdict else {
                is_wrong = false;
                break;
            };
            same = self.cx.is_shown_the_same(input);
        }
        if is_wrong {
            return verdict;
        }
        self.layout = Some(ty);
        Verdict::Unknown
    }

    /// `no` is when the clause that failed is false, which is not all there is besides true.
    fn report_obligation(
        &mut self,
        kind: ObligationKind,
        clause: Option<String>,
        verdict: Verdict,
        no: Option<Pred>,
    ) {
        if self.mode.keeps && !kind.is_about_the_rest() {
            return;
        }
        let mut open: Vec<Stuck> = Vec::new();
        let layout = self.layout.take().filter(|_| verdict == Verdict::Unknown);
        open.extend(layout.map(|ty| format!("how `{ty}` is laid out is for rustc to choose")));
        for (_, why) in self.unsaid.iter().rev().filter(|_| verdict == Verdict::Unknown) {
            if open.len() < 3 && !open.contains(why) {
                open.push(why.clone());
            }
        }
        let hung_on = self.cx.hung_on.take().filter(|_| verdict == Verdict::Unknown);
        open.extend(hung_on.map(|what| format!("{what} is not known here")));
        if verdict == Verdict::Unknown && open.is_empty() {
            let methods = self.report.brought.iter().filter(|name| name.starts_with("`<"));
            open.extend(methods.take(3).map(|name| {
                format!("it hangs on what {name} gives, and nothing here says what that is")
            }));
            open.extend(
                self.often.iter().take(3).map(|name| {
                    format!("it hangs on what {name} writes, and that is not known here")
                }),
            );
            open.extend(
                self.unfollowed
                    .iter()
                    .take(3)
                    .map(|name| format!("it hangs on what {name} gives, and that is not followed")),
            );
            let constants = self.constants.keys().filter(|name| self.is_a_brought_constant(name));
            open.extend(
                constants.take(3).map(|name| {
                    format!("it hangs on what `{name}` is, and nothing here says that")
                }),
            );
        }
        if verdict == Verdict::Unknown && self.cx.left_some_out() {
            open.push(
                "an invariant was not taken up of a value that is deep inside another".into(),
            );
        }
        let input = match &verdict {
            // Only the last query's input is there to be read, and this is it.
            Verdict::Counterexample(c) => {
                let last = c.iter().all(|(v, _, value)| smt::found(v) == Some(value));
                last.then(|| self.cx.input(no))
            }
            _ => None,
        };
        let at = self.here();
        let (input, valueless) = input.unzip();
        let valueless = valueless.unwrap_or(false);
        let o = Obligation { kind, verdict, input, clause, valueless, open, at };
        if self.mode.seeks.is(&o) && !self.has_failed() {
            self.failed = Some(self.report.obligations.len());
        }
        self.report.obligations.push(o);
    }

    /// Whether `goal` is true wherever `path` is.
    pub(crate) fn prove(&self, path: Pred, goal: Pred) -> Verdict {
        // Each part of it was often asked about before, and an input is of use only for one that
        // does not hold.
        if self.always(path, goal) {
            return Verdict::Valid;
        }
        let deadline = self.clock.map(|c| c.deadline());
        let ask = |path| {
            let ask = |known| smt::until::prove_implies(smt::and(path, known), goal, deadline);
            self.cx.decide(smt::and(path, smt::not(goal)), &ask, &|v| v.is_proved())
        };
        self.vouched(path, smt::and(path, smt::not(goal)), &ask, &|v| v.is_proved())
    }

    /// The answer to a question about `path`, for which an input is one that `wrong` is true of.
    /// One that is not `good` has to be so without what the library leaves open: an input that
    /// fails only where a result means nothing need not fail with the library that there is.
    /// Nor may it be about what a method gave that nobody here has.
    fn vouched(
        &self,
        mut path: Pred,
        wrong: Pred,
        ask: &dyn Fn(Pred) -> Verdict,
        good: &dyn Fn(&Verdict) -> bool,
    ) -> Verdict {
        let mut answer = ask(path);
        if good(&answer) || answer == Verdict::Unknown {
            return answer;
        }
        if self.cx.left_some_out() || self.cx.is_about_a_guess(wrong) {
            return Verdict::Unknown;
        }
        if let Some(apart) = self.cx.when_apart() {
            path = smt::and(path, apart);
            answer = ask(path);
            if good(&answer) {
                return Verdict::Unknown;
            }
        }
        if let Some((quiet, what)) = self.cx.when_quiet(wrong) {
            path = smt::and(path, quiet);
            answer = ask(path);
            if good(&answer) {
                *self.cx.hung_on.borrow_mut() = Some(what);
                return Verdict::Unknown;
            }
        }
        let near = self.cx.when_near_are_apart(wrong);
        if near.as_ref().is_none_or(|near| !near.is_empty()) {
            let is_open = near.is_none();
            path = near.into_iter().flatten().fold(path, smt::and);
            answer = ask(path);
            if is_open || good(&answer) {
                let what = "what two places have in common whose addresses are compared";
                *self.cx.hung_on.borrow_mut() = Some(what.into());
                return Verdict::Unknown;
            }
        }
        let mut open = self.cx.off_the_page(wrong);
        open.extend(self.unsaid.iter().map(|(when, _)| *when));
        if open.is_empty() {
            return answer;
        }
        match ask(smt::and(path, smt::not(smt::any(&open)))) {
            answer if good(&answer) => Verdict::Unknown,
            answer => answer,
        }
    }

    /// An input that takes `path` and that `wrong` is true of.
    pub(crate) fn find_where(&self, path: Pred, wrong: Pred) -> Verdict {
        match self.cannot_be(path, wrong) {
            true => Verdict::Unsat,
            false => self.find(smt::and(path, wrong)),
        }
    }

    /// Whether a few conditions of `path` tell that `wrong` is never true on it.
    fn cannot_be(&self, path: Pred, wrong: Pred) -> bool {
        let deadline = self.clock.map(|c| c.deadline());
        let ask = |all| smt::until::is_soon_possible(all, Effort::Little, deadline);
        self.cx.few_rule_out(path, wrong, &ask)
    }

    /// An input that takes `path`.
    pub(crate) fn find(&self, path: Pred) -> Verdict {
        if self.never(path) {
            return Verdict::Unsat;
        }
        self.vouched(path, path, &|path| self.find_any(path), &|v| *v == Verdict::Unsat)
    }

    /// The same, where it does not matter whether there is such an input with every library.
    pub(crate) fn find_any(&self, path: Pred) -> Verdict {
        let deadline = self.clock.map(|c| c.deadline());
        let ask = |known| smt::until::find_model(smt::and(path, known), deadline);
        self.cx.decide(path, &ask, &|v| *v == Verdict::Unsat)
    }

    /// Whether a path need not be followed, because no input takes it. Where that is hard to tell
    /// it is followed: what is asked about on the way is mostly easier, and there is time for it.
    pub(crate) fn is_dead(&self, path: Pred) -> bool {
        let deadline = self.clock.map(|c| c.deadline());
        let ask = |all| smt::until::is_soon_possible(all, Effort::Fair, deadline);
        self.cx.is_ruled_out(path, &ask)
    }

    /// Whether [`Self::find`] finds that there is no input. This is much faster where there
    /// is one, since one that was found for something else can do.
    pub(crate) fn never(&self, path: Pred) -> bool {
        let deadline = self.clock.map(|c| c.deadline());
        self.cx.is_never(path, &|all| smt::until::is_possible(all, deadline)) == Some(true)
    }

    /// Whether [`Self::never`] says yes without more of a search than this.
    pub(crate) fn soon_never(&self, path: Pred, effort: Effort) -> bool {
        self.soon(path, effort) == Some(true)
    }

    /// The same, and `None` where that was given up.
    pub(crate) fn soon(&self, path: Pred, effort: Effort) -> Option<bool> {
        let deadline = self.clock.map(|c| c.deadline());
        self.cx.is_never(path, &|all| smt::until::is_soon_possible(all, effort, deadline))
    }

    /// Whether [`Self::prove`] proves `goal`, for one who needs no input for which it is wrong.
    pub(crate) fn always(&self, path: Pred, goal: Pred) -> bool {
        let wrong = smt::not(goal);
        self.cannot_be(path, wrong) || self.never(smt::and(path, wrong))
    }

    /// The same without much of a search.
    pub(crate) fn soon_always(&self, path: Pred, goal: Pred) -> bool {
        let wrong = smt::not(goal);
        self.cannot_be(path, wrong) || self.soon_never(smt::and(path, wrong), Effort::Little)
    }

    /// Report a panic reachable under `when`, and go on assuming it did not happen.
    pub(crate) fn panic_if(&mut self, st: &mut State, when: Pred, message: impl Into<String>) {
        st.absorb(self.cx);
        let before = st.path;
        let message = message.into();
        // A closure that was run by itself did it.
        if let Some(what) = message.strip_prefix(UNDEFINED) {
            self.memory_if(st, when, what);
            return st.assume(smt::not(when));
        }
        st.assume(smt::not(when));
        let both = smt::and(before, when);
        if self.owed.is_some() {
            // `x % 2` is checked too, and nothing is told of it.
            return self.tells_of(both, message);
        }
        if self.mode.keeps {
            return self.seen_after_a_panic(st, both);
        }
        let Some(before) = self.unsaid_on(before, both, &message) else { return };
        let ask = |m: &Self, path| m.find_where(path, when);
        let verdict = self.whatever_the_layout(before, when, ask);
        self.oblige(ObligationKind::Panic { message }, verdict);
    }

    /// A panic `core` guards with an overflow check, which a release build leaves out.
    pub(crate) fn overflow_if(&mut self, st: &mut State, when: Pred, message: impl Into<String>) {
        if self.overflow_checks {
            self.panic_if(st, when, message);
        }
    }

    pub(crate) fn frame(&mut self, f: &'a MirFn, depth: u32) -> Frame<'a> {
        let call = self.cx.next_call();
        self.frames.insert(call, f);
        Frame { f, call, depth, cfg: self.cfg(f), loops: Rc::default() }
    }

    pub(crate) fn cfg(&mut self, f: &'a MirFn) -> Rc<Cfg> {
        self.cfgs.entry(f).or_insert_with(|| Rc::new(Cfg::new(f))).clone()
    }

    /// Run `work` on budgets of its own, for a computation that is not one of the
    /// function's paths.
    pub(crate) fn aside<R>(&mut self, work: impl FnOnce(&mut Self) -> R) -> (R, MirReport) {
        let outer = std::mem::take(&mut self.report);
        let run = std::mem::take(&mut self.blocks_run);
        let trace = self.trace.clone();
        let failed = self.failed.take();
        let out = work(self);
        self.trace = trace;
        self.failed = failed;
        self.blocks_run = run;
        // A budget that ran out in there was reported in there. Left set, the function's
        // own paths would stop too, with nothing in their report to say so.
        self.halted = false;
        let report = std::mem::replace(&mut self.report, outer);
        report.processor.iter().for_each(|name| self.report.needs(name));
        self.report.may_panic.extend(report.may_panic.iter().cloned());
        (out, report)
    }

    /// Do some work that leaves nothing in the report where it does not come to an end. What
    /// it reported until then comes with the reason.
    pub(crate) fn attempt<R>(
        &mut self,
        work: impl FnOnce(&mut Self) -> Result<R, Stuck>,
    ) -> Result<R, (Stuck, Vec<Obligation>)> {
        let mark = self.mark();
        work(self).map_err(|why| (why, self.forget(&mark)))
    }

    /// Whether there is something in the report that says all there is to say. It is looked up
    /// each time: what is taken out of the report again ended nothing.
    pub(crate) fn has_failed(&self) -> bool {
        let there = self.failed.and_then(|i| self.report.obligations.get(i));
        there.is_some_and(|o| self.mode.seeks.is(o))
    }

    /// How much there is in the report by now.
    pub(crate) fn mark(&self) -> Mark {
        let obligations = self.report.obligations.len();
        let unknown = self.report.unknown_paths.len();
        let all = |of: &Option<Vec<(Pred, String)>>| of.as_ref().map_or(0, Vec::len);
        let (owed, unclear) = (all(&self.owed), all(&self.unclear));
        Mark { obligations, unknown, owed, unclear, times_it_may: self.times_it_may }
    }

    /// Take out of the report what came after a mark.
    pub(crate) fn forget(&mut self, since: &Mark) -> Vec<Obligation> {
        if let Some(owed) = &mut self.owed {
            owed.truncate(since.owed);
        }
        if let Some(unclear) = &mut self.unclear {
            unclear.truncate(since.unclear);
        }
        if !self.halted {
            self.report.unknown_paths.truncate(since.unknown);
        }
        self.report.obligations.split_off(since.obligations)
    }

    /// Whether what ran since a mark can panic, or wrote something.
    pub(crate) fn is_noticed(&self, since: &Mark, before: &Memory, st: &State) -> bool {
        let owed = self.owed.iter().flat_map(|all| &all[since.owed..]);
        let mut owed = owed.map(|(reached, _)| *reached);
        self.report.unknown_paths.len() > since.unknown
            || self.unclear.as_ref().is_some_and(|all| all.len() > since.unclear)
            || self.report.obligations[since.obligations..].iter().any(|o| !o.is_discharged())
            || self.times_it_may > since.times_it_may
            || owed.any(|reached| self.find(reached) != Verdict::Unsat)
            || !st.mem.is_shaken_like(before)
            || !st.mem.changes_since(self.cx, before, None).is_empty()
    }

    /// Whether to stop here, saying so in the report the first time.
    pub(crate) fn out_of_budget(&mut self) -> bool {
        if self.halted {
            return true;
        }
        if let Some(c) = self.clock.filter(TimeBudget::expired) {
            self.unknown(c.reason(self.blocks_run));
            self.halted = true;
        } else if self.blocks_run >= self.block_budget.max(self.blocks * self.rounds_per_block()) {
            let ran = self.blocks_run;
            self.unknown(format!(
                "{TOO_MANY_PATHS} after {ran} blocks; the remainder was not explored"
            ));
            self.halted = true;
        }
        self.halted
    }

    fn rounds_per_block(&self) -> usize {
        ROUNDS_PER_BLOCK[usize::from(self.mode.cuts || self.mode.joins)]
    }

    /// Run a region until no path is left in it.
    pub(crate) fn run(&mut self, frame: &Frame<'a>, region: &mut Region) {
        while self.run_some(frame, region) {}
    }

    /// Run the next block of a region. False when there was no path left in it.
    pub(crate) fn run_some(&mut self, frame: &Frame<'a>, region: &mut Region) -> bool {
        if self.has_failed() {
            region.work.clear();
        }
        if region.work.is_empty() {
            return false;
        }
        // None of those that are at one place may be possible, and there are others still.
        for flow in self.next_to_run(frame, region) {
            self.run_block(frame, flow, region);
        }
        true
    }

    /// The path that goes on, or where paths are joined all those that are where it is, as
    /// one.
    fn next_to_run(&self, frame: &Frame<'a>, region: &mut Region) -> Vec<Flow> {
        if region.work.len() < 2 {
            return region.work.pop().into_iter().collect();
        }
        if !self.mode.joins || self.owed.is_some() {
            // In turn the last one, which gets to the end of long runs, and one that went round
            // the least, which gets to all of the short ones. There can be more than there is
            // time for of either.
            let rounds = |i: &usize| region.work[*i].trips.values().sum::<u32>();
            let last = region.work.len() - 1;
            let next = match self.blocks_run % 2 {
                0 => last,
                _ => (0..=last).rev().min_by_key(rounds).unwrap_or(last),
            };
            return vec![region.work.remove(next)];
        }
        let turns: Vec<Vec<usize>> =
            region.work.iter().map(|f| frame.cfg.turn(f.block, &f.trips)).collect();
        let first = turns.iter().min().cloned();
        let mut here = Vec::new();
        for (flow, turn) in std::mem::take(&mut region.work).into_iter().zip(turns) {
            if Some(&turn) == first.as_ref() { &mut here } else { &mut region.work }.push(flow);
        }
        if here.len() == 1 {
            return here;
        }
        here.retain(|f: &Flow| !(f.unchecked && self.is_impossible(f)));
        let mut out: Vec<Flow> = Vec::new();
        for flow in here {
            let Some(last) = out.pop() else {
                out.push(Flow { unchecked: false, ..flow });
                continue;
            };
            // Of two that one input can take, neither is the only one.
            if !self.never(smt::and(last.state.path, flow.state.path)) {
                out.extend([Flow { unchecked: false, ..flow }, last]);
                continue;
            }
            let (one, other) = (last.state, flow.state);
            let mem = Memory::select(self.cx, other.path, &other.mem, &one.mem);
            out.push(Flow { state: State::either(other, one, mem), ..last });
        }
        out
    }

    fn run_block(&mut self, frame: &Frame<'a>, flow: Flow, region: &mut Region) {
        if self.out_of_budget() {
            region.work.clear();
            return;
        }
        self.blocks_run += 1;
        // A path whose condition cannot hold is not a path. Pruning it here keeps
        // everything after it from being checked under a contradiction, where it
        // would all hold.
        if flow.unchecked && self.is_impossible(&flow) {
            return;
        }
        let Some(block) = frame.f.block(flow.block) else {
            return self.unknown(format!("missing block bb{}", flow.block));
        };
        let others = region.work.len();
        if let Err(why) = self.block(frame, block, Flow { unchecked: false, ..flow }, region) {
            self.unknown(why);
        }
        // The one that leaves a loop goes on first: what is wrong for a small input is found
        // before time runs out for the large ones.
        if let Some(new) = region.work.get_mut(others..).filter(|_| !self.mode.joins) {
            new.sort_by_key(|f| Reverse(frame.cfg.depth(f.block)));
        }
    }

    fn is_impossible(&self, flow: &Flow) -> bool {
        let path = flow.state.path;
        match smt::truth_of(path) {
            Some(b) => !b,
            // A value is the same whichever branches that cannot be taken it is made of, so
            // a run for its value asks only where it could go on for ever.
            None if self.owed.is_some() && flow.trips.is_empty() => false,
            None => self.is_dead(path),
        }
    }

    /// Note where the run is. What a macro of another crate expands to has no place of its
    /// own, and counts as where the path was last.
    fn step(&mut self, frame: &Frame<'a>, flow: &mut Flow, block: &Block, i: usize) {
        if let Some(at) = block.at.get(i).filter(|at| self.env.place(**at).is_some()) {
            flow.at = *at;
        }
        self.trace.resize(frame.depth as usize, At::default());
        self.trace.push(flow.at);
    }

    fn block(
        &mut self,
        frame: &Frame<'a>,
        block: &'a Block,
        mut flow: Flow,
        region: &mut Region,
    ) -> Result<(), Stuck> {
        for (i, s) in block.stmts.iter().enumerate() {
            self.step(frame, &mut flow, block, i);
            // Nothing that another path has read, and failed at, says anything of this one.
            self.compiled.clear();
            self.reads_no_union(frame, true, &s.places());
            match s {
                Stmt::Nop => {}
                Stmt::Dead(local) => flow.state.mem.bury(self.cx, frame.local(*local).slot),
                Stmt::Assume(cond) => {
                    let Value::Bool(holds) = self.operand(frame, &flow.state, cond) else {
                        return Err("an `assume` of what is not known".into());
                    };
                    self.as_compiled(&mut flow.state);
                    self.takes_as_true(&mut flow.state, holds);
                }
                Stmt::Unknown(text) => return Err(format!("unmodelled statement: {text}")),
                Stmt::Assign(dest, rv) => {
                    if let Rvalue::Repeat(_, len @ Len::Param(_)) = rv {
                        if let Some(n) = self.cx.array_len(len) {
                            self.takes(&mut flow.state, n);
                        }
                    }
                    let value = self.rvalue(frame, &mut flow.state, dest, rv)?;
                    self.as_compiled(&mut flow.state);
                    self.store(frame, &mut flow.state, dest, value)?;
                    flow.state.absorb(self.cx);
                }
            }
        }
        self.step(frame, &mut flow, block, block.stmts.len());
        self.compiled.clear();
        self.reads_no_union(frame, matches!(block.term, Term::Call { .. }), &block.term.places());
        let at = flow.at;
        match &block.term {
            Term::Goto(b) => self.enter(frame, block.id, *b, flow, region),
            Term::Return => region.returned.push(flow.state),
            // rustc put it there, after an arm for every variant.
            Term::Unreachable if self.owed.is_some() => {}
            Term::Unreachable => {
                let verdict = self.find(flow.state.path);
                self.oblige(ObligationKind::Unreachable, verdict);
            }
            Term::Assert { cond, negated, msg, msg_args, target } => {
                // A pointer to a value is aligned as its type is, however that may be.
                let address = msg_args.last().filter(|_| msg.contains("misaligned pointer"));
                let address = address.map(|a| self.operand(frame, &flow.state, a));
                let address = address.and_then(|v| v.word());
                let aligned = address.is_some_and(|v| {
                    smt::is_var(v) && self.cx.aligned.borrow().contains(&smt::index(v))
                });
                let holds = match self.operand(frame, &flow.state, cond) {
                    _ if aligned => smt::truth(!*negated),
                    Value::Bool(p) => p,
                    // A debug build asks this of every raw pointer before it is used.
                    _ if msg.contains("pointer dereference") => {
                        return Err(UNSAID.into());
                    }
                    _ => {
                        return Err(format!("unmodelled assert condition: {msg}"));
                    }
                };
                self.as_compiled(&mut flow.state);
                let fails = if *negated { holds } else { smt::not(holds) };
                if !aligned && address.is_some_and(|v| self.cx.may_be_aligned(v)) {
                    let when = smt::and(flow.state.path, fails);
                    self.unless(
                        &flow.state,
                        when,
                        "whether a raw pointer that was cast is aligned",
                    );
                    flow.state.assume(smt::not(fails));
                }
                if msg.contains("pointer dereference") && self.cx.asks_unsaid(fails) {
                    let when = smt::and(flow.state.path, fails);
                    self.unless(&flow.state, when, UNSAID);
                    flow.state.assume(smt::not(fails));
                }
                // The library checks its sums where the crate that uses it does.
                let is_checked = self.overflow_checks || !msg.contains("which would overflow");
                if is_checked || !library::has(frame.f) {
                    self.panic_if(&mut flow.state, fails, as_printed(msg));
                }
                flow.unchecked = true;
                self.enter(frame, block.id, *target, flow, region);
            }
            Term::SwitchInt { discr, cases, otherwise } => {
                let d = self.operand(frame, &flow.state, discr);
                let int = discr.place().and_then(|p| Int::of(&self.place_ty(frame, p)?));
                self.as_compiled(&mut flow.state);
                flow.state.absorb(self.cx);
                let mut rest = flow.state.path;
                let mut arms = Vec::new();
                for (k, target) in cases {
                    let Some(is) = self.equals_case(&d, int, *k) else {
                        return Err("unmodelled switch discriminant".into());
                    };
                    let mut arm = flow.clone();
                    arm.state.assume(is);
                    arm.unchecked = true;
                    rest = smt::and(rest, smt::not(is));
                    arms.push((*target, arm));
                }
                // rustc puts nothing there where it has an arm for each variant that there is.
                let is_tag = matches!(d, Value::Word(v, _)
                    if smt::is_var(v) && self.cx.tags.borrow().contains(&smt::index(v)));
                let is_never = |b: &Block| {
                    b.id == *otherwise && b.stmts.is_empty() && b.term == Term::Unreachable
                };
                if !(is_tag && frame.f.blocks.iter().any(is_never)) {
                    flow.state.path = rest;
                    flow.unchecked = true;
                    arms.push((*otherwise, flow));
                }
                // The last one goes on first. A panic is over soon, and may say it all.
                arms.sort_by_key(|(target, _)| frame.cfg.is_doomed(*target));
                for (target, arm) in arms {
                    self.enter(frame, block.id, target, arm, region);
                }
            }
            Term::Drop { place, target } => {
                if self.counting(&flow.state).is_some() {
                    self.drop_takes(frame, &mut flow.state, place);
                }
                if self.cx.lets_loose {
                    self.leaves_place(frame, &mut flow.state, place);
                }
                let states = self.drop_place(frame, flow.state.clone(), place)?;
                for mut state in states.into_iter().rev() {
                    self.freed_by_drop(frame, &mut state, place);
                    self.moves_out(frame, &mut state, place);
                    let next = Flow { state, unchecked: true, ..flow.clone() };
                    self.enter(frame, block.id, *target, next, region);
                }
            }
            Term::Call { callee, args, dest, diverges, target } => {
                if *diverges {
                    return self.diverging_call(frame, flow.state, callee, args);
                }
                let trips = flow.trips.clone();
                let done = self.call(frame, flow.state, callee, args, dest)?;
                // The path found first runs first.
                for (mut state, value) in done.into_iter().rev() {
                    self.store(frame, &mut state, dest, value)?;
                    state.absorb(self.cx);
                    let next =
                        Flow { block: *target, state, trips: trips.clone(), at, unchecked: true };
                    self.enter(frame, block.id, *target, next, region);
                }
            }
            Term::Unknown(text) => return Err(format!("unmodelled terminator: {text}")),
        }
        Ok(())
    }

    /// Follow the edge `from -> to`.
    pub(crate) fn enter(
        &mut self,
        frame: &Frame<'a>,
        from: usize,
        to: usize,
        mut flow: Flow,
        region: &mut Region,
    ) {
        flow.block = to;
        if let Some(header) = region.within {
            if to == header {
                self.takes(&mut flow.state, smt::word(1, 64));
                region.came_back.push(flow.state);
                return;
            }
            if !frame.cfg.contains(header, to) {
                region.left.push(flow);
                return;
            }
        }
        let contract = frame.loops.contracts.get(&to);
        if let Some(c) = contract.filter(|c| c.cuts() && !self.is_short(frame, c, &flow.state)) {
            self.cut_loop(frame, to, c, flow, region);
            return;
        }
        if frame.cfg.is_header(to) {
            if frame.cfg.contains(to, from) {
                let n = flow.trips.entry(to).or_insert(0);
                *n += 1;
                let bound = contract.and_then(|c| c.unwind).or(self.root.promises.unwind);
                self.report.went_round |= bound.is_none();
                // One of a known size ends by itself.
                let usual = match self.mode.size {
                    _ if self.computes(&flow.state) => u32::MAX - MORE_ROUNDS,
                    Some(_) => MAX_ROUNDS,
                    None => DEFAULT_UNWIND,
                };
                let is_first = *n == usual + 1;
                let is_known = |m: &Self, st: &State| match is_first {
                    true => m.is_soon_over(frame, st),
                    false => *n <= usual + MORE_ROUNDS,
                };
                if *n > bound.unwrap_or(usual) && (bound.is_some() || !is_known(self, &flow.state))
                {
                    self.unwound_past(frame, from, &flow.state, bound);
                    return;
                }
                self.takes(&mut flow.state, smt::word(1, 64));
            } else {
                // Reached from outside: this is a new run of the loop.
                flow.trips.remove(&to);
            }
        }
        region.work.push(flow);
    }

    /// Whether a constant is being worked out that so far hangs on nothing. There is one way
    /// through it then, which rustc went to its end.
    fn computes(&self, st: &State) -> bool {
        self.in_a_constant && smt::truth_of(st.path) == Some(true)
    }

    /// Whether a loop without a contract goes round so few times that it is run.
    fn is_short(&self, frame: &Frame<'a>, contract: &LoopContract, st: &State) -> bool {
        let rounds = || {
            let (_, iter) = contract.counter.as_ref()?;
            let iter = Iter::of(st.mem.read(self.cx, &frame.local(*iter)))?;
            constant(self.cx.settled(self.positions_left(st, &iter)?))
        };
        contract.inferred && rounds().is_some_and(|n| n <= DEFAULT_UNWIND.into())
    }

    /// Whether a loop is over something that has so few items left that it can be run to its end.
    fn is_soon_over(&self, frame: &Frame<'a>, st: &State) -> bool {
        let most = smt::word(MORE_ROUNDS.into(), 128);
        let few = |at: Loc| {
            let is_there = st.mem.holds(&at.slot);
            let v = is_there.then(|| self.cx.force(&st.mem.held(self.cx, &at)))?;
            let v = if let Value::Ref(_) = v { self.follow(st, &v) } else { v };
            let Value::Iter(it) = v else { return None };
            Some(smt::ule(self.positions_left(st, &it)?, most))
        };
        let mut all = frame.f.locals.keys().filter_map(|l| few(frame.local(*l)));
        all.any(|p| {
            let many = smt::not(p);
            self.cannot_be(st.path, many) || self.never_goes_on(smt::and(st.path, many))
        })
    }

    /// Whether there is no input with which a loop goes on. What is hard to tell takes the time of
    /// the invariant that is looked for next, and is asked again where none is found.
    fn never_goes_on(&self, path: Pred) -> bool {
        match self.mode.yields {
            true => self.soon_never(path, Effort::Little),
            false => self.never(path),
        }
    }

    fn unwound_past(&mut self, frame: &Frame<'a>, block: usize, st: &State, bound: Option<u32>) {
        if self.never_goes_on(st.path) {
            return;
        }
        if let Some(bound) = bound {
            let verdict = self.find(st.path);
            self.oblige(ObligationKind::UnwindBound { bound }, verdict);
            return;
        }
        self.unknown(format!(
            "{TOO_MANY_ROUNDS} {DEFAULT_UNWIND} at bb{block} of {}; assuming it exited would be \
             unsound -- this is a missing loop contract, not an unmodelled construct: declare \
             `invariant:` or `unwind:` to decide it",
            frame.f.name
        ));
        self.halted |= self.mode.yields;
    }

    /// The condition that a switch takes the arm printed as `k`.
    fn equals_case(&self, d: &Value, int: Option<Int>, k: u128) -> Option<Pred> {
        Some(match d {
            Value::Bool(p) if k == 0 => smt::not(*p),
            Value::Bool(p) => *p,
            // The arm prints the discriminant's bit pattern, at the width it is
            // compared at; a pattern the word cannot hold is an arm it never takes.
            Value::Word(v, _) => smt::eq_const(*v, k),
            Value::Tag(def, tag) => {
                // `-1` prints as 255 for an `i8` and as 65535 for an `i16`, which can have a
                // variant that is 255 as well.
                let int = int?;
                let hits =
                    def.variants.iter().enumerate().filter(|(_, v)| int.bits(v.discriminant) == k);
                let is: Vec<Pred> = hits.map(|(i, _)| smt::eq_const(*tag, i as u128)).collect();
                smt::any(&is)
            }
            _ => return None,
        })
    }

    /// Check what the source says of the fields a body uses against what rustc printed of
    /// them. The two only differ when the source was misread, and then every verdict that
    /// depends on the layout would be about another program.
    pub(super) fn confirm(&mut self, f: &'a MirFn) -> Result<(), Stuck> {
        if !self.confirmed.insert(std::ptr::from_ref(f)) {
            return Ok(());
        }
        let frame = self.frame(f, 0);
        for (place, printed) in &f.field_types {
            let Some(ty) = self.place_ty(&frame, place) else { continue };
            if !self.cx.layouts.is_read_as(&ty, printed) {
                self.confirmed.remove(&std::ptr::from_ref(f));
                return Err(format!(
                    "the source gives a field the type `{}` and rustc gives it `{}`",
                    ty.label(),
                    printed.label()
                ));
            }
        }
        Ok(())
    }

    /// Run a body to its returns, giving each path's state and what it returned.
    pub(crate) fn run_body(
        &mut self,
        f: &'a MirFn,
        args: Vec<Value>,
        mut state: State,
        depth: u32,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        let Some(entry) = f.blocks.first().map(|b| b.id) else {
            return Err(format!("`{}` has no body", f.name));
        };
        if args.len() != f.arg_locals.len() {
            return Err(format!("`{}` is called with a different number of arguments", f.name));
        }
        self.confirm(f)?;
        if self.entered.insert((std::ptr::from_ref(f), self.trace.last().copied())) {
            self.blocks += f.blocks.len();
        }
        let may_panic = self.may_panic_with(f, &args, &mut state);
        let mut frame = self.frame(f, depth);
        let contracts = self.callee_loops(&frame)?;
        let names: BTreeMap<String, Value> = match contracts.is_empty() {
            true => BTreeMap::new(),
            false => f.arg_locals.iter().map(|l| f.name_of(*l)).zip(args.clone()).collect(),
        };
        for (&l, value) in f.arg_locals.iter().zip(args) {
            let _ = state.mem.write(self.cx, &frame.local(l), value, || Value::Unknown);
        }
        if !contracts.is_empty() {
            frame.loops = Rc::new(Loops { contracts, args: names, entry: state.mem.clone() });
        }
        let mut region = Region::body(entry, state);
        self.active.push(frame.call);
        self.may_panic.extend(may_panic.map(|may| (frame.call, may)));
        self.run(&frame, &mut region);
        self.may_panic.remove(&frame.call);
        self.active.pop();
        self.trace.truncate(depth as usize);
        let mut done = Vec::with_capacity(region.returned.len());
        for mut st in region.returned {
            let value = st.mem.moved(self.cx, &Target::At(frame.local(0)));
            st.absorb(self.cx);
            st.mem.release(frame.call);
            self.returns_none_loose(&st, &value, Some(&f.ret_ty), None);
            done.push((st, value));
        }
        Ok(done)
    }
}

/// What a program prints for a check of the compiler, from the message that the MIR has,
/// which is the one for a value that is known when it compiles.
fn as_printed(msg: &str) -> &str {
    const KNOWN: [(&str, &str); 13] = [
        ("`{} + {}`", "attempt to add with overflow"),
        ("`{} - {}`", "attempt to subtract with overflow"),
        ("`{} * {}`", "attempt to multiply with overflow"),
        ("`{} / {}`", "attempt to divide with overflow"),
        ("`{} % {}`", "attempt to calculate the remainder with overflow"),
        ("negate `{}`", "attempt to negate with overflow"),
        ("shift left by `{}`", "attempt to shift left with overflow"),
        ("shift right by `{}`", "attempt to shift right with overflow"),
        ("a divisor of zero", "attempt to calculate the remainder with a divisor of zero"),
        ("divide `{}` by zero", "attempt to divide by zero"),
        ("index out of bounds", "index out of bounds"),
        ("misaligned pointer", "misaligned pointer dereference"),
        ("null pointer", "null pointer dereference occurred"),
    ];
    KNOWN.iter().find(|(text, _)| msg.contains(text)).map_or(msg, |(_, printed)| printed)
}
