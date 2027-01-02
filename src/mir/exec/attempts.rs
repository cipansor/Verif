//! The ways in which a function is run, one after the other until one of them decides it.
//!
//! The first follows every path on its own and goes round every loop without a contract a few
//! times. What it cannot decide another one may: a loop whose invariant is guessed, paths that
//! go on as one, or inputs of one size. Each is right in what it says, so the first answer is
//! the answer.

use crate::mir::exec::below::Below;
use crate::mir::exec::budget::OUT_OF_TIME;
use crate::mir::exec::call::TOO_DEEP;
use crate::mir::exec::cfg::Cfg;
use crate::mir::exec::closed::Subject;
use crate::mir::exec::induction::{About, Facts, fact, own_calls};
use crate::mir::exec::machine::{TOO_MANY_PATHS, TOO_MANY_ROUNDS};
use crate::mir::exec::obligation::{MirReport, Obligation};
use crate::mir::exec::root::{RunOptions, run_fn};
use crate::mir::link::{Claim, Linked};
use crate::smt::{self, Verdict};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

/// How a function is run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Mode {
    /// Whether paths that come to one block go on as one.
    pub(crate) joins: bool,
    /// Whether the invariant of a loop without a contract is guessed. It has to be shown to
    /// end then.
    pub(crate) cuts: bool,
    /// The size of the inputs, where it is only asked what happens to a few. Their loops are
    /// run round by round, and not by what is written over them.
    pub(crate) size: Option<Size>,
    /// Whether it ends at the first loop that goes round more often than it is followed, as no
    /// proof comes of it any more.
    pub(crate) yields: bool,
    /// What there need not be more of than one.
    pub(crate) seeks: Seeks,
    /// Whether it is only asked which clauses of a guessed invariant the function keeps when it
    /// returns. That it returns, and that its contract holds, is for another run to show.
    pub(crate) keeps: bool,
    /// Whether its caller sees to it that nothing undefined happens, as for an `unsafe fn`.
    pub(crate) trusted: bool,
    /// How deep a function is followed into calls to itself.
    pub(crate) into_itself: Depth,
    /// Whether a call of a large function is answered by what was shown of that one alone, where
    /// something was, and not by running it.
    pub(crate) by_parts: bool,
    /// The `static`, by its number, of which it is only asked what the function stores there. A
    /// path ends where that is known.
    pub(crate) watches: Option<usize>,
}

/// What an attempt comes to an end with. Whatever else there is to find beside it, no proof
/// comes of it any more, and what is reported of the function is the first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Seeks {
    /// Any input that something is wrong for.
    #[default]
    Wrong,
    /// One for which something other than the time is. Of what is said about the time one thing
    /// is enough.
    WrongButForTime,
    /// One that takes too long.
    TooLong,
}

impl Seeks {
    /// Whether this is what is sought.
    pub(crate) fn is(self, o: &Obligation) -> bool {
        matches!(o.verdict, Verdict::Counterexample(_))
            && match self {
                Seeks::Wrong => true,
                Seeks::WrongButForTime => !o.is_about_steps(),
                Seeks::TooLong => o.is_about_steps(),
            }
    }
}

/// In how many of its own calls a function is run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Depth {
    #[default]
    Some,
    /// So few that there is an answer where each call makes several more.
    Few,
    /// As many as it takes to take one digit after the other from a number, where it calls itself
    /// in one place.
    Many,
}

/// Inputs of one size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Size {
    /// How many elements each sequence has.
    pub(crate) len: u64,
    /// Whether each number is that one too.
    pub(crate) numbers: bool,
}

/// The inputs that a number of steps is tried on that no proof was found for.
const SIZES: [Size; 3] = [
    Size { len: 5, numbers: true },
    Size { len: 12, numbers: true },
    Size { len: 9, numbers: false },
];

/// More blocks than one run looks at, see [`TOO_MANY_PATHS`]. And how many are too many to go over
/// them time and again.
const TOO_DEEP_TO_RUN: usize = 1024;
const MANY: usize = 128;

/// In how many ways a function can get to its end before its paths are followed as one first. There
/// are more of them than one run looks at then, even where no input takes most.
const TOO_MANY_WAYS: u64 = 1 << 8;

/// Of how many functions it is asked what was shown of them, before one that calls them all is given
/// up.
const MAX_PARTS: usize = 64;

/// The part of the time that a guess may take, before the run that needs none.
const GUESS: u32 = 3;
/// The part of it that a run may take that could only say more than an earlier one did.
const LEFT: u32 = 10;

/// What there is to try where it is not known what a function keeps.
#[derive(PartialEq)]
enum Next {
    Nothing,
    /// It took too long to run all that it calls.
    Parts,
    /// Something is to be shown of another function first.
    Fact(About),
}

struct Attempts<'e, 'a> {
    env: &'e Linked<'a>,
    of: &'e Subject<'a>,
    claim: Option<&'e Claim<'e>>,
    options: RunOptions,
    /// Clauses of which one is enough. Empty when all that is said has to hold.
    any_of: &'e [String],
    /// See [`Mode::by_parts`].
    by_parts: bool,
    /// Whether that was tried, where it is to be tried as soon as the paths are too many.
    parts: Option<&'e Cell<bool>>,
    /// The attempts that came to an end without a fact that is not known yet, where all are made
    /// again with each fact that is found. They would come to the same one.
    ended: Option<&'e Ended>,
}

type Ended = RefCell<Vec<(Mode, MirReport)>>;

/// Run a function against its contract. `Err` says why the contract cannot be
/// checked at all.
pub(crate) fn verify_fn(
    env: &Linked<'_>,
    of: &Subject<'_>,
    claim: Option<&Claim<'_>>,
    options: RunOptions,
) -> Result<MirReport, String> {
    Attempts::new(env, of, claim, options).run()
}

/// The first of some clauses that holds whenever the function returns, with the code of which each
/// call was counted as one step, or what there is to say when none was shown to. The contract has
/// them all, and none of them may be assumed.
pub(crate) fn find_bound(
    env: &Linked<'_>,
    of: &Subject<'_>,
    claim: &Claim<'_>,
    options: RunOptions,
    clauses: &[String],
) -> Result<Result<(usize, BTreeSet<String>), MirReport>, String> {
    let attempts = Attempts { any_of: clauses, ..Attempts::new(env, of, Some(claim), options) };
    let report = attempts.run()?;
    Ok(match attempts.first_that_holds(&report) {
        Some(i) => Ok((i, report.one_step_each)),
        None => Err(report),
    })
}

/// An input of a few that is given more steps than the contract says, as a report shows it.
pub(crate) fn find_slow(
    env: &Linked<'_>,
    of: &Subject<'_>,
    claim: &Claim<'_>,
    options: RunOptions,
) -> Option<String> {
    let report = Attempts::new(env, of, Some(claim), options).takes_longer()?;
    report.first_failure().map(Obligation::failure_detail)
}

/// What became of a guessed invariant in one function.
#[derive(Clone, Debug, Default)]
pub(crate) struct Kept {
    /// The clauses that it was not shown to keep. `None` where not all that it does is known.
    pub(crate) broken: Option<BTreeSet<String>>,
    /// The same for what it gives to other functions of the crate, by the numbers of their bodies.
    pub(crate) misgiven: BTreeMap<usize, BTreeSet<String>>,
    /// The structs whose invariant it took to be true of what it was given, by their paths.
    pub(crate) relied: BTreeSet<String>,
    /// Whether it took each function that it calls to keep the guess, and did not run them all.
    pub(crate) leans: bool,
}

/// Find out which clauses of a guessed invariant a function keeps.
pub(crate) fn find_kept(
    env: &Linked<'_>,
    of: &Subject<'_>,
    claim: Option<&Claim<'_>>,
    options: RunOptions,
) -> Kept {
    Attempts::new(env, of, claim, options).keeps()
}

/// Whether there are more ways through a function than are followed one by one. There is one for
/// each arm of a `match`, and no more than there are blocks, where nothing comes after it.
fn are_many(ways: u64, blocks: usize) -> bool {
    ways > TOO_MANY_WAYS.max(blocks as u64)
}

fn stopped(r: &MirReport, why: &str) -> bool {
    r.unknown_paths.iter().any(|u| u.why.starts_with(why))
}

impl<'e, 'a> Attempts<'e, 'a> {
    fn new(
        env: &'e Linked<'a>,
        of: &'e Subject<'a>,
        claim: Option<&'e Claim<'e>>,
        options: RunOptions,
    ) -> Self {
        Attempts { env, of, claim, options, any_of: &[], by_parts: false, parts: None, ended: None }
    }
}

impl Attempts<'_, '_> {
    /// The first of the clauses that one is enough of that is proved, with all the rest.
    fn first_that_holds(&self, r: &MirReport) -> Option<usize> {
        let one = |o: &Obligation| {
            let clause = o.clause.as_ref().filter(|_| o.is_about_steps());
            clause.and_then(|c| self.any_of.iter().position(|a| a == c))
        };
        let (of_one, rest): (Vec<_>, Vec<_>) = r.obligations.iter().partition(|o| one(o).is_some());
        if !r.unknown_paths.is_empty() || !rest.iter().all(|o| o.is_discharged()) {
            return None;
        }
        (0..self.any_of.len())
            .find(|i| of_one.iter().filter(|o| one(o) == Some(*i)).all(|o| o.is_discharged()))
    }

    fn is_proved(&self, r: &MirReport) -> bool {
        match self.any_of {
            [] => r.is_proved(),
            _ => self.first_that_holds(r).is_some(),
        }
    }

    fn is_settled(&self, r: &MirReport) -> bool {
        self.is_proved(r) || self.any_of.is_empty() && r.first_failure().is_some()
    }

    /// Each call is run where one run gets to the end of them all. Those of large functions are
    /// answered by what was shown of each alone where it does not, so that what a function needs
    /// does not grow with all that is called below it.
    fn run(&self) -> Result<MirReport, String> {
        let all = self.below();
        let has_large = all.has_large;
        let is_deep = has_large && (all.blocks > TOO_DEEP_TO_RUN || are_many(all.ways, all.blocks));
        if is_deep {
            if let Some(done) = self.in_parts()? {
                return Ok(done);
            }
        }
        // The time it took to show others alone is not this function's.
        let options = if is_deep { self.options.again() } else { self.options };
        let tried = Cell::new(is_deep || !has_large);
        let report = Attempts { parts: Some(&tried), options, ..*self }.run_whole()?;
        let is_too_much = stopped(&report, TOO_MANY_PATHS) || stopped(&report, OUT_OF_TIME);
        if tried.get() || !is_too_much || self.is_settled(&report) {
            return Ok(report);
        }
        Ok(self.in_parts()?.unwrap_or(report))
    }

    /// What there is in the function with all that it calls.
    fn below(&self) -> Below {
        let body = self.env.number(self.of.f);
        body.map(|body| Below::of(self.env, body)).unwrap_or_default()
    }

    /// Whether there are more ways through the function than are followed one by one.
    fn has_many_ways(&self) -> bool {
        let all = self.below();
        are_many(if self.by_parts { all.ways_in_parts } else { all.ways }, all.blocks)
    }

    /// What is proved with each large function that is called shown alone. What goes wrong then
    /// need not for what that one gives.
    fn in_parts(&self) -> Result<Option<MirReport>, String> {
        let (mut facts, ended) = (Facts::default(), Ended::default());
        let ended = Some(&ended);
        for _ in 0..MAX_PARTS {
            let of = Subject { facts: Some(facts.clone()), ..self.of.clone() };
            let options = self.options.again();
            let parts = Attempts { of: &of, options, by_parts: true, parts: None, ended, ..*self };
            let report = parts.run_all()?;
            match report.asks_about.as_ref().filter(|of| facts.get(of).is_none()) {
                Some(asked) => facts.keep(asked, fact(self.env, asked, self.options)),
                None => return Ok(Some(report).filter(|r| self.is_proved(r))),
            };
        }
        Ok(None)
    }

    /// First each call to a function that calls itself is answered by what was shown of it, where
    /// something was. What goes wrong then need not for what the function gives, so it is run
    /// otherwise.
    fn run_whole(&self) -> Result<MirReport, String> {
        let mut facts = Facts::default();
        let mut options = self.options;
        let is_open = self.claim.is_none_or(|c| c.contract.decreases.is_empty());
        if is_open && own_calls(self.env, self.of.f) > 1 {
            if let Some(done) = self.in_a_few_calls()? {
                return Ok(done);
            }
        }
        loop {
            let of = Subject { facts: Some(facts.clone()), ..self.of.clone() };
            let report = Attempts { of: &of, options, ..*self }.run_all()?;
            let Some(asked) = report.asks_about.as_ref().filter(|of| facts.get(of).is_none())
            else {
                if facts.is_empty() || self.is_proved(&report) {
                    return Ok(report);
                }
                break;
            };
            let found = facts.keep(asked, fact(self.env, asked, self.options));
            if found.is_none() && own_calls(self.env, self.env.at(asked.body)) > 1 {
                if let Some(done) = self.in_a_few_calls()? {
                    return Ok(done);
                }
            }
            options = self.options.again();
        }
        Attempts { options: self.options.again(), ..*self }.run_all()
    }

    /// The answer where a function is followed into few of its own calls. Where each makes several
    /// more, going deeper can take all the time there is.
    fn in_a_few_calls(&self) -> Result<Option<MirReport>, String> {
        let few = Mode { into_itself: Depth::Few, ..Mode::default() };
        let report = self.attempt(few, self.options.again())?;
        Ok(Some(report).filter(|r| self.is_settled(r)))
    }

    fn run_all(&self) -> Result<MirReport, String> {
        let bare = self.has_bare_loop();
        let many = self.has_many_ways();
        let mut guessed = None;
        if bare {
            // Before the loops are gone round one by one, which seldom says how long they take.
            guessed = self.guessed(if many { 2 } else { GUESS }, many);
            if let Some(done) = guessed.take_if(|r| self.is_proved(r) || r.asks_about.is_some()) {
                return Ok(done);
            }
            if let Some(done) = self.takes_longer() {
                return Ok(done);
            }
        }
        let settled = |r: MirReport| Some(r).filter(|r| self.is_settled(r));
        // As one they are harder to decide, and only as many as there are blocks.
        let as_one = |mode, options| {
            let done = self.attempt(Mode { joins: true, ..mode }, options).ok();
            done.filter(|r| self.is_settled(r) || r.asks_about.is_some())
        };
        if many {
            let options =
                RunOptions { clock: self.options.clock.map(|c| c.part(2)), ..self.options };
            if let Some(done) = as_one(Mode::default(), options) {
                return Ok(done);
            }
        }
        let mut report = self.attempt(Mode { yields: !bare, ..Mode::default() }, self.options)?;
        if self.is_settled(&report) || report.asks_about.is_some() {
            return Ok(report);
        }
        let is_new = |tried: &&Cell<bool>| stopped(&report, TOO_MANY_PATHS) && !tried.replace(true);
        if self.parts.is_some_and(|tried| is_new(&tried)) {
            if let Some(done) = self.in_parts()? {
                return Ok(done);
            }
        }
        let is_endless = stopped(&report, TOO_MANY_ROUNDS);
        let is_open = is_endless || stopped(&report, TOO_MANY_PATHS);
        if !bare && (report.sorted_a_few || report.went_round && is_open) {
            // A loop of a function that it calls, or a sort.
            if let Some(done) = self.guessed(2, many).filter(|r| self.is_proved(r)) {
                return Ok(done);
            }
            if is_endless {
                report = self.attempt(Mode::default(), self.options)?;
                if self.is_settled(&report) {
                    return Ok(report);
                }
            }
        }
        // Each of them was followed on its own, and there can be twice as many for each `if`.
        if stopped(&report, TOO_DEEP) {
            let mode = Mode { into_itself: Depth::Many, ..Mode::default() };
            let done = self.attempt(mode, self.options).ok().and_then(settled);
            if let Some(done) = done.or_else(|| as_one(mode, self.options)) {
                return Ok(done);
            }
        }
        if stopped(&report, TOO_MANY_PATHS) && !many {
            if let Some(done) = as_one(Mode::default(), self.options) {
                return Ok(done);
            }
        }
        if !bare {
            return Ok(self.takes_longer().unwrap_or(report));
        }
        // Where all else is proved, what is not known about the time says more than that the loop
        // goes round more often than it was followed.
        let open = |o: &Obligation| {
            o.is_discharged() || o.is_about_steps() && o.verdict == Verdict::Unknown
        };
        Ok(guessed.filter(|r| r.obligations.iter().all(open)).unwrap_or(report))
    }

    /// What a function keeps, with each large one that it calls shown alone where it takes too
    /// long to run all of them.
    fn keeps(&self) -> Kept {
        // It is asked for each guess, and each time of everything that has to do with the struct.
        let all = self.below();
        let mut next = match all.has_large && all.blocks > MANY {
            true => Next::Parts,
            false => Next::Nothing,
        };
        let mut whole = Kept::default();
        if next == Next::Nothing {
            (whole, next) = self.keeps_whole();
        }
        if whole.broken.is_some() || next != Next::Parts {
            return whole;
        }
        let mut facts = Facts::default();
        for _ in 0..MAX_PARTS {
            let of = Subject { facts: Some(facts.clone()), ..self.of.clone() };
            let options = self.options.again();
            let (kept, next) = Attempts { of: &of, options, by_parts: true, ..*self }.keeps_whole();
            match next {
                Next::Fact(asked) if facts.get(&asked).is_none() => {
                    facts.keep(&asked, fact(self.env, &asked, self.options));
                }
                _ => return Kept { leans: true, ..kept },
            }
        }
        whole
    }

    /// What is shown in any of the attempts holds, each of which goes through all that there is.
    fn keeps_whole(&self) -> (Kept, Next) {
        let trusted = self.of.source.is_some_and(|s| s.is_unsafe);
        let plain = Mode { keeps: true, trusted, ..Mode::default() };
        let cuts = Mode { cuts: true, ..plain };
        let (mut out, mut then) = (Kept::default(), Next::Nothing);
        let mut has_cut = self.has_bare_loop();
        let mut next = if has_cut { vec![plain, cuts] } else { vec![plain] };
        while let Some(mode) = next.pop() {
            if mode.joins && out.broken.is_some() {
                continue;
            }
            // What is known by now is an answer, and going round each loop seldom gives a better one.
            let part = match out.broken {
                Some(_) => LEFT,
                None if mode.cuts => GUESS,
                None => 1,
            };
            let clock = self.options.clock.map(|c| c.part(part));
            let Ok(r) = self.attempt(mode, RunOptions { clock, ..self.options }) else { continue };
            if let Some(asked) = r.asks_about {
                return (out, Next::Fact(asked));
            }
            if stopped(&r, TOO_MANY_PATHS) || stopped(&r, OUT_OF_TIME) {
                then = Next::Parts;
            }
            out.relied.extend(r.relied.iter().cloned());
            if r.is_proved() {
                let both = |a: &BTreeSet<String>, b: &BTreeSet<String>| a & b;
                let (broken, misgiven) = match out.broken.take() {
                    Some(so_far) => {
                        let given = out.misgiven.iter();
                        let given =
                            given.filter_map(|(to, a)| Some((*to, both(a, r.misgiven.get(to)?))));
                        (both(&so_far, &r.broken), given.filter(|(_, a)| !a.is_empty()).collect())
                    }
                    None => (r.broken, r.misgiven),
                };
                let settled = broken.is_empty() && misgiven.is_empty() || !mode.cuts;
                out.misgiven = misgiven;
                out.broken = Some(broken);
                if settled {
                    break;
                }
                continue;
            }
            if !mode.joins && stopped(&r, TOO_MANY_PATHS) {
                next.push(Mode { joins: true, ..mode });
            }
            // A loop of a function that it calls. Going on as one round after round of it takes
            // much longer.
            if !has_cut && (r.went_round || r.sorted_a_few) {
                has_cut = true;
                next.push(cuts);
            }
        }
        (out, then)
    }

    fn attempt(&self, mut mode: Mode, options: RunOptions) -> Result<MirReport, String> {
        if !self.any_of.is_empty() {
            mode.seeks = Seeks::WrongButForTime;
        }
        mode.by_parts = self.by_parts;
        let known = self.ended.and_then(|ended| {
            let ended = ended.borrow();
            ended.iter().find(|(of, _)| *of == mode).map(|(_, report)| report.clone())
        });
        if let Some(report) = known {
            return Ok(report);
        }
        // Nothing of an earlier run is asked about any more.
        smt::reset();
        let report = run_fn(self.env, self.of, self.claim, options, mode)?;
        if let Some(ended) = self.ended.filter(|_| report.asks_about.is_none()) {
            ended.borrow_mut().push((mode, report.clone()));
        }
        Ok(report)
    }

    /// Whether the function has a loop that nothing is written over.
    fn has_bare_loop(&self) -> bool {
        let written = self.of.source.map_or(0, |s| s.loops.len());
        let own = self.claim.map(|c| c.contract);
        let written = written + usize::from(own.is_some_and(|c| !c.invariants.is_empty()));
        let bounded = own.is_some_and(|c| c.unwind.is_some());
        !bounded && Cfg::new(self.of.f).headers().len() > written
    }

    /// The report with the invariants guessed that are not written. What is false then can be true
    /// with a better guess, so only what it proves counts. It may take one of `parts` of the time.
    /// Where there are `many` ways through the function they are followed as one from the start.
    fn guessed(&self, parts: u32, many: bool) -> Option<MirReport> {
        let clock = self.options.clock.map(|c| c.part(parts));
        let options = RunOptions { clock, ..self.options };
        let cuts = Mode { cuts: true, joins: many, ..Mode::default() };
        let mut report = self.attempt(cuts, options).ok()?;
        if !many && !self.is_proved(&report) && stopped(&report, TOO_MANY_PATHS) {
            report = self.attempt(Mode { joins: true, ..cuts }, options).ok()?;
        }
        Some(report)
    }

    /// Look for an input that takes more steps than the contract says. Where the invariants do
    /// not say enough there can be nothing to say.
    fn takes_longer(&self) -> Option<MirReport> {
        let says = |c: &Claim<'_>| c.contract.ensures.iter().any(|t| t.contains("steps"));
        if !self.any_of.is_empty() || !self.claim.is_some_and(says) {
            return None;
        }
        SIZES.iter().find_map(|size| {
            let seeks = Seeks::TooLong;
            let mode = Mode { joins: true, size: Some(*size), seeks, ..Mode::default() };
            let mut report = self.attempt(mode, self.options).ok()?;
            let failed = |o: &Obligation| {
                !o.is_discharged() && o.verdict != Verdict::Unknown && o.is_about_steps()
            };
            // What else is said of these inputs is not said of all.
            let found = report.obligations.into_iter().find(failed)?;
            report.obligations = vec![found];
            Some(report)
        })
    }
}
