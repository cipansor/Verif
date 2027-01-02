//! From a dump to a report.

use crate::mir::cache::{Cached, Entries, Known, Store};
use crate::mir::exec;
use crate::mir::link::Linked;
use crate::mir::link::joined::{Names, take_in};
use crate::mir::link::nested::{by_declaration, shown};
use crate::mir::parse::{self, MirProgram};
use crate::mir::spec::Specs;
use crate::mir::spec::joined::Root;
use crate::mir::verify::dump::Dump;
use crate::mir::verify::function::{Check, check};
use crate::mir::verify::linear;
use crate::mir::verify::options::MirOptions;
use crate::mir::verify::report::{FileReport, FnOutcome, Found};
use crate::mir::verify::search::Search;
use crate::mir::verify::targets::{Target, Targets, site};
use crate::smt;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

/// Check every contract of the crate a source file is the root of.
///
/// `only` limits the run to the functions it names, whether or not they have a contract:
/// one without is checked for panics.
///
/// An error means there is no verdict: the file does not compile, or there is no compiler.
pub fn verify_file(
    source: &Path,
    only: &[String],
    opts: &MirOptions,
) -> Result<FileReport, String> {
    let dump = Dump::of_file(source, opts)?;
    let specs = dump.specs()?;
    dump.verify(&specs, only, opts)
}

/// Check the functions of a dump against contracts read from a text, for a 64-bit build
/// with its overflow checks on.
pub fn verify_mir(mir: &str, specs: &Specs, only: &[String], opts: &MirOptions) -> FileReport {
    let prog = parse::parse_program(&by_declaration(mir, specs));
    let env = Linked::new(&prog, specs);
    run(&env, only, opts, true, &mut Entries::new())
}

impl Dump {
    /// Check the functions of the crate. `specs` is [`Dump::specs`].
    pub fn verify(
        &self,
        specs: &Specs,
        only: &[String],
        opts: &MirOptions,
    ) -> Result<FileReport, String> {
        self.supported()?;
        let prog = self.program(specs);
        let env = Linked::new(&prog, specs);
        // Everything a verdict depends on, and the engine itself.
        let store = opts.cache.as_deref().map(|dir| {
            let edition = self.edition.as_str();
            let checks = if self.overflow_checks { "checked" } else { "unchecked" };
            let search = if opts.search { "search" } else { "" };
            let build = self.cfg.describe();
            let mut all = vec![&self.mir, specs.text(), edition, checks, &build, search];
            // The code of the crates that it is built with is run with its own.
            all.extend(self.joined(specs).flat_map(|d| [d.name.as_str(), &d.mir]));
            Store::new(dir, &all)
        });
        let mut known = store.as_ref().map(Store::load).unwrap_or_default();
        let before = known.len();
        let mut report = run(&env, only, opts, self.overflow_checks, &mut known);
        if let Some(store) = store.filter(|_| known.len() > before) {
            // The verdicts are in the report. Not keeping them costs the next run time.
            let _ = store.save(&known);
        }
        (report.source, report.edition) = (self.source.clone(), Some(self.edition));
        Ok(report)
    }

    /// The dumps of the crates that were joined to this one.
    fn joined<'s>(&'s self, specs: &'s Specs) -> impl Iterator<Item = &'s Dump> {
        let named = |name: &str| self.with.iter().find(|d| d.name == name);
        specs.krate.roots.iter().skip(1).filter_map(move |r| named(&r.name))
    }

    /// Everything that there is to run.
    fn program(&self, specs: &Specs) -> MirProgram {
        let read = |d: &Dump, n: usize| {
            let mir = by_declaration(&d.mir, specs.parts.get(n).unwrap_or(specs));
            let mut prog = parse::parse_program(&mir);
            let is_clear = |root: &Root| {
                specs.krate.of_two(root).is_empty() && root.called_otherwise().next().is_none()
            };
            if specs.krate.is_joined() || !specs.krate.roots.iter().all(is_clear) {
                Names::of(&specs.krate, n).apply(&mut prog);
            }
            prog
        };
        let others: Vec<(usize, &Dump)> = (1..).zip(self.joined(specs)).collect();
        let (mut all, others) = std::thread::scope(|s| {
            let others: Vec<_> =
                others.into_iter().map(|(n, d)| s.spawn(move || read(d, n))).collect();
            let done = others.into_iter().map(|t| t.join().expect("it reads any text"));
            (read(self, 0), done.collect::<Vec<_>>())
        });
        others.into_iter().for_each(|other| take_in(&mut all, other));
        all.whole = specs.krate.whole;
        all
    }

    /// Refuse a target whose integers are not the ones the executor computes with.
    fn supported(&self) -> Result<(), String> {
        let width = self.cfg.value("target_pointer_width");
        if width != Some("64") {
            return Err(format!(
                "the target has {}-bit pointers, and `usize` is modelled with 64",
                width.unwrap_or("unknown")
            ));
        }
        let host = if cfg!(target_endian = "big") { "big" } else { "little" };
        let endian = self.cfg.value("target_endian");
        if endian != Some(host) {
            return Err(format!(
                "the target is {}-endian, and `to_be` and `to_le` are modelled for this \
                 machine, which is {host}-endian",
                endian.unwrap_or("of unknown")
            ));
        }
        Ok(())
    }
}

/// Check the functions asked for, taking verdicts that are known already and adding the new
/// ones.
fn run(
    env: &Linked<'_>,
    only: &[String],
    opts: &MirOptions,
    overflow_checks: bool,
    known: &mut Entries,
) -> FileReport {
    let mut targets = Targets::find(env, opts.all_functions).within(env, &opts.files);
    let (selected, unknown) = targets.select(env, only);
    // By the name in the dump, which no two functions share.
    let name = |t: &Target| env.at(t.body).name.as_str();
    // No function is called that.
    let of_steps = |t: &Target| format!("steps of {}", name(t));
    let how = Check { body: 0, time_budget: opts.time_budget, overflow_checks };
    env.held.get_or_init(|| exec::find_held(env, how.options()));
    let first = |t: &Target| match known.get(name(t)) {
        Some(Known::Outcome(c)) => c.to_outcome(),
        _ => smt::with_fresh(|| check(env, Check { body: t.body, ..how })),
    };
    let begin = Instant::now();
    let outcomes = in_parallel(&selected, opts.jobs, &first);
    // What was decided earlier was decided with all that was found then.
    let mut search = Search::new(env, how, opts.jobs);
    // It may take as long again as all else did.
    search.until = opts.time_budget.map(|one| Instant::now() + begin.elapsed().max(one));
    let found = if opts.search {
        look_further(&mut search, &selected, &outcomes, known)
    } else {
        Vec::new()
    };
    let further;
    let env = match found.is_empty() {
        true => env,
        false => {
            further = env.with(&search.specs);
            &further
        }
    };
    // Those that have one of the structs in their hands may be verified now.
    let concerned = search.concerned(&found, &selected);
    let one = |(t, outcome): &(Target, FnOutcome)| {
        let how = Check { body: t.body, ..how };
        let is_new = !known.contains_key(name(t)) && !outcome.is_verified();
        let outcome = match is_new && concerned.contains(&t.body) {
            true => smt::with_fresh(|| check(env, how)),
            false => outcome.clone(),
        };
        if !(opts.linear && outcome.is_verified()) {
            return (outcome, None);
        }
        let bound = match known.get(&of_steps(t)) {
            Some(Known::Bound(b)) => Ok(b.clone()),
            _ => linear::bound(env, how),
        };
        (outcome, Some(bound))
    };
    let selected: Vec<(Target, FnOutcome)> = selected.into_iter().zip(outcomes).collect();
    let outcomes = in_parallel(&selected, opts.jobs, &one);
    let selected: Vec<Target> = selected.into_iter().map(|(t, _)| t).collect();
    let not_run = targets.not_run(&selected);
    let mut report = FileReport { unknown, not_run, ..FileReport::default() };
    for (t, (mut outcome, bound)) in selected.into_iter().zip(outcomes) {
        if let Some(c) = Cached::of(&outcome) {
            known.insert(name(&t).to_string(), Known::Outcome(c));
        }
        match bound {
            Some(Err(reasons)) => outcome = FnOutcome::Incomplete { reasons },
            Some(Ok(bound)) => {
                known.insert(of_steps(&t), Known::Bound(bound.clone()));
                report.bounds.extend(bound.map(|b| (t.label.clone(), b)));
            }
            None => {}
        }
        if let Some(at) = site(env, t.body) {
            report.places.insert(t.label.clone(), at);
        }
        report.outcomes.push((t.label, outcome));
    }
    (report.missing, report.left_out) = (targets.missing, targets.left_out);
    report.relies_on = env.specs.krate.taken_at_their_word();
    report.apart.clone_from(&env.specs.apart);
    let rests = |f: &Found| {
        let given =
            |o: &FnOutcome| matches!(o, FnOutcome::Verified { given, .. } if given.contains(&f.of));
        report.outcomes.iter().any(|(_, o)| given(o))
    };
    let all = known.values().filter_map(|k| match k {
        Known::Found(f) if rests(f) => {
            Some(Found { of: shown(&f.of, &env.specs.krate), ..f.clone() })
        }
        _ => None,
    });
    report.found = all.collect();
    report
}

/// Look for what is always true of the structs that the functions are given which are not
/// verified, and say what was found.
fn look_further(
    search: &mut Search<'_>,
    selected: &[Target],
    outcomes: &[FnOutcome],
    known: &mut Entries,
) -> Vec<Found> {
    let open = |o: &FnOutcome| matches!(o, FnOutcome::Failed { .. } | FnOutcome::Incomplete { .. });
    let left = selected.iter().zip(outcomes).filter(|(_, o)| open(o));
    let left: Vec<usize> = left.map(|(t, _)| t.body).collect();
    let mut all = Vec::new();
    for path in search.structs_of(&left) {
        let key = format!("what is true of {path}");
        let found = match known.get(&key) {
            Some(Known::Found(found)) => {
                search.take(found);
                Some(found.clone())
            }
            _ => {
                let it = search.find(&path);
                let nothing = || Found { of: path.clone(), ..Found::default() };
                if it.found.is_some() || it.settled {
                    known.insert(key, Known::Found(it.found.clone().unwrap_or_else(nothing)));
                }
                it.found
            }
        };
        all.extend(found.filter(|f| !f.says.is_empty()));
    }
    all
}

/// The outcome of each target, in order, from as many threads as asked for.
pub(super) fn in_parallel<T: Sync, R: Send>(
    targets: &[T],
    jobs: usize,
    one: &(dyn Fn(&T) -> R + Sync),
) -> Vec<R> {
    if jobs.min(targets.len()) < 2 {
        return targets.iter().map(one).collect();
    }
    let next = AtomicUsize::new(0);
    let done: Mutex<Vec<Option<R>>> = Mutex::new(targets.iter().map(|_| None).collect());
    let work = || {
        while let Some((i, t)) = {
            let i = next.fetch_add(1, Ordering::Relaxed);
            targets.get(i).map(|t| (i, t))
        } {
            let outcome = one(t);
            done.lock().expect("no thread panics with the lock")[i] = Some(outcome);
        }
    };
    std::thread::scope(|s| {
        for _ in 0..jobs.min(targets.len()) {
            // The main thread's size on most systems. A thread's own is a quarter of it.
            let thread = std::thread::Builder::new().stack_size(8 << 20);
            thread.spawn_scoped(s, work).expect("the system has room for a thread");
        }
    });
    let done = done.into_inner().expect("no thread panics with the lock");
    done.into_iter().map(|o| o.expect("every target was taken")).collect()
}
