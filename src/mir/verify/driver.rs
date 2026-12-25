//! From a dump to a report.

use crate::mir::cache::{Cached, Entries, Known, Store};
use crate::mir::link::Linked;
use crate::mir::parse;
use crate::mir::spec::Specs;
use crate::mir::verify::dump::Dump;
use crate::mir::verify::function::{Check, check};
use crate::mir::verify::linear;
use crate::mir::verify::options::MirOptions;
use crate::mir::verify::report::{FileReport, FnOutcome};
use crate::mir::verify::targets::{Target, Targets, site};
use crate::smt;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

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
    let prog = parse::parse_program(mir);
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
        let prog = parse::parse_program(&self.mir);
        let env = Linked::new(&prog, specs);
        // Everything a verdict depends on, and the engine itself.
        let store = opts.cache.as_deref().map(|dir| {
            let edition = self.edition.as_str();
            let checks = if self.overflow_checks { "checked" } else { "unchecked" };
            Store::new(dir, &[&self.mir, specs.text(), edition, checks, &self.cfg.describe()])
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
    let one = |t: &Target| {
        let how = Check { body: t.body, time_budget: opts.time_budget, overflow_checks };
        let outcome = match known.get(name(t)) {
            Some(Known::Outcome(c)) => c.to_outcome(),
            _ => smt::with_fresh(|| check(env, how)),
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
    let outcomes = in_parallel(&selected, opts.jobs, &one);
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
    report
}

/// The outcome of each target, in order, from as many threads as asked for.
fn in_parallel<R: Send>(
    targets: &[Target],
    jobs: usize,
    one: &(dyn Fn(&Target) -> R + Sync),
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
