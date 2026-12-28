//! How much there is to run in a function with all that it calls.
//!
//! It is counted before anything is run: where it is more than one run looks at, what each large
//! function does is better shown alone. The bodies and the calls between them are gone over once
//! for the whole crate.

use crate::mir::exec::callee::Resolved;
use crate::mir::exec::cfg::Cfg;
use crate::mir::exec::layout::Layouts;
use crate::mir::link::Linked;
use crate::mir::parse::{Callee, MirFn, Term};
use std::collections::BTreeMap;

/// More blocks than a small function has.
const LARGE: usize = 24;

/// What there is in a function and in all that it calls.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct Below {
    /// How many blocks, those of a function as often as it is called somewhere. There is no end to
    /// it where one calls itself.
    pub(crate) blocks: usize,
    is_large: bool,
    /// Whether a large function is called.
    pub(crate) has_large: bool,
    /// One of those that call each other, or itself, which is the same for all of them.
    pub(crate) circle: Option<usize>,
}

impl Below {
    pub(crate) fn of(env: &Linked<'_>, body: usize) -> Below {
        below(env, &mut env.below.lock().expect("no thread panics with the lock"), body)
    }
}

/// Whether a function is long enough to be shown alone rather than in each call to it: one that has
/// a loop, or many blocks. What a small one gives is often what matters.
pub(crate) fn is_large(f: &MirFn) -> bool {
    f.blocks.len() > LARGE || !Cfg::new(f).headers().is_empty()
}

/// The functions that a body and the closures in it call, by the numbers of their bodies.
fn calls(env: &Linked<'_>, layouts: &Layouts<'_>, body: usize) -> (usize, Vec<usize>) {
    let f = env.at(body);
    let (mut own, mut out) = (0, Vec::new());
    for f in env.closures_in(f).chain([f]) {
        for b in f.blocks.iter().filter(|b| !b.cleanup) {
            own += 1;
            if let Term::Call { callee: Callee::Name(name), .. } = &b.term {
                if let Resolved::Body(to, _) = env.resolve(layouts, name) {
                    out.push(to);
                }
            }
        }
    }
    (own, out)
}

/// A body whose calls are gone through.
struct Open {
    body: usize,
    calls: Vec<usize>,
    all: Below,
    /// The first one in `Circles` that something from here on calls.
    low: usize,
}

/// The bodies that can still turn out to be in one circle, in the order that they were found in,
/// with where each is and the first one that it leads back to.
#[derive(Default)]
struct Circles {
    order: Vec<usize>,
    low: BTreeMap<usize, usize>,
}

/// What there is in a function and in all that it calls. What was counted before is `known`.
fn below(env: &Linked<'_>, known: &mut BTreeMap<usize, Below>, body: usize) -> Below {
    if let Some(all) = known.get(&body) {
        return *all;
    }
    let layouts = Layouts::of(env);
    let mut open: Vec<Open> = Vec::new();
    let mut circles = Circles::default();
    let mut next = Some(body);
    loop {
        if let Some(body) = next.take() {
            let (blocks, calls) = calls(env, &layouts, body);
            let is_large = is_large(env.at(body));
            let all = Below { blocks, is_large, has_large: false, circle: None };
            // What another one finds that this one calls.
            known.insert(body, Below { blocks: usize::MAX, ..all });
            let low = circles.order.len();
            circles.order.push(body);
            circles.low.insert(body, low);
            open.push(Open { body, calls, all, low });
        }
        let last = open.last_mut().expect("the first one ends it");
        match last.calls.pop() {
            Some(to) => match known.get(&to) {
                Some(of_it) => {
                    last.all.blocks = last.all.blocks.saturating_add(of_it.blocks);
                    last.all.has_large |= of_it.has_large || of_it.is_large;
                    if to == last.body {
                        last.all.circle = Some(to);
                    }
                    last.low = last.low.min(circles.low.get(&to).copied().unwrap_or(usize::MAX));
                }
                None => {
                    last.calls.push(to);
                    next = Some(to);
                }
            },
            None => {
                let Open { body, all, low, .. } = open.pop().expect("it is the last one");
                known.insert(body, all);
                if circles.order.get(low) != Some(&body) {
                    circles.low.insert(body, low);
                    continue;
                }
                // All from here on lead to each other, and to nothing before.
                let circle = circles.order.split_off(low);
                for one in &circle {
                    circles.low.remove(one);
                    if circle.len() > 1 {
                        known.entry(*one).and_modify(|all| all.circle = Some(body));
                    }
                }
                if open.is_empty() {
                    return known[&body];
                }
            }
        }
    }
}
