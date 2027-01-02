//! How much there is to run in a function with all that it calls.
//!
//! It is counted before anything is run: where it is more than one run looks at, what each large
//! function does is better shown alone. The bodies and the calls between them are gone over once
//! for the whole crate.

use crate::mir::exec::callee::Resolved;
use crate::mir::exec::cfg::{Cfg, successors};
use crate::mir::exec::layout::Layouts;
use crate::mir::link::Linked;
use crate::mir::parse::{Block, Callee, MirFn, Operand, Rvalue, Stmt, Term};
use std::collections::{BTreeMap, BTreeSet};

/// More blocks than a small function has.
const LARGE: usize = 24;

/// What there is in a function and in all that it calls.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct Below {
    /// How many blocks, those of a function as often as it is called somewhere. There is no end to
    /// it where one calls itself.
    pub(crate) blocks: usize,
    /// In how many ways it gets to its end, where no loop is gone round. Some of them no input can
    /// take.
    pub(crate) ways: u64,
    /// The same with each large function that is called shown alone.
    pub(crate) ways_in_parts: u64,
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

/// The locals that are only ever given a constant, as what says whether something was moved is. A
/// `match` on one goes the one way that the path before it led to.
fn flags(f: &MirFn) -> BTreeSet<u32> {
    let (mut given, mut others) = (BTreeSet::new(), BTreeSet::new());
    let blocks = f.blocks.iter().filter(|b| !b.cleanup);
    for s in blocks.clone().flat_map(|b| &b.stmts) {
        if let Stmt::Assign(to, value) = s {
            let is_constant = matches!(value, Rvalue::Use(Operand::Const(_)));
            let is_whole = to.proj.is_empty() && is_constant;
            (if is_whole { &mut given } else { &mut others }).insert(to.local);
        }
    }
    for b in blocks {
        if let Term::Call { dest, .. } = &b.term {
            others.insert(dest.local);
        }
    }
    others.extend(&f.arg_locals);
    &given - &others
}

/// In how many ways a body gets to its end, where a call goes on in as many as `of_call` says.
fn ways(f: &MirFn, of_call: &dyn Fn(&str) -> u64) -> u64 {
    let (cfg, flags) = (Cfg::new(f), flags(f));
    let blocks: BTreeMap<usize, &Block> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut ways: BTreeMap<usize, u64> = BTreeMap::new();
    for b in cfg.blocks().iter().rev().filter_map(|id| blocks.get(id)) {
        // What goes back to the head of a loop is not there yet.
        let from = |to: &usize| ways.get(to).copied().unwrap_or(0);
        let targets: BTreeSet<usize> = successors(&b.term).into_iter().collect();
        let on = targets.iter().map(from);
        let n = match &b.term {
            Term::Return => 1,
            Term::SwitchInt { discr: Operand::Copy(p) | Operand::Move(p), .. }
                if p.proj.is_empty() && flags.contains(&p.local) =>
            {
                on.max().unwrap_or(0)
            }
            Term::Call { callee: Callee::Name(name), .. } => {
                on.fold(0, u64::saturating_add).saturating_mul(of_call(name))
            }
            _ => on.fold(0, u64::saturating_add),
        };
        ways.insert(b.id, n);
    }
    let first = f.blocks.first().and_then(|b| ways.get(&b.id));
    first.copied().unwrap_or(0).max(1)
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
            let all = Below { blocks, is_large, ..Below::default() };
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
                let Open { body, mut all, low, .. } = open.pop().expect("it is the last one");
                let f = env.at(body);
                let of_all = |in_parts: bool| {
                    let of_call = |name: &str| match env.resolve(&layouts, name) {
                        Resolved::Body(to, _) => match known.get(&to) {
                            Some(of) if in_parts && !of.is_large => of.ways_in_parts.max(1),
                            Some(of) if !in_parts => of.ways.max(1),
                            _ => 1,
                        },
                        _ => 1,
                    };
                    let each = env.closures_in(f).chain([f]).map(|f| ways(f, &of_call));
                    each.fold(1, u64::saturating_mul)
                };
                (all.ways, all.ways_in_parts) = (of_all(false), of_all(true));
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::parse::parse_program;

    /// The ways through a body of these blocks, in which a call goes on in three.
    fn ways_of(blocks: &[(usize, &str)]) -> u64 {
        let body: String =
            blocks.iter().map(|(i, t)| format!("    bb{i}: {{\n        {t};\n    }}\n")).collect();
        let locals = "    let mut _0: ();\n    let mut _2: bool;\n    let mut _3: bool;\n";
        let dump = format!("fn f(_1: bool) -> () {{\n{locals}{body}}}\n");
        ways(&parse_program(&dump).fns[0], &|_| 3)
    }

    #[test]
    fn one_branch_after_another_has_twice_as_many() {
        let fork =
            |at: usize| format!("switchInt(copy _1) -> [0: bb{}, otherwise: bb{at}]", at + 1);
        let on = |at: usize| format!("goto -> bb{at}");
        let all = [fork(1), on(3), on(3), fork(4), on(6), on(6), "return".into()];
        let all: Vec<(usize, &str)> = all.iter().enumerate().map(|(i, t)| (i, &**t)).collect();
        assert_eq!(ways_of(&all), 4);
        let many: Vec<String> = (0..70)
            .flat_map(|i| [fork(3 * i + 1), on(3 * i + 3), on(3 * i + 3)])
            .chain(["return".into()])
            .collect();
        let many: Vec<(usize, &str)> = many.iter().enumerate().map(|(i, t)| (i, &**t)).collect();
        assert_eq!(ways_of(&many), u64::MAX);
    }

    #[test]
    fn what_ends_in_a_panic_and_a_way_back_are_none() {
        let arms = "switchInt(copy _1) -> [0: bb1, 1: bb2, 2: bb3, otherwise: bb4]";
        let panics = "_0 = core::panicking::panic(const \"no\") -> unwind continue";
        let all = [(0, arms), (1, "return"), (2, "return"), (3, panics), (4, "goto -> bb0")];
        assert_eq!(ways_of(&all), 2);
        assert_eq!(ways_of(&[(0, panics)]), 1);
    }

    #[test]
    fn a_call_goes_on_in_as_many_as_it_has() {
        let call = "_0 = g(copy _1) -> [return: bb1, unwind continue]";
        let twice = "_0 = g(copy _1) -> [return: bb2, unwind continue]";
        assert_eq!(ways_of(&[(0, call), (1, twice), (2, "return")]), 9);
    }

    #[test]
    fn a_flag_goes_the_way_that_led_to_it() {
        let first = "switchInt(copy _1) -> [0: bb1, otherwise: bb2]";
        let (no, yes) =
            ("_2 = const false;\n        goto -> bb3", "_2 = const true;\n        goto -> bb3");
        let of = |flag: &str| format!("switchInt(copy {flag}) -> [0: bb4, otherwise: bb5]");
        let count = |flag: &str| {
            let then = of(flag);
            ways_of(&[(0, first), (1, no), (2, yes), (3, &then), (4, "return"), (5, "return")])
        };
        assert_eq!((count("_2"), count("_1")), (2, 4));
    }
}
