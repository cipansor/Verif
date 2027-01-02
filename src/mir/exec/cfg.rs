//! The control-flow graph of one body: its loops, and which edges close them.

use crate::mir::parse::{MirFn, Term};
use std::collections::{BTreeMap, BTreeSet};

/// The loops of a body, by header block.
///
/// An edge closes a loop when its target dominates its source: every way to the
/// source goes through the target. The order blocks are printed in says nothing
/// about that, and a `continue` or a match arm often jumps to an earlier block that
/// heads no loop.
#[derive(Clone, Debug, Default)]
pub(crate) struct Cfg {
    /// Header to the blocks of its loop, the header among them.
    loops: BTreeMap<usize, BTreeSet<usize>>,
    /// The headers, outermost and earliest first.
    order: Vec<usize>,
    /// The headers of the loops that each block is in, in that order.
    around: BTreeMap<usize, Vec<usize>>,
    /// A number for each block, less than those of the blocks that it goes to. The way back
    /// to a header is the exception.
    rank: BTreeMap<usize, usize>,
    /// The blocks that nothing leads out of but a panic.
    doomed: BTreeSet<usize>,
}

/// The blocks a terminator can go to. An unwinding edge is not one: a panic is an
/// obligation of its own, and nothing after it is checked.
pub(crate) fn successors(t: &Term) -> Vec<usize> {
    match t {
        Term::Goto(b) => vec![*b],
        Term::SwitchInt { cases, otherwise, .. } => {
            cases.iter().map(|(_, b)| *b).chain([*otherwise]).collect()
        }
        Term::Call { diverges: true, .. } => Vec::new(),
        Term::Call { target, .. } | Term::Assert { target, .. } | Term::Drop { target, .. } => {
            vec![*target]
        }
        Term::Return | Term::Unreachable | Term::Unknown(_) => Vec::new(),
    }
}

impl Cfg {
    pub(crate) fn new(f: &MirFn) -> Cfg {
        let Some(entry) = f.blocks.first().map(|b| b.id) else { return Cfg::default() };
        let succs: BTreeMap<usize, Vec<usize>> =
            f.blocks.iter().map(|b| (b.id, successors(&b.term))).collect();
        let order = reverse_postorder(entry, &succs);
        let rank: BTreeMap<usize, usize> = order.iter().enumerate().map(|(i, b)| (*b, i)).collect();
        let mut preds: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for b in &order {
            for s in succs.get(b).into_iter().flatten() {
                preds.entry(*s).or_default().push(*b);
            }
        }
        let idom = immediate_dominators(&order, &rank, &preds);
        let dominates = |a: usize, mut b: usize| loop {
            if a == b {
                return true;
            }
            match idom.get(&b) {
                Some(&d) if d != b => b = d,
                _ => return false,
            }
        };
        let mut loops: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for b in &order {
            for s in succs.get(b).into_iter().flatten().filter(|s| dominates(**s, *b)) {
                // The loop is what reaches this edge without passing the header.
                let body = loops.entry(*s).or_insert_with(|| BTreeSet::from([*s]));
                let mut stack = vec![*b];
                while let Some(x) = stack.pop() {
                    if body.insert(x) {
                        stack.extend(preds.get(&x).into_iter().flatten());
                    }
                }
            }
        }
        let order: Vec<usize> = order.into_iter().filter(|b| loops.contains_key(b)).collect();
        let mut around: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for h in &order {
            loops[h].iter().for_each(|b| around.entry(*b).or_default().push(*h));
        }
        let doomed = doomed(f, &succs, &preds);
        Cfg { loops, order, around, rank, doomed }
    }

    /// Whether every way on from a block is a panic.
    pub(crate) fn is_doomed(&self, block: usize) -> bool {
        self.doomed.contains(&block)
    }

    pub(crate) fn is_header(&self, block: usize) -> bool {
        self.loops.contains_key(&block)
    }

    /// True when `block` is inside the loop `header` heads.
    pub(crate) fn contains(&self, header: usize, block: usize) -> bool {
        self.loops.get(&header).is_some_and(|b| b.contains(&block))
    }

    /// The blocks that the entry leads to, each before those that it goes to.
    pub(crate) fn blocks(&self) -> Vec<usize> {
        let mut all: Vec<usize> = self.rank.keys().copied().collect();
        all.sort_by_key(|b| self.rank[b]);
        all
    }

    /// The headers, outermost and earliest first.
    pub(crate) fn headers(&self) -> &[usize] {
        &self.order
    }

    /// Which of two paths goes on first, so that all of those that meet in a block are there
    /// before one goes on: the one with the lesser of these. Equal ones are in the same round
    /// of the same loops, at the same block.
    pub(crate) fn turn(&self, block: usize, trips: &BTreeMap<usize, u32>) -> Vec<usize> {
        let rank = |b: &usize| self.rank.get(b).copied().unwrap_or(usize::MAX);
        let around = self.around.get(&block).into_iter().flatten();
        let mut turn: Vec<usize> =
            around.flat_map(|h| [rank(h), trips.get(h).map_or(0, |n| *n as usize)]).collect();
        turn.push(rank(&block));
        turn
    }

    /// How many loops a block is in.
    pub(crate) fn depth(&self, block: usize) -> usize {
        self.around.get(&block).map_or(0, Vec::len)
    }

    /// The blocks of a loop.
    pub(crate) fn body(&self, header: usize) -> impl Iterator<Item = usize> + '_ {
        self.loops.get(&header).into_iter().flatten().copied()
    }
}

/// The blocks from which a function only gets to a call that never returns.
fn doomed(
    f: &MirFn,
    succs: &BTreeMap<usize, Vec<usize>>,
    preds: &BTreeMap<usize, Vec<usize>>,
) -> BTreeSet<usize> {
    let ends = |t: &Term| matches!(t, Term::Call { diverges: true, .. });
    let mut open: Vec<usize> = f.blocks.iter().filter(|b| ends(&b.term)).map(|b| b.id).collect();
    let mut out = BTreeSet::new();
    while let Some(b) = open.pop() {
        if out.insert(b) {
            let before = preds.get(&b).into_iter().flatten().copied();
            open.extend(before.filter(|p| succs[p].iter().all(|s| out.contains(s))));
        }
    }
    out
}

fn reverse_postorder(entry: usize, succs: &BTreeMap<usize, Vec<usize>>) -> Vec<usize> {
    let mut seen = BTreeSet::from([entry]);
    let mut out = Vec::new();
    let mut stack = vec![(entry, 0usize)];
    while let Some((b, next)) = stack.pop() {
        match succs.get(&b).and_then(|s| s.get(next)) {
            Some(&s) => {
                stack.push((b, next + 1));
                if seen.insert(s) {
                    stack.push((s, 0));
                }
            }
            None => out.push(b),
        }
    }
    out.reverse();
    out
}

/// Cooper, Harvey and Kennedy's iteration: a block's immediate dominator is the
/// nearest common dominator of its predecessors.
fn immediate_dominators(
    order: &[usize],
    rank: &BTreeMap<usize, usize>,
    preds: &BTreeMap<usize, Vec<usize>>,
) -> BTreeMap<usize, usize> {
    let entry = order[0];
    let mut idom = BTreeMap::from([(entry, entry)]);
    let mut changed = true;
    while changed {
        changed = false;
        for b in &order[1..] {
            let mut new = None;
            for p in preds.get(b).into_iter().flatten().filter(|p| idom.contains_key(p)) {
                new = Some(match new {
                    None => *p,
                    Some(mut x) => {
                        let mut y = *p;
                        while x != y {
                            if rank[&x] > rank[&y] {
                                x = idom[&x];
                            } else {
                                y = idom[&y];
                            }
                        }
                        x
                    }
                });
            }
            if let Some(d) = new {
                changed |= idom.insert(*b, d) != Some(d);
            }
        }
    }
    idom
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::parse::parse_program;

    fn cfg(blocks: &[(usize, &str)]) -> Cfg {
        let body: String =
            blocks.iter().map(|(i, t)| format!("    bb{i}: {{\n        {t};\n    }}\n")).collect();
        let dump = format!("fn f(_1: bool) -> () {{\n    let mut _0: ();\n{body}}}\n");
        Cfg::new(&parse_program(&dump).fns[0])
    }

    const FORK: &str = "switchInt(copy _1) -> [0: bb2, otherwise: bb3]";

    #[test]
    fn a_jump_to_an_earlier_block_is_not_a_loop() {
        // bb4 is printed before the block that reaches it and heads nothing.
        let c = cfg(&[
            (0, "goto -> bb1"),
            (4, "return"),
            (1, FORK),
            (2, "goto -> bb4"),
            (3, "goto -> bb4"),
        ]);
        assert_eq!(c.headers().first(), None);
    }

    #[test]
    fn a_loop_is_what_reaches_its_back_edge() {
        let c = cfg(&[
            (0, "goto -> bb1"),
            (1, "switchInt(copy _1) -> [0: bb5, otherwise: bb2]"),
            (2, "switchInt(copy _1) -> [0: bb3, otherwise: bb4]"),
            (3, "goto -> bb1"),
            (4, "goto -> bb1"),
            (5, "return"),
        ]);
        assert_eq!(c.headers().first(), Some(&1));
        assert_eq!(c.body(1).collect::<Vec<_>>(), [1, 2, 3, 4], "both latches close one loop");
        assert!(!c.contains(1, 5));
    }

    #[test]
    fn a_nested_loop_has_a_header_of_its_own() {
        let c = cfg(&[
            (0, "goto -> bb1"),
            (1, "switchInt(copy _1) -> [0: bb5, otherwise: bb2]"),
            (2, "switchInt(copy _1) -> [0: bb4, otherwise: bb3]"),
            (3, "goto -> bb2"),
            (4, "goto -> bb1"),
            (5, "return"),
        ]);
        assert_eq!(c.headers().first(), Some(&1), "the outer loop comes first");
        assert!(c.is_header(2) && c.contains(1, 3));
        assert_eq!(c.body(2).collect::<Vec<_>>(), [2, 3]);
    }
}
