//! One path's state, and the call it is in.

use crate::mir::exec::cfg::Cfg;
use crate::mir::exec::loops::Loops;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Loc, Slot};
use crate::mir::parse::{At, LocalIdx, MirFn};
use crate::smt::{self, Pred};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// What is known on one path.
#[derive(Clone, Debug)]
pub(crate) struct State {
    /// Every condition the path took, conjoined.
    pub(crate) path: Pred,
    pub(crate) mem: Memory,
    /// The facts about inputs already conjoined into `path`.
    known: BTreeSet<u32>,
}

impl State {
    pub(crate) fn new(path: Pred, mem: Memory) -> State {
        State { path, mem, known: BTreeSet::new() }
    }

    pub(crate) fn assume(&mut self, p: Pred) {
        self.path = smt::and(self.path, p);
    }

    /// The state of whichever of two paths was taken, holding `mem`.
    pub(crate) fn either(a: State, b: State, mem: Memory) -> State {
        let known = a.known.intersection(&b.known).copied().collect();
        State { path: smt::either(a.path, b.path), mem, known }
    }

    /// Take up the facts the last step relied on. They hold on every path, so taking
    /// them up never rules anything out.
    pub(crate) fn absorb(&mut self, cx: &Symbols<'_>) {
        for fact in cx.facts_for_a_path() {
            if self.known.insert(fact.0.id()) {
                self.assume(fact);
            }
        }
    }
}

/// One call being executed.
#[derive(Clone, Debug)]
pub(crate) struct Frame<'a> {
    pub(crate) f: &'a MirFn,
    /// The number its locals are stored under. The function being verified is 0.
    pub(crate) call: u32,
    /// How many calls it is inside of.
    pub(crate) depth: u32,
    pub(crate) cfg: Rc<Cfg>,
    pub(crate) loops: Rc<Loops>,
}

impl Frame<'_> {
    pub(crate) fn local(&self, local: LocalIdx) -> Loc {
        Loc::slot(Slot::Local { call: self.call, local })
    }
}

/// A path about to run a block.
#[derive(Clone, Debug)]
pub(crate) struct Flow {
    pub(crate) block: usize,
    pub(crate) state: State,
    /// Where in the source it came from.
    pub(crate) at: At,
    /// How many times it went round each loop it is in, by header.
    pub(crate) trips: BTreeMap<usize, u32>,
    /// True when a condition was added since the path was last known to be possible.
    pub(crate) unchecked: bool,
}

/// The part of a body being run: all of it, or one loop's blocks.
#[derive(Debug, Default)]
pub(crate) struct Region {
    /// Paths still to run, the next one last.
    pub(crate) work: Vec<Flow>,
    /// Paths that returned.
    pub(crate) returned: Vec<State>,
    /// The header of the loop this is confined to.
    pub(crate) within: Option<usize>,
    /// Paths back at that header, one iteration later.
    pub(crate) came_back: Vec<State>,
    /// Paths that left the loop, about to enter the block they left it for.
    pub(crate) left: Vec<Flow>,
}

impl Region {
    pub(crate) fn body(entry: usize, state: State) -> Region {
        let (at, trips) = (At::default(), BTreeMap::new());
        let flow = Flow { block: entry, state, at, trips, unchecked: true };
        Region { work: vec![flow], ..Region::default() }
    }
}
