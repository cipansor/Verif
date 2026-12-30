//! The arena: every term once, in the order they were made.

use crate::smt::limits::{CAP, MAX_VARS};
use crate::smt::term::{FIRST, FULL, ILL_FORMED, Id, NONE, Node, Op, STALE, Term};
use crate::table::{Table, constructor};

const BUCKETS: usize = 2 * CAP;

const OPS: [Op; 21] = [
    Op::Poison,
    Op::Var,
    Op::Const,
    Op::Not,
    Op::And,
    Op::Or,
    Op::Xor,
    Op::Add,
    Op::Sub,
    Op::Mul,
    Op::UDiv,
    Op::URem,
    Op::Shl,
    Op::LShr,
    Op::AShr,
    Op::Eq,
    Op::Ult,
    Op::Slt,
    Op::Ite,
    Op::Resize,
    Op::Extend,
];

/// The terms of one arena.
///
/// Equal terms are one term, so a term is a graph and not a tree, and a term's operands
/// were made before it. Everything that goes over a term uses both: it visits each of its
/// parts once, in the order of their ids, without recursion.
pub(crate) struct Terms {
    /// The operator in the low byte, the width in the next.
    head: Table<u32, CAP>,
    a: Table<u32, CAP>,
    b: Table<u32, CAP>,
    c: Table<u32, CAP>,
    pub(crate) len: usize,
    /// From where to where each can be. It takes more memory than a small machine has to spare.
    #[cfg(feature = "std")]
    pub(super) rooms: Table<(u128, u128), CAP>,
    /// The same where what most questions say is true.
    #[cfg(feature = "std")]
    pub(super) usual: crate::smt::usual::Usual,
    /// Which term is in a bucket of the hash table, under the reset it was put there in.
    /// One from an earlier reset is an empty bucket, so a reset has nothing to clear.
    bucket: Table<u64, BUCKETS>,
    stamp: u32,
    /// The number no other arena has. Zero before the first use.
    pub(crate) era: u64,
    /// The term of each variable, or [`NONE`].
    vars: Table<u32, MAX_VARS>,
    pub(crate) n_vars: usize,
    /// Whether an operation without a meaning was asked for since the last reset.
    pub(crate) ill_formed: bool,
}

/// The largest number of a width.
pub(crate) const fn mask(width: u8) -> u128 {
    if width >= 128 { u128::MAX } else { (1 << width) - 1 }
}

/// Where the search for a node in the table starts.
fn first_bucket(n: &Node) -> usize {
    let mut h = u64::from(n.op as u8) | u64::from(n.width) << 8 | u64::from(n.a) << 32;
    h = (h ^ (h >> 31)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^= u64::from(n.b) | u64::from(n.c) << 32;
    h = (h ^ (h >> 29)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (h >> 32) as usize % BUCKETS
}

impl Terms {
    constructor! {
        pub(crate) fn new() -> Terms {
            Terms {
                head: Table::new(0),
                a: Table::new(0),
                b: Table::new(0),
                c: Table::new(0),
                len: 0,
                #[cfg(feature = "std")]
                rooms: Table::new((0, 0)),
                #[cfg(feature = "std")]
                usual: crate::smt::usual::Usual::default(),
                bucket: Table::new(0),
                stamp: 0,
                era: 0,
                vars: Table::new(NONE),
                n_vars: 0,
                ill_formed: false,
            }
        }
    }

    /// Start over as the arena `era`.
    pub(crate) fn reset(&mut self, era: u64) {
        self.era = era;
        self.vars[..self.n_vars].fill(NONE);
        self.n_vars = 0;
        self.ill_formed = false;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.bucket.fill(0);
            self.stamp = 1;
        }
        #[cfg(feature = "std")]
        {
            self.usual = crate::smt::usual::Usual::default();
        }
        // What is no term reads as one bit wide.
        self.head[..FIRST as usize].fill(1 << 8);
        self.len = FIRST as usize;
    }

    /// The id a handle stands for here, or [`STALE`].
    pub(crate) fn open(&self, t: Term) -> Id {
        let ours = t.era() == self.era && (t.id() as usize) < self.len;
        if ours && t.id() != NONE { t.id() } else { STALE }
    }

    pub(crate) fn close(&self, id: Id) -> Term {
        Term::new(self.era, id)
    }

    pub(crate) fn node(&self, id: Id) -> Node {
        let i = id as usize;
        let head = self.head[i];
        Node {
            op: OPS[(head & 0xff) as usize],
            width: (head >> 8) as u8,
            a: self.a[i],
            b: self.b[i],
            c: self.c[i],
        }
    }

    /// The node behind a handle.
    pub(crate) fn node_of(&self, t: Term) -> Node {
        self.node(self.open(t))
    }

    pub(crate) fn width(&self, id: Id) -> u8 {
        (self.head[id as usize] >> 8) as u8
    }

    pub(crate) fn op(&self, id: Id) -> Op {
        OPS[(self.head[id as usize] & 0xff) as usize]
    }

    /// The number a constant is.
    pub(crate) fn value(&self, id: Id) -> Option<u128> {
        if self.op(id) != Op::Const {
            return None;
        }
        self.number_of(&self.node(id))
    }

    /// The same, of a node.
    pub(crate) fn number_of(&self, n: &Node) -> Option<u128> {
        if n.op != Op::Const {
            return None;
        }
        let low = u128::from(n.a) | u128::from(n.b) << 32;
        let above = if n.c == NONE { 0 } else { self.value(n.c)? };
        Some(above << 64 | low)
    }

    pub(crate) fn ill(&mut self) -> Id {
        self.ill_formed = true;
        ILL_FORMED
    }

    /// The first of these that is no term.
    pub(crate) fn poison(ids: &[Id]) -> Option<Id> {
        ids.iter().copied().find(|&i| i < FIRST)
    }

    /// Take back every term from an id on.
    ///
    /// The last one put in the table took a bucket that was empty, so nothing that is there
    /// was put behind it, and it can be emptied again.
    #[cfg(feature = "std")]
    pub(crate) fn forget(&mut self, from: usize) {
        while self.len > from {
            let id = self.len - 1;
            let entry = u64::from(self.stamp) << 32 | id as u64;
            let mut i = first_bucket(&self.node(id as Id));
            while self.bucket[i] != entry {
                i = (i + 1) % BUCKETS;
            }
            self.bucket[i] = 0;
            self.len = id;
        }
        self.usual.forget(from);
    }

    /// The term with this node, made if there is none.
    pub(crate) fn intern(&mut self, n: Node) -> Id {
        let mut i = first_bucket(&n);
        // Half the buckets are empty even when the arena is full.
        loop {
            let entry = self.bucket[i];
            if (entry >> 32) as u32 != self.stamp {
                break;
            }
            if self.node(entry as u32) == n {
                return entry as u32;
            }
            i = (i + 1) % BUCKETS;
        }
        if self.len == CAP {
            return FULL;
        }
        let id = self.len;
        #[cfg(feature = "std")]
        {
            self.rooms[id] = self.room_of(&n, &|x| self.room(x));
        }
        self.len += 1;
        self.head[id] = u32::from(n.op as u8) | u32::from(n.width) << 8;
        self.a[id] = n.a;
        self.b[id] = n.b;
        self.c[id] = n.c;
        self.bucket[i] = u64::from(self.stamp) << 32 | id as u64;
        id as Id
    }

    /// The variable with an index, which has one width.
    pub(crate) fn variable(&mut self, index: usize, width: u8) -> Id {
        if index >= MAX_VARS {
            return FULL;
        }
        let known = self.vars[index];
        if known != NONE {
            return if self.width(known) == width { known } else { self.ill() };
        }
        let id = self.intern(Node { op: Op::Var, width, a: index as u32, b: 0, c: 0 });
        if id >= FIRST {
            self.vars[index] = id;
            self.n_vars = self.n_vars.max(index + 1);
        }
        id
    }

    /// The term of a variable that was asked for.
    pub(crate) fn term_of(&self, index: usize) -> Option<Id> {
        self.vars.get(index).copied().filter(|&id| id != NONE)
    }
}
