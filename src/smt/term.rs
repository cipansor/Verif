//! Term handles. Each packs the arena generation that created it, so a stale one is detectable.

use crate::smt::arena::with_ctx;
use crate::smt::limits::MAX_VARS;
use core::fmt;

/// Term id 0 is reserved, never a real term.
///
/// [`Var::SENTINEL`] is `Var(Term(TERM_SENTINEL))`, and it has to be distinguishable from
/// every real term, because the fixed-size buffers in [`crate::wp`] use it as their
/// "no variable here" filler and rely on it never colliding with a live handle. It did
/// collide: the allocator handed out ids from 0, so `Term(0)` was the *first* real term,
/// and `Var::SENTINEL == var(8)` held -- the exact opposite of the comment on
/// `wp::writes` that promised "slot 0 is never a real variable". The collision was latent
/// because every reader is `[..n]`-counted, but an invariant a reviewer would lean on was
/// simply false. Reserving id 0 makes it true, and the reserved slot is one term out of
/// [`CAP`](crate::smt::CAP).
pub const TERM_SENTINEL: u32 = 0;

/// Bits of a term id that name a slot in the arena.
///
/// [`CAP`] is `1 << 14`, so 14 bits address every slot. The remaining bits of the id
/// carry the generation that created it.
pub(super) const TERM_SLOT_BITS: u32 = 14;

/// Mask selecting the slot half of a packed term id.
const TERM_SLOT_MASK: u32 = (1 << TERM_SLOT_BITS) - 1;

/// Bits of a term id that carry the creating generation.
const TERM_GEN_BITS: u32 = u32::BITS - TERM_SLOT_BITS;

/// Mask selecting the generation half of a packed term id.
const TERM_GEN_MASK: u32 = u32::MAX << TERM_SLOT_BITS;

/// The largest generation a packed id can name.
///
/// A term id carries its generation so that a *recycled slot* cannot validate a stale
/// handle. The count of generations an arena has lived through is far smaller than
/// [`CAP`], so 18 bits is not a real limit: it would take that many `with_fresh` calls
/// on one thread while still holding a handle from the first, which the no-nesting
/// contract already forbids. It is documented rather than asserted because a wrapping
/// generation would only mean "a very old handle may match again", and the alternative
/// (a `usize` id) would double the size of every handle in the crate.
pub(super) const TERM_GEN_MAX: u32 = (1 << TERM_GEN_BITS) - 1;

/// A packed term id: the low [`TERM_SLOT_BITS`] bits name a slot in the arena, the rest
/// carry the generation that created it.
///
/// The generation is *inside the handle* rather than in a side table indexed by slot.
/// Stamping a side table (`term_gen[slot] = generation`) cannot detect a recycled slot,
/// because the reset that recycles the slot rewrites the stamp the stale handle would
/// have been checked against: a predicate saved from one arena, looked up in the next,
/// found a *current* stamp on whatever term now occupied its slot and was reported
/// `Valid` when it was false. Packing the generation into the id makes the comparison
/// against the handle's own bits, which no later allocation can rewrite.
///
/// Child references in a [`Node`] hold a packed id verbatim in `a`/`b`/`c`, so
/// `Term(n.a)` reconstructs the same handle and the traversal code needs no change.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Term(pub(crate) u32);

impl Term {
    /// The arena slot this id names.
    pub(super) fn slot(self) -> usize {
        (self.0 & TERM_SLOT_MASK) as usize
    }

    /// The generation bits of this id.
    pub(super) fn gen_bits(self) -> u32 {
        self.0 & TERM_GEN_MASK
    }

    /// Pack a slot and a generation into an id.
    pub(super) fn pack(slot: u32, generation: u32) -> Term {
        Term((slot & TERM_SLOT_MASK) | (generation << TERM_SLOT_BITS))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Op {
    Var,
    Const,
    Not,
    And,
    Or,
    Xor,
    Shl,
    LShr,
    Shr,
    Add,
    Sub,
    Mul,
    Eq,
    Ult,
    Ule,
    Ite,
    /// Zero-extend or truncate: the width changes, the low bits are kept.
    ///
    /// `a` is the operand, `b` the source width. Bit `i` of the result is bit `i`
    /// of the operand when `i < b`, and zero otherwise. This is the one width-
    /// changing operation in the language, and it exists because a loop counter
    /// often has to be wider than the value it indexes: with four addresses a
    /// 2-bit counter cannot reach 4, so the counter is 3 bits and gets truncated
    /// at the point of use.
    Trunc,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Node {
    pub(crate) op: Op,
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) c: u32,
    pub(crate) width: u8,
    /// High 32 bits of a constant payload.
    pub(crate) hi: u32,
}

/// A symbolic bit-vector of width 1..=64.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Var(pub(crate) Term);

impl Var {
    /// A placeholder, for initialising a fixed-size buffer of variables.
    ///
    /// Not a usable variable: comparing against it is a way to say "no variable
    /// here". It exists so that the frame computation needs no allocator.
    ///
    /// It is [`crate::smt::TERM_SENTINEL`], a term id the allocator never hands out, so
    /// it is distinguishable from every real variable. That is not decorative: the
    /// buffers in [`crate::wp`] are fixed-size and zero-initialised with this, and the
    /// reads are `[..n]`-counted, but the whole scheme assumes a sentinel cannot equal a
    /// live handle. When id 0 *was* the first real term, `Var::SENTINEL == var(8)` held.
    pub const SENTINEL: Var = Var(Term(TERM_SENTINEL));
}

/// A symbolic boolean predicate (a width-1 term).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pred(pub(crate) Term);

impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = with_ctx(|c| c.node_of(self.0));
        write!(f, "u{}({})", n.width, n.a)
    }
}

/// Declare a symbolic variable of `width` bits. Indices are assigned in order.
pub fn var(width: u8) -> Var {
    assert!((1..=64).contains(&width), "width must be 1..=64");
    with_ctx(|c| {
        let idx = c.n_vars as u32;
        Var(c.var_term(idx, width))
    })
}

/// Declare a symbolic variable with an explicit index (readable models).
pub fn var_named(idx: u32, width: u8) -> Var {
    assert!((1..=64).contains(&width), "width must be 1..=64");
    assert!((idx as usize) < MAX_VARS, "index out of range");
    with_ctx(|c| Var(c.var_term(idx, width)))
}

/// Width of a symbolic word, in bits.
pub fn bits(v: Var) -> u8 {
    with_ctx(|c| c.width_of(v.0))
}
