//! Constructors: literals, connectives, comparisons, arithmetic, shifts and width changes.

use crate::smt::arena::with_ctx;
use crate::smt::term::{Node, Op, Pred, Var, bits};

/// The numeric index of a symbolic variable (as shown in models).
pub fn index(v: Var) -> u32 {
    with_ctx(|c| c.node_of(v.0).a)
}

/// Whether `v` is a bare variable. A pin is indexed by a variable, so a caller that
/// looks a pin up by `index` must first confirm the term *is* a variable -- `index` of
/// a constant returns its value and `index` of a compound returns a term id, either of
/// which could match an unrelated pin.
pub fn is_var(v: Var) -> bool {
    with_ctx(|c| c.node_of(v.0).op == Op::Var)
}

/// A word-shaped constant.
/// A constant of the given width.
///
/// `v` must fit in `width` bits. A constant that does not is a mistake in the
/// specification, not a value to wrap: `word(300, 8)` would otherwise be the same term as
/// `word(44, 8)`, and a DSL expression like `x + 300u32` on a `u8` would silently mean
/// `x + 44`. `eq_const` already refuses an out-of-range constant; this marks the term
/// instead, so the query answers `Unknown` rather than a verdict about a constant that was
/// never written. [`all_ones`] and [`truncate`] remain the ways to say "wrap on purpose".
///
/// `width` must be `1..=64`, like [`var`](crate::smt::var). A wider one used to be accepted and to build a
/// term the blaster could not represent: the bit-blaster's buffers are `[u32; 64]`, so
/// `word(1, 65)` indexed `out[64]` and panicked *inside the solver* rather than being
/// refused. Marking the query ill-formed keeps the failure an answer (`Unknown`) instead
/// of an unwind, which is what every other malformed term in this crate does.
pub fn word(v: u64, width: u8) -> Var {
    with_ctx(|c| {
        if !(1..=64).contains(&width) {
            c.ill_formed = true;
        }
        if !fits(v, width) {
            c.ill_formed = true;
        }
        Var(c.konst(v, width))
    })
}

/// The largest value of the given width, i.e. every bit set.
///
/// This is the explicit spelling of the "all ones" idiom, so that `word(u64::MAX, 8)` --
/// which reads as a 64-bit constant but is the same term as `word(255, 8)` -- can go away.
/// A mask or a maximum should say what it is rather than rely on truncation.
pub fn all_ones(width: u8) -> Var {
    word(if width >= 64 { u64::MAX } else { (1u64 << width) - 1 }, width)
}

/// Whether `v` is representable in `width` bits.
fn fits(v: u64, width: u8) -> bool {
    width >= 64 || v < (1u64 << width)
}

/// `true` / `false`.
pub fn truth(b: bool) -> Pred {
    with_ctx(|c| Pred(c.konst(b as u64, 1)))
}

// --- boolean connectives ---------------------------------------------------

/// `a && b`
pub fn and(a: Pred, b: Pred) -> Pred {
    with_ctx(|c| Pred(c.bin_bool(Op::And, a.0, b.0)))
}
/// `a || b`
pub fn or(a: Pred, b: Pred) -> Pred {
    with_ctx(|c| Pred(c.bin_bool(Op::Or, a.0, b.0)))
}
/// `a ^ b`
pub fn xor(a: Pred, b: Pred) -> Pred {
    with_ctx(|c| Pred(c.bin_bool(Op::Xor, a.0, b.0)))
}
/// `!a`
pub fn not(a: Pred) -> Pred {
    with_ctx(|c| Pred(c.un_bool(Op::Not, a.0)))
}
/// `a => b`
pub fn implies(a: Pred, b: Pred) -> Pred {
    with_ctx(|c| {
        let na = c.un_bool(Op::Not, a.0);
        Pred(c.bin_bool(Op::Or, na, b.0))
    })
}
/// `a <=> b`
pub fn iff(a: Pred, b: Pred) -> Pred {
    with_ctx(|c| {
        let x = c.bin_bool(Op::Xor, a.0, b.0);
        Pred(c.un_bool(Op::Not, x))
    })
}
/// Conjunction of a slice.
pub fn all(preds: &[Pred]) -> Pred {
    with_ctx(|c| {
        let mut acc = c.konst(1, 1);
        for p in preds {
            acc = c.bin_bool(Op::And, acc, p.0);
        }
        Pred(acc)
    })
}
/// Disjunction of a slice.
pub fn any(preds: &[Pred]) -> Pred {
    with_ctx(|c| {
        let mut acc = c.konst(0, 1);
        for p in preds {
            acc = c.bin_bool(Op::Or, acc, p.0);
        }
        Pred(acc)
    })
}

// --- word comparisons and arithmetic --------------------------------------

/// `x == y`
pub fn eq(x: Var, y: Var) -> Pred {
    with_ctx(|c| Pred(c.cmp(Op::Eq, x.0, y.0)))
}
/// `x == k`
pub fn eq_const(x: Var, k: u64) -> Pred {
    with_ctx(|c| {
        let w = c.width_of(x.0);
        // A constant that cannot be represented in `w` bits makes the equality
        // unsatisfiable; say so instead of silently truncating `k`.
        if k > c.max_of(w) {
            return Pred(c.konst(0, 1));
        }
        let kt = c.konst(k, w);
        Pred(c.cmp(Op::Eq, x.0, kt))
    })
}
/// `x < y` (unsigned)
pub fn ult(x: Var, y: Var) -> Pred {
    with_ctx(|c| Pred(c.cmp(Op::Ult, x.0, y.0)))
}
/// `x <= y` (unsigned)
pub fn ule(x: Var, y: Var) -> Pred {
    with_ctx(|c| Pred(c.cmp(Op::Ule, x.0, y.0)))
}
/// The sign bit of `x` as a predicate: true when the top bit is set, which is
/// what "negative" means in two's complement.
pub fn negative(x: Var) -> Pred {
    let w = bits(x);
    // `x >= 2^(w-1)` is exactly "the top bit is set".
    uge_const(x, 1u64 << (w - 1))
}
/// Whether bit `k` of `x` is set. `k` is a *constant*, so bit 0 is the `& 1`
/// test and bit `k` is a constant shift followed by the same test.
///
/// A shift is used rather than a comparison against `2^k` because the two differ
/// at the top bit: `x >= 2^(w-1)` and `bit(w-1)` agree, but a reader that took
/// `x >= 2^k` as "bit `k`" would be right only up to the width, and the shift
/// spelling has no such edge. A `k` past the width yields `false` rather than a
/// shift the engine would have to define.
pub fn bit_set(x: Var, k: u32) -> Pred {
    let w = bits(x);
    if k >= u32::from(w) {
        return truth(false);
    }
    eq_const(band(lshr(x, k), word(1, w)), 1)
}
/// `x < y` (signed, two's complement).
///
/// The unsigned comparison next to this one is *wrong* for a signed operand, and
/// wrong in the direction that hides bugs: it calls `-1` larger than `1`. The
/// sign bits settle it -- equal signs mean the unsigned order is the signed
/// order, and differing signs mean the negative one is smaller -- so the
/// unsigned primitive is reused rather than a second ordering circuit built.
pub fn slt(x: Var, y: Var) -> Pred {
    let sx = negative(x);
    let sy = negative(y);
    let same = iff(sx, sy);
    or(and(same, ult(x, y)), and(not(same), sx))
}
/// `x <= y` (signed)
pub fn sle(x: Var, y: Var) -> Pred {
    not(slt(y, x))
}
/// `x > y` (signed)
pub fn sgt(x: Var, y: Var) -> Pred {
    slt(y, x)
}
/// `x >= y` (signed)
pub fn sge(x: Var, y: Var) -> Pred {
    not(slt(x, y))
}
/// `x < k`
pub fn ult_const(x: Var, k: u64) -> Pred {
    with_ctx(|c| {
        let w = c.width_of(x.0);
        if k > c.max_of(w) {
            // every `w`-bit value is below an out-of-range bound
            return Pred(c.konst(1, 1));
        }
        let kt = c.konst(k, w);
        Pred(c.cmp(Op::Ult, x.0, kt))
    })
}
/// `x <= k`
pub fn ule_const(x: Var, k: u64) -> Pred {
    with_ctx(|c| {
        let w = c.width_of(x.0);
        if k > c.max_of(w) {
            return Pred(c.konst(1, 1));
        }
        let kt = c.konst(k, w);
        Pred(c.cmp(Op::Ule, x.0, kt))
    })
}
/// `x > k` (unsigned)
pub fn ugt_const(x: Var, k: u64) -> Pred {
    with_ctx(|c| {
        let w = c.width_of(x.0);
        if k >= c.max_of(w) {
            // nothing exceeds the maximum representable value
            return Pred(c.konst(0, 1));
        }
        let kt = c.konst(k, w);
        Pred(c.cmp(Op::Ult, kt, x.0))
    })
}
/// `x >= k` (unsigned)
pub fn uge_const(x: Var, k: u64) -> Pred {
    with_ctx(|c| {
        let w = c.width_of(x.0);
        if k > c.max_of(w) {
            return Pred(c.konst(0, 1));
        }
        let kt = c.konst(k, w);
        Pred(c.cmp(Op::Ule, kt, x.0))
    })
}

/// `x + y == z`
pub fn add_eq(x: Var, y: Var, z: Var) -> Pred {
    with_ctx(|c| {
        let s = c.bin_word(Op::Add, x.0, y.0);
        Pred(c.cmp(Op::Eq, s, z.0))
    })
}
/// `x - y == z`
pub fn sub_eq(x: Var, y: Var, z: Var) -> Pred {
    with_ctx(|c| {
        let s = c.bin_word(Op::Sub, x.0, y.0);
        Pred(c.cmp(Op::Eq, s, z.0))
    })
}
/// `x * y == z`
pub fn mul_eq(x: Var, y: Var, z: Var) -> Pred {
    with_ctx(|c| {
        let s = c.bin_word(Op::Mul, x.0, y.0);
        Pred(c.cmp(Op::Eq, s, z.0))
    })
}
/// The constant value of `v`, when `v` is a literal.
///
/// `None` for anything else. The MIR frontend uses this to keep a shift by a
/// *constant* amount on the cheap `Op::Shl` path instead of paying for a barrel
/// shifter; both paths agree, but only one of them is free. `pow_fold` uses it for
/// the same reason: a constant exponent lets the fold skip the steps that cannot
/// run instead of building them behind a zero gate. The divider's constant paths
/// ([`divmod`], [`sdivmod`]) use it too, which is why it is *not* gated on `std`:
/// those run at every build, including bare metal.
pub(crate) fn const_of(v: Var) -> Option<u64> {
    with_ctx(|c| {
        let n = c.node_of(v.0);
        if n.op == Op::Const { Some(c.const_value(v.0)) } else { None }
    })
}

/// `x + y` as a word.
pub fn add(x: Var, y: Var) -> Var {
    with_ctx(|c| Var(c.bin_word(Op::Add, x.0, y.0)))
}
/// `x - y` as a word.
pub fn sub(x: Var, y: Var) -> Var {
    with_ctx(|c| Var(c.bin_word(Op::Sub, x.0, y.0)))
}
/// `x * y` as a word.
pub fn mul(x: Var, y: Var) -> Var {
    with_ctx(|c| Var(c.bin_word(Op::Mul, x.0, y.0)))
}
/// `x & y`
pub fn band(x: Var, y: Var) -> Var {
    with_ctx(|c| Var(c.bin_word(Op::And, x.0, y.0)))
}
/// `x | y`
pub fn bor(x: Var, y: Var) -> Var {
    with_ctx(|c| Var(c.bin_word(Op::Or, x.0, y.0)))
}
/// `x ^ y`
pub fn bxor(x: Var, y: Var) -> Var {
    with_ctx(|c| Var(c.bin_word(Op::Xor, x.0, y.0)))
}
/// `x` widened to `wide` bits by replicating its sign bit.
///
/// A *value* operation, unlike [`truncate`], which zero-fills. The difference is
/// the whole of signed multiplication: zero-extending `-1` to 16 bits gives `255`
/// rather than `65535`, and a product computed from the wrong magnitude is a
/// product that misses its overflow. Built from shifts the engine already has:
/// move the `w` significant bits to the top of the wide word, then bring them
/// back with the sign fill.
pub fn sign_extend(x: Var, wide: u8) -> Var {
    let w = bits(x);
    if wide <= w {
        return truncate(x, wide);
    }
    let sh = (wide - w) as u32;
    ashr(shl(truncate(x, wide), sh), sh)
}

/// `x << k`
pub fn shl(x: Var, k: u32) -> Var {
    with_ctx(|c| Var(c.shift(Op::Shl, x.0, k)))
}
/// `x >> k` (logical)
pub fn lshr(x: Var, k: u32) -> Var {
    with_ctx(|c| Var(c.shift(Op::LShr, x.0, k)))
}
/// `x >> k` (arithmetic)
pub fn ashr(x: Var, k: u32) -> Var {
    with_ctx(|c| Var(c.shift(Op::Shr, x.0, k)))
}

/// Which shift `x << n` / `x >> n` with a *variable* amount means.
///
/// `Shr` is arithmetic for a signed operand and logical for an unsigned one, and
/// the bit pattern does not say which, so the caller states it rather than the
/// engine guessing. The constant-amount functions above are the same three
/// operations at a fixed amount.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shift {
    /// `x << n`. Zero fill from the low end.
    Left,
    /// `x >> n` on an unsigned value. Zero fill from the high end.
    LogicalRight,
    /// `x >> n` on a signed value. The sign bit is replicated.
    ArithmeticRight,
}

/// `x << n`, `x >> n` (logical) or `x >> n` (arithmetic) with a *symbolic* amount.
///
/// A barrel shifter: `log2(w)` stages of select, each conditionally shifting by one
/// power of two, driven by one bit of `n`. `u16` costs 4 stages, `u64` costs 6, and
/// the cost is linear in the width rather than quadratic, which is what keeps it
/// inside the BDD arena where a `w`-bit multiplier is not.
///
/// # The out-of-range amount
///
/// `n >= w` has a *defined* result here — zero for [`Shift::Left`] and
/// [`Shift::LogicalRight`], sign fill for [`Shift::ArithmeticRight`] — rather than
/// being left unknown. That is the same choice [`divmod`](crate::smt::divmod) makes for `y == 0`, and
/// for the same reason: rustc guards a variable shift with `assert(n < w)`, so a
/// path that reaches the shift out of range has already been reported as a panic,
/// and a value left unknown here would refuse every function that shifts by a
/// variable rather than by a literal.
pub fn shift_var(op: Shift, x: Var, n: Var) -> Var {
    with_ctx(|c| {
        let w = c.width_of(x.0);
        let hop = match op {
            Shift::Left => Op::Shl,
            Shift::LogicalRight => Op::LShr,
            Shift::ArithmeticRight => Op::Shr,
        };
        // The amount is tested in *its own* width, not the value's. `_1 >> _2`
        // where `_1: u8` and `_2: u32` is the ordinary shape -- Rust takes the
        // shift amount as any integer type -- and building the mask at the
        // value's width made `n & mask` mix 32 bits with 8, which is ill-formed
        // and refused the whole function. `n`'s width is at least the `log2(w)`
        // bits the stages read for every real shift-amount type, so no bit is
        // lost; an amount *narrower* than the value is the case the mask has to
        // be read from, and it is read from `n`.
        let nw = c.width_of(n.0);
        let mut acc = x;
        let mut i = 0u32;
        while (1u32 << i) < w as u32 {
            let amt = 1u32 << i;
            // Bit `i` of `n`, as `(n & 2^i) == 2^i`. Testing the masked value
            // against the mask avoids needing a bit-extraction primitive.
            let mask = c.konst(amt as u64, nw);
            let masked = c.bin_word(Op::And, n.0, mask);
            let bit = c.cmp(Op::Eq, masked, mask);
            let shifted = c.shift(hop, acc.0, amt);
            acc = Var(c.mk_term(Node {
                op: Op::Ite,
                a: bit.0,
                b: shifted.0,
                c: acc.0.0,
                width: w,
                hi: 0,
            }));
            i += 1;
        }
        // The stages above only read the low `ceil(log2(w))` bits of `n`, so an
        // amount at or above the width -- which sets a higher bit that no stage
        // covers -- would otherwise come out as the identity. Select the defined
        // out-of-range value explicitly. Without this, `x << 4` at 4 bits returns
        // `x`, which is neither the documented value nor anything Rust does;
        // `tests/shift.rs` pins it.
        // `w <= 64` and every shift-amount type is at least 8 bits wide, so this
        // constant is exact in `n`'s width rather than truncated.
        let wt = c.konst(w as u64, nw);
        let in_range = c.cmp(Op::Ult, n.0, wt);
        let oor = match op {
            // An arithmetic shift by `w - 1` replicates the sign bit across the
            // whole word, which is exactly the sign fill.
            Shift::ArithmeticRight => c.shift(Op::Shr, x.0, (w - 1) as u32),
            _ => c.konst(0, w),
        };
        Var(c.mk_term(Node { op: Op::Ite, a: in_range.0, b: acc.0.0, c: oor.0, width: w, hi: 0 }))
    })
}

/// `x` re-typed to `width` bits: low bits kept, high bits zero-filled or dropped.
/// The one operation in the language that changes a width. It is what makes an
/// index wider than its address space expressible, which a loop over addresses
/// needs: see [`crate::mem::Mem::addr_of`].
///
/// # Panics
///
/// If `width` is not in `1..=64`. Shrinking never loses information silently —
/// the dropped bits are gone by definition, and that is the point of the
/// operation — but a caller who wants to be sure nothing is dropped should check
/// `x < 2^width` first.
pub fn truncate(x: Var, width: u8) -> Var {
    assert!((1..=64).contains(&width), "width must be 1..=64");
    with_ctx(|c| Var(c.trunc(x.0, width)))
}

/// `c ? t : e`
pub fn ite(c: Pred, t: Var, e: Var) -> Var {
    with_ctx(|c_| {
        c_.require_same_width(t.0, e.0, "ite branches");
        let w = c_.width_of(t.0);
        // A literal condition selects a branch: the term is that branch, not a mux
        // with a constant selector. This is what lets a constant-pinned dividend
        // reach the divider's constant path instead of building the general loop.
        let cn = c_.node_of(c.0);
        if cn.op == Op::Const {
            return if c_.const_of(c.0) != 0 { t } else { e };
        }
        Var(c_.mk_term(Node { op: Op::Ite, a: c.0.0, b: t.0.0, c: e.0.0, width: w, hi: 0 }))
    })
}
