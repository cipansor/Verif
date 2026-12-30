//! Making terms, in the simplest form a few local rules give.
//!
//! A rule replaces an operation by one that has the same value for every input. The rules
//! are worth their cost for two reasons. Two spellings of one thing become one term, so a
//! guard and the check it guards cancel before anything is solved; and what is decided by
//! constants never reaches a circuit.

use crate::smt::arena::{Terms, mask};
use crate::smt::limits::{MAX_CHOICES, MAX_SPINE, MAX_STEP_BITS};
use crate::smt::semantics::{apply, signed};
use crate::smt::term::{FIRST, Id, NONE, Node, Op};

/// How deep [`Terms::length`] looks.
pub(crate) const LOOK: u32 = 6;

impl Terms {
    /// The constant `v`.
    pub(crate) fn number(&mut self, v: u128, width: u8) -> Id {
        if !(1..=128).contains(&width) || v > mask(width) {
            return self.ill();
        }
        let c = match v >> 64 {
            0 => NONE,
            above => self.number(above, 64),
        };
        if c != NONE && c < FIRST {
            return c;
        }
        self.intern(Node { op: Op::Const, width, a: v as u32, b: (v >> 32) as u32, c })
    }

    /// The low bits of `v`.
    fn low(&mut self, v: u128, width: u8) -> Id {
        self.number(v & mask(width), width)
    }

    pub(crate) fn truth(&mut self, b: bool) -> Id {
        self.number(u128::from(b), 1)
    }

    /// Any operation, from its operands. The unused ones are ignored.
    ///
    /// `width` is only read for the operators whose operands do not give it.
    pub(crate) fn operation(&mut self, op: Op, width: u8, a: Id, b: Id, c: Id) -> Id {
        match op {
            Op::Poison | Op::Var | Op::Const => self.ill(),
            Op::Not => self.not(a),
            Op::Ite => self.ite(a, b, c),
            Op::Resize => self.resize(a, width),
            Op::Extend => self.extend(a, width),
            _ => self.binary(op, a, b),
        }
    }

    pub(crate) fn not(&mut self, a: Id) -> Id {
        if let Some(p) = Self::poison(&[a]) {
            return p;
        }
        let n = self.node(a);
        if n.op == Op::Not {
            return n.a;
        }
        // A constant has a part of its number where an operation has an operand.
        if let Some(v) = (n.op == Op::Xor).then(|| self.value(n.b)).flatten() {
            let v = self.low(!v, n.width);
            return self.binary(Op::Xor, n.a, v);
        }
        match self.value(a) {
            Some(v) => self.low(!v, n.width),
            None => self.intern(Node { op: Op::Not, width: n.width, a, b: 0, c: 0 }),
        }
    }

    pub(crate) fn binary(&mut self, op: Op, a: Id, b: Id) -> Id {
        if let Some(p) = Self::poison(&[a, b]) {
            return p;
        }
        let w = self.width(a);
        if w != self.width(b) {
            return self.ill();
        }
        let out = if op.compares() { 1 } else { w };
        let (x, y) = (self.value(a), self.value(b));
        if let (Some(x), Some(y)) = (x, y) {
            let v = apply(op, x, y, 0, w, out).expect("a binary operator");
            return self.number(v, out);
        }
        // One order for the operands of an operator that has none, constants last.
        let swap = op.commutes() && (x.is_some() || (y.is_none() && b < a));
        let (a, b) = if swap { (b, a) } else { (a, b) };
        let y = if swap { x } else { y };
        #[cfg(feature = "std")]
        if let Some(always) = self.is_always(op, (a, b), &|x| self.room(x)) {
            return self.truth(always);
        }
        let simpler = match op {
            Op::And | Op::Or | Op::Xor => self.bitwise(op, a, b, y, w),
            Op::Add | Op::Sub | Op::Mul => {
                self.arithmetic(op, a, b, y, w).or_else(|| self.in_fewer_bits(op, a, b, w))
            }
            Op::UDiv | Op::URem => (self.division(op, a, y, w))
                .or_else(|| self.multiple(op, a, b, w))
                .or_else(|| self.in_fewer_bits(op, a, b, w)),
            Op::Shl | Op::LShr | Op::AShr => self.shift(op, a, y, w),
            Op::Eq => self.equality(a, b, y, w),
            Op::Ult => self.below(a, b, y, w),
            Op::Slt => self.signed_below(a, b, y, w),
            _ => None,
        };
        simpler.unwrap_or_else(|| self.intern(Node { op, width: out, a, b, c: 0 }))
    }

    /// Whether one of two terms is the negation of the other.
    fn negates(&self, a: Id, b: Id) -> bool {
        let not = |x: Id, y: Id| {
            let n = self.node(x);
            n.op == Op::Not && n.a == y
        };
        not(a, b) || not(b, a)
    }

    fn bitwise(&mut self, op: Op, a: Id, b: Id, y: Option<u128>, w: u8) -> Option<Id> {
        let opposite = self.negates(a, b);
        if op == Op::Xor {
            if a == b || opposite {
                return Some(self.low(if opposite { u128::MAX } else { 0 }, w));
            }
            // `!p ^ q` is `!(p ^ q)`, so that a negation is only ever on the outside.
            let bare = |t: &Self, x: Id| {
                let n = t.node(x);
                if n.op == Op::Not { (n.a, true) } else { (x, false) }
            };
            let ((p, i), (q, j)) = (bare(self, a), bare(self, b));
            if i || j {
                let x = self.binary(op, p, q);
                return Some(if i == j { x } else { self.not(x) });
            }
        }
        if let Some(y) = y {
            match op {
                Op::And if y == 0 => return Some(b),
                Op::And if y == mask(w) => return Some(a),
                Op::Or if y == 0 => return Some(a),
                Op::Or if y == mask(w) => return Some(b),
                Op::Xor if y == 0 => return Some(a),
                Op::Xor if y == mask(w) => return Some(self.not(a)),
                _ => {}
            }
            // `(x & 3) & 5`
            let n = self.node(a);
            if let Some(z) = (n.op == op).then(|| self.value(n.b)).flatten() {
                let both = apply(op, z, y, 0, w, w)?;
                let both = self.number(both, w);
                return Some(self.binary(op, n.a, both));
            }
        }
        match op {
            Op::Xor => None,
            _ if a == b => Some(a),
            _ if opposite => Some(self.low(if op == Op::Or { u128::MAX } else { 0 }, w)),
            _ => self.as_order(op, a, b).or_else(|| self.through_spine(op, a, b, w)),
        }
    }

    /// `a < b || a == b` as `a <= b`, and `a <= b && a != b` as `a < b`: paths that part where
    /// two numbers are compared come together again, and what they know is one comparison then.
    fn as_order(&mut self, op: Op, p: Id, q: Id) -> Option<Id> {
        // Both of them or neither, for a conjunction is what a disjunction is of the negations.
        let of = |t: &Self, x: Id| {
            let n = t.node(x);
            match op {
                Op::Or => Some(n),
                _ => (n.op == Op::Not).then(|| t.node(n.a)),
            }
        };
        let (p, q) = (of(self, p)?, of(self, q)?);
        let is_order = |n: &Node| matches!(n.op, Op::Ult | Op::Slt);
        let (less, same) = if is_order(&p) { (p, q) } else { (q, p) };
        let alike = (same.a, same.b) == (less.a, less.b) || (same.b, same.a) == (less.a, less.b);
        if !is_order(&less) || same.op != Op::Eq || !alike {
            return None;
        }
        let more = self.binary(less.op, less.b, less.a);
        Some(if op == Op::Or { self.not(more) } else { more })
    }

    /// The operands of nested `op`s, as far as there is room.
    pub(crate) fn spine(&self, op: Op, t: Id, out: &mut [Id; MAX_SPINE]) -> usize {
        let mut n = 1;
        out[0] = t;
        let mut i = 0;
        while i < n {
            let node = self.node(out[i]);
            if node.op == op && n < MAX_SPINE {
                out[i] = node.a;
                out[n] = node.b;
                n += 1;
            } else {
                i += 1;
            }
        }
        n
    }

    /// `p && (q && !p)` is false, and `p && (q && p)` is `q && p`.
    ///
    /// The condition of a path is a chain of conjuncts, so what decides a new one is
    /// seldom at the top. What does not fit in the buffers is only missed.
    fn through_spine(&mut self, op: Op, a: Id, b: Id, w: u8) -> Option<Id> {
        let (mut left, mut right) = ([0; MAX_SPINE], [0; MAX_SPINE]);
        let (n, m) = (self.spine(op, a, &mut left), self.spine(op, b, &mut right));
        let (left, right) = (&left[..n], &right[..m]);
        if left.iter().any(|&x| right.iter().any(|&y| self.negates(x, y))) {
            return Some(self.low(if op == Op::Or { u128::MAX } else { 0 }, w));
        }
        if n == 1 && right.contains(&a) {
            return Some(b);
        }
        if m == 1 && left.contains(&b) {
            return Some(a);
        }
        // `p && (p || q)` is `p`, and `p && (!p || q)` is `p && q`.
        let other = if op == Op::And { Op::Or } else { Op::And };
        for (x, y, known) in [(a, b, left), (b, a, right)] {
            let n = self.node(y);
            if n.op != other {
                continue;
            }
            let mut within = [0; MAX_SPINE];
            let k = self.spine(other, y, &mut within);
            if within[..k].iter().any(|p| known.contains(p)) {
                return Some(x);
            }
            let denied = |t: &Self, p: Id| known.iter().any(|&q| t.negates(p, q));
            for (p, q) in [(n.a, n.b), (n.b, n.a)] {
                if denied(self, p) {
                    return Some(self.binary(op, x, q));
                }
            }
        }
        None
    }

    fn arithmetic(&mut self, op: Op, a: Id, b: Id, y: Option<u128>, w: u8) -> Option<Id> {
        let (na, nb) = (self.node(a), self.node(b));
        match (op, y) {
            (Op::Add | Op::Sub, Some(0)) | (Op::Mul, Some(1)) => return Some(a),
            (Op::Mul, Some(0)) => return Some(b),
            (Op::Sub, Some(y)) => {
                let less = self.low(y.wrapping_neg(), w);
                return Some(self.binary(Op::Add, a, less));
            }
            (Op::Mul, Some(y)) if y.is_power_of_two() => {
                let k = self.low(u128::from(y.trailing_zeros()), w);
                return Some(self.binary(Op::Shl, a, k));
            }
            // `(x + 1) + 2`, `(x * 3) * 5`
            (Op::Add | Op::Mul, Some(y)) if na.op == op => {
                let z = self.value(na.b)?;
                let both = self.number(apply(op, z, y, 0, w, w)?, w);
                return Some(self.binary(op, na.a, both));
            }
            _ => {}
        }
        match op {
            Op::Sub if a == b => Some(self.low(0, w)),
            // `(x + y) - y`
            Op::Sub if na.op == Op::Add && na.b == b => Some(na.a),
            Op::Sub if na.op == Op::Add && na.a == b => Some(na.b),
            // `x - (x - y)`
            Op::Sub if nb.op == Op::Sub && nb.a == a => Some(nb.b),
            // `(x - y) + y`
            Op::Add if na.op == Op::Sub && na.b == b => Some(na.a),
            Op::Add if nb.op == Op::Sub && nb.b == a => Some(nb.a),
            Op::Mul => (self.product(a, b, w).or_else(|| self.product(b, a, w)))
                .or_else(|| self.product_of_choice(a, b, w))
                .or_else(|| self.product_of_choice(b, a, w)),
            _ => None,
        }
    }

    /// `(x + 1) * y` is `x * y + y`.
    ///
    /// What a step of a loop does to a product is then one more addition to the product that
    /// was there, which no circuit has to find out. The number can be inside a widening,
    /// `(x + 1) as u32 * y`, where the addition may have wrapped before it.
    fn product(&mut self, a: Id, b: Id, w: u8) -> Option<Id> {
        let (inner, v) = match self.widened(a) {
            Some((x, false)) => (x, self.width(x)),
            Some(_) => return None,
            None => (a, w),
        };
        let n = self.node(inner);
        let k = (n.op == Op::Add).then(|| self.value(n.b)).flatten()?;
        // What is added, or taken away.
        let less = k.wrapping_neg() & mask(v);
        let (step, op, back) = match k <= less {
            true => (k, Op::Add, Op::Sub),
            false => (less, Op::Sub, Op::Add),
        };
        if step.count_ones() > MAX_STEP_BITS {
            return None;
        }
        let x = self.resize(n.a, w);
        let whole = self.binary(Op::Mul, x, b);
        let step_w = self.number(step, w);
        let more = self.binary(Op::Mul, b, step_w);
        let out = self.binary(op, whole, more);
        if v == w {
            return Some(out);
        }
        // It wrapped when the sum is less than what was added, or what it is taken from is.
        let step = self.number(step, v);
        let wrapped = self.binary(Op::Ult, if op == Op::Add { inner } else { n.a }, step);
        let (by, zero) = (self.number(u128::from(v), w), self.number(0, w));
        let lost = self.binary(Op::Shl, b, by);
        let lost = self.ite(wrapped, lost, zero);
        Some(self.binary(back, out, lost))
    }

    /// `if p { x } else { x + 1 }` times `y` is `x * y`, and `y` more where `p` is not. That
    /// is how a number is rounded up. And `if p { -x } else { x }` times `y` is `x * y`, or
    /// that negated.
    fn product_of_choice(&mut self, a: Id, b: Id, w: u8) -> Option<Id> {
        let n = self.node(a);
        if n.op != Op::Ite {
            return None;
        }
        let zero = self.number(0, w);
        for (x, other, then) in [(n.b, n.c, true), (n.c, n.b, false)] {
            let o = self.node(other);
            let more = match o.op {
                Op::Add if o.a == x => self.value(o.b).filter(|k| k.count_ones() <= MAX_STEP_BITS),
                Op::Sub if self.value(o.a) == Some(0) && o.b == x => None,
                _ => continue,
            };
            let whole = self.binary(Op::Mul, x, b);
            let differs = if then { self.not(n.a) } else { n.a };
            return Some(match more {
                Some(k) => {
                    let k = self.number(k, w);
                    let more = self.binary(Op::Mul, b, k);
                    let more = self.ite(differs, more, zero);
                    self.binary(Op::Add, whole, more)
                }
                None if o.op == Op::Sub => {
                    let less = self.binary(Op::Sub, zero, whole);
                    self.ite(differs, less, whole)
                }
                None => return None,
            });
        }
        None
    }

    fn division(&mut self, op: Op, a: Id, y: Option<u128>, w: u8) -> Option<Id> {
        let y = y?;
        let quotient = op == Op::UDiv;
        Some(match y {
            0 if quotient => self.low(u128::MAX, w),
            0 => a,
            _ if !y.is_power_of_two() => return None,
            _ if quotient => {
                let k = self.low(u128::from(y.trailing_zeros()), w);
                self.binary(Op::LShr, a, k)
            }
            _ => {
                let low = self.number(y - 1, w);
                self.binary(Op::And, a, low)
            }
        })
    }

    /// A product or a quotient of more than 64 bits, in as many as it needs.
    ///
    /// The sum of two words that were made twice as wide has one bit more than they had, and
    /// to divide it in 128 bits is several times the work of doing it in 65.
    fn in_fewer_bits(&mut self, op: Op, a: Id, b: Id, w: u8) -> Option<Id> {
        if w <= 64 {
            return None;
        }
        let (x, y) = (self.length(a, LOOK), self.length(b, LOOK));
        let v = match op {
            Op::Mul => x.saturating_add(y),
            Op::UDiv | Op::URem => x.max(y),
            _ => return None,
        };
        if v >= w {
            return None;
        }
        let v = v.max(64);
        let (short_a, short_b) = (self.resize(a, v), self.resize(b, v));
        let out = self.binary(op, short_a, short_b);
        let out = self.resize(out, w);
        if op != Op::UDiv {
            return Some(out);
        }
        // By zero the quotient is as many ones as the width has.
        let (zero, ones) = (self.number(0, w), self.low(u128::MAX, w));
        let by_zero = self.binary(Op::Eq, b, zero);
        Some(self.ite(by_zero, ones, out))
    }

    fn is_never_zero(&self, t: Id) -> bool {
        self.value(t).is_some_and(|v| v != 0)
    }

    /// How many of the low bits of a term can be set, as far as that shows. `left` is how
    /// deep to look.
    pub(crate) fn length(&self, t: Id, left: u32) -> u8 {
        let n = self.node(t);
        if let Some(v) = self.value(t) {
            return (128 - v.leading_zeros()) as u8;
        }
        let Some(left) = left.checked_sub(1) else { return n.width };
        let of = |t: Id| self.length(t, left);
        let most = match n.op {
            Op::Resize => of(n.a),
            Op::And => of(n.a).min(of(n.b)),
            // By zero it is what was divided.
            Op::URem if !self.is_never_zero(n.b) => of(n.a),
            Op::URem => of(n.a).min(of(n.b)),
            Op::UDiv if self.is_never_zero(n.b) => of(n.a),
            Op::Or | Op::Xor => of(n.a).max(of(n.b)),
            Op::Add => of(n.a).max(of(n.b)).saturating_add(1),
            Op::Mul => of(n.a).saturating_add(of(n.b)),
            Op::Ite => of(n.b).max(of(n.c)),
            Op::LShr => match self.value(n.b) {
                Some(k) => of(n.a).saturating_sub(k.min(128) as u8),
                None => of(n.a),
            },
            _ => n.width,
        };
        most.min(n.width)
    }

    /// `a / b * b` divided by `b`, which leaves nothing. By zero too, where it is `0 / 0`.
    fn multiple(&mut self, op: Op, a: Id, b: Id, w: u8) -> Option<Id> {
        let n = self.node(a);
        let quotient = match n.op {
            Op::Mul if n.b == b => n.a,
            Op::Mul if n.a == b => n.b,
            _ => return None,
        };
        let q = self.node(quotient);
        (q.op == Op::UDiv && q.b == b)
            .then(|| if op == Op::UDiv { quotient } else { self.low(0, w) })
    }

    fn shift(&mut self, op: Op, a: Id, y: Option<u128>, w: u8) -> Option<Id> {
        let zero = self.value(a) == Some(0);
        if y == Some(0) || zero {
            return Some(a);
        }
        let y = y?;
        let last = u128::from(w) - 1;
        if y > last {
            return Some(match op {
                Op::AShr => {
                    let k = self.low(last, w);
                    self.binary(op, a, k)
                }
                _ => self.low(0, w),
            });
        }
        // `(x << 1) << 2`
        let n = self.node(a);
        let z = (n.op == op).then(|| self.value(n.b)).flatten()?;
        let both = z.saturating_add(y).min(if op == Op::AShr { last } else { last + 1 });
        if both > last {
            return Some(self.low(0, w));
        }
        let both = self.number(both, w);
        Some(self.binary(op, n.a, both))
    }

    /// What a term is a wider copy of, and whether by its sign.
    fn widened(&self, t: Id) -> Option<(Id, bool)> {
        let n = self.node(t);
        let wider = matches!(n.op, Op::Resize | Op::Extend) && self.width(n.a) < n.width;
        wider.then_some((n.a, n.op == Op::Extend))
    }

    /// `if p { 3 } else { 5 }`
    fn choice(&self, t: Id) -> Option<(Id, u128, u128)> {
        let n = self.node(t);
        let chosen = |t: &Self| Some((n.a, t.value(n.b)?, t.value(n.c)?));
        (n.op == Op::Ite).then(|| chosen(self)).flatten()
    }

    /// `p` where only the first holds, `!p` where only the second does.
    fn chosen(&mut self, p: Id, then: bool, other: bool) -> Id {
        match (then, other) {
            (true, false) => p,
            (false, true) => self.not(p),
            _ => self.truth(then),
        }
    }

    fn equality(&mut self, a: Id, b: Id, y: Option<u128>, w: u8) -> Option<Id> {
        if a == b {
            return Some(self.truth(true));
        }
        if self.negates(a, b) {
            return Some(self.truth(false));
        }
        let (na, nb) = (self.node(a), self.node(b));
        let Some(y) = y else {
            if let Some(same) = self.same_sum(a, b, w) {
                return Some(self.truth(same));
            }
            if na.op == Op::Not && nb.op == Op::Not {
                return Some(self.binary(Op::Eq, na.a, nb.a));
            }
            return match (self.widened(a), self.widened(b)) {
                (Some((x, s)), Some((z, t))) if s == t && self.width(x) == self.width(z) => {
                    Some(self.binary(Op::Eq, x, z))
                }
                _ => None,
            };
        };
        if w == 1 {
            return Some(if y == 1 { a } else { self.not(a) });
        }
        if let Some((p, t, e)) = self.choice(a) {
            return Some(self.chosen(p, t == y, e == y));
        }
        if let Some(found) = self.one_of_few(a, y) {
            return Some(found);
        }
        if let Some((x, by_sign)) = self.widened(a) {
            let v = self.width(x);
            let short = y & mask(v);
            let back = if by_sign { signed(short, v) as u128 & mask(w) } else { short };
            if back != y {
                return Some(self.truth(false));
            }
            let short = self.number(short, v);
            return Some(self.binary(Op::Eq, x, short));
        }
        let undo = match (na.op, self.value(na.b)) {
            (Op::Not, _) => !y,
            (Op::Add, Some(z)) => y.wrapping_sub(z),
            (Op::Xor, Some(z)) => y ^ z,
            // `x - y == 0`
            (Op::Sub, _) if y == 0 => return Some(self.binary(Op::Eq, na.a, na.b)),
            _ => return None,
        };
        let undo = self.low(undo, w);
        Some(self.binary(Op::Eq, na.a, undo))
    }

    /// `if p { 0 } else if q { 1 } else { 2 } == 1`, which is `!p && q`. For a few numbers: of
    /// a long table every question would be a new one.
    fn one_of_few(&mut self, a: Id, y: u128) -> Option<Id> {
        let mut steps = [(0, false); MAX_CHOICES];
        let mut at = a;
        for k in 0..MAX_CHOICES {
            let n = self.node(at);
            if n.op != Op::Ite {
                return None;
            }
            // Where the branch that is a number is the one that is asked for.
            let (number, last) = match (self.value(n.b), self.value(n.c)) {
                (Some(t), Some(e)) => (t, Some(e)),
                (Some(t), None) => (t, None),
                (None, Some(e)) => {
                    let not = self.not(n.a);
                    steps[k] = (not, e == y);
                    at = n.b;
                    continue;
                }
                (None, None) => return None,
            };
            steps[k] = (n.a, number == y);
            let Some(last) = last else {
                at = n.c;
                continue;
            };
            let mut found = self.truth(last == y);
            for &(p, is) in steps[..=k].iter().rev() {
                let is = self.truth(is);
                found = self.ite(p, is, found);
            }
            return Some(found);
        }
        None
    }

    fn below(&mut self, a: Id, b: Id, y: Option<u128>, w: u8) -> Option<Id> {
        if a == b {
            return Some(self.truth(false));
        }
        let (na, nb) = (self.node(a), self.node(b));
        if let Some(y) = y {
            if y == 0 {
                return Some(self.truth(false));
            }
            if y == 1 {
                let zero = self.number(0, w);
                return Some(self.binary(Op::Eq, a, zero));
            }
            if y == mask(w) {
                let same = self.binary(Op::Eq, a, b);
                return Some(self.not(same));
            }
            if let Some((p, t, e)) = self.choice(a) {
                return Some(self.chosen(p, t < y, e < y));
            }
            if let Some((x, false)) = self.widened(a) {
                let v = self.width(x);
                if y > mask(v) {
                    return Some(self.truth(true));
                }
                let y = self.number(y, v);
                return Some(self.binary(Op::Ult, x, y));
            }
        }
        if let Some(x) = self.value(a) {
            if x == mask(w) {
                return Some(self.truth(false));
            }
            if x == 0 {
                let none = self.binary(Op::Eq, b, a);
                return Some(self.not(none));
            }
            if x == mask(w) - 1 {
                let most = self.number(mask(w), w);
                return Some(self.binary(Op::Eq, b, most));
            }
            if let Some((p, t, e)) = self.choice(b) {
                return Some(self.chosen(p, x < t, x < e));
            }
            if let Some((z, false)) = self.widened(b) {
                let v = self.width(z);
                if x >= mask(v) {
                    return Some(self.truth(false));
                }
                let x = self.number(x, v);
                return Some(self.binary(Op::Ult, x, z));
            }
        }
        if na.op == Op::Not && nb.op == Op::Not {
            return Some(self.binary(Op::Ult, nb.a, na.a));
        }
        // `x < y + 1` is `x <= y`, but for the `y` that makes the sum zero. And `x - 1 < y`
        // is `x <= y`, but for zero.
        let by = |t: &Self, n: Node| (n.op == Op::Add).then(|| t.value(n.b)).flatten();
        let edge = match (by(self, na), by(self, nb)) {
            (_, Some(1)) => Some((nb.a, a, mask(w), nb.a)),
            (Some(k), _) if k == mask(w) => Some((b, na.a, 0, na.a)),
            _ => None,
        };
        if let Some((less, than, edge, of)) = edge {
            let edge = self.number(edge, w);
            let (more, edge) = (self.binary(Op::Ult, less, than), self.binary(Op::Eq, of, edge));
            let (more, edge) = (self.not(more), self.not(edge));
            return Some(self.binary(Op::And, more, edge));
        }
        match (self.widened(a), self.widened(b)) {
            (Some((x, s)), Some((z, t))) if s == t && self.width(x) == self.width(z) => {
                Some(self.binary(Op::Ult, x, z))
            }
            _ => None,
        }
    }

    fn signed_below(&mut self, a: Id, b: Id, y: Option<u128>, w: u8) -> Option<Id> {
        if a == b {
            return Some(self.truth(false));
        }
        let least = 1u128 << (w - 1);
        let x = self.value(a);
        // Against a constant at the edge, or zero: a test of the sign or of one value.
        match (x, y) {
            (_, Some(y)) if y == least => return Some(self.truth(false)),
            (Some(x), _) if x == least - 1 => return Some(self.truth(false)),
            (_, Some(0)) => {
                let min = self.number(least, w);
                let positive = self.binary(Op::Ult, a, min);
                return Some(self.not(positive));
            }
            (Some(x), _) if x == mask(w) => {
                let min = self.number(least, w);
                return Some(self.binary(Op::Ult, b, min));
            }
            _ => {}
        }
        let as_signed = |v| signed(v, w);
        if let (Some(y), Some((p, t, e))) = (y, self.choice(a)) {
            let y = as_signed(y);
            return Some(self.chosen(p, as_signed(t) < y, as_signed(e) < y));
        }
        if let (Some(x), Some((p, t, e))) = (x, self.choice(b)) {
            let x = as_signed(x);
            return Some(self.chosen(p, x < as_signed(t), x < as_signed(e)));
        }
        let (wa, wb) = (self.widened(a), self.widened(b));
        // Two that were widened alike compare as they did before.
        if let (Some((s, i)), Some((t, j))) = (wa, wb) {
            if i == j && self.width(s) == self.width(t) {
                return Some(self.binary(if i { Op::Slt } else { Op::Ult }, s, t));
            }
        }
        // A widened one against a constant: outside of what it can be, or a comparison
        // before it was widened.
        let (t, by_sign, k, below) = match (wa, y, wb, x) {
            (Some((t, s)), Some(y), _, _) => (t, s, as_signed(y), true),
            (_, _, Some((t, s)), Some(x)) => (t, s, as_signed(x), false),
            _ => return None,
        };
        let v = self.width(t);
        let (lo, hi) = match by_sign {
            true => (-(1i128 << (v - 1)), (1i128 << (v - 1)) - 1),
            false => (0, mask(v) as i128),
        };
        if k < lo || k > hi {
            return Some(self.truth((k > hi) == below));
        }
        let k = self.low(k as u128, v);
        let op = if by_sign { Op::Slt } else { Op::Ult };
        Some(if below { self.binary(op, t, k) } else { self.binary(op, k, t) })
    }

    pub(crate) fn ite(&mut self, p: Id, t: Id, e: Id) -> Id {
        if let Some(poison) = Self::poison(&[p, t, e]) {
            return poison;
        }
        let w = self.width(t);
        if self.width(p) != 1 || self.width(e) != w {
            return self.ill();
        }
        if let Some(v) = self.value(p) {
            return if v == 1 { t } else { e };
        }
        let np = self.node(p);
        if np.op == Op::Not {
            return self.ite(np.a, e, t);
        }
        // Inside `if p`, another `if p` is decided.
        let inner = |me: &Self, x: Id, taken: bool| {
            let n = me.node(x);
            if n.op == Op::Ite && n.a == p { if taken { n.b } else { n.c } } else { x }
        };
        let (t, e) = (inner(self, t, true), inner(self, e, false));
        if t == e {
            return t;
        }
        if w == 1 {
            let (x, y) = (self.value(t), self.value(e));
            match (x, y) {
                (Some(1), Some(_)) => return p,
                (Some(_), Some(_)) => return self.not(p),
                (Some(1), _) => return self.binary(Op::Or, p, e),
                (_, Some(0)) => return self.binary(Op::And, p, t),
                (Some(_), _) => {
                    let q = self.not(p);
                    return self.binary(Op::And, q, e);
                }
                (_, Some(_)) => {
                    let q = self.not(p);
                    return self.binary(Op::Or, q, t);
                }
                _ => {}
            }
        }
        self.intern(Node { op: Op::Ite, width: w, a: p, b: t, c: e })
    }

    pub(crate) fn resize(&mut self, a: Id, width: u8) -> Id {
        if let Some(p) = Self::poison(&[a]) {
            return p;
        }
        if !(1..=128).contains(&width) {
            return self.ill();
        }
        let n = self.node(a);
        if n.width == width {
            return a;
        }
        if let Some(v) = self.value(a) {
            return self.low(v, width);
        }
        if matches!(n.op, Op::Resize | Op::Extend) {
            let first = self.width(n.a);
            // Cut again; or widened with zeros and then to any width; or cut to what was
            // there before the sign was copied.
            let direct = match first < n.width {
                true => n.op == Op::Resize || width <= first,
                false => width < n.width,
            };
            if direct {
                return self.resize(n.a, width);
            }
            if width < n.width {
                return self.extend(n.a, width);
            }
        }
        self.intern(Node { op: Op::Resize, width, a, b: 0, c: 0 })
    }

    /// Widen by the sign, or cut.
    pub(crate) fn extend(&mut self, a: Id, width: u8) -> Id {
        if let Some(p) = Self::poison(&[a]) {
            return p;
        }
        let n = self.node(a);
        if width <= n.width {
            return self.resize(a, width);
        }
        if width > 128 {
            return self.ill();
        }
        if let Some(v) = self.value(a) {
            return self.low(signed(v, n.width) as u128, width);
        }
        match n.op {
            Op::Extend => self.extend(n.a, width),
            // Its sign is a zero.
            Op::Resize if self.width(n.a) < n.width => self.resize(n.a, width),
            _ => self.intern(Node { op: Op::Extend, width, a, b: 0, c: 0 }),
        }
    }
}
