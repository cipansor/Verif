//! Making a question smaller before it is searched.
//!
//! What a function requires and what a path went through are equations as often as not:
//! `n == xs.len()`, `i + 1 == j`, or `i <= n` where `i < n` was just false. A variable that
//! an equation gives is replaced by what it is, and what is left has fewer unknowns and
//! fewer ways to write the same thing. The two questions have an answer for the same
//! inputs, once each variable that is gone is computed from the others.
//!
//! None of this is needed for an answer to be right. It decides whether there is one: a
//! solver sees bits, and it takes it very long to see that two chains of additions are the
//! same.

use crate::smt::arena::{Terms, mask};
use crate::smt::engine::Engine;
use crate::smt::term::{FIRST, Id, Op};
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

/// How often it starts over with what the last round found.
const ROUNDS: usize = 16;
/// How large a term a variable is replaced by.
const MOST_PARTS: usize = 256;

/// How many bits a range has that does not begin at zero. A larger one costs an addition
/// that it is not worth.
const MOST_ABOVE: u8 = 10;

/// Variables that are gone, each with what it is.
pub(super) type Gone = Vec<(Id, Id)>;

impl Engine {
    /// A question that `p` is true, made smaller. The variables that are not in it any more
    /// are computed from the last to the first.
    pub(super) fn simplify(&mut self, p: Id) -> (Id, Gone) {
        let mut p = p;
        let mut gone = Gone::new();
        for _ in 0..ROUNDS {
            let facts = self.terms.conjuncts(p);
            let mut known = self.equations(&facts);
            if known.is_empty() {
                known = self.ranges(&facts);
            }
            let next = self.apply(&facts, &known);
            if next < FIRST {
                break;
            }
            let same = next == p && known.is_empty();
            p = next;
            gone.extend(known);
            if same || self.terms.value(p).is_some() {
                break;
            }
        }
        (p, gone)
    }

    /// Give the variables that are gone the numbers they have where the others have theirs.
    pub(super) fn recover(&mut self, gone: &Gone) {
        for &(v, is) in gone.iter().rev() {
            self.cone.collect(&self.terms, [is].into_iter());
            self.evaluate(|e, i| Some(e.model[i as usize]));
            let index = self.terms.node(v).a as usize;
            self.model[index] = self.result(is).unwrap_or(0);
        }
    }

    /// Variables that the facts say the value of. None of the values has one of them in it.
    fn equations(&mut self, facts: &[Id]) -> Gone {
        let mut out = Gone::new();
        // The variables with a value here, and those in the values.
        let (mut given, mut used) = (BTreeSet::new(), BTreeSet::new());
        for fact in self.terms.with_bounds(facts) {
            for (v, is) in self.terms.solutions(fact) {
                if given.contains(&v) || used.contains(&v) {
                    continue;
                }
                let Some(vars) = self.terms.variables_of(is) else { continue };
                if vars.contains(&v) || vars.iter().any(|x| given.contains(x)) {
                    continue;
                }
                given.insert(v);
                used.extend(vars);
                out.push((v, is));
                break;
            }
        }
        out
    }

    /// Variables of which the facts leave only so many low bits open, each with those bits.
    /// `x < 4` leaves two of them, and `10 <= x && x <= 13` too, above ten.
    ///
    /// Only where that is half of the bits at most. What is there of a sum of two variables is
    /// harder to see where one of them lacks a few bits, and little is gained by it.
    ///
    /// Each value is of its variable. Where the facts hold, it is the variable, and any number
    /// that is put into it gives one within the range.
    fn ranges(&mut self, facts: &[Id]) -> Gone {
        // From where to where, without a sign and with the highest bit turned over.
        let mut found: BTreeMap<Id, [(u128, u128); 2]> = BTreeMap::new();
        for &fact in facts {
            let n = self.terms.node(fact);
            let (of, yes) = match n.op {
                Op::Not => (self.terms.node(n.a), false),
                _ => (n, true),
            };
            if !matches!(of.op, Op::Ult | Op::Slt) {
                continue;
            }
            let w = self.terms.width(of.a);
            let by_sign = of.op == Op::Slt;
            let turned = |v: u128| if by_sign { v ^ 1 << (w - 1) } else { v };
            let (v, constant, first) = match (self.terms.value(of.a), self.terms.value(of.b)) {
                (None, Some(c)) => (of.a, turned(c), true),
                (Some(c), None) => (of.b, turned(c), false),
                _ => continue,
            };
            if self.terms.op(v) != Op::Var {
                continue;
            }
            let all = (0, mask(w));
            let range = &mut found.entry(v).or_insert([all; 2])[usize::from(by_sign)];
            // `v < c`, `v >= c`, `c < v` and `c >= v`.
            match (first, yes) {
                (true, true) => range.1 = range.1.min(constant.saturating_sub(1)),
                (true, false) => range.0 = range.0.max(constant),
                (false, true) => range.0 = range.0.max(constant.saturating_add(1)),
                (false, false) => range.1 = range.1.min(constant),
            }
        }
        let mut out = Gone::new();
        for (v, [plain, signed]) in found {
            let w = self.terms.width(v);
            let span = |(from, to): (u128, u128)| to.checked_sub(from);
            // Nothing is in a range that ends before it begins, which is for others to find.
            let (Some(a), Some(b)) = (span(plain), span(signed)) else { continue };
            let from = if a <= b { plain.0 } else { signed.0 ^ 1 << (w - 1) };
            let bits = (128 - a.min(b).leading_zeros()) as u8;
            if bits > w / 2 || (from != 0 && bits > MOST_ABOVE) {
                continue;
            }
            let from = self.terms.number(from, w);
            let is = match bits {
                0 => from,
                _ => {
                    let low = self.terms.resize(v, bits);
                    let low = self.terms.resize(low, w);
                    self.terms.binary(Op::Add, low, from)
                }
            };
            if is != v {
                out.push((v, is));
            }
        }
        out
    }

    /// The conjunction of the facts, with each variable replaced by what it is, each fact
    /// taken as known in the others, and sums written in one way.
    fn apply(&mut self, facts: &[Id], known: &Gone) -> Id {
        let Some(root) = facts.iter().copied().reduce(|a, b| self.terms.binary(Op::And, a, b))
        else {
            return self.terms.truth(true);
        };
        if root < FIRST {
            return root;
        }
        self.cone.collect(&self.terms, facts.iter().copied());
        // What a fact is on its own, and what it is where another mentions it.
        let holds: BTreeSet<Id> = facts.iter().copied().collect();
        let nodes = facts.iter().map(|&f| self.terms.node(f));
        let fails: BTreeSet<Id> = nodes.filter(|n| n.op == Op::Not).map(|n| n.a).collect();
        let known: BTreeMap<Id, Id> = known.iter().copied().collect();
        let shared = self.shared_divisors();
        let mut own = BTreeMap::new();
        for i in 0..self.cone.len() {
            let id = self.cone.get(i);
            let n = self.terms.node(id);
            let to = |x: Id| self.image[x as usize];
            let made = match n.op {
                Op::Var => known.get(&id).copied().unwrap_or(id),
                Op::Const => id,
                // The remainder is what the quotient leaves.
                Op::URem if shared.contains(&n.b) => {
                    let (a, b) = (to(n.a), to(n.b));
                    let quotient = self.terms.binary(Op::UDiv, a, b);
                    let whole = self.terms.binary(Op::Mul, quotient, b);
                    let rest = self.terms.binary(Op::Sub, a, whole);
                    self.terms.tidy(rest)
                }
                _ => {
                    let [a, b, c] = match n.op.arity() {
                        1 => [to(n.a), 0, 0],
                        2 => [to(n.a), to(n.b), 0],
                        _ => [to(n.a), to(n.b), to(n.c)],
                    };
                    let made = self.terms.operation(n.op, n.width, a, b, c);
                    self.terms.tidy(made)
                }
            };
            let mut elsewhere = made;
            if n.width == 1 && self.terms.value(id).is_none() {
                let (yes, no) = (holds.contains(&id), fails.contains(&id));
                if yes || no {
                    own.insert(id, made);
                    elsewhere = self.terms.truth(yes);
                }
            }
            self.image[id as usize] = elsewhere;
        }
        let mut all = self.terms.truth(true);
        for &fact in facts {
            let n = self.terms.node(fact);
            // A negation is made of what it negates and not of what that is elsewhere.
            let made = match n.op {
                Op::Not => own.get(&n.a).map(|&inner| self.terms.not(inner)),
                _ => own.get(&fact).copied(),
            };
            let made = made.unwrap_or(fact);
            all = self.terms.binary(Op::And, all, made);
        }
        all
    }
}

impl Engine {
    /// What is divided by more than once, or divided by and multiplied with. A remainder has
    /// then to do with something else, by way of its quotient.
    fn shared_divisors(&self) -> BTreeSet<Id> {
        let (mut once, mut out, mut factors) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        for &id in self.cone.ids() {
            let n = self.terms.node(id);
            match n.op {
                Op::UDiv | Op::URem if !once.insert(n.b) => _ = out.insert(n.b),
                Op::Mul => factors.extend([n.a, n.b]),
                _ => {}
            }
        }
        out.extend(once.intersection(&factors));
        out
    }
}

impl Terms {
    /// The conditions that all have to hold for one to.
    pub(super) fn conjuncts(&mut self, p: Id) -> Vec<Id> {
        let (mut out, mut seen, mut left) = (Vec::new(), BTreeSet::new(), std::vec![p]);
        while let Some(p) = left.pop() {
            if p < FIRST || !seen.insert(p) {
                continue;
            }
            let n = self.node(p);
            let inner = self.node(if n.op == Op::Not { n.a } else { p });
            match (n.op, inner.op) {
                (Op::And, _) => left.extend([n.b, n.a]),
                (Op::Not, Op::Or) => {
                    let (a, b) = (self.not(inner.a), self.not(inner.b));
                    left.extend([b, a]);
                }
                _ => out.push(p),
            }
        }
        out
    }

    /// `p || q`, with what both have to have on the outside: `(a && b) || (a && c)` is
    /// `a && (b || c)`, however deep `a` is in either.
    pub(super) fn either(&mut self, p: Id, q: Id) -> Id {
        if p < FIRST || q < FIRST || self.width(p) != 1 || self.width(q) != 1 {
            return self.binary(Op::Or, p, q);
        }
        let shared: BTreeSet<Id> = self.leaves(p).intersection(&self.leaves(q)).copied().collect();
        if shared.is_empty() {
            return self.binary(Op::Or, p, q);
        }
        let (common, p) = self.divide(p, &shared);
        let (_, q) = self.divide(q, &shared);
        let either = self.binary(Op::Or, p, q);
        self.binary(Op::And, common, either)
    }

    /// What is on the outside of nested `&&`s, as it stands.
    fn leaves(&self, p: Id) -> BTreeSet<Id> {
        let (mut out, mut seen, mut left) = (BTreeSet::new(), BTreeSet::new(), std::vec![p]);
        while let Some(p) = left.pop() {
            let n = self.node(p);
            match n.op {
                Op::And if seen.insert(p) => left.extend([n.a, n.b]),
                Op::And => {}
                _ => _ = out.insert(p),
            }
        }
        out
    }

    /// What `p` has of some leaves, and what else it has.
    fn divide(&mut self, p: Id, shared: &BTreeSet<Id>) -> (Id, Id) {
        let mut done: BTreeMap<Id, (Id, Id)> = BTreeMap::new();
        let mut left = std::vec![p];
        while let Some(&p) = left.last() {
            if done.contains_key(&p) {
                left.pop();
                continue;
            }
            let n = self.node(p);
            if n.op != Op::And {
                let one = self.number(1, 1);
                let parts = if shared.contains(&p) { (p, one) } else { (one, p) };
                done.insert(p, parts);
                left.pop();
                continue;
            }
            match (done.get(&n.a).copied(), done.get(&n.b).copied()) {
                (Some((a, c)), Some((b, d))) => {
                    let parts = (self.binary(Op::And, a, b), self.binary(Op::And, c, d));
                    done.insert(p, parts);
                    left.pop();
                }
                (a, b) => {
                    left.extend(b.is_none().then_some(n.b));
                    left.extend(a.is_none().then_some(n.a));
                }
            }
        }
        done[&p]
    }

    /// The facts, and the equations that two bounds make: `a <= b && b <= a`, and
    /// `a < b && b <= a + 1`.
    fn with_bounds(&mut self, facts: &[Id]) -> Vec<Id> {
        let mut out = facts.to_vec();
        let (mut below, mut not_below) = (Vec::new(), BTreeSet::new());
        for &f in facts {
            let n = self.node(f);
            let inner = self.node(if n.op == Op::Not { n.a } else { f });
            match (n.op, inner.op) {
                (Op::Ult, _) => below.push((n.a, n.b)),
                (Op::Not, Op::Ult) => _ = not_below.insert((inner.a, inner.b)),
                _ => {}
            }
        }
        for &(a, b) in &not_below {
            if a < b && not_below.contains(&(b, a)) {
                out.push(self.binary(Op::Eq, a, b));
            }
        }
        for (a, b) in below {
            let one = self.number(1, self.width(a));
            let (next, before) = (self.binary(Op::Add, a, one), self.binary(Op::Sub, b, one));
            // The same said where `a + 1` does not wrap. With an `a < b` it does not here.
            let [far_a, far_b] = [a, b].map(|x| self.resize(x, 128));
            let far = self.number(1, 128);
            let far = (self.binary(Op::Add, far_a, far), far_b);
            if [(next, b), (a, before), far].iter().any(|two| not_below.contains(two)) {
                out.push(self.binary(Op::Eq, next, b));
            }
        }
        out
    }

    /// The variables a fact gives a value, each with the value. Any one of them can be used.
    fn solutions(&mut self, fact: Id) -> Vec<(Id, Id)> {
        let n = self.node(fact);
        let mut out = Vec::new();
        let yes = self.truth(true);
        let (inner, value) = match n.op {
            Op::Not => (n.a, self.truth(false)),
            _ => (fact, yes),
        };
        let of = self.node(inner);
        match of.op {
            Op::Var => out.push((inner, value)),
            // `x == y` of two conditions is that not just one of them holds.
            Op::Xor => {
                for (x, y) in [(of.a, of.b), (of.b, of.a)] {
                    if self.op(x) == Op::Var {
                        let y = if value == yes { self.not(y) } else { y };
                        out.push((x, y));
                    }
                }
            }
            Op::Eq if value == yes => {
                out = self.solved_for(of.a, of.b);
                for (x, y) in [(of.a, of.b), (of.b, of.a)] {
                    let x = self.node(x);
                    let wider = matches!(x.op, Op::Resize | Op::Extend);
                    if wider && self.op(x.a) == Op::Var && self.width(x.a) < x.width {
                        // That it is no more than that stays to be shown.
                        let short = self.resize(y, self.width(x.a));
                        out.push((x.a, short));
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// The variables of a term, or `None` when it is a large one.
    fn variables_of(&self, t: Id) -> Option<Vec<Id>> {
        let (mut seen, mut left, mut out) = (BTreeSet::new(), std::vec![t], Vec::new());
        while let Some(t) = left.pop() {
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > MOST_PARTS {
                return None;
            }
            let n = self.node(t);
            match n.op {
                Op::Var => out.push(t),
                _ => left.extend(n.operands()),
            }
        }
        Some(out)
    }
}
