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

use crate::smt::arena::Terms;
use crate::smt::engine::Engine;
use crate::smt::term::{FIRST, Id, Op};
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

/// How often it starts over with what the last round found.
const ROUNDS: usize = 16;
/// How large a term a variable is replaced by.
const MOST_PARTS: usize = 256;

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
            let known = self.equations(&facts);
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
    fn conjuncts(&mut self, p: Id) -> Vec<Id> {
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
            if not_below.contains(&(next, b)) || not_below.contains(&(a, before)) {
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
