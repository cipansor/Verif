//! The number a term is for one input.

use crate::smt::engine::{Engine, with_engine};
use crate::smt::semantics::apply;
use crate::smt::term::{FIRST, Id, Op, Pred, Term, Var};

/// How many inputs are asked for without using the heap.
const FEW: usize = 256;

impl Engine {
    /// Give every term of the collected cone its number, from those of the variables,
    /// which are given by the index of the variable.
    ///
    /// A term whose number depends on an input that is not given has none.
    pub(super) fn evaluate(&mut self, input: impl Fn(&Engine, u32) -> Option<u128>) {
        for i in 0..self.cone.len() {
            let id = self.cone.get(i);
            let n = self.terms.node(id);
            let of = |x: Id| (self.known[x as usize] == 1).then_some(self.number[x as usize]);
            let given = |x: Id, v: u128| of(x) == Some(v);
            let r = match n.op {
                Op::Var => input(self, n.a).map(|v| v & crate::smt::arena::mask(n.width)),
                Op::Const => self.terms.value(id),
                // Some are decided by one operand.
                Op::And if given(n.a, 0) || given(n.b, 0) => Some(0),
                Op::Or if n.width == 1 && (given(n.a, 1) || given(n.b, 1)) => Some(1),
                Op::Ite => of(n.a).and_then(|p| of(if p != 0 { n.b } else { n.c })),
                _ => {
                    let w = self.terms.width(n.a);
                    let y = if n.op.arity() > 1 { of(n.b) } else { Some(0) };
                    of(n.a).zip(y).and_then(|(x, y)| apply(n.op, x, y, 0, w, n.width))
                }
            };
            self.known[id as usize] = u8::from(r.is_some());
            self.number[id as usize] = r.unwrap_or(0);
        }
    }

    /// The number of a term of the cone that was evaluated last.
    pub(super) fn result(&self, id: Id) -> Option<u128> {
        (id >= FIRST && self.known[id as usize] == 1).then_some(self.number[id as usize])
    }
}

/// Whether a variable occurs in a formula. One that made no difference may have been left
/// out when the formula was built.
pub fn depends_on(p: Pred, v: Var) -> bool {
    with_engine(|e| {
        let (p, v) = (e.terms.open(p.0), e.terms.open(v.0));
        e.cone.collect(&e.terms, [p].into_iter());
        v >= FIRST && e.cone.has(v)
    })
}

/// The index of every variable that some terms depend on.
#[cfg(feature = "std")]
pub(crate) fn variables(roots: &[Term]) -> std::vec::Vec<u32> {
    with_engine(|e| {
        let ids: std::vec::Vec<Id> = roots.iter().map(|t| e.terms.open(*t)).collect();
        e.cone.collect(&e.terms, ids.into_iter());
        let nodes = e.cone.ids().iter().map(|id| e.terms.node(*id));
        nodes.filter(|n| n.op == Op::Var).map(|n| n.a).collect()
    })
}

/// What has to hold for `p` to, each once.
#[cfg(feature = "std")]
pub(crate) fn conjuncts(p: Pred) -> std::vec::Vec<Pred> {
    with_engine(|e| {
        let p = e.terms.open(p.0);
        let all = e.terms.conjuncts(p);
        all.into_iter().map(|id| Pred(e.terms.close(id))).collect()
    })
}

/// The variables of what has to hold for `p` to, besides what `known` says.
#[cfg(feature = "std")]
pub(crate) fn variables_besides(p: Pred, known: &[Pred]) -> std::vec::Vec<u32> {
    with_engine(|e| {
        let mut parts = |p: &Pred| {
            let p = e.terms.open(p.0);
            e.terms.conjuncts(p)
        };
        let all: std::collections::BTreeSet<Id> = known.iter().flat_map(&mut parts).collect();
        let mut left = parts(&p);
        left.retain(|part| !all.contains(part));
        e.cone.collect(&e.terms, left.into_iter());
        let nodes = e.cone.ids().iter().map(|id| e.terms.node(*id));
        nodes.filter(|n| n.op == Op::Var).map(|n| n.a).collect()
    })
}

/// The index of every variable that a formula depends on, with whether the formula can need
/// it to be true and whether it can need it to be false. Of a variable of one bit that only
/// connectives lead to, often just one of the two. Those of the numbers in `also` are there too,
/// as ones that can be needed to be anything.
#[cfg(feature = "std")]
pub(crate) fn needs(p: Pred, also: &[Var]) -> std::vec::Vec<(u32, bool, bool)> {
    const TRUE: u8 = 1;
    const FALSE: u8 = 2;
    with_engine(|e| {
        let root = e.terms.open(p.0);
        let also: std::vec::Vec<Id> = also.iter().map(|t| e.terms.open(t.0)).collect();
        e.cone.collect(&e.terms, also.iter().copied().chain([root]));
        let ids = e.cone.ids();
        let mut need = std::vec![0u8; ids.len()];
        let mut out = std::vec::Vec::new();
        // What uses a term comes after it.
        for (i, &id) in ids.iter().enumerate().rev() {
            if id == root {
                need[i] |= TRUE;
            }
            if also.contains(&id) {
                need[i] = TRUE | FALSE;
            }
            let node = e.terms.node(id);
            let pass = match node.op {
                Op::Var => {
                    out.push((node.a, need[i] & TRUE != 0, need[i] & FALSE != 0));
                    continue;
                }
                Op::And | Op::Or if node.width == 1 => need[i],
                Op::Not if node.width == 1 => need[i] >> 1 | (need[i] & TRUE) << 1,
                _ => TRUE | FALSE,
            };
            for x in node.operands() {
                if let Ok(at) = ids.binary_search(&x) {
                    need[at] |= pass;
                }
            }
        }
        out
    })
}

/// The width a variable was declared with, or 0.
pub fn var_width(index: u32) -> u8 {
    with_engine(|e| e.terms.term_of(index as usize).map_or(0, |id| e.terms.width(id)))
}

/// The number `t` is when each variable is what `value` gives for its index.
///
/// `None` when it depends on a variable `value` gives nothing for, or when `t` has no
/// meaning here. `value` may use the engine itself.
pub fn evaluate(t: Var, value: impl Fn(u32) -> Option<u128>) -> Option<u128> {
    evaluate_term(t.0, &value)
}

/// [`evaluate`] for a truth value.
pub fn evaluate_pred(p: Pred, value: impl Fn(u32) -> Option<u128>) -> Option<bool> {
    evaluate_term(p.0, &value).map(|v| v != 0)
}

fn evaluate_term(t: Term, value: &dyn Fn(u32) -> Option<u128>) -> Option<u128> {
    // Which variables it depends on is found first, and `value` is asked with the engine
    // free.
    let mut few = [(0u32, None); FEW];
    #[cfg(feature = "std")]
    let mut many = std::vec::Vec::new();
    let n = with_engine(|e| {
        let id = e.terms.open(t);
        e.cone.collect(&e.terms, [id].into_iter());
        let mut n = 0;
        for &id in e.cone.ids() {
            let node = e.terms.node(id);
            if node.op == Op::Var {
                match few.get_mut(n) {
                    Some(slot) => slot.0 = node.a,
                    #[cfg(feature = "std")]
                    None => many.push((node.a, None)),
                    #[cfg(not(feature = "std"))]
                    None => {}
                }
                n += 1;
            }
        }
        n
    });
    let few = &mut few[..n.min(FEW)];
    few.iter_mut().for_each(|(i, v)| *v = value(*i));
    #[cfg(feature = "std")]
    many.iter_mut().for_each(|(i, v)| *v = value(*i));
    #[cfg(feature = "std")]
    let many = many.as_slice();
    #[cfg(not(feature = "std"))]
    let many: &[(u32, Option<u128>)] = &[];
    with_engine(|e| {
        let id = e.terms.open(t);
        // `value` may have put another cone in place of this one.
        e.cone.collect(&e.terms, [id].into_iter());
        e.evaluate(|_, i| few.iter().chain(many).find(|(j, _)| *j == i).and_then(|(_, v)| *v));
        e.result(id)
    })
}
