//! Replacing variables by terms.

use crate::smt::engine::{Engine, with_engine};
use crate::smt::term::{FIRST, Id, Op, Pred, Term, Var};

impl Engine {
    /// `t` with every variable replaced at once, by what `image` holds for its term.
    ///
    /// The cone of `t` is collected, and `image` is set for its variables.
    pub(super) fn rebuild(&mut self, t: Id) -> Id {
        for i in 0..self.cone.len() {
            let id = self.cone.get(i);
            let n = self.terms.node(id);
            let to = |x: Id| self.image[x as usize];
            let made = match n.op {
                Op::Var => continue,
                Op::Const => id,
                _ => {
                    let [a, b, c] = match n.op.arity() {
                        1 => [to(n.a), 0, 0],
                        2 => [to(n.a), to(n.b), 0],
                        _ => [to(n.a), to(n.b), to(n.c)],
                    };
                    match [a, b, c] == [n.a, n.b, n.c] {
                        true => id,
                        false => self.terms.operation(n.op, n.width, a, b, c),
                    }
                }
            };
            self.image[id as usize] = made;
        }
        if t < FIRST { t } else { self.image[t as usize] }
    }

    fn substitute(&mut self, t: Term, bindings: &[(Var, Var)]) -> Term {
        let t = self.terms.open(t);
        self.cone.collect(&self.terms, [t].into_iter());
        for i in 0..self.cone.len() {
            let id = self.cone.get(i);
            self.image[id as usize] = id;
        }
        for (i, (from, to)) in bindings.iter().enumerate() {
            let (v, to) = (self.terms.open(from.0), self.terms.open(to.0));
            if let Some(p) = crate::smt::arena::Terms::poison(&[v, to]) {
                return self.terms.close(p);
            }
            assert!(
                self.terms.op(v) == Op::Var,
                "only a variable can be replaced, and this is another term"
            );
            let twice = bindings[..i].iter().any(|(other, _)| other == from);
            if twice || self.terms.width(v) != self.terms.width(to) {
                let ill = self.terms.ill();
                return self.terms.close(ill);
            }
            self.image[v as usize] = to;
        }
        let made = self.rebuild(t);
        self.terms.close(made)
    }
}

/// `w` with every variable in `bindings` replaced, all at the same time: in
/// `[(x, y), (y, x)]` the two change places.
///
/// Replacing one variable twice, or by a term of another width, has no meaning, and a query
/// about the result is not answered.
///
/// # Panics
///
/// When what is to be replaced is no variable.
pub fn substitute_word(w: Var, bindings: &[(Var, Var)]) -> Var {
    Var(with_engine(|e| e.substitute(w.0, bindings)))
}

/// [`substitute_word`] for a truth value.
pub fn substitute(p: Pred, bindings: &[(Var, Var)]) -> Pred {
    Pred(with_engine(|e| e.substitute(p.0, bindings)))
}
