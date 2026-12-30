//! Generic bodies with their parameters filled in.

use crate::mir::link::Bindings;
use crate::mir::parse::path::substitute_text;
use crate::mir::parse::{
    Block, Callee, Const, Len, MirFn, Operand, Rvalue, Stmt, Term, Ty, parse_const, parse_rvalue,
};
use std::sync::OnceLock;

/// Generic bodies made concrete, kept for as long as the dump is.
///
/// Lists that only grow: each cell is written once, so a body handed out stays where it is.
#[derive(Debug)]
pub(super) struct Instances {
    /// Which one a copy is in is said by the body and by what its parameters are.
    lists: Vec<OnceLock<Box<Instance>>>,
}

/// How many lists there are at most.
const LISTS: usize = 1024;

#[derive(Debug)]
struct Instance {
    body: usize,
    bindings: Bindings,
    f: MirFn,
    next: OnceLock<Box<Instance>>,
}

/// A number for a body and what its parameters are, which is another one for most others.
fn sum(body: usize, bindings: &Bindings) -> usize {
    let mut out = body as u64;
    for (name, ty) in bindings {
        for b in name.bytes().chain([0]).chain(ty.label().bytes()).chain([0]) {
            out = (out ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
    }
    (out ^ (out >> 32)) as usize
}

impl Instances {
    pub(super) fn new(bodies: usize) -> Instances {
        Instances { lists: (0..bodies.clamp(1, LISTS)).map(|_| OnceLock::new()).collect() }
    }

    fn list(&self, n: usize) -> impl Iterator<Item = &Instance> {
        let first = self.lists[n % self.lists.len()].get();
        std::iter::successors(first, |i| i.next.get()).map(|i| &**i)
    }

    pub(super) fn get(
        &self,
        body: usize,
        mut bindings: Bindings,
        make: impl Fn(usize, &Bindings) -> MirFn,
    ) -> &MirFn {
        let list = sum(body, &bindings) % self.lists.len();
        let mut at = &self.lists[list];
        // Each has a number of its own, and that says in which list it is.
        let mut n = list;
        loop {
            if let Some(i) = at.get() {
                if i.body == body && i.bindings == bindings {
                    return &i.f;
                }
                at = &i.next;
                n += self.lists.len();
                continue;
            }
            let f = make(n, &bindings);
            let new = Instance { body, bindings, f, next: OnceLock::new() };
            // Another thread can have put its own here meanwhile. That one is passed like
            // any other: to take it for this one would be to run another function.
            match at.set(Box::new(new)) {
                Ok(()) => return &at.get().expect("it was just set").f,
                Err(mine) => bindings = mine.bindings,
            }
        }
    }

    /// The number of the body that one of these was made of.
    pub(super) fn body_of(&self, f: &MirFn) -> Option<usize> {
        let mut all = (0..self.lists.len()).flat_map(|n| self.list(n));
        all.find(|i| std::ptr::eq(&i.f, f)).map(|i| i.body)
    }

    pub(super) fn bindings(&self, n: usize) -> Option<Bindings> {
        self.list(n).nth(n / self.lists.len()).map(|i| i.bindings.clone())
    }
}

/// Replace the parameters of a body by what they are bound to.
///
/// `consts` are its const parameters, and `unclear` those that some constant is named
/// like too, so that a use of the name is not certainly the parameter.
pub(super) fn fill(
    f: &MirFn,
    tag: usize,
    bindings: &Bindings,
    consts: &[(&str, &Ty)],
    unclear: &dyn Fn(&str) -> bool,
) -> MirFn {
    let known = |name: &str| match name {
        "{}" => Some(Ty::Other(format!("#{tag}"))),
        name => bindings.get(name).cloned(),
    };
    let ty = |t: &Ty| t.substitute(&known);
    let text = |s: &str| substitute_text(s, &known);
    let constant = |c: &Const| match c {
        Const::Other(name) => match consts.iter().find(|(n, _)| n == name) {
            None => Const::Other(text(name)),
            Some((_, t)) => match bindings.get(name).filter(|_| !unclear(name)) {
                // `const N` with `N = 4` is `const 4_usize`.
                Some(v) if v.label().starts_with(|c: char| c.is_ascii_digit() || c == '-') => {
                    parse_const(&format!("{}_{}", v.label(), t.label()))
                }
                Some(v) => parse_const(&v.label()),
                None => Const::Other(format!("?{name}")),
            },
        },
        c => c.clone(),
    };
    let length = |n: &Len| match n {
        Len::Param(name) => {
            let bound = bindings.get(name).filter(|_| !unclear(name));
            // What is not known has a name that nothing has.
            let bound = bound.and_then(|t| Len::parse(&t.label()));
            bound.unwrap_or_else(|| Len::Param(format!("?{name}")))
        }
        n => n.clone(),
    };
    let operand = |o: &Operand| match o {
        Operand::Const(c) => Operand::Const(constant(c)),
        o => o.clone(),
    };
    let operands = |os: &[Operand]| os.iter().map(operand).collect::<Vec<_>>();
    let rvalue = |r: &Rvalue| match r {
        Rvalue::Use(a) => Rvalue::Use(operand(a)),
        Rvalue::Binary(op, a, b) => Rvalue::Binary(*op, operand(a), operand(b)),
        Rvalue::CheckedBinary(op, a, b) => Rvalue::CheckedBinary(*op, operand(a), operand(b)),
        Rvalue::Unary(op, a) => Rvalue::Unary(*op, operand(a)),
        Rvalue::Cast(a, t, kind) => Rvalue::Cast(operand(a), ty(t), kind.clone()),
        Rvalue::Array(os) => Rvalue::Array(operands(os)),
        Rvalue::Repeat(a, n) => Rvalue::Repeat(operand(a), length(n)),
        Rvalue::Tuple(os) => Rvalue::Tuple(operands(os)),
        Rvalue::Adt(name, os) => Rvalue::Adt(text(name), operands(os)),
        // `[const 0_u8; { N + 1 }]` may be read once `N` is a number.
        Rvalue::Unknown(t) => parse_rvalue(&text(t)),
        r => r.clone(),
    };
    let term = |t: &Term| match t {
        Term::Call { callee, args, dest, diverges, target } => Term::Call {
            callee: match callee {
                Callee::Name(n) => Callee::Name(text(n)),
                c => c.clone(),
            },
            args: operands(args),
            dest: dest.clone(),
            diverges: *diverges,
            target: *target,
        },
        Term::SwitchInt { discr, cases, otherwise } => {
            Term::SwitchInt { discr: operand(discr), cases: cases.clone(), otherwise: *otherwise }
        }
        Term::Assert { cond, negated, msg, msg_args, target } => Term::Assert {
            cond: operand(cond),
            negated: *negated,
            msg: msg.clone(),
            msg_args: operands(msg_args),
            target: *target,
        },
        t => t.clone(),
    };
    let stmt = |s: &Stmt| match s {
        Stmt::Assign(p, r) => Stmt::Assign(p.clone(), rvalue(r)),
        s => s.clone(),
    };
    let block = |b: &Block| Block {
        id: b.id,
        stmts: b.stmts.iter().map(stmt).collect(),
        term: term(&b.term),
        at: b.at.clone(),
        cleanup: b.cleanup,
    };
    MirFn {
        ret_ty: ty(&f.ret_ty),
        locals: f.locals.iter().map(|(l, t)| (*l, ty(t))).collect(),
        blocks: f.blocks.iter().map(block).collect(),
        field_types: f.field_types.iter().map(|(p, t)| (p.clone(), ty(t))).collect(),
        ..f.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::parse::parse_program;
    use std::cell::Cell;

    /// A thread that adds its body while another one is making its own must not make the
    /// other one get it.
    #[test]
    fn a_body_that_is_added_meanwhile_is_not_taken_for_ours() {
        let of = |n: usize| {
            let text = format!("fn f{n}() -> u8 {{\n    bb0: {{\n        return;\n    }}\n}}\n");
            parse_program(&text).fns.remove(0)
        };
        // Both are in the one list there is.
        let list = Instances::new(1);
        let bound = |n: &str| Bindings::from([("T".to_string(), Ty::Other(n.into()))]);
        let ours = list.get(1, bound("A"), |_, _| {
            list.get(2, bound("B"), |_, _| of(2));
            of(1)
        });
        assert_eq!(ours.name, "f1");
        assert_eq!(list.get(1, bound("A"), |_, _| of(9)).name, "f1");
        assert_eq!(list.get(2, bound("B"), |_, _| of(9)).name, "f2");
        assert_eq!(list.bindings(0), Some(bound("B")));
        assert_eq!(list.bindings(1), Some(bound("A")));
        assert_eq!(list.bindings(2), None);
        assert_eq!(list.body_of(ours), Some(1));
    }

    /// The number that a closure of a copy is told by leads back to the copy.
    #[test]
    fn a_copy_is_found_by_its_number_in_any_list() {
        let body = || parse_program("fn f() -> u8 {\n    bb0: {\n        return;\n    }\n}\n");
        let list = Instances::new(3);
        let bound = |n: usize| Bindings::from([("T".to_string(), Ty::Other(format!("A{n}")))]);
        for n in 0..20 {
            let number = Cell::new(None);
            for _ in 0..2 {
                list.get(n % 7, bound(n), |tag, _| {
                    assert_eq!(number.replace(Some(tag)), None);
                    body().fns.remove(0)
                });
            }
            assert_eq!(number.get().and_then(|n| list.bindings(n)), Some(bound(n)));
        }
    }
}
