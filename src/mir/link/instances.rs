//! Generic bodies with their parameters filled in.

use crate::mir::link::Bindings;
use crate::mir::parse::path::substitute_text;
use crate::mir::parse::{
    Block, Callee, Const, MirFn, Operand, Rvalue, Stmt, Term, Ty, parse_const, parse_rvalue,
};
use std::sync::OnceLock;

/// Generic bodies made concrete, kept for as long as the dump is.
///
/// A list that only grows: each cell is written once, so a body handed out stays where it
/// is.
#[derive(Debug, Default)]
pub(super) struct Instances {
    first: OnceLock<Box<Instance>>,
}

#[derive(Debug)]
struct Instance {
    body: usize,
    bindings: Bindings,
    f: MirFn,
    next: OnceLock<Box<Instance>>,
}

impl Instances {
    pub(super) fn get(
        &self,
        body: usize,
        bindings: Bindings,
        make: impl FnOnce(usize, &Bindings) -> MirFn,
    ) -> &MirFn {
        let mut at = &self.first;
        let mut n = 0;
        while let Some(i) = at.get() {
            if i.body == body && i.bindings == bindings {
                return &i.f;
            }
            at = &i.next;
            n += 1;
        }
        let f = make(n, &bindings);
        &at.get_or_init(|| Box::new(Instance { body, bindings, f, next: OnceLock::new() })).f
    }

    pub(super) fn bindings(&self, n: usize) -> Option<Bindings> {
        let mut at = self.first.get()?;
        for _ in 0..n {
            at = at.next.get()?;
        }
        Some(at.bindings.clone())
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
        Rvalue::Repeat(a, n) => Rvalue::Repeat(operand(a), *n),
        Rvalue::Tuple(os) => Rvalue::Tuple(operands(os)),
        Rvalue::Adt(name, os) => Rvalue::Adt(text(name), operands(os)),
        // `[const 0_u8; N]` can be read once `N` is a number.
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
