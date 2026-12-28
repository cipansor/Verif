//! What a function leaves as it was of what it is given a `&mut` to.
//!
//! A method of a scanner is given `&mut self` to move on, and not to go over another text. A call
//! that is answered by what was shown of the function would leave neither known. Which fields its
//! body can change is seen without running it: those that it assigns to, or takes a `&mut` of.

use crate::mir::exec::callee::Resolved;
use crate::mir::exec::layout::{Layouts, Shape};
use crate::mir::link::Linked;
use crate::mir::parse::{Callee, LocalIdx, MirFn, Operand, Place, Proj, Rvalue, Stmt, Term, Ty};
use std::collections::BTreeSet;

/// How many calls down it is looked for.
const MAX_DEPTH: usize = 8;

/// The numbers of the fields of a struct.
pub(super) type Fields = BTreeSet<u32>;

/// What a body does with a reference that it is given.
struct Uses<'e, 'a> {
    env: &'e Linked<'a>,
    layouts: &'e Layouts<'e>,
    /// The bodies that are looked at, with the argument that it is about.
    within: Vec<(usize, LocalIdx)>,
}

/// The fields that a body can change of the struct that one of its arguments leads to, which is a
/// `&mut` to one that has no other way to change anything in it. `None` where that is not seen.
pub(super) fn changed(
    env: &Linked<'_>,
    layouts: &Layouts<'_>,
    body: usize,
    arg: LocalIdx,
) -> Option<Fields> {
    Uses { env, layouts, within: Vec::new() }.of(body, arg)
}

impl Layouts<'_> {
    /// Whether every pointer in a value of this type, however deep, is a `&` through which
    /// nothing can be written.
    pub(super) fn only_shares(&self, ty: &Ty) -> bool {
        let mut seen = BTreeSet::new();
        let left = std::cell::RefCell::new(vec![ty.clone()]);
        let shares = |s: &Shape| match s {
            Shape::Pointer { to, mutable: false, raw: false } => {
                left.borrow_mut().push(to.clone());
                true
            }
            Shape::Pointer { .. } | Shape::Iter { mutable: true, .. } | Shape::Opaque(_) => false,
            _ => true,
        };
        loop {
            let Some(ty) = left.borrow_mut().pop() else { return true };
            if !self.holds_only(&ty, &mut seen, &shares) {
                return false;
            }
        }
    }
}

impl Uses<'_, '_> {
    fn of(&mut self, body: usize, arg: LocalIdx) -> Option<Fields> {
        if self.within.contains(&(body, arg)) {
            // What it does there is looked at already.
            return Some(Fields::new());
        }
        if self.within.len() >= MAX_DEPTH {
            return None;
        }
        self.within.push((body, arg));
        let out = self.in_body(self.env.at(body), arg);
        self.within.pop();
        out
    }

    fn in_body(&mut self, f: &MirFn, arg: LocalIdx) -> Option<Fields> {
        // Somebody else could write through what it gives back.
        if !self.layouts.only_shares(&f.ret_ty) {
            return None;
        }
        let same = same_as(f, arg);
        let mut out = Fields::new();
        for b in &f.blocks {
            for s in &b.stmts {
                match s {
                    Stmt::Assign(dest, value) => {
                        self.assigned(f, &same, dest, value, &mut out)?;
                    }
                    Stmt::Nop | Stmt::Dead(_) => {}
                    Stmt::Assume(of) => self.read(f, &same, of, &mut out)?,
                    Stmt::Unknown(_) => return None,
                }
            }
            match &b.term {
                Term::Goto(_) | Term::Return | Term::Unreachable => {}
                Term::SwitchInt { discr, .. } => self.read(f, &same, discr, &mut out)?,
                Term::Assert { cond, msg_args, .. } => {
                    for of in msg_args.iter().chain([cond]) {
                        self.read(f, &same, of, &mut out)?;
                    }
                }
                Term::Drop { place, .. } if !same.contains(&place.local) => {}
                Term::Drop { place, .. } if place.proj.is_empty() => {}
                Term::Drop { place, .. } => drop(out.insert(field(place)?)),
                Term::Call { callee, args, dest, .. } => {
                    self.written(&same, dest, &mut out)?;
                    if matches!(callee, Callee::Indirect(p) if same.contains(&p.local)) {
                        return None;
                    }
                    for (i, of) in args.iter().enumerate() {
                        match of.as_local().filter(|l| same.contains(l)) {
                            Some(_) => out.extend(self.given_on(callee, args.len(), i)?),
                            None => self.read(f, &same, of, &mut out)?,
                        }
                    }
                }
                Term::Unknown(_) => return None,
            }
        }
        Some(out)
    }

    /// The same for a function that the reference is passed to.
    fn given_on(&mut self, callee: &Callee, count: usize, i: usize) -> Option<Fields> {
        let Callee::Name(name) = callee else { return None };
        let Resolved::Body(body, _) = self.env.resolve(self.layouts, name) else { return None };
        let f = self.env.at(body);
        let args = f.arg_locals.iter().filter(|_| f.arg_locals.len() == count);
        self.of(body, *args.clone().nth(i)?)
    }

    fn assigned(
        &self,
        f: &MirFn,
        same: &BTreeSet<LocalIdx>,
        dest: &Place,
        value: &Rvalue,
        out: &mut Fields,
    ) -> Option<()> {
        self.written(same, dest, out)?;
        let to = || f.ty_of(dest.local).filter(|_| dest.proj.is_empty());
        match value {
            // Another name for it, which is known as one.
            Rvalue::Use(of) if same.contains(&dest.local) && dest.proj.is_empty() => {
                let is_it = |l| same.contains(&l);
                if !of.as_local().is_some_and(is_it) {
                    self.read(f, same, of, out)?;
                }
            }
            Rvalue::Ref(of) if same.contains(&of.local) => match (of.proj.as_slice(), to()) {
                ([Proj::Deref], Some(Ty::Ref { .. })) => {}
                ([Proj::Deref, ..], Some(Ty::Ref { mutable: false, .. })) => {
                    self.looked_at(f, of, out)?;
                }
                _ => drop(out.insert(field(of)?)),
            },
            Rvalue::Len(of) | Rvalue::Discriminant(of) if same.contains(&of.local) => {
                field(of)?;
            }
            Rvalue::Unknown(_) => return None,
            _ => {
                for of in value.operands() {
                    self.read(f, same, of, out)?;
                }
            }
        }
        Some(())
    }

    fn written(&self, same: &BTreeSet<LocalIdx>, to: &Place, out: &mut Fields) -> Option<()> {
        // One that is assigned itself leads elsewhere then.
        if same.contains(&to.local) && !to.proj.is_empty() {
            out.insert(field(to)?);
        }
        Some(())
    }

    fn read(
        &self,
        f: &MirFn,
        same: &BTreeSet<LocalIdx>,
        of: &Operand,
        out: &mut Fields,
    ) -> Option<()> {
        match of {
            Operand::Copy(p) | Operand::Move(p) if same.contains(&p.local) => {
                self.looked_at(f, p, out)
            }
            _ => Some(()),
        }
    }

    /// What is only read stays, but for what a `Box` in it leads to: its address is copied out
    /// before something is written there.
    fn looked_at(&self, f: &MirFn, p: &Place, out: &mut Fields) -> Option<()> {
        let n = field(p)?;
        let whole = f.ty_of(p.local)?.referent();
        let Shape::Record(def) = self.layouts.shape(whole) else { return None };
        let no_box = |s: &Shape| !matches!(s, Shape::Box(_));
        let ty = &def.fields.get(n as usize)?.ty;
        if !self.layouts.holds_only(ty, &mut BTreeSet::new(), &no_box) {
            out.insert(n);
        }
        Some(())
    }
}

/// The field behind a reference that a place is in.
fn field(p: &Place) -> Option<u32> {
    match p.proj.as_slice() {
        [Proj::Deref, Proj::Field(n), ..] => Some(*n),
        _ => None,
    }
}

/// The variables that can be the same reference as an argument.
fn same_as(f: &MirFn, arg: LocalIdx) -> BTreeSet<LocalIdx> {
    let mut same = BTreeSet::from([arg]);
    loop {
        let before = same.len();
        for s in f.blocks.iter().flat_map(|b| &b.stmts) {
            let Stmt::Assign(dest, value) = s else { continue };
            let is_it = match value {
                Rvalue::Use(of) => of.as_local().is_some_and(|l| same.contains(&l)),
                Rvalue::Ref(of) => {
                    let mutable =
                        matches!(f.ty_of(dest.local), Some(Ty::Ref { mutable: true, .. }));
                    mutable && same.contains(&of.local) && of.proj == [Proj::Deref]
                }
                _ => false,
            };
            if is_it && dest.proj.is_empty() {
                same.insert(dest.local);
            }
        }
        if same.len() == before {
            return same;
        }
    }
}
