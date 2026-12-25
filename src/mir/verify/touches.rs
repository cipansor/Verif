//! Which bodies can break the `invariant:` of a struct, and so have to be checked whether they
//! have a contract or not.
//!
//! Safe code can only do it by making a value of the struct from its fields, or by writing to
//! one of the fields that the invariant is about, itself or through a `&mut` to it. Raw
//! pointers and the like can do it anywhere, so a body that has the struct and one of those in
//! its hands counts too. A body that does neither, such as a `main` that calls the methods of
//! the struct, leaves it to them.

use crate::mir::contract::Expr;
use crate::mir::exec::invariant::clauses_over;
use crate::mir::exec::layout::{Layouts, Shape};
use crate::mir::link::Linked;
use crate::mir::parse::path::{tail, type_head};
use crate::mir::parse::{Callee, Const, MirFn, Operand, Place, Proj, Rvalue, Stmt, Term, Ty};
use crate::mir::spec::krate::StructDef;
use std::collections::{BTreeMap, BTreeSet};

/// What makes a value out of bytes, or out of what a raw pointer leads to.
const OUT_OF_NOTHING: [&str; 6] =
    ["transmute", "zeroed", "assume_init", "ptr::read", "from_raw", "_ptr::"];

/// What there is to look for in the bodies of a crate.
pub(super) struct Touches<'e, 'a> {
    env: &'e Linked<'a>,
    layouts: Layouts<'a>,
    /// The fields that the invariant of each struct is about, by the struct's path. `None` for
    /// all of them.
    fields: BTreeMap<&'a str, Option<BTreeSet<String>>>,
    /// The names of the functions with a `breaks:`.
    broken: BTreeSet<&'a str>,
}

impl<'e, 'a> Touches<'e, 'a> {
    /// `None` for a crate without an invariant.
    pub(super) fn new(env: &'e Linked<'a>) -> Option<Touches<'e, 'a>> {
        let krate = &env.specs.krate;
        let layouts = Layouts::new(krate);
        if !layouts.have_invariants() {
            return None;
        }
        let with = krate.structs.iter().filter(|s| s.invariant.is_some());
        let fields = with.map(|s| (s.path.as_str(), fields_of(s))).collect();
        let breaks =
            krate.fns.iter().filter(|f| f.contract.as_ref().is_some_and(|c| !c.breaks.is_empty()));
        let broken = breaks.map(|f| f.name.as_str()).collect();
        Some(Touches { env, layouts, fields, broken })
    }

    /// The bodies that can break an invariant, but for the closures and the promoted constants,
    /// which are part of another one.
    pub(super) fn bodies(&self) -> Vec<usize> {
        let mut out = BTreeMap::new();
        let mut named: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        self.env.bodies().for_each(|(n, f)| named.entry(&f.name).or_default().push(n));
        // The function that a tuple struct is, is no more visible than its fields are. Whoever
        // calls it, or hands it on, is looked at instead.
        for (n, f) in self.env.bodies().filter(|(_, f)| self.touches(f) && !self.makes(&f.name)) {
            let cut = |at: &str| f.name.find(at).unwrap_or(f.name.len());
            let whole = &f.name[..cut("::{closure#").min(cut("::promoted["))];
            if whole == f.name {
                out.insert(n, ());
                continue;
            }
            out.extend(named.get(whole).into_iter().flatten().map(|n| (*n, ())));
        }
        out.into_keys().collect()
    }

    fn touches(&self, f: &MirFn) -> bool {
        if !f.locals.values().any(|ty| self.layouts.has_invariant(ty)) {
            return false;
        }
        let raw = |ty: &Ty| {
            let label = ty.label();
            label.contains("*mut ") || label.contains("NonNull<")
        };
        if f.locals.values().any(raw) {
            return true;
        }
        // One that is copied out of a field is written through afterwards.
        let handed = |o: &Operand| {
            let place = o.place().filter(|p| !p.proj.is_empty());
            place.is_some_and(|p| {
                let writes = self.ty(f, p, &mut |_, _| ());
                writes.is_none_or(|ty| self.layouts.can_write_through(&ty)) && self.reaches(f, p)
            })
        };
        let made = |o: &Operand| matches!(o, Operand::Const(Const::Other(c)) if self.makes(c));
        if f.operands().any(|o| handed(o) || made(o)) {
            return true;
        }
        f.blocks.iter().filter(|b| !b.cleanup).any(|b| {
            b.stmts.iter().any(|s| self.does(f, s))
                || match &b.term {
                    Term::Call { callee, dest, .. } => {
                        self.reaches(f, dest) || self.calls_out(callee)
                    }
                    Term::Unknown(_) => true,
                    _ => false,
                }
        })
    }

    fn does(&self, f: &MirFn, s: &Stmt) -> bool {
        let (dest, value) = match s {
            Stmt::Assign(dest, value) => (dest, value),
            Stmt::Unknown(_) => return true,
            Stmt::Nop | Stmt::Dead(_) | Stmt::Assume(_) => return false,
        };
        self.reaches(f, dest)
            || match value {
                Rvalue::Adt(name, _) => self.makes(name),
                Rvalue::Ref(of) => {
                    let shared = matches!(
                        self.ty(f, dest, &mut |_, _| ()),
                        Some(Ty::Ref { mutable: false, .. })
                    );
                    !shared && self.reaches(f, of)
                }
                Rvalue::Cast(_, ty, kind) => {
                    (matches!(ty, Ty::Ptr { .. }) || kind.contains("Transmute"))
                        && self.layouts.has_invariant(ty)
                }
                Rvalue::Unknown(_) => true,
                _ => false,
            }
    }

    fn calls_out(&self, callee: &Callee) -> bool {
        let Callee::Name(name) = callee else { return false };
        OUT_OF_NOTHING.iter().any(|w| name.contains(w))
            || self.broken.contains(tail(type_head(name)))
            || self.makes(name)
    }

    /// Whether this names a struct with an invariant, as the function that makes one.
    fn makes(&self, name: &str) -> bool {
        self.layouts.with_invariant(type_head(name)).is_some()
    }

    /// Whether a place is in a field that an invariant is about.
    fn reaches(&self, f: &MirFn, p: &Place) -> bool {
        let mut hit = false;
        let ty = self.ty(f, p, &mut |ty, step| {
            let (Proj::Field(i), Shape::Record(def)) = (step, self.layouts.shape(ty)) else {
                return;
            };
            let Some(item) = self.layouts.with_invariant(&def.name) else { return };
            let name = def.fields.get(*i as usize).and_then(|f| f.name.clone());
            let name = name.unwrap_or_else(|| i.to_string());
            let about = self.fields.get(item.path.as_str()).and_then(Option::as_ref);
            hit |= about.is_none_or(|about| about.contains(&name));
        });
        // Where it leads is not known.
        hit || ty.is_none()
    }

    /// The type of a place, by the layouts or else by what the dump prints beside a field.
    fn ty(&self, f: &MirFn, p: &Place, each: &mut dyn FnMut(&Ty, &Proj)) -> Option<Ty> {
        let mut variant = None;
        let mut ty = f.ty_of(p.local)?.clone();
        for (n, step) in p.proj.iter().enumerate() {
            if variant.is_none() {
                each(&ty, step);
            }
            let printed = || {
                let mut of = f.field_types.iter();
                let hit = of.find(|(q, _)| q.local == p.local && q.proj == p.proj[..=n]);
                hit.map(|(_, ty)| ty.clone())
            };
            ty = self.layouts.part_ty(&ty, step, &mut variant).or_else(printed)?;
        }
        Some(ty)
    }
}

/// The fields that an invariant names, or `None` when it is about the value as a whole.
fn fields_of(item: &StructDef) -> Option<BTreeSet<String>> {
    let clauses = clauses_over(item).ok()?;
    let (mut all, mut fields, mut direct) = (0, BTreeSet::new(), 0);
    for c in &clauses {
        c.expr.visit(&mut |e| match e {
            Expr::Name(n) if n == "self" => all += 1,
            Expr::Field(of, f) if matches!(&**of, Expr::Name(n) if n == "self") => {
                direct += 1;
                fields.insert(f.clone());
            }
            _ => {}
        });
    }
    (all == direct).then_some(fields)
}
