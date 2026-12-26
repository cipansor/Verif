//! Which bodies can break the `invariant:` of a struct, and so have to be checked whether they
//! have a contract or not.
//!
//! Safe code can only do it by making a value of the struct from its fields, or by writing to
//! one of the fields that the invariant is about, itself or through a `&mut` to it. Raw
//! pointers and the like can do it anywhere, so a body that has the struct and one of those in
//! its hands counts too, and so does one that calls code which does not know the type: a generic
//! function that makes any `T` of nothing, or one in another language. A body that does none of
//! this, such as a `main` that calls the methods of the struct, leaves it to them.

use crate::mir::contract::Expr;
use crate::mir::exec::invariant::clauses_over;
use crate::mir::exec::layout::{Layouts, Shape};
use crate::mir::link::Linked;
use crate::mir::parse::path::{split_last, tail, type_head, without_arguments};
use crate::mir::parse::{Callee, Const, MirFn, Operand, Place, Proj, Rvalue, Stmt, Term, Ty};
use crate::mir::spec::krate::{Owner, StructDef, TraitId};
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
    /// The names of those that can make or change a value of whatever type their caller says.
    blind: BTreeSet<&'a str>,
    /// The names of those that are written elsewhere.
    foreign: BTreeSet<&'a str>,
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
        let foreign = krate.fns.iter().filter(|f| !f.has_body && f.owner == Owner::Free);
        let foreign = foreign.map(|f| f.name.as_str()).collect();
        let mut out = Touches { env, layouts, fields, broken, blind: BTreeSet::new(), foreign };
        out.find_blind();
        Some(out)
    }

    /// Look for the functions that do something to a type parameter that takes `unsafe`, and then
    /// for the generic ones that call those.
    fn find_blind(&mut self) {
        let whole = |name: &'a str| match name.find("::{closure#") {
            Some(end) => split_last(&name[..end]).1,
            None => split_last(name).1,
        };
        let is_generic = |n| self.env.source(n).is_none() || !self.env.params(n).is_empty();
        let generic = self.env.bodies().filter(|(n, _)| is_generic(*n));
        let mut left: Vec<&'a MirFn> = generic.map(|(_, f)| f).collect();
        loop {
            let (found, rest): (Vec<_>, Vec<_>) = left.into_iter().partition(|f| {
                f.locals.values().any(|ty| is_raw(ty) || self.layouts.is_union(ty))
                    || f.operands()
                        .any(|o| matches!(o, Operand::Const(Const::Other(c)) if self.is_blind(c)))
                    || f.blocks.iter().any(|b| {
                        matches!(&b.term, Term::Call { callee: Callee::Name(name), .. }
                            if comes_from_nothing(name) || self.is_blind(name))
                            || b.stmts.iter().any(is_recast)
                    })
            });
            if found.is_empty() {
                return;
            }
            self.blind.extend(found.into_iter().map(|f| whole(&f.name)));
            left = rest;
        }
    }

    /// Whether a body does not know what types it is for, and code outside the crate can call it
    /// for a type with an invariant: that has a trait which is asked for, or it is what the trait
    /// provides. For one that anything will do for, it is of no matter that there is an invariant:
    /// it makes a `&u8` of nothing just as well.
    fn is_for_one(&self, body: usize, f: &MirFn) -> bool {
        let krate = &self.env.specs.krate;
        let Some(of) = self.env.source(body).filter(|_| self.is_blind(&f.name)) else {
            return false;
        };
        let known = match of.owner {
            Owner::Free => false,
            Owner::Impl(i) => krate.impls[i].of.is_some(),
            Owner::Trait(_) => true,
        };
        let asked = self.env.asked_of(of).into_iter().filter(|_| known || of.exported);
        let mut traits = asked.flat_map(|p| p.bounds).filter_map(|b| match b.id {
            TraitId::Local(t) => Some(t),
            _ => None,
        });
        traits.any(|t| krate.impls_of(t).any(|i| self.layouts.has_invariant(&i.ty)))
    }

    /// Whether this can be the name of one that does not know what types it is for.
    fn is_blind(&self, name: &str) -> bool {
        self.blind.contains(tail(&without_arguments(name)))
    }

    /// Whether a function that is called or handed on can make or change such a value without
    /// knowing it, which has these types in its hands.
    fn is_unaware(&self, name: &str, mut types: impl Iterator<Item = Option<Ty>>) -> bool {
        let known = tail(&without_arguments(name)).to_string();
        let says = || {
            let args = name.find('<').map_or("", |at| &name[at..]);
            !args.is_empty() && self.layouts.has_invariant(&Ty::Other(format!("({args})")))
        };
        let has = |ty: Option<Ty>| ty.is_none_or(|ty| self.layouts.has_invariant(&ty));
        (self.blind.contains(known.as_str()) || self.foreign.contains(known.as_str()))
            && (says() || types.any(has))
    }

    /// The bodies that can break an invariant, but for the closures and the promoted constants,
    /// which are part of another one.
    pub(super) fn bodies(&self) -> Vec<usize> {
        let mut out = BTreeMap::new();
        let mut named: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        self.env.bodies().for_each(|(n, f)| named.entry(&f.name).or_default().push(n));
        // The function that a tuple struct is, is no more visible than its fields are. Whoever
        // calls it, or hands it on, is looked at instead.
        let can = |n: usize, f: &MirFn| self.touches(f) || self.is_for_one(n, f);
        for (n, f) in self.env.bodies().filter(|(n, f)| can(*n, f) && !self.makes(&f.name)) {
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
        if f.locals.values().any(|ty| is_raw(ty) || self.layouts.is_union(ty)) {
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
        let made = |o: &Operand| {
            matches!(o, Operand::Const(Const::Other(c))
                if self.makes(c) || self.is_unaware(c, std::iter::empty()))
        };
        if f.operands().any(|o| handed(o) || made(o)) {
            return true;
        }
        f.blocks.iter().filter(|b| !b.cleanup).any(|b| {
            b.stmts.iter().any(|s| self.does(f, s))
                || match &b.term {
                    Term::Call { callee, args, dest, .. } => {
                        self.reaches(f, dest) || self.calls_out(f, callee, args, dest)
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

    fn calls_out(&self, f: &MirFn, callee: &Callee, args: &[Operand], dest: &Place) -> bool {
        let Callee::Name(name) = callee else { return false };
        let places = args.iter().filter_map(Operand::place).chain([dest]);
        comes_from_nothing(name)
            || self.broken.contains(tail(type_head(name)))
            || self.makes(name)
            || self.is_unaware(name, places.map(|p| self.ty(f, p, &mut |_, _| ())))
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

fn comes_from_nothing(name: &str) -> bool {
    OUT_OF_NOTHING.iter().any(|w| name.contains(w))
}

/// Whether something can be written through a pointer in a value of this type that is none of
/// Rust's references.
fn is_raw(ty: &Ty) -> bool {
    let label = ty.label();
    label.contains("*mut ") || label.contains("NonNull<")
}

/// Whether a statement reads something as another type.
fn is_recast(s: &Stmt) -> bool {
    matches!(s, Stmt::Assign(_, Rvalue::Cast(_, ty, kind))
        if matches!(ty, Ty::Ptr { .. }) || kind.contains("Transmute"))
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
