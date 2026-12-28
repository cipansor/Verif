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
use crate::mir::spec::FnContract;
use crate::mir::spec::krate::{Crate, Owner, StructDef, TraitId};
use std::collections::{BTreeMap, BTreeSet};

/// What makes a value out of bytes, or out of what a raw pointer leads to.
const OUT_OF_NOTHING: [&str; 6] =
    ["transmute", "zeroed", "assume_init", "ptr::read", "from_raw", "_ptr::"];

/// What there is to know of the bodies of a crate, whatever is said of its structs.
pub(super) struct Bodies<'p> {
    /// The names of those that can make or change a value of whatever type their caller says.
    blind: BTreeSet<&'p str>,
    /// The names of those that are written elsewhere.
    foreign: BTreeSet<String>,
    /// Each by its name.
    named: BTreeMap<&'p str, Vec<usize>>,
    /// Those that have something in their hands which can lead to a struct, by its path.
    with: BTreeMap<String, Vec<usize>>,
    /// Those that can have anything there, or that are blind themselves.
    others: Vec<usize>,
}

impl<'p> Bodies<'p> {
    pub(super) fn new(env: &Linked<'p>) -> Bodies<'p> {
        let krate = &env.specs.krate;
        let layouts = Layouts::new(krate);
        let foreign = krate.fns.iter().filter(|f| !f.has_body && f.owner == Owner::Free);
        let mut out = Bodies {
            blind: BTreeSet::new(),
            foreign: foreign.map(|f| f.name.clone()).collect(),
            named: BTreeMap::new(),
            with: BTreeMap::new(),
            others: Vec::new(),
        };
        out.find_blind(env, &layouts);
        let mut known = BTreeMap::new();
        for (n, f) in env.bodies() {
            out.named.entry(&f.name).or_default().push(n);
            let mut structs = Some(BTreeSet::new());
            for ty in f.locals.values() {
                let of = known.entry(ty.label()).or_insert_with(|| layouts.structs_in(ty));
                structs = structs.zip(of.as_ref()).map(|(mut all, of)| {
                    all.extend(of.iter().cloned());
                    all
                });
            }
            if structs.is_none() || out.is_blind(&f.name) {
                out.others.push(n);
            }
            for path in structs.into_iter().flatten() {
                out.with.entry(path).or_default().push(n);
            }
        }
        out
    }

    /// Whether this can be the name of one that does not know what types it is for.
    fn is_blind(&self, name: &str) -> bool {
        self.blind.contains(tail(&without_arguments(name)))
    }

    /// Look for the functions that do something to a type parameter that takes `unsafe`, and then
    /// for the generic ones that call those.
    fn find_blind(&mut self, env: &Linked<'p>, layouts: &Layouts<'_>) {
        let whole = |name: &'p str| match name.find("::{closure#") {
            Some(end) => split_last(&name[..end]).1,
            None => split_last(name).1,
        };
        let is_generic = |n| env.source(n).is_none() || !env.params(n).is_empty();
        let generic = env.bodies().filter(|(n, _)| is_generic(*n));
        let mut left: Vec<&'p MirFn> = generic.map(|(_, f)| f).collect();
        loop {
            let (found, rest): (Vec<_>, Vec<_>) = left.into_iter().partition(|f| {
                f.locals.values().any(|ty| is_raw(ty) || layouts.is_union(ty))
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
}

/// What there is to look for in the bodies of a crate.
pub(super) struct Touches<'e, 'a> {
    env: &'e Linked<'a>,
    all: &'e Bodies<'e>,
    layouts: Layouts<'a>,
    /// The fields that the invariant of each struct is about, by the struct's path. `None` for
    /// all of them.
    fields: BTreeMap<&'a str, Option<BTreeSet<String>>>,
    /// The names of the functions with a `breaks:`.
    broken: BTreeSet<&'a str>,
}

impl<'e, 'a> Touches<'e, 'a> {
    /// All the invariants that there are.
    pub(super) fn new(env: &'e Linked<'a>, all: &'e Bodies<'e>) -> Touches<'e, 'a> {
        let with = env.specs.krate.structs.iter().filter(|s| s.invariant.is_some());
        let fields = with.map(|s| (s.path.as_str(), fields_of(&env.specs.krate, s))).collect();
        let breaks = env.specs.krate.fns.iter().filter(|f| {
            let says = f.contract.as_ref().is_some_and(|c| !c.breaks.is_empty());
            says || !f.loosens.is_empty()
        });
        let broken = breaks.map(|f| f.name.as_str()).collect();
        Touches { env, all, layouts: Layouts::new(&env.specs.krate), fields, broken }
    }

    /// That of one struct alone, or one clause of it.
    pub(super) fn of_one(
        env: &'e Linked<'a>,
        all: &'e Bodies<'e>,
        of: usize,
        clause: Option<&str>,
    ) -> Touches<'e, 'a> {
        let krate = &env.specs.krate;
        let item = &krate.structs[of];
        let fields = match (clause, &item.invariant) {
            (Some(says), Some((contract, at))) => {
                let one = FnContract { invariants: vec![says.to_string()], ..contract.clone() };
                fields_of(krate, &StructDef { invariant: Some((one, *at)), ..item.clone() })
            }
            _ => fields_of(krate, item),
        };
        let mut out = Touches::new(env, all);
        out.fields = BTreeMap::from([(item.path.as_str(), fields)]);
        out.layouts.only = Some(of);
        out
    }

    /// Whether a body does not know what types it is for, and code outside the crate can call it
    /// for a type with an invariant: that has a trait which is asked for, or it is what the trait
    /// provides. For one that anything will do for, it is of no matter that there is an invariant:
    /// it makes a `&u8` of nothing just as well.
    fn is_for_one(&self, body: usize, f: &MirFn) -> bool {
        let krate = &self.env.specs.krate;
        let Some(of) = self.env.source(body).filter(|_| self.all.is_blind(&f.name)) else {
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

    /// Whether a function that is called or handed on can make or change such a value without
    /// knowing it, which has these types in its hands.
    fn is_unaware(&self, name: &str, mut types: impl Iterator<Item = Option<Ty>>) -> bool {
        let known = tail(&without_arguments(name)).to_string();
        let says = || {
            let args = name.find('<').map_or("", |at| &name[at..]);
            !args.is_empty() && self.layouts.has_invariant(&Ty::Other(format!("({args})")))
        };
        let has = |ty: Option<Ty>| ty.is_none_or(|ty| self.layouts.has_invariant(&ty));
        (self.all.blind.contains(known.as_str()) || self.all.foreign.contains(known.as_str()))
            && (says() || types.any(has))
    }

    /// The bodies that can break an invariant, but for the closures and the promoted constants,
    /// which are part of another one.
    pub(super) fn bodies(&self) -> Vec<usize> {
        let mut out = BTreeSet::new();
        let with = self.fields.keys().filter_map(|path| self.all.with.get(*path)).flatten();
        let could: BTreeSet<usize> = with.chain(&self.all.others).copied().collect();
        // The function that a tuple struct is, is no more visible than its fields are. Whoever
        // calls it, or hands it on, is looked at instead.
        let can = |n: usize, f: &MirFn| self.touches(f) || self.is_for_one(n, f);
        let could = could.into_iter().map(|n| (n, self.env.at(n)));
        for (n, f) in could.filter(|(n, f)| can(*n, f) && !self.makes(&f.name)) {
            let cut = |at: &str| f.name.find(at).unwrap_or(f.name.len());
            let whole = &f.name[..cut("::{closure#").min(cut("::promoted["))];
            if whole == f.name {
                out.insert(n);
                continue;
            }
            out.extend(self.all.named.get(whole).into_iter().flatten());
        }
        out.into_iter().collect()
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

    /// Whether a body makes such a struct out of its fields.
    pub(super) fn makes_one(&self, body: usize) -> bool {
        let f = self.env.at(body);
        let makes = |s: &Stmt| match s {
            Stmt::Assign(_, Rvalue::Adt(name, _)) => self.makes(name),
            _ => false,
        };
        let calls = |t: &Term| match t {
            Term::Call { callee: Callee::Name(name), .. } => self.makes(name),
            _ => false,
        };
        let mut all = self.env.closures_in(f).chain([f]).flat_map(|f| &f.blocks);
        all.any(|b| b.stmts.iter().any(makes) || calls(&b.term))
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

/// The fields that an invariant names, or `None` when it is about the value as a whole. How long
/// an array is says nothing of what is in it.
fn fields_of(krate: &Crate, item: &StructDef) -> Option<BTreeSet<String>> {
    let clauses = clauses_over(item).ok()?;
    let own_len = krate.fns.iter().any(|f| {
        let by_trait = match f.owner {
            Owner::Impl(i) => krate.impls[i].of.is_some(),
            Owner::Trait(_) => true,
            Owner::Free => false,
        };
        f.name == "len" && by_trait
    });
    let is_array = |name: &str| {
        let mut fields = item.fields.iter().flat_map(|f| &f.list);
        // One whose length has a name is nothing that the reader of types knows.
        let is = |ty: &Ty| match ty {
            Ty::Array(..) => true,
            Ty::Other(name) => name.starts_with('['),
            _ => false,
        };
        fields.any(|(n, ty)| n == name && is(ty))
    };
    // The field that this is, where it is one.
    let field = |e: &Expr| match e {
        Expr::Field(of, f) if matches!(&**of, Expr::Name(n) if n == "self") => Some(f.clone()),
        _ => None,
    };
    let (mut all, mut direct, mut lengths) = (0, Vec::new(), Vec::new());
    for c in &clauses {
        c.expr.visit(&mut |e| match e {
            Expr::Name(n) if n == "self" => all += 1,
            Expr::Method(of, m, _) if m == "len" && !own_len => {
                lengths.extend(field(of).filter(|f| is_array(f)));
            }
            _ => direct.extend(field(e)),
        });
    }
    if all != direct.len() {
        return None;
    }
    // Each length was counted as its field too.
    for f in lengths {
        direct.swap_remove(direct.iter().position(|d| *d == f)?);
    }
    Some(direct.into_iter().collect())
}
