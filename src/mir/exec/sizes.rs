//! How many bytes a value of a type has, and what its address is a multiple of.
//!
//! Rust fixes that for numbers, pointers and arrays of them. For what the crate declares and for
//! a type parameter both are numbers that are not known, and the same ones wherever the type is
//! named. What the language promises of them is known all the same.

use std::collections::BTreeSet;

use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::layout::{CellOf, EnumDef, Field, RecordDef, Shape, ty_label};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::symbols::Symbols;
use crate::mir::parse::path::{type_args, type_head};
use crate::mir::parse::{Len, Ty};
use crate::mir::spec::krate::Repr;
use crate::smt::{self, Pred, Var};

/// The largest alignment that rustc lets a type have.
const MOST_ALIGNED: u64 = 1 << 29;

/// A type that rustc lays out as it likes.
#[derive(Clone, Debug)]
pub(crate) struct LaidOut {
    ty: String,
    /// What its size and its alignment can be with the rustc of today, of which one is so. None
    /// where that is not known.
    now: Vec<Pred>,
}

/// Of how many ways to lay out the types of one question each is asked about.
const MAX_LAYOUTS: usize = 8;

fn max(a: Var, b: Var) -> Var {
    smt::ite(smt::ult(a, b), b, a)
}

/// The first multiple of an alignment that is not below `v`.
pub(super) fn up(v: Var, to: Var) -> Var {
    let below = smt::sub(to, usize_word(1));
    smt::band(smt::add(v, below), smt::bxor(below, smt::all_ones(64)))
}

impl Symbols<'_> {
    /// The size and the alignment of a type. `None` for one that has no size, or whose name does
    /// not say which type it is.
    pub(crate) fn size_of(&self, ty: &Ty) -> Option<(Var, Var)> {
        let ty = &self.layouts.bare(ty);
        if let Some((size, align)) = self.layouts.size(ty) {
            return Some((usize_word(size), usize_word(align)));
        }
        let shape = self.layouts.shape(ty);
        match &shape {
            // There is no type of more bytes than memory can have.
            Shape::Array(elem, Len::Param(_)) => {
                let (size, align) = self.layouts.size(elem)?;
                let Shape::Array(_, len) = &shape else { unreachable!("it is one") };
                let n = self.array_len(len)?;
                if let Some(most) = (i64::MAX as u64).checked_div(size) {
                    self.assume(smt::ule_const(n, most.into()));
                }
                return Some((smt::mul(n, usize_word(size)), usize_word(align)));
            }
            Shape::Array(elem, Len::Is(n)) => {
                let (size, align) = self.size_of(elem)?;
                if let Some(most) = (i64::MAX as u64).checked_div(*n) {
                    self.assume(smt::ule(size, usize_word(most)));
                }
                return Some((smt::mul(size, usize_word(*n)), align));
            }
            // A pointer to a type that may have no size has one word or two.
            Shape::Slice(_) | Shape::Str | Shape::Pointer { .. } | Shape::Box(_) => return None,
            // No pointer that is not raw is null, and an `Option` of one makes use of that. So
            // does one of a `NonZero`.
            Shape::Enum(def) if self.has_none_for_zero(def) => {
                return self.size_of(&def.variants[1].payload.fields[0].ty);
            }
            // It has the same layout as what is in it.
            Shape::Opaque(_) if self.layouts.cell(ty).is_some_and(|c| c.is_plain()) => {
                return self.size_of(&self.layouts.cell(ty)?.of);
            }
            _ if !self.is_one_type(ty) || !self.has_size(ty) => return None,
            Shape::Record(def) => {
                if let Some(known) = self.size_in_order(def) {
                    return Some(known);
                }
            }
            _ => {}
        }
        let name = ty_label(ty);
        let known = self.sizes.borrow().get(&name).copied();
        let (size, align) = known.unwrap_or_else(|| {
            let new = (self.hidden(64), self.hidden(64));
            self.sizes.borrow_mut().insert(name.clone(), new);
            // What a parameter stands for is up to whoever calls.
            if !matches!(ty, Ty::Other(n) if n.starts_with('<') || self.type_params.contains(n)) {
                let now = self.as_laid_out_now(&shape).into_iter();
                let now = now.map(|(s, a)| smt::and(smt::eq(new.0, s), smt::eq(new.1, a)));
                let laid = LaidOut { ty: name, now: now.collect() };
                let both = [new.0, new.1].map(|v| (smt::index(v), laid.clone()));
                self.laid_out.borrow_mut().extend(both);
            }
            new
        });
        let below = |v: Var| smt::sub(v, usize_word(1));
        self.assume(smt::ult(usize_word(0), align));
        self.assume(smt::ule(align, usize_word(MOST_ALIGNED)));
        self.assume(smt::eq_const(smt::band(align, below(align)), 0));
        self.assume(smt::ule(size, usize_word(i64::MAX as u64)));
        self.assume(smt::eq_const(smt::band(size, below(align)), 0));
        if self.layouts.takes_space(ty) {
            self.assume(smt::not(smt::eq_const(size, 0)));
        }
        let (repr, parts): (Repr, Vec<&[Field]>) = match &shape {
            Shape::Record(def) => {
                (self.layouts.repr(&def.name).unwrap_or_default(), vec![&def.fields])
            }
            Shape::Enum(def) => (
                self.layouts.repr(&def.name).unwrap_or_default(),
                def.variants.iter().map(|v| v.payload.fields.as_slice()).collect(),
            ),
            _ => return Some((size, align)),
        };
        self.assume(smt::ule(usize_word(repr.align.unwrap_or(1)), align));
        for fields in parts {
            // There is room for all of them, and each is where its type asks for.
            let mut all = usize_word(0);
            for f in fields {
                let Some((s, a)) = self.size_of(&f.ty) else { continue };
                let more = smt::add(all, s);
                self.assume(smt::ule(all, more));
                all = more;
                if repr.packed.is_none() {
                    self.assume(smt::ule(a, align));
                }
            }
            self.assume(smt::ule(all, size));
        }
        Some((size, align))
    }

    /// The size and the alignment of a struct whose fields are where the source has them.
    fn size_in_order(&self, def: &RecordDef) -> Option<(Var, Var)> {
        let repr = self.layouts.repr(&def.name).filter(Repr::in_order)?;
        let (mut end, mut most) = (usize_word(0), usize_word(repr.align.unwrap_or(1)));
        let mut before: Option<&Ty> = None;
        for f in &def.fields {
            let (size, mut align) = self.size_of(&f.ty)?;
            if let Some(n) = repr.packed {
                align = smt::ite(smt::ult(usize_word(n), align), usize_word(n), align);
            }
            // The size of a type is a multiple of its alignment, so one of the same type
            // comes right after.
            let start = if before.is_none_or(|t| *t == f.ty) { end } else { up(end, align) };
            let next = smt::add(start, size);
            self.assume(smt::ule(end, start));
            self.assume(smt::ule(start, next));
            end = next;
            most = max(most, align);
            before = Some(&f.ty);
        }
        let one = def.fields.windows(2).all(|w| w[0].ty == w[1].ty) && repr.align.is_none();
        let all = if one { end } else { up(end, most) };
        self.assume(smt::ule(end, all));
        self.assume(smt::ule(all, usize_word(i64::MAX as u64)));
        Some((all, most))
    }

    /// Whether something depends on how rustc lays a type out where that is up to it: one such
    /// type, and what can be so of the layouts that it chooses now. Nothing if that is not known.
    pub(crate) fn depends_on_layout(&self, of: Pred) -> Option<(String, Vec<Pred>)> {
        let all = self.laid_out.borrow();
        if all.is_empty() {
            return None;
        }
        let mut left = smt::variables(&[of.0]);
        let (mut seen, mut ty, mut now) = (BTreeSet::new(), None, vec![smt::truth(true)]);
        // The size and the alignment of a type have one.
        let mut types = BTreeSet::new();
        while let Some(v) = left.pop() {
            let Some(laid) = all.get(&v).filter(|_| seen.insert(v)) else { continue };
            ty.get_or_insert_with(|| laid.ty.clone());
            if !types.insert(&laid.ty) {
                continue;
            }
            let each = now.iter().flat_map(|all| laid.now.iter().map(|one| smt::and(*all, *one)));
            now = each.take(MAX_LAYOUTS + 1).collect();
            if now.len() > MAX_LAYOUTS {
                now.clear();
            }
            // The types that it is made of can be such as well.
            left.extend(laid.now.iter().flat_map(|p| smt::variables(&[p.0])));
        }
        Some((ty?, now))
    }

    /// The size and the alignment that rustc gives a type that it lays out as it likes, which
    /// Rust does not promise. It puts the fields that have to be aligned the most first, so
    /// that nothing is between them. The tag of an enum can be where a field has values that it
    /// cannot have, so there it is one of two. Nothing where that is not known.
    fn as_laid_out_now(&self, shape: &Shape) -> Vec<(Var, Var)> {
        match shape {
            Shape::Enum(def) if !def.is_fieldless() => self.enum_as_laid_out_now(def),
            _ => self.known_as_laid_out_now(shape).into_iter().collect(),
        }
    }

    /// The same for one with a field. There is room for the largest variant. A tag of a byte goes
    /// before it, and what is between that and the fields is less than the alignment, so there is
    /// no more than that much besides.
    fn enum_as_laid_out_now(&self, def: &EnumDef) -> Vec<(Var, Var)> {
        let is_plain = self.layouts.repr(&def.name).unwrap_or_default() == Repr::default();
        if !is_plain || !def.has_a_small_tag() {
            return Vec::new();
        }
        let (mut most, mut align) = (usize_word(0), usize_word(1));
        for v in &def.variants {
            let mut all = usize_word(0);
            for f in &v.payload.fields {
                let Some((s, a)) = self.size_of(&f.ty) else { return Vec::new() };
                (all, align) = (smt::add(all, s), max(align, a));
            }
            most = max(most, all);
        }
        let without = up(most, align);
        if def.variants.len() == 1 {
            return vec![(without, align)];
        }
        let mut fields = def.variants.iter().flat_map(|v| &v.payload.fields);
        let least = match fields.all(|f| self.has_every_value(&f.ty)) {
            true => up(smt::add(most, usize_word(1)), align),
            false => without,
        };
        let mut all = vec![(least, align), (smt::add(without, align), align)];
        all.dedup();
        all
    }

    /// The same for what is laid out in one way.
    fn known_as_laid_out_now(&self, shape: &Shape) -> Option<(Var, Var)> {
        match shape {
            Shape::Vec(_) | Shape::String => Some((usize_word(24), usize_word(8))),
            // A `RefCell` counts in a word how it is borrowed.
            Shape::Opaque(name) => {
                let cell = self.layouts.cell(&Ty::Other(name.clone())).filter(CellOf::counts)?;
                let (size, align) = self.size_of(&cell.of)?;
                let align = max(align, usize_word(8));
                Some((up(smt::add(size, usize_word(8)), align), align))
            }
            Shape::Record(def) => {
                let repr = self.layouts.repr(&def.name).unwrap_or_default();
                let mut all = (usize_word(0), usize_word(repr.align.unwrap_or(1)));
                for f in &def.fields {
                    let (size, mut align) = self.size_of(&f.ty)?;
                    if let Some(n) = repr.packed {
                        align = smt::ite(smt::ult(usize_word(n), align), usize_word(n), align);
                    }
                    all = (smt::add(all.0, size), max(all.1, align));
                }
                Some((up(all.0, all.1), all.1))
            }
            Shape::Enum(def) if def.is_fieldless() => {
                let size = u64::from(def.variants.len() > 1);
                let plain = self.layouts.repr(&def.name).unwrap_or_default() == Repr::default();
                (def.has_a_small_tag() && plain).then(|| (usize_word(size), usize_word(1)))
            }
            _ => None,
        }
    }

    /// Whether each pattern of bits is a value of the type, or lies where nothing is kept.
    fn has_every_value(&self, ty: &Ty) -> bool {
        match self.layouts.shape(ty) {
            _ if *ty == Ty::Char || self.layouts.wrapped(ty).is_some() => false,
            Shape::Int(_) | Shape::Float(_) => true,
            Shape::Pointer { raw, .. } => raw,
            Shape::Array(elem, _) => self.has_every_value(&elem),
            Shape::Record(def) if def.is_limited() => false,
            Shape::Record(def) => def.fields.iter().all(|f| self.has_every_value(&f.ty)),
            _ => false,
        }
    }

    /// Whether this is an `Option` of something that is never 0, which is 0 for `None`.
    fn has_none_for_zero(&self, def: &EnumDef) -> bool {
        let of = def.variants.get(1).and_then(|v| v.payload.fields.first());
        def.name == "std::option::Option"
            && of.is_some_and(|f| match self.layouts.shape(&f.ty) {
                Shape::Box(_) => true,
                Shape::Pointer { .. } => !matches!(f.ty, Ty::Ptr { .. }),
                Shape::Record(def) => def.is_non_zero(),
                _ => false,
            })
    }

    /// Whether every type parameter that a type is made of has a size. One that is `?Sized` has
    /// none, and nobody asks for that of a type that is one itself.
    fn has_size(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Other(name) => !name.starts_with("dyn ") && !name.starts_with("impl "),
            _ => true,
        }
    }

    /// Whether a type that is printed like this one is this one, wherever that is.
    fn is_one_type(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Ref { to, .. } => self.is_one_type(to),
            Ty::Ptr { to, .. } | Ty::Slice(to) | Ty::Array(to, _) => self.is_one_type(to),
            Ty::Tuple(all) => all.iter().all(|t| self.is_one_type(t)),
            Ty::Other(name) if self.type_params.contains(name) => true,
            // `<A as Tr>::Item`
            Ty::Other(name) if name.starts_with('<') => {
                let path = CalleeName::parse(name);
                let mut parts = path.self_ty.iter().chain(&path.trait_args).chain(&path.generics);
                let one = path.trait_path.is_some_and(|t| self.layouts.is_one_trait(&t));
                one && parts.all(|t| self.is_one_type(t))
            }
            Ty::Other(name) => {
                let numeric = name.parse::<u64>().is_ok();
                let known = self.layouts.is_one_declared(type_head(name));
                numeric || (known && type_args(name).iter().all(|t| self.is_one_type(t)))
            }
            _ => true,
        }
    }
}
