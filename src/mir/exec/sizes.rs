//! How many bytes a value of a type has, and what its address is a multiple of.
//!
//! Rust fixes that for numbers, pointers and arrays of them. For what the crate declares and for
//! a type parameter both are numbers that are not known, and the same ones wherever the type is
//! named. What the language promises of them is known all the same.

use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::layout::{EnumDef, Field, RecordDef, Shape, ty_label};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::symbols::Symbols;
use crate::mir::parse::path::{type_args, type_head};
use crate::mir::parse::{Len, Ty};
use crate::mir::spec::krate::Repr;
use crate::smt::{self, Var};

/// The largest alignment that rustc lets a type have.
const MOST_ALIGNED: u64 = 1 << 29;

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
            // No pointer that is not raw is null, and an `Option` of one makes use of that.
            Shape::Enum(def) if self.is_option_of_pointer(def) => {
                return self.size_of(&def.variants[1].payload.fields[0].ty);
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
            self.sizes.borrow_mut().insert(name, new);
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
        let max = |a: Var, b: Var| smt::ite(smt::ult(a, b), b, a);
        let up = |v: Var, to: Var| {
            let below = smt::sub(to, usize_word(1));
            smt::band(smt::add(v, below), smt::bxor(below, smt::all_ones(64)))
        };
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

    fn is_option_of_pointer(&self, def: &EnumDef) -> bool {
        let of = def.variants.get(1).and_then(|v| v.payload.fields.first());
        def.name == "std::option::Option"
            && of.is_some_and(|f| match self.layouts.shape(&f.ty) {
                Shape::Box(_) => true,
                Shape::Pointer { .. } => !matches!(f.ty, Ty::Ptr { .. }),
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
