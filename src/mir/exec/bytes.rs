//! Whether a reference needs something to be where it leads.
//!
//! One to no bytes at all does not: `&[]` may lead to a buffer that was freed. That is so of an
//! empty slice, and of a value whose type takes no space.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Loc, Step, Value};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred, Var};

impl Symbols<'_> {
    /// Whether a value of a type takes any space. `None` where that is not known.
    ///
    /// That one of a type parameter can take some is enough, for the function is there for each.
    fn takes_space(&self, ty: &Ty) -> Option<bool> {
        if let Some((size, _)) = self.layouts.size(ty) {
            return Some(size != 0);
        }
        if self.layouts.least_size(ty) != 0 {
            return Some(true);
        }
        match self.layouts.shape(ty) {
            Shape::Opaque(name) if self.type_params.contains(&*name) => Some(true),
            Shape::Record(def) => {
                let all: Option<Vec<bool>> =
                    def.fields.iter().map(|f| self.takes_space(&f.ty)).collect();
                all.map(|all| all.contains(&true))
            }
            _ => None,
        }
    }

    /// When a reference to a `ty` at a place needs something to be there. The second is whether
    /// that is certain, and not only possible.
    pub(super) fn needs_bytes(&self, mem: &Memory, at: &Loc, ty: Option<&Ty>) -> (Pred, bool) {
        let Some(ty) = ty.map(|ty| self.layouts.bare(ty)) else {
            return (smt::truth(true), false);
        };
        let one = match self.layouts.shape(&ty) {
            Shape::Str => Some(true),
            Shape::Slice(elem) => self.takes_space(&elem),
            _ => {
                let takes = self.takes_space(&ty);
                return (smt::truth(takes != Some(false)), takes.is_some());
            }
        };
        let some = self.row_at(mem, at).map(|n| smt::not(smt::eq_const(n, 0)));
        let when = smt::and(smt::truth(one != Some(false)), some.unwrap_or(smt::truth(true)));
        (when, one.is_some() && some.is_some())
    }

    /// How many elements are where a reference to a slice leads, or were there until they were
    /// freed.
    fn row_at(&self, mem: &Memory, at: &Loc) -> Option<Var> {
        if let Some(Step::Window(_, n, _)) = at.path.last() {
            return Some(*n);
        }
        let there = match mem.read(self, at) {
            Value::Seq(s) => Value::Seq(s),
            _ => mem.last_at(self, at)?,
        };
        match there {
            Value::Seq(s) => Some(s.len),
            _ => None,
        }
    }
}
