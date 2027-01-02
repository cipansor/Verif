//! Constants a dump names by path.

use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::state::{Region, State};
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::value::{Loc, Maker, Slot, Target, Value};
use crate::mir::link::{Bindings, Definition};
use crate::mir::parse::path::{split_last, std_path, type_head};
use crate::mir::parse::{Const, ConstItem, Int, MirFn, Ty, type_bound};
use crate::smt::{self, Pred};
use std::collections::BTreeMap;
use std::rc::Rc;

/// How many blocks may be run for a constant, which can be a table that a loop fills.
const MAX_BLOCKS: usize = 1 << 16;

impl<'a> Machine<'_, 'a> {
    /// The value of a constant that is not a literal: an item, a promoted temporary,
    /// a function, a unit struct or variant.
    pub(crate) fn named_constant(&mut self, name: &str) -> Value {
        if let Some(v) = self.root.params.get(name) {
            return self.cx.force(v);
        }
        // One of the function that is verified, in what its contract calls.
        if let Some(n) = self.cx.counts.borrow().get(name) {
            return Value::Word(*n, Int::Usize);
        }
        // What is known of a size is to be known on every path that asks for it.
        if let Some(v) = self.size_constant(name) {
            return v;
        }
        let value = match self.constants.get(name) {
            // Still being evaluated: a constant defined through itself.
            Some(done) => done.clone().unwrap_or(Value::Unknown),
            None => {
                self.constants.insert(name.to_string(), None);
                let value = self.evaluate_constant(name);
                self.constants.insert(name.to_string(), Some(value.clone()));
                value
            }
        };
        if let Some(compiles) = self.compiles.get(name) {
            self.compiled.push((name.to_string(), *compiles));
        }
        // What is known of one that came with a type is to be known on every path too.
        self.cx.force(&value)
    }

    /// Go on where the constants that were just read have a value. rustc works them out for each
    /// size that the function is used with, and compiles none for which one of them panics.
    pub(crate) fn as_compiled(&mut self, st: &mut State) {
        for (name, compiles) in std::mem::take(&mut self.compiled) {
            let name = Self::short_name(&name);
            match compiles {
                // What is made of it has no value there either.
                Some(p) if self.exact => {
                    self.panic_if(st, smt::not(p), format!("`{name}` does not compile"));
                }
                Some(p) => st.assume(p),
                None if self.exact => self.unknown(format!("whether `{name}` compiles")),
                None => self.unsaid.push((st.path, format!("whether `{name}` compiles"))),
            }
        }
    }

    fn evaluate_constant(&mut self, name: &str) -> Value {
        if let Some(ty) = name.strip_prefix("ZeroSized: ") {
            // A closure that captures nothing.
            return match ty.starts_with("{closure@") {
                true => {
                    self.takes_with_it(ty, || Some(Vec::new()));
                    Value::Closure(ty.into(), Vec::new())
                }
                false => Value::Unknown,
            };
        }
        if name.starts_with("{alloc") || name.starts_with("<static(") {
            return self.static_item(name).unwrap_or(Value::Unknown);
        }
        let item = match name.rsplit_once("::") {
            Some((owner, number))
                if ["promoted[", "{constant#"].iter().any(|w| number.starts_with(w)) =>
            {
                self.promoted(owner, number).map(Some).ok_or(())
            }
            _ => match self.env.constant(&self.cx.layouts, name) {
                Ok(Some(c)) => Ok(Some(c)),
                other => self.within(name).map_or(other, |c| Ok(Some(c))),
            },
        };
        match item {
            Ok(Some(c)) => {
                let is_generic = !c.bindings.is_empty() || !c.consts.is_empty();
                let (value, compiles) = match self.defined_where(c) {
                    Some((value, compiles)) => (value, Some(compiles)),
                    None => (Value::Unknown, None),
                };
                let is_certain = match compiles {
                    Some(p) => smt::truth_of(p) == Some(true),
                    // What rustc lifts out of a function cannot fail on its own.
                    None => !is_generic || name.contains("::promoted["),
                };
                if !is_certain {
                    self.compiles.insert(name.to_string(), compiles);
                }
                return value;
            }
            Ok(None) => {}
            Err(()) => return Value::Unknown,
        }
        if let Some(v) = self.brought_constant(name) {
            return v;
        }
        if let Some(v) = self.library_constant(name) {
            return v;
        }
        if let Some(v) = self.construct(name, Vec::new(), None) {
            return v;
        }
        match self.env.resolve(&self.cx.layouts, name) {
            Resolved::Unsure(_) if !self.env.is_constructor(name) => Value::Unknown,
            Resolved::Elsewhere => {
                let own = self.env.name_of_path(name);
                Value::Fn(own.map_or_else(|| name.into(), |own| own.as_str().into()))
            }
            // A function by its path. A constant this dump does not define ends here
            // too, and a function value has no number to read.
            _ => Value::Fn(name.into()),
        }
    }

    /// A constant that came with a type of the caller, `<T as Tr>::K`. It is any one of its type,
    /// and the same wherever it is read. If the trait gives one, `T` can still have another.
    fn brought_constant(&mut self, name: &str) -> Option<Value> {
        if !self.is_a_brought_constant(name) {
            return None;
        }
        let call = CalleeName::parse(name);
        let (same, ty) = self.env.asked_constant(&self.cx.layouts, &call)?;
        // The trait can be printed by more than one path.
        if same != name {
            return Some(self.named_constant(&same));
        }
        self.cx.begins_to_guess();
        let by = Maker { outside: true, ..Maker::KEEPER };
        Some(self.cx.any_at(&ty, &format!("{GUESSED}{}", Self::short_name(name)), None, by))
    }

    /// Whether a path is that of such a constant, if it is one of a constant.
    pub(crate) fn is_a_brought_constant(&self, name: &str) -> bool {
        name.starts_with('<')
            && CalleeName::parse(name).self_ty.is_some_and(|of| self.is_brought(&of))
    }

    /// The same, for the contract of the function that is verified.
    pub(crate) fn brought_by_name(&mut self, scope: usize, name: &str) -> Option<Value> {
        let (of, name) = self.env.asked_by_name(scope, name, self.root.source?)?;
        self.is_brought(&of).then(|| self.named_constant(&name))
    }

    /// The reference to a `static`.
    ///
    /// What nobody can write to has the value that it was given. An atomic in it has any, as
    /// others can have written there before this function was called and while it runs.
    fn static_item(&mut self, name: &str) -> Option<Value> {
        let body = self.env.prog.static_at(name)?;
        if !self.cx.layouts.is_fixed(&body.ret_ty) {
            return None;
        }
        let there = self.cx.how_many_cells();
        let first = self.run_constant(body).map_or(Value::Unknown, |(v, _)| v);
        self.cx.gives_out_after(there);
        let slot = self.cx.fixed(first);
        self.statics.insert(slot, body.name.clone());
        Some(Value::Ref(Target::At(Loc::slot(slot))))
    }

    /// `<T as SizedTypeProperties>::SIZE` and `::ALIGN`, which the checks around a raw
    /// pointer compare against.
    fn size_constant(&self, name: &str) -> Option<Value> {
        let (head, item) = name.rsplit_once("::")?;
        let ty = head.strip_prefix('<')?.strip_suffix(" as std::mem::SizedTypeProperties>")?;
        let known = self.cx.size_of(&Ty::parse(ty));
        let bytes = match item {
            "SIZE" => known.map(|(size, _)| size),
            "ALIGN" => known.map(|(_, align)| align),
            _ => return None,
        };
        Some(bytes.map_or(Value::Unknown, Value::usize))
    }

    /// `core::f32::<impl f32>::MAX`, `std::f64::consts::PI` and `std::usize::MAX`.
    pub(crate) fn library_constant(&self, name: &str) -> Option<Value> {
        let (head, item) = name.rsplit_once("::")?;
        // `std::usize::MAX` is in a module that is called like the type.
        let of_int = || match type_bound(&Ty::parse(std_path(head)?), item)? {
            Const::UInt(bits, Some(ty)) => Some(Value::int(bits, Int::of(&ty)?)),
            _ => None,
        };
        let of_float = std_path(head).and_then(|_| self.cx.float_constant(head, item));
        of_float.or_else(of_int).or_else(|| self.cx.limited_constant(&Ty::parse(head), item))
    }

    /// The value a definition gives, and when it does if that is not always.
    pub(crate) fn defined(&mut self, c: Definition<'a>) -> (Value, Option<Pred>) {
        let Some((value, compiles)) = self.defined_where(c) else { return (Value::Unknown, None) };
        (value, Some(compiles).filter(|p| !self.never(smt::not(*p))))
    }

    /// The value a definition gives, and when it does.
    fn defined_where(&mut self, c: Definition<'a>) -> Option<(Value, Pred)> {
        match c.item {
            ConstItem::Value(v) => Some((self.constant(v), smt::truth(true))),
            ConstItem::Body(_) => self.run_constant(self.env.const_body(c)?),
        }
    }

    /// The definition of a constant that is written in the body of a function: `S::m::K`.
    fn within(&self, name: &str) -> Option<Definition<'a>> {
        let (owner, own) = split_last(name);
        if owner.is_empty() { None } else { self.promoted(owner, own) }
    }

    /// The definition of a constant rustc lifted out of the function printed as `owner`.
    ///
    /// The definition stands under the function's own name, and a use of it under the
    /// name a call would have: `<Self as Tr>::m::promoted[0]` is `Tr::m::promoted[0]`. That of a
    /// function in a module is the whole path: `m::f::promoted[0]` is `f::promoted[0]`.
    fn promoted(&self, owner: &str, number: &str) -> Option<Definition<'a>> {
        let env = self.env;
        let mut found = env.resolve(&self.cx.layouts, owner);
        if !matches!(found, Resolved::Body(..)) {
            if let Some(own) = env.name_of_path(owner) {
                found = env.resolve(&self.cx.layouts, &own);
            }
        }
        let (body, bindings) = match found {
            Resolved::Body(i, bound) => (i, bound),
            Resolved::Unsure(_) => return None,
            // In a trait's own body the type is still `Self`.
            Resolved::Elsewhere => match env.provided(&self.cx.layouts, owner) {
                Some(i) => (i, Bindings::new()),
                None => return self.lifted_out(owner, number),
            },
        };
        let consts = env.const_params(body);
        let item = env.promoted(body, number).or_else(|| env.const_within(body, number))?;
        Some(Definition { item, bindings, consts })
    }

    /// The definition of a constant rustc lifted out of another constant, or out of a `static`.
    /// It stands under the name that is printed over that one, which can be shorter than the
    /// name it is used by.
    fn lifted_out(&self, owner: &str, number: &str) -> Option<Definition<'a>> {
        let env = self.env;
        let plain = |item| Definition { item, bindings: Bindings::new(), consts: Vec::new() };
        if let Some(item) = env.loose_const(&format!("{owner}::{number}")) {
            return Some(plain(item));
        }
        let of = match env.constant(&self.cx.layouts, owner) {
            Ok(Some(of)) => of,
            Ok(None) => match self.within(owner) {
                Some(of) => of,
                None => plain(&env.prog.static_with_path(owner)?.item),
            },
            Err(()) => return None,
        };
        let ConstItem::Body(f) = of.item else { return None };
        let item = env.loose_const(&format!("{}::{number}", f.name))?;
        Some(Definition { item, ..of })
    }

    /// Evaluate a constant's body, and say when it has a value. rustc has worked out one that
    /// depends on nothing, so that has one way through and no panic on it. One that depends on
    /// a size can have more, and can panic for some.
    pub(crate) fn run_constant(&mut self, f: &'a MirFn) -> Option<(Value, Pred)> {
        let entry = f.blocks.first()?.id;
        let frame = self.frame(f, 0);
        let run = |m: &mut Self| {
            let (region, report) = m.aside(|m| {
                let start = State::new(smt::truth(true), Memory::default());
                let mut region = Region::body(entry, start);
                let outer = (m.exact, m.in_a_constant, m.block_budget);
                let read = std::mem::take(&mut m.compiled);
                (m.exact, m.in_a_constant) = (true, true);
                m.block_budget = outer.2.max(MAX_BLOCKS);
                m.run(&frame, &mut region);
                (m.exact, m.in_a_constant, m.block_budget) = outer;
                m.compiled = read;
                region
            });
            (region.returned, report)
        };
        let (mut ends, report) = run(self);
        if !report.is_proved() || ends.len() != 1 {
            if !report.unknown_paths.is_empty() {
                return None;
            }
            // This time the panics are only noted.
            let outer = self.owed.replace(Vec::new());
            let (returned, report) = run(self);
            self.owed = outer;
            if !report.is_proved() || returned.is_empty() {
                return None;
            }
            ends = returned;
        }
        let compiles = match ends.len() {
            1 if report.is_proved() => smt::truth(true),
            _ => smt::any(&ends.iter().map(|st| st.path).collect::<Vec<_>>()),
        };
        let mut value: Option<Value> = None;
        for State { path, mem, .. } in ends.into_iter().rev() {
            let v = mem.read(self.cx, &frame.local(0));
            let v = self.outlive(&v, &mem, &mut BTreeMap::new());
            value = Some(match value {
                None => v,
                Some(rest) => self.cx.select(path, &v, &rest),
            });
        }
        Some((value?, compiles))
    }

    /// Move what a constant points at out of the call that made it, with every number
    /// in it worked out.
    fn outlive(&self, v: &Value, mem: &Memory, moved: &mut BTreeMap<Slot, Slot>) -> Value {
        let each = |vs: &[Value], moved: &mut BTreeMap<Slot, Slot>| {
            vs.iter().map(|v| self.outlive(v, mem, moved)).collect()
        };
        match v {
            Value::Ref(Target::At(loc)) if matches!(loc.slot, Slot::Local { .. }) => {
                let slot = match moved.get(&loc.slot) {
                    Some(s) => *s,
                    None => {
                        let held = mem.read(self.cx, &Loc::slot(loc.slot));
                        let held = self.outlive(&held, mem, moved);
                        let slot = self.cx.fixed(held);
                        moved.insert(loc.slot, slot);
                        slot
                    }
                };
                Value::Ref(Target::At(Loc { slot, ..loc.clone() }))
            }
            Value::Ref(Target::Either(..)) => Value::Unknown,
            Value::Record(def, vs) => Value::Record(def.clone(), each(vs, moved)),
            Value::Closure(ty, vs) => Value::Closure(ty.clone(), each(vs, moved)),
            Value::Enum(e) => {
                let mut e = e.clone();
                for vs in e.payload.values_mut() {
                    *vs = each(vs, moved);
                }
                Value::Enum(e)
            }
            Value::Seq(s) => {
                let mut s = s.clone();
                s.contents = s.contents.map(&mut |v| self.outlive(v, mem, moved));
                Value::Seq(s)
            }
            Value::Boxed(v) => Value::Boxed(Rc::new(self.outlive(v, mem, moved))),
            Value::Owned(..) => self.outlive(&mem.opened(self.cx, v.clone()), mem, moved),
            // Each use of it makes another one, see [`Symbols::anew`].
            Value::Cell(at) => match at.cases()[..] {
                [(_, loc)] => {
                    let has = self.outlive(&mem.held(self.cx, loc), mem, moved);
                    match self.cx.cell_in(loc.slot) {
                        Some(of) => Value::Cell(Target::At(Loc::slot(self.cx.made_cell(has, &of)))),
                        None => Value::Unknown,
                    }
                }
                _ => Value::Unknown,
            },
            Value::Guard(_) => Value::Unknown,
            v => v.clone(),
        }
    }

    /// The name to report for a function that panicked.
    pub(crate) fn short_name(name: &str) -> &str {
        type_head(split_last(name).1)
    }
}
