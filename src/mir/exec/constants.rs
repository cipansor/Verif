//! Constants a dump names by path.

use crate::mir::exec::callee::Resolved;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::{Region, State};
use crate::mir::exec::value::{Contents, Loc, Slot, Target, Value, constant};
use crate::mir::link::{Bindings, Definition};
use crate::mir::parse::path::{tail, type_head};
use crate::mir::parse::{ConstItem, Int, MirFn, Ty};
use crate::smt;
use std::collections::BTreeMap;
use std::rc::Rc;

impl<'a> Machine<'a> {
    /// The value of a constant that is not a literal: an item, a promoted temporary,
    /// a function, a unit struct or variant.
    pub(crate) fn named_constant(&mut self, name: &str) -> Value {
        if let Some(v) = self.root.params.get(name) {
            return self.cx.force(v);
        }
        if let Some(done) = self.constants.get(name) {
            // Still being evaluated: a constant defined through itself.
            return done.clone().unwrap_or(Value::Unknown);
        }
        self.constants.insert(name.to_string(), None);
        let value = self.evaluate_constant(name);
        self.constants.insert(name.to_string(), Some(value.clone()));
        value
    }

    fn evaluate_constant(&mut self, name: &str) -> Value {
        if let Some(ty) = name.strip_prefix("ZeroSized: ") {
            // A closure that captures nothing.
            return match ty.starts_with("{closure@") {
                true => Value::Closure(ty.into(), Vec::new()),
                false => Value::Unknown,
            };
        }
        if let Some(v) = self.size_constant(name) {
            return v;
        }
        let item = match name.rsplit_once("::") {
            Some((owner, number)) if number.starts_with("promoted[") => {
                self.promoted(owner, number).map(Some).ok_or(())
            }
            _ => self.env.constant(&self.cx.layouts, name),
        };
        match item {
            Ok(Some(c)) => return self.defined(c),
            Ok(None) => {}
            Err(()) => return Value::Unknown,
        }
        if let Some(v) = self.construct(name, Vec::new(), None) {
            return v;
        }
        match self.env.resolve(&self.cx.layouts, name) {
            Resolved::Unsure(_) => Value::Unknown,
            // A function by its path. A constant this dump does not define ends here
            // too, and a function value has no number to read.
            _ => Value::Fn(name.into()),
        }
    }

    /// `<T as SizedTypeProperties>::SIZE` and `::ALIGN`, which the checks around a raw
    /// pointer compare against.
    fn size_constant(&self, name: &str) -> Option<Value> {
        let (head, item) = name.rsplit_once("::")?;
        let ty = head.strip_prefix('<')?.strip_suffix(" as std::mem::SizedTypeProperties>")?;
        let bytes = match Ty::parse(ty) {
            Ty::Bool => 1,
            // An integer's alignment is its size.
            ty => u64::from(Int::of(&ty)?.width() / 8),
        };
        matches!(item, "SIZE" | "ALIGN").then(|| Value::usize(usize_word(bytes)))
    }

    /// The value a definition gives.
    pub(crate) fn defined(&mut self, c: Definition<'a>) -> Value {
        match c.item {
            ConstItem::Value(v) => self.constant(v),
            ConstItem::Body(_) => match self.env.const_body(c) {
                Some(f) => self.run_constant(f).unwrap_or(Value::Unknown),
                None => Value::Unknown,
            },
        }
    }

    /// The definition of a constant rustc lifted out of the function printed as `owner`.
    ///
    /// The definition stands under the function's own name, and a use of it under the
    /// name a call would have: `<Self as Tr>::m::promoted[0]` is `Tr::m::promoted[0]`.
    fn promoted(&self, owner: &str, number: &str) -> Option<Definition<'a>> {
        let env = self.env;
        let (body, bindings) = match env.resolve(&self.cx.layouts, owner) {
            Resolved::Body(i, bound) => (i, bound),
            Resolved::Unsure(_) => return None,
            // In a trait's own body the type is still `Self`.
            Resolved::Elsewhere => match env.provided(&self.cx.layouts, owner) {
                Some(i) => (i, Bindings::new()),
                None => {
                    let item = env.loose_const(&format!("{owner}::{number}"))?;
                    return Some(Definition {
                        item,
                        bindings: Bindings::new(),
                        consts: Vec::new(),
                    });
                }
            },
        };
        let name = format!("{}::{number}", env.prog.fns[body].name);
        let consts = env.const_params(body);
        Some(Definition { item: env.loose_const(&name)?, bindings, consts })
    }

    /// Evaluate a constant's body. rustc has done so already, so it has one way
    /// through and no panic on it; a body that seems to have more is not understood.
    fn run_constant(&mut self, f: &'a MirFn) -> Option<Value> {
        let entry = f.blocks.first()?.id;
        let frame = self.frame(f, 0);
        let (mut region, report) = self.aside(|m| {
            let mut region = Region::body(entry, State::new(smt::truth(true), Memory::default()));
            m.run(&frame, &mut region);
            region
        });
        if !report.is_proved() || region.returned.len() != 1 {
            return None;
        }
        let mem = region.returned.pop()?.mem;
        let value = mem.read(&self.cx, &frame.local(0));
        Some(self.outlive(&value, &mem, &mut BTreeMap::new()))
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
                        let held = mem.read(&self.cx, &Loc::slot(loc.slot));
                        let held = self.outlive(&held, mem, moved);
                        let slot = self.cx.outside(held);
                        moved.insert(loc.slot, slot);
                        slot
                    }
                };
                Value::Ref(Target::At(Loc { slot, path: loc.path.clone() }))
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
                if let Contents::Base { writes, .. } = Rc::make_mut(&mut s.contents) {
                    for (_, v) in writes.iter_mut() {
                        *v = self.outlive(v, mem, moved);
                    }
                }
                Value::Seq(s)
            }
            Value::Boxed(v) => Value::Boxed(Box::new(self.outlive(v, mem, moved))),
            Value::Word(v, int) => {
                Value::Word(constant(*v).map_or(*v, |k| smt::word(k, int.width())), *int)
            }
            Value::Bool(p) => Value::Bool(smt::evaluate_pred(*p, |_| None).map_or(*p, smt::truth)),
            v => v.clone(),
        }
    }

    /// The name to report for a function that panicked.
    pub(crate) fn short_name(name: &str) -> &str {
        tail(type_head(name))
    }
}
