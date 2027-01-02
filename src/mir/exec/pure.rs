//! Running a function of the crate for a contract that calls it.
//!
//! `ensures: ret.is_valid()` asks what `is_valid` returns. Its body is run like any other,
//! from the memory the clause is read in and on every path, and the value is the one of
//! whichever path is taken. What the function writes is forgotten: a clause changes
//! nothing. Where it would panic, the clause means nothing, so the contract owes that it
//! does not.
//!
//! The closures of an iterator with any number of items are run like this as well.

use crate::mir::contract::ByBound;
use crate::mir::exec::call::TOO_DEEP;
use crate::mir::exec::callee::Resolved;
use crate::mir::exec::layout::{Shape, type_name};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::root::{Promises, Root};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Index, Loc, Slot, Target, Value};
use crate::mir::parse::path::type_head;
use crate::mir::parse::{MirFn, Ty};
use crate::smt::{self, Pred};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

/// What a function gives for some arguments.
#[derive(Clone, Debug)]
pub(crate) struct Answer {
    pub(crate) value: Value,
    /// When it panics instead, and with what message.
    pub(crate) panics: Vec<(Pred, String)>,
    /// When it is not known whether it does something undefined, and what. Only a clause has to do
    /// with it, which can show that this is not so where it stands.
    pub(crate) unclear: Vec<(Pred, String)>,
    /// True of the arguments whatever they are.
    fact: Pred,
}

/// What a formula runs.
#[derive(Clone)]
pub(super) enum Code<'a> {
    Body(&'a MirFn),
    /// A function of the library, by its path, and the type of what it gives where that is known.
    Library(Rc<str>, Ty),
}

impl Code<'_> {
    fn is(&self, other: &Code<'_>) -> bool {
        match (self, other) {
            (Code::Body(f), Code::Body(g)) => std::ptr::eq(*f, *g),
            (Code::Library(f, t), Code::Library(g, u)) => f == g && t == u,
            _ => false,
        }
    }
}

/// An answer, and what was asked.
pub(super) struct Asked<'a> {
    code: Code<'a>,
    args: Vec<Value>,
    mem: Memory,
    through: bool,
    answer: Answer,
    /// The elements that were read for it. Who asks again reads them too.
    reads: Vec<(u32, Index)>,
}

/// How many blocks a call in a contract may run.
const MAX_BLOCKS: usize = 2000;
/// How many answers are remembered. A clause is read several times.
const REMEMBERED: usize = 64;

/// Which function of the crate a contract means by a name.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Meant<'t> {
    Path,
    /// The method of a value of this type.
    MethodOf(&'t Ty, Option<usize>),
    /// The method that this type has by a trait.
    OfATrait(&'t Ty, &'t ByBound),
}

impl<'a> Symbols<'a> {
    /// The body behind a function that a contract names, or behind a method of a type.
    pub(crate) fn function(&self, name: &str, of: Meant<'_>) -> Result<&'a MirFn, String> {
        let other = || format!("a contract cannot call `{name}`");
        let (env, _) = self.code.ok_or_else(other)?;
        let found = match of {
            Meant::Path => env.resolve(&self.layouts, name),
            Meant::MethodOf(ty, from) => env.method(&self.layouts, ty, name, from),
            Meant::OfATrait(ty, a) => {
                env.trait_method(&self.layouts, ty, a.of, a.args.as_deref(), name)
            }
        };
        match found {
            Resolved::Body(i, bound) => Ok(env.instance(i, bound)),
            Resolved::Unsure(why) => Err(format!("`{name}` {why}")),
            Resolved::Elsewhere => Err(other()),
        }
    }

    /// The types of a function's parameters.
    pub(crate) fn parameters(&self, f: &MirFn) -> Vec<Ty> {
        let ty = |l| f.ty_of(l).cloned().unwrap_or(Ty::Other("?".into()));
        f.arg_locals.iter().map(|l| ty(*l)).collect()
    }

    /// Whether a type can have a method of this name by a trait that the crate implements.
    pub(crate) fn may_have(&self, ty: &Ty, method: &str) -> bool {
        self.code.is_some_and(|(env, _)| env.may_have(&self.layouts, ty, method))
    }

    /// Whether a type of the crate can have a `PartialEq` that somebody wrote.
    pub(crate) fn compares_itself(&self, name: &str) -> bool {
        self.does_itself(name, ("PartialEq", "eq"))
    }

    /// Whether a type of the crate can have an order that somebody wrote.
    pub(crate) fn orders_itself(&self, ty: &Ty) -> bool {
        let name = type_head(type_name(ty).unwrap_or_default());
        self.does_itself(name, ("PartialOrd", "partial_cmp"))
            || self.does_itself(name, ("Ord", "cmp"))
    }

    /// Whether a value of such a type comes before another one and whether it is level with it,
    /// where every way to ask that has one answer.
    pub(crate) fn level_itself(
        &self,
        ty: &Ty,
        a: &Value,
        b: &Value,
        mem: &Memory,
    ) -> Option<(Pred, Pred)> {
        let name = type_name(ty)?;
        if ["PartialOrd", "Ord"].iter().any(|tr| self.does_otherwise(name, tr)) {
            return None;
        }
        let method = |tr: &str, m: &str| {
            self.function(&format!("<{name} as std::cmp::{tr}>::{m}"), Meant::Path).ok()
        };
        let more =
            [("PartialOrd", &["lt", "le", "gt", "ge"][..]), ("Ord", &["max", "min", "clamp"])];
        if more.iter().any(|(tr, all)| all.iter().any(|m| method(tr, m).is_some())) {
            return None;
        }
        let told = |f: &'a MirFn| {
            let answer = self.answer(Code::Body(f), vec![a.clone(), b.clone()], mem, false).ok()?;
            answer.panics.is_empty().then(|| self.force(&answer.value))
        };
        let read = |v: &Value| match self.force(v) {
            Value::Enum(e) => Some((e.is(0)?, e.is(1)?)),
            _ => None,
        };
        let Value::Enum(some) = told(method("PartialOrd", "partial_cmp")?)? else { return None };
        if smt::truth_of(some.is(1)?) != Some(true) {
            return None;
        }
        let (less, equal) = read(some.payload.get(&1)?.first()?)?;
        match method("Ord", "cmp") {
            Some(f) => {
                let (l, e) = read(&told(f)?)?;
                let same = smt::and(smt::iff(less, l), smt::iff(equal, e));
                (smt::truth_of(same) == Some(true)).then_some((less, equal))
            }
            None if self.does_itself(type_head(name), ("Ord", "cmp")) => None,
            None => Some((less, equal)),
        }
    }

    /// `a == b` of a type whose `PartialEq` somebody may have written, by the code of it, and
    /// `None` for one that is compared part by part.
    pub(crate) fn equals_itself(
        &self,
        ty: &Ty,
        a: &Value,
        b: &Value,
        mem: &Memory,
    ) -> Result<Option<Pred>, String> {
        let name = type_name(ty).unwrap_or_default();
        if !self.compares_itself(type_head(name)) {
            return Ok(None);
        }
        let refuse = |why: &str| format!("`{name}` has a `PartialEq` of its own{why}");
        if self.does_otherwise(name, "PartialEq") {
            return Err(refuse(" for a pointer or for another type, so compare its parts"));
        }
        let method =
            |m: &str| self.function(&format!("<{name} as std::cmp::PartialEq>::{m}"), Meant::Path);
        let f = method("eq").map_err(|_| refuse(", so compare its parts"))?;
        // `!=` asks for that one.
        if method("ne").is_ok() {
            return Err(refuse(" with a `ne`, so compare its parts"));
        }
        let args = vec![a.clone(), b.clone()];
        let answer = self.answer(Code::Body(f), args, mem, false)?;
        // There may be nothing to compare, as in two `Option`s, and then nothing panics.
        if !answer.panics.is_empty() {
            return Err(refuse(" that can panic, so compare its parts"));
        }
        match self.force(&answer.value) {
            Value::Bool(p) => Ok(Some(p)),
            _ => Err(refuse(", and what it says is not known")),
        }
    }

    /// Whether what a trait of the library does for a type can be code that somebody wrote.
    pub(crate) fn does_itself(&self, name: &str, of: (&str, &str)) -> bool {
        // A tuple has no name.
        if name.is_empty() || name.starts_with("std::") {
            return false;
        }
        let ty = Ty::Other(name.to_string());
        self.code.is_none_or(|(env, _)| env.does_itself(&self.layouts, &ty, of))
    }

    /// The same, where that is not an `impl` of the type for itself.
    pub(crate) fn does_otherwise(&self, name: &str, tr: &str) -> bool {
        let ty = Ty::Other(type_head(name).to_string());
        self.code.is_none_or(|(env, _)| env.does_it_otherwise(&self.layouts, &ty, tr))
    }

    /// Whether a type is `Copy`, as far as that is known.
    pub(crate) fn is_copy(&self, ty: &Ty) -> bool {
        let says_so = |name: &str| self.code.is_some_and(|(env, _)| env.copies_itself(name));
        self.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| match s {
            Shape::Record(def) => def.name.is_empty() || !def.is_std() && says_so(&def.name),
            Shape::Enum(def) => def.is_std() || says_so(&def.name),
            Shape::Pointer { mutable, .. } => !mutable,
            Shape::Int(_) | Shape::Float(_) | Shape::Bool | Shape::Array(..) => true,
            _ => false,
        })
    }

    /// The first type in values of this one whose clone may be another value.
    pub(crate) fn clones_itself(&self, ty: &Ty, method: &str) -> Option<String> {
        let found = RefCell::new(None);
        let same = |s: &Shape| {
            let name = match s {
                Shape::Record(def) if !def.name.is_empty() && !def.is_std() => &def.name,
                Shape::Enum(def) if !def.is_std() => &def.name,
                Shape::Opaque(name) => name,
                _ => return true,
            };
            let itself = matches!(s, Shape::Opaque(_))
                || self.does_itself(name, ("Clone", "clone"))
                || (method == "to_owned" && self.does_itself(name, ("ToOwned", method)));
            if itself {
                found.replace(Some(name.clone()));
            }
            !itself
        };
        self.layouts.holds_only(ty, &mut BTreeSet::new(), &same);
        found.into_inner()
    }

    /// A pointer to a type, or to any where it is not known, that can have such a method.
    pub(crate) fn pointer_with(&self, to: Option<&Ty>, method: &str) -> Option<String> {
        let (env, _) = self.code?;
        let Some(to) = to else { return env.any_pointer_with(method) };
        let lent = |to: &Ty, mutable| Ty::Ref { to: Box::new(to.clone()), mutable };
        let boxed = Ty::Other(format!("Box<{}>", to.label()));
        let shared = lent(to, false);
        let all = [lent(&shared, false), lent(&boxed, false), lent(to, true), boxed, shared];
        all.iter().rev().find(|ty| env.may_have(&self.layouts, ty, method)).map(Ty::label)
    }

    /// A value as an argument of a type, behind a reference where the type is one.
    fn passed(&self, v: Value, ty: &Ty, mem: &Memory) -> Value {
        let v = self.force(&v);
        match (self.layouts.shape(ty), v) {
            (Shape::Pointer { to, .. }, Value::Ref(at)) => match self.layouts.shape(&to) {
                // One reference stands for any number of them in a clause.
                Shape::Pointer { .. } => self.passed(mem.read_target(self, &at), ty, mem),
                _ => Value::Ref(at),
            },
            (Shape::Pointer { to, .. }, v) => {
                let v = self.passed(v, &to, mem);
                Value::Ref(Target::At(Loc::slot(self.outside(v))))
            }
            (_, Value::Ref(at)) => self.passed(mem.read_target(self, &at), ty, mem),
            (_, v) => v,
        }
    }

    /// What a function gives for some arguments. A reference that it returns is followed, as
    /// everywhere in a clause.
    pub(crate) fn run(
        &self,
        f: &'a MirFn,
        args: Vec<Value>,
        mem: &Memory,
    ) -> Result<Answer, String> {
        self.ask_for(Code::Body(f), args, mem, true)
            .map_err(|why| format!("`{}` cannot be used in a contract: {why}", short(&f.name)))
    }

    /// What a function of the library gives, by its path, for arguments of these types.
    pub(crate) fn run_library(
        &self,
        name: &str,
        args: Vec<(Value, Ty)>,
        ret: Ty,
        mem: &Memory,
    ) -> Result<Answer, String> {
        let args = args.into_iter().map(|(v, ty)| self.passed(v, &ty, mem)).collect();
        self.answer(Code::Library(name.into(), ret), args, mem, true)
            .map_err(|why| format!("`{}` cannot be used in a contract: {why}", short(name)))
    }

    /// What a closure or a function gives that changes nothing.
    pub(crate) fn apply(
        &self,
        f: &Value,
        mut args: Vec<Value>,
        mem: &Memory,
    ) -> Result<Answer, String> {
        let mut f = self.force(f);
        while let Value::Ref(at) = &f {
            f = self.force(&mem.read_target(self, at));
        }
        let code = self.code_of(&f)?;
        if matches!(f, Value::Closure(..)) {
            args.insert(0, f);
        }
        self.answer(code, args, mem, false)
    }

    /// The same for a contract that calls a variable.
    pub(crate) fn run_value(
        &self,
        f: &Value,
        mut args: Vec<Value>,
        mem: &Memory,
    ) -> Result<Answer, String> {
        let code = self.code_of(f)?;
        if matches!(f, Value::Closure(..)) {
            args.insert(0, f.clone());
        }
        self.ask_for(code, args, mem, true)
            .map_err(|why| format!("this closure cannot be used in a contract: {why}"))
    }

    /// The types of what a closure or a function takes, where that is known.
    pub(crate) fn taken_by(&self, f: &Value) -> Option<Vec<Ty>> {
        let Code::Body(body) = self.code_of(f).ok()? else { return None };
        // A closure takes itself first.
        let own = usize::from(matches!(f, Value::Closure(..)));
        Some(self.parameters(body).split_off(own))
    }

    /// What is run where a closure or a function is called.
    fn code_of(&self, f: &Value) -> Result<Code<'a>, String> {
        match f {
            Value::Fn(name) => match self.function(name, Meant::Path) {
                Ok(f) => Ok(Code::Body(f)),
                Err(why) => {
                    let (env, _) = self.code.ok_or("there is no code")?;
                    let Resolved::Elsewhere = env.resolve(&self.layouts, name) else {
                        return Err(why);
                    };
                    Ok(Code::Library(name.clone(), Ty::Other("?".into())))
                }
            },
            Value::Closure(ty, _) => {
                let (env, _) = self.code.ok_or("there is no code")?;
                Ok(Code::Body(env.closure_body(ty)?))
            }
            _ => Err("a call through a value that is not known".into()),
        }
    }

    fn answer(
        &self,
        code: Code<'a>,
        args: Vec<Value>,
        mem: &Memory,
        through: bool,
    ) -> Result<Answer, String> {
        let answer = self.ask_for(code, args, mem, through)?;
        match answer.unclear.first() {
            Some((_, why)) => Err(why.clone()),
            None => Ok(answer),
        }
    }

    fn ask_for(
        &self,
        code: Code<'a>,
        args: Vec<Value>,
        mem: &Memory,
        through: bool,
    ) -> Result<Answer, String> {
        let known = self.answers.borrow().iter().find_map(|a| {
            let same =
                !self.stays.get() && a.code.is(&code) && a.args == args && a.through == through;
            let same = same && a.mem.is(mem);
            same.then(|| (a.answer.clone(), a.reads.clone()))
        });
        let answer = match known {
            Some((a, reads)) => {
                let mut quantifiers = self.quantifiers.borrow_mut();
                reads.into_iter().for_each(|(origin, at)| quantifiers.note_read(origin, at));
                a
            }
            None => {
                // A closure can call the function that it is in, which goes over something with
                // the same closure again.
                if self.being_asked.borrow().iter().any(|c| c.is(&code)) {
                    return Err(format!("{TOO_DEEP} in a closure that calls itself"));
                }
                self.being_asked.borrow_mut().push(code.clone());
                let outer = self.take_facts();
                let (answer, reads) =
                    self.watch(|| self.run_anew(&code, args.clone(), mem, through));
                self.take_facts();
                self.being_asked.borrow_mut().pop();
                outer.into_iter().for_each(|p| self.assume(p));
                let answer = answer?;
                let mut all = self.answers.borrow_mut();
                if all.len() == REMEMBERED {
                    all.remove(0);
                }
                let mem = mem.clone();
                all.push(Asked { code, args, mem, through, answer: answer.clone(), reads });
                answer
            }
        };
        self.assume(answer.fact);
        Ok(answer)
    }

    fn run_anew(
        &self,
        code: &Code<'a>,
        mut args: Vec<Value>,
        mem: &Memory,
        through: bool,
    ) -> Result<Answer, String> {
        let (env, overflow_checks) = self.code.expect("it has the function");
        let mut f = None;
        if let Code::Body(body) = *code {
            let tys = self.parameters(body);
            if tys.len() != args.len() {
                return Err(format!("it takes {} values", tys.len()));
            }
            // A closure gets itself as `&mut` wherever it could write something.
            if through && tys.iter().any(|t| matches!(t, Ty::Ref { mutable: true, .. })) {
                return Err("it takes a `&mut`".into());
            }
            args = args.into_iter().zip(&tys).map(|(v, ty)| self.passed(v, ty, mem)).collect();
            f = Some(body);
        }
        let root = Root::new(f, Promises::default(), mem.clone());
        let mut m = Machine::new(env, self, root, None, overflow_checks);
        m.block_budget = MAX_BLOCKS;
        m.exact = true;
        m.owed = Some(Vec::new());
        m.unclear = Some(Vec::new());
        let st = State::new(smt::truth(true), mem.clone());
        let cells = self.how_many_cells();
        let returned = match code {
            Code::Body(f) => m.run_function(f, args, st, 0)?,
            Code::Library(name, ret) => {
                m.invoke(st, Value::Fn(name.clone()), args.into(), ret.clone(), 0)?
            }
        };
        if let Some(why) = m.report.unknown_paths.first() {
            return Err(why.why.clone());
        }
        let panics = m.owed.take().unwrap_or_default();
        let writes = |(st, _): &(State, Value)| {
            let wrote = st.mem.changes_since(self, mem, Some(cells));
            let in_a_cell = wrote.iter().any(|loc| matches!(loc.slot, Slot::Cell(_)));
            !st.mem.is_shaken_like(mem) || in_a_cell || !through && !wrote.is_empty()
        };
        if returned.iter().any(writes) {
            return Err("it writes something".into());
        }
        // One of these happens for every input, so together they say what the steps relied
        // on and nothing about which happened.
        let ends = returned.iter().map(|(st, _)| st.path).chain(panics.iter().map(|(p, _)| *p));
        let fact = smt::any(&ends.collect::<Vec<_>>());
        let mut value: Option<Value> = None;
        for (st, v) in returned.iter().rev() {
            let mut v = self.force(v);
            while let (true, Value::Ref(at)) = (through, &v) {
                v = self.force(&st.mem.read_target(self, at));
            }
            value = Some(match value {
                None => v,
                Some(rest) => self.select(st.path, &v, &rest),
            });
        }
        let value = value.ok_or("it never returns")?;
        if value == Value::Unknown {
            return Err("its value is not known".into());
        }
        let unclear = m.unclear.take().unwrap_or_default();
        Ok(Answer { value, panics, unclear, fact })
    }
}

fn short(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}
