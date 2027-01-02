//! Calls: by running the callee, by a model of it, or by what its contract promises.

use crate::mir::contract::{Clause, Words};
use crate::mir::exec::attempts::Depth;
use crate::mir::exec::below::{Below, is_large};
use crate::mir::exec::budget::DEFAULT_INLINE_DEPTH;
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::closed::Written;
use crate::mir::exec::closures::moves_only;
use crate::mir::exec::induction::{About, Size, own_calls};
use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::obligation::{Divergence, ObligationKind};
use crate::mir::exec::root::{Names, Promises, Whose};
use crate::mir::exec::span::Keeps;
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::steps::{number, plus};
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::untouched::{self, Fields};
use crate::mir::exec::value::{Loc, Maker, Owner, Step, Target, Value};
use crate::mir::link::{Bindings, library};
use crate::mir::parse::path::{split_as, split_last, type_head};
use crate::mir::parse::{Callee, MirFn, Operand, Place, Ty};
use crate::mir::spec::FnContract;
use crate::mir::spec::krate::SourceFn;
use crate::smt::{self, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

/// How deep calls are run, and in how many of its own a function is with an input of a known size.
const MAX_CALLS: u32 = 32;

/// Why a function was not followed further into its own calls.
pub(super) const TOO_DEEP: &str = "call depth limit reached";

/// In how many calls of its own a function is that calls itself in one place, where fewer did not
/// do. One that takes a digit or a bit from a number is in 65 at most.
const MAX_OWN_CALLS: u32 = 72;

/// The same where each call can make several, so that there are too many of them with more.
const FEW_OWN_CALLS: u32 = 3;

/// How many references and boxes there can be around a function that is called.
const MAX_AROUND: u32 = 8;

/// Why the contract of a function that is called holds.
enum Why {
    /// Nobody can look at its body.
    Said,
    /// It was verified.
    Shown,
    /// It is the function that is verified, which was given something with this size.
    ByInduction(Size),
}

/// The states a call can return in, each with what it returned.
pub(crate) type Returns = Vec<(State, Value)>;

/// A call about to be made.
#[derive(Clone, Debug)]
pub(crate) struct Call {
    /// The callee, as the dump prints it.
    pub(crate) name: String,
    pub(crate) args: Vec<Value>,
    /// The type of the place the result goes to.
    pub(crate) ret: Ty,
    /// How many calls deep the caller is.
    pub(crate) depth: u32,
    /// The types of the arguments, where they are known.
    pub(crate) tys: Vec<Ty>,
}

/// What is passed on to a function value, with the type of each where it is known.
#[derive(Clone, Debug)]
pub(crate) struct Passed {
    pub(crate) args: Vec<Value>,
    pub(crate) tys: Vec<Ty>,
}

impl From<Vec<Value>> for Passed {
    fn from(args: Vec<Value>) -> Passed {
        let ty = |v: &Value| match v {
            Value::Word(_, int) => int.ty(),
            Value::Bool(_) => Ty::Bool,
            Value::Float(f) => f.real.ty(),
            Value::Lazy(l) => l.ty.clone(),
            _ => Ty::Other("?".into()),
        };
        Passed { tys: args.iter().map(ty).collect(), args }
    }
}

impl<'a> Machine<'_, 'a> {
    pub(crate) fn call(
        &mut self,
        frame: &Frame<'a>,
        mut st: State,
        callee: &Callee,
        args: &[Operand],
        dest: &Place,
    ) -> Result<Returns, Stuck> {
        let ret = self.place_ty(frame, dest).unwrap_or(Ty::Other("?".into()));
        let ty = |a: &Operand| self.operand_ty(frame, a).unwrap_or(Ty::Other("?".into()));
        let tys: Vec<Ty> = args.iter().map(ty).collect();
        let args: Vec<Value> = args.iter().map(|a| self.passed(frame, &mut st, a)).collect();
        self.as_compiled(&mut st);
        st.absorb(self.cx);
        match callee {
            Callee::Indirect(p) => {
                let f = self.read_place(frame, &st, p);
                self.invoke(st, f, Passed { args, tys }, ret, frame.depth)
            }
            // A constant that is a pointer to a function.
            Callee::Name(name) if name.starts_with("const ") => {
                let f = self.named_constant(&name["const ".len()..]);
                self.as_compiled(&mut st);
                st.absorb(self.cx);
                self.invoke(st, f, Passed { args, tys }, ret, frame.depth)
            }
            Callee::Name(name) => {
                if let Some(some) = self.up_to(frame, name, &args) {
                    return Ok(vec![(st, some)]);
                }
                let call = Call { name: name.clone(), args, ret, depth: frame.depth, tys };
                // What the library calls it calls for the function that called it.
                let careful = match library::has(frame.f) {
                    true => self.careful,
                    false => self.mode.keeps && self.env.is_careful(frame.f),
                };
                let outer = std::mem::replace(&mut self.careful, careful);
                let done = self.dispatch(st, &call);
                self.careful = outer;
                done
            }
        }
    }

    /// Make a call by name.
    pub(crate) fn dispatch(&mut self, st: State, c: &Call) -> Result<Returns, Stuck> {
        if !self.cx.lets_loose {
            return self.dispatched(st, c);
        }
        let around = self.cx.source.take();
        let mut done = self.dispatched(st, c);
        if let Ok([(st, _)]) = done.as_deref() {
            self.cx.has_written(&st.mem);
        }
        self.cx.source.set(around);
        for (st, v) in done.iter_mut().flatten() {
            *v = self.by_elements(st, v, Some(&c.ret));
        }
        done
    }

    fn dispatched(&mut self, st: State, c: &Call) -> Result<Returns, Stuck> {
        if let Some(c) = self.of_what_is_behind(c) {
            return self.dispatched(st, &c);
        }
        if let Some(done) = self.recursive_call(&st, c) {
            return done;
        }
        if self.env.is_constructor(&c.name) {
            if let Some(v) = self.construct(&c.name, c.args.clone(), Some(&c.ret)) {
                return Ok(vec![(st, v)]);
            }
        }
        match self.env.resolve(&self.cx.layouts, &c.name) {
            Resolved::Body(i, bound) => {
                let f = self.env.instance(i, bound.clone());
                self.gives(&st, i, f, &c.args);
                if let Some(done) = self.known_call(&st, c, (i, bound), f) {
                    return done;
                }
                return self.run_function(f, c.args.clone(), st, c.depth);
            }
            Resolved::Unsure(why) => {
                return Err(format!("`{}` {why}, so what runs is not known", c.name));
            }
            Resolved::Elsewhere => {}
        }
        // `Some` as a function. The dump has the ones of the crate itself with a body.
        if type_head(split_last(&c.name).1).starts_with(|c: char| c.is_ascii_uppercase()) {
            if let Some(v) = self.construct(&c.name, c.args.clone(), Some(&c.ret)) {
                return Ok(vec![(st, v)]);
            }
        }
        let (mut st, mut args) = (st, c.args.clone());
        self.begins_to_look_away(&mut st, &mut args, (&c.tys, &c.ret));
        if !moves_only(&c.name) && self.cx.reaches_code(&st.mem, &args, &c.tys) {
            self.may_be_kept(&mut st, &args, &c.tys);
        }
        let c = &Call { args, ..c.clone() };
        let declared = self.env.declared(&self.cx.layouts, &c.name);
        if declared.is_none_or(|f| f.contract.is_none()) {
            if let Some(done) = self.call_brought(&st, c, true) {
                return done;
            }
        }
        let known = self.with_code(c);
        let before = self.spent.len();
        let modelled = self.counted_model(st.clone(), &known);
        let mut why_not = None;
        if !matches!(modelled, Some(Ok(_))) {
            match self.run_of_library(&st, &known) {
                Some(Ok(done)) => return Ok(done),
                Some(Err(why)) => why_not = Some(why),
                None => {}
            }
            if let Some(done) = self.compared_by_others(&st, &known) {
                self.spent.truncate(before);
                return done;
            }
        }
        if let Some(done) = modelled {
            let spent = self.spent.split_off(before);
            let mut done = done.map_err(|why| self.asks_another(&known).unwrap_or(why))?;
            self.takes_for_thrown(&st, &known, &mut done, &spent);
            return self.lets_go(&known, done, &spent);
        }
        self.spent.truncate(before);
        if self.owed.is_some() {
            return Err(format!("it calls `{}`, whose body is not here", c.name));
        }
        if let Some(done) = self.table_function(&st, c) {
            return done;
        }
        if let Some(done) = self.unfollowed_function(&st, c) {
            return done;
        }
        if let Some(done) = self.over_parts(&st, c) {
            return done;
        }
        match declared.and_then(|f| Some((f, f.contract.as_ref()?))) {
            Some((f, contract)) => self.call_by_contract(st, c, f, contract),
            None => match self.call_brought(&st, c, false) {
                Some(done) => done,
                None if self.careful && declared.is_none() => self.call_outside(st, c),
                None => Err((self.asks_another(c).or(why_not))
                    .unwrap_or_else(|| format!("call to unmodelled function `{}`", c.name))),
            },
        }
    }

    /// A method of a `dyn Tr` as the one of the type that the value has, where that is known.
    fn of_what_is_behind(&self, c: &Call) -> Option<Call> {
        if !c.name.starts_with("<dyn ")
            || !self.cx.layouts.is_of_what_is_behind(&CalleeName::parse(&c.name))
        {
            return None;
        }
        let (of, method) = split_last(&c.name);
        let (_, tr) = split_as(of.strip_prefix('<')?.strip_suffix('>')?);
        let Value::Ref(at) = self.cx.force(c.args.first()?) else { return None };
        let ty = self.cx.what_is_behind(&at)?;
        let name = format!("<{} as {}>::{}", ty_label(&ty), tr?, method);
        let mut c = Call { name, ..c.clone() };
        if let Some(Ty::Ref { to, .. }) = c.tys.first_mut() {
            **to = ty;
        }
        Some(c)
    }

    /// Run a function's body from a call `depth` calls deep.
    pub(crate) fn run_function(
        &mut self,
        f: &'a MirFn,
        args: Vec<Value>,
        st: State,
        depth: u32,
    ) -> Result<Returns, Stuck> {
        let is_it = |n: &&u32| self.frames.get(n).is_some_and(|g| std::ptr::eq(*g, f));
        let around = self.active.iter().filter(is_it).count();
        let into_itself = self.mode.into_itself;
        let is_a_chain = into_itself == Depth::Many && around > 0 && own_calls(self.env, f) == 1;
        let most = match self.mode.size {
            _ if is_a_chain => MAX_OWN_CALLS,
            None if into_itself == Depth::Few => FEW_OWN_CALLS,
            Some(_) => MAX_CALLS,
            None => DEFAULT_INLINE_DEPTH,
        };
        if depth >= MAX_CALLS && !is_a_chain || around >= most as usize {
            return Err(format!("{TOO_DEEP} at `{}`", f.name));
        }
        let mut st = st;
        self.enters_body(&st, f);
        self.takes(&mut st, smt::word(1, 64));
        self.run_body(f, args, st, depth + 1)
    }

    /// Call a function value or a closure, with arguments of these types.
    pub(crate) fn invoke(
        &mut self,
        st: State,
        f: Value,
        Passed { mut args, tys }: Passed,
        ret: Ty,
        depth: u32,
    ) -> Result<Returns, Stuck> {
        // `call_mut` passes the closure by reference, and what it captured by value
        // lives there between calls.
        let (mut at, mut held) = (None, self.cx.force(&f));
        for _ in 0..MAX_AROUND {
            held = self.cx.force(&match held {
                Value::Ref(to) => {
                    let there = st.mem.read_target(self.cx, &to);
                    at = Some(to);
                    there
                }
                // Calling a `Box<dyn Fn()>` calls what is in it.
                Value::Boxed(inner) => {
                    at = at.map(|at| at.step(Step::Unbox));
                    Rc::unwrap_or_clone(inner)
                }
                _ => break,
            });
        }
        match held {
            Value::Fn(name) => {
                self.dispatch(st, &Call { name: name.to_string(), args, ret, depth, tys })
            }
            Value::Closure(ref ty, _) => {
                let body = self.env.closure_body(ty)?;
                if !body.ty_of(body.arg_locals[0]).is_some_and(Ty::is_ref) {
                    args.insert(0, held);
                    return self.run_function(body, args, st, depth);
                }
                if let Some(at) = at {
                    args.insert(0, Value::Ref(at));
                    return self.run_function(body, args, st, depth);
                }
                // It is in no place where the next call would look for what this one leaves.
                let at = Target::At(Loc::slot(self.cx.outside(held.clone())));
                args.insert(0, Value::Ref(at.clone()));
                let done = self.run_function(body, args, st, depth)?;
                match done.iter().all(|(st, _)| st.mem.read_target(self.cx, &at) == held) {
                    true => Ok(done),
                    false => Err(format!("`{ty}` changes what it holds, and is called again")),
                }
            }
            _ => match self.given_code(&st, &f).filter(|_| self.owed.is_none()) {
                Some(name) => self.visit_function(st, &name, &args, &tys, &ret),
                None => Err("indirect call through a value that is not known".into()),
            },
        }
    }

    /// A call that never returns: reaching it is the failure.
    pub(crate) fn diverging_call(
        &mut self,
        frame: &Frame<'a>,
        st: State,
        callee: &Callee,
        args: &[Operand],
    ) -> Result<(), Stuck> {
        let name = match callee {
            Callee::Name(n) => n.clone(),
            Callee::Indirect(_) => "an indirect call".into(),
        };
        let kind = Divergence::of(&name);
        let message = self.panic_message(frame, &st, &name, args);
        let panics = kind == Divergence::Panic;
        if let Some(owed) = &mut self.owed {
            match panics {
                true => self.tells_of(st.path, message),
                false => owed.push((st.path, message)),
            }
            return Ok(());
        }
        if self.mode.keeps {
            self.seen_after_a_panic(&st, st.path);
            return Ok(());
        }
        let unsaid =
            if panics { self.unsaid_on(st.path, st.path, &message) } else { Some(st.path) };
        let Some(path) = unsaid else { return Ok(()) };
        let verdict = self.whatever_the_layout(path, path, |m, path| m.find(path));
        self.oblige(ObligationKind::DivergingCall { kind, message }, verdict);
        Ok(())
    }

    /// Answer the function's call to itself by its own contract.
    ///
    /// This is induction on the `decreases:` measure: the contract may be assumed of
    /// the inner call because the measure is smaller there. Without a measure the
    /// call is run like any other, and so it is where it is asked what one input does.
    fn recursive_call(&mut self, st: &State, c: &Call) -> Option<Result<Returns, Stuck>> {
        let measure = self.root.measure.clone()?;
        // One that a contract makes is run.
        let is_run = self.mode.size.is_some() || self.owed.is_some() || self.exact;
        if self.root.promises.ensures.is_empty() || is_run {
            return None;
        }
        let f = self.root.f?;
        match self.env.resolve(&self.cx.layouts, &c.name) {
            Resolved::Body(i, b) if std::ptr::eq(self.env.instance(i, b.clone()), f) => {}
            _ => return None,
        }
        if c.args.len() != f.arg_locals.len() {
            return Some(Err(format!("`{}` is called with too few arguments", c.name)));
        }
        // The contract's names for the parameters are the ones it was read with.
        let mut params = Vec::new();
        for (name, passed) in self.root.param_names.iter().zip(&f.arg_locals) {
            let ty = f.ty_of(*passed).cloned().unwrap_or(Ty::Other("?".into()));
            params.push((name.clone(), ty));
        }
        let promises = self.root.promises.clone();
        let words = self.root.words.clone();
        Some(self.assume_contract(
            st.clone(),
            c,
            (&promises, Some(f)),
            &words,
            &params,
            Why::ByInduction(measure),
        ))
    }

    /// Answer a call to a function that calls itself by what was shown of it, or ask about it
    /// when it does. What is true for whatever its types are is asked first.
    fn known_call(
        &mut self,
        st: &State,
        c: &Call,
        (body, bindings): (usize, Bindings),
        f: &'a MirFn,
    ) -> Option<Result<Returns, Stuck>> {
        let is_it = |g: &MirFn| std::ptr::eq(g, f);
        let is_asked = self.mode.size.is_none() && self.owed.is_none() && !self.exact;
        if !is_asked || self.root.f.is_some_and(is_it) {
            return None;
        }
        let is_active = self.active.iter().any(|n| self.frames.get(n).is_some_and(|g| is_it(g)));
        let is_a_part = !is_active && self.mode.by_parts && self.is_a_part(body);
        let timed = st.mem.steps().is_some();
        let any = About { body, with: Bindings::new(), timed };
        let these = self.are_known(&bindings).then(|| About { with: bindings, ..any.clone() });
        for of in [Some(any), these].into_iter().flatten() {
            match self.root.facts.as_ref()?.get(&of) {
                Some(Some(fact)) => {
                    let fact = Arc::clone(fact);
                    let source = self.env.source(body)?;
                    let answer = |m: &mut Self| {
                        m.enters_body(st, f);
                        m.promised(st.clone(), c, f, source, &fact.contract)
                    };
                    let done = match is_a_part {
                        // One that can also be run.
                        true => Ok(self.attempt(answer).ok()?),
                        false => answer(self),
                    };
                    self.report.relied.extend(fact.relied.iter().cloned());
                    self.report.may_panic.extend(fact.may_panic.iter().cloned());
                    self.report.may_not_end.extend(&fact.may_not_end);
                    return Some(done);
                }
                Some(None) => {}
                None => {
                    if !is_active && !is_a_part {
                        return None;
                    }
                    self.report.asks_about = Some(of);
                    self.halted = true;
                    return Some(Err(format!("what is known of `{}` is not said yet", f.name)));
                }
            }
        }
        None
    }

    /// Whether a function is one to be shown alone, and not by what is being shown right now.
    fn is_a_part(&self, body: usize) -> bool {
        let circle = Below::of(self.env, body).circle;
        let is_around =
            |f| self.env.number(f).map(|of| Below::of(self.env, of).circle) == Some(circle);
        is_large(self.env.at(body)) && !(circle.is_some() && self.root.f.is_some_and(is_around))
    }

    /// Whether these types are some, and none is a parameter of the function that is verified.
    fn are_known(&self, bindings: &Bindings) -> bool {
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        let is_one = |ty: &Ty| {
            let label = ty.label();
            let mut words = label.split(|c| !is_word(c));
            !label.contains('?') && !words.any(|w| self.cx.type_params.contains(w))
        };
        !bindings.is_empty() && bindings.values().all(is_one)
    }

    /// Answer a call to a function whose body is here by a contract that it was shown to keep.
    fn promised(
        &mut self,
        st: State,
        c: &Call,
        f: &MirFn,
        source: &SourceFn,
        contract: &FnContract,
    ) -> Result<Returns, Stuck> {
        let name = &c.name;
        let params = source.params.as_ref().filter(|p| p.len() == f.arg_locals.len());
        let params = params.ok_or_else(|| format!("the parameters of `{name}` were not read"))?;
        let ty = |l: &u32| f.ty_of(*l).cloned().unwrap_or(Ty::Other("?".into()));
        let params: Vec<(String, Ty)> = params
            .iter()
            .zip(&f.arg_locals)
            .enumerate()
            .map(|(i, (p, l))| (p.name.clone().unwrap_or(format!("argument {i}")), ty(l)))
            .collect();
        let mut promises = Promises::read(contract)
            .map_err(|e| format!("call to `{name}`: its contract has an {e}"))?;
        // It was shown to end.
        promises.decreases = None;
        let words = self.words_of_a_callee(&promises, &params, source)?;
        self.assume_contract(st, c, (&promises, Some(f)), &words, &params, Why::Shown)
    }

    fn words_of_a_callee(
        &mut self,
        promises: &Promises,
        params: &[(String, Ty)],
        f: &SourceFn,
    ) -> Result<Words, String> {
        let clauses: Vec<&Clause> = promises.requires.iter().chain(&promises.ensures).collect();
        let known: BTreeSet<String> = params
            .iter()
            .map(|(n, _)| n.clone())
            .chain(["ret".to_string(), "result".to_string()])
            .collect();
        self.words(&clauses, &known, Written::for_a_function(f), Whose::Another)
    }

    /// Answer a call to a function whose body is not here by its contract.
    fn call_by_contract(
        &mut self,
        st: State,
        c: &Call,
        f: &'a SourceFn,
        contract: &FnContract,
    ) -> Result<Returns, Stuck> {
        let name = &c.name;
        if let Some((line, text)) = contract.unknown.first() {
            return Err(format!("call to `{name}`: line {line} of its contract, `{text}`"));
        }
        self.enters(&st, f);
        let params = f.params.as_ref().filter(|p| p.len() == c.args.len()).ok_or_else(|| {
            format!(
                "call to `{name}`: the callee's parameters could not be read, so its contract \
                 cannot be bound to the call"
            )
        })?;
        // A pattern has no name for the contract to use, and needs none.
        let params: Vec<(String, Ty)> = params
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name.clone().unwrap_or(format!("argument {i}")), p.ty.clone()))
            .collect();
        let promises = Promises::read(contract)
            .map_err(|e| format!("call to `{name}`: the callee's contract has an {e}"))?;
        if promises.ensures.is_empty() {
            return Err(format!(
                "call to `{name}`: the callee has no `ensures`, so there is nothing to assume \
                 about its result and no body in the dump to execute"
            ));
        }
        if !promises.panics_if.is_empty() {
            self.report.may_panic.insert(format!("`{}`", self.env.specs.krate.label(f)));
        }
        let words = self.words_of_a_callee(&promises, &params, f)?;
        self.assume_contract(st, c, (&promises, None), &words, &params, Why::Said)
    }

    /// The fields that a body can change of the struct that an argument leads to. `None` where
    /// that can be all of it.
    fn changed_by(&self, f: &MirFn, arg: usize) -> Option<Fields> {
        let key = (std::ptr::from_ref(f), arg);
        if let Some(known) = self.changed.borrow().get(&key) {
            return known.clone();
        }
        let of = self.env.number(f).zip(f.arg_locals.get(arg));
        let changed =
            of.and_then(|(body, arg)| untouched::changed(self.env, &self.cx.layouts, body, *arg));
        self.changed.borrow_mut().insert(key, changed.clone());
        changed
    }

    /// A struct with some of its fields from `any` value of its type, and what was in these
    /// before, with their types.
    fn but_for(
        &self,
        changed: &Fields,
        old: &Value,
        any: &Value,
    ) -> Option<(Vec<(Value, Ty)>, Value)> {
        let (Value::Record(was, before), Value::Record(def, mut parts)) =
            (self.cx.force(old), self.cx.force(any))
        else {
            return None;
        };
        if was.name != def.name || before.len() != parts.len() || changed.len() >= parts.len() {
            return None;
        }
        let mut gone = Vec::new();
        for (i, (part, before)) in parts.iter_mut().zip(before).enumerate() {
            match changed.contains(&(i as u32)) {
                true => gone.push((before, def.fields.get(i)?.ty.clone())),
                false => *part = before,
            }
        }
        Some((gone, Value::Record(def, parts)))
    }

    /// Whether everything a callee can write through this type is what one `&mut` in
    /// front of it points at: `None` when it can reach more.
    fn writes_through(&self, ty: &Ty) -> Option<bool> {
        match self.cx.layouts.shape(ty) {
            Shape::Pointer { to, mutable: true, raw: false } => {
                self.only_shares(&to).then_some(true)
            }
            _ => self.only_shares(ty).then_some(false),
        }
    }

    fn only_shares(&self, ty: &Ty) -> bool {
        self.cx.layouts.only_shares(ty)
    }

    /// Whether an argument is a `&` that nothing known can be changed through.
    ///
    /// A type that is not known, such as a type parameter, can be written through a `&` of
    /// it if there is a cell in it. What is in a cell is not known any more after the call.
    fn only_read(&self, st: &State, arg: &Value, ty: &Ty) -> bool {
        let Shape::Pointer { to, mutable: false, .. } = self.cx.layouts.shape(ty) else {
            return false;
        };
        matches!(self.cx.force(arg), Value::Ref(at) if self.unchanging(st, &at, &to, 0))
    }

    fn unchanging(&self, st: &State, at: &Target, ty: &Ty, depth: usize) -> bool {
        if at.casts() > 0 || depth > 8 {
            return false;
        }
        let v = self.cx.force(&st.mem.read_target(self.cx, at));
        self.unchanging_value(st, &v, ty, depth)
    }

    fn unchanging_value(&self, st: &State, v: &Value, ty: &Ty, depth: usize) -> bool {
        match (self.cx.layouts.shape(ty), v) {
            (
                Shape::Opaque(_),
                Value::Unknown | Value::Brought(_) | Value::Owned(_, Owner::Own),
            ) => true,
            (Shape::Opaque(_), Value::Cell(_)) => {
                self.cx.layouts.cell(ty).is_some_and(|c| self.only_shares(&c.of))
            }
            // What stands behind a type parameter or a `dyn` can be known all the same.
            (Shape::Opaque(_) | Shape::Record(_), Value::Record(def, fields)) => fields
                .iter()
                .zip(&def.fields)
                .all(|(v, f)| self.unchanging_value(st, &self.cx.force(v), &f.ty, depth + 1)),
            (Shape::Pointer { to, raw: false, .. }, Value::Ref(at)) => {
                self.unchanging(st, at, &to, depth + 1)
            }
            (Shape::Opaque(_), _) => false,
            _ => self.owns_no_pointer(ty),
        }
    }

    fn owns_no_pointer(&self, ty: &Ty) -> bool {
        self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| {
            // An `IterMut` leads to what it goes over.
            !matches!(
                s,
                Shape::Pointer { .. } | Shape::Iter { mutable: true, .. } | Shape::Opaque(_)
            )
        })
    }

    /// Whether a call hands code on that this function was not given itself: in an argument, or
    /// with a type.
    fn gives_code_of_its_own(&self, st: &State, c: &Call, params: &[(String, Ty)]) -> bool {
        if self.counting(st).is_none() {
            return false;
        }
        let tys = params.iter().map(|(_, ty)| ty);
        let tys = tys.enumerate().map(|(i, ty)| c.tys.get(i).unwrap_or(ty));
        self.names_code_of_the_crate(&CalleeName::parse(&c.name))
            || c.args.iter().zip(tys).any(|(v, ty)| st.mem.is_ours(self.cx, v, ty))
    }

    /// Whether a function is called for a type whose methods can be code of the crate: it is asked
    /// of a type parameter how long they take, and here they are not what somebody brings.
    pub(super) fn names_code_of_the_crate(&self, path: &CalleeName) -> bool {
        let mut types = path.generics.iter().chain(&path.trait_args);
        types.any(|ty| self.has_code_of_the_crate(ty, 0))
    }

    /// The code that this function was given and gives to one that it calls, as a report names it.
    fn code_given_on(&self, st: &State, c: &Call) -> Vec<String> {
        let given = c.args.iter().filter_map(|v| self.given_code(st, v));
        let mut out: Vec<String> =
            given.map(|label| format!("`{}`", label.replace(GUESSED, ""))).collect();
        let path = CalleeName::parse(&c.name);
        let types = path.generics.iter().chain(&path.trait_args).map(Ty::referent);
        let types = types.filter(|ty| self.is_brought(ty));
        out.extend(types.map(|ty| format!("a method of `{}`", ty_label(ty))));
        out
    }

    /// Whether the code of a method came with a type, or with the value that it is called on.
    fn brings_it(&self, st: &State, c: &Call) -> bool {
        let of = CalleeName::parse(&c.name).self_ty;
        of.is_some_and(|ty| self.is_brought(ty.referent()))
            || c.args.first().is_some_and(|v| self.given_code(st, v).is_some())
    }

    /// Assume what a contract promises of a call, having shown what it asks for. What the `body`
    /// of the function leaves as it was is known besides, where there is one.
    fn assume_contract(
        &mut self,
        mut st: State,
        c: &Call,
        (promises, body): (&Promises, Option<&MirFn>),
        words: &Words,
        params: &[(String, Ty)],
        why: Why,
    ) -> Result<Returns, Stuck> {
        let mut args = c.args.clone();
        self.begins_to_look_away(&mut st, &mut args, (&c.tys, &c.ret));
        if !moves_only(&c.name) && self.cx.reaches_code(&st.mem, &args, &c.tys) {
            self.may_be_kept(&mut st, &args, &c.tys);
        }
        let c = &Call { args, ..c.clone() };
        let name = &c.name;
        let gives_code = self.gives_code_of_its_own(&st, c, params);
        let given = self.code_given_on(&st, c);
        let mut values = BTreeMap::new();
        let mut written = Vec::new();
        for (i, ((param, ty), arg)) in params.iter().zip(&c.args).enumerate() {
            let read = || self.only_read(&st, arg, ty).then_some(false);
            let mutable = self.writes_through(ty).or_else(read).ok_or_else(|| {
                format!(
                    "call to `{name}`: `{param}` can lead to more than it points at, and a \
                     contract does not say what is written through it"
                )
            })?;
            let arg = self.cx.force(arg);
            if arg == Value::Unknown {
                return Err(format!(
                    "call to `{name}`: argument `{param}` is not a modelled value, so the \
                     contract cannot be evaluated at the call site"
                ));
            }
            if let (true, Value::Ref(at)) = (mutable, &arg) {
                written.push((i, at.clone()));
            }
            values.insert(param.clone(), arg);
        }
        self.look_in_all(&mut st, &c.args);
        let none = BTreeMap::new();
        let mut says = promises.ensures.iter().filter(|c| c.expr.counts_steps());
        let taken = says.next().map(|_| self.cx.hidden(64));
        let names = |entry: Option<_>| {
            let steps = taken.filter(|_| entry.is_some());
            Names { values: &values, unclear: &none, words, entry, steps }
        };

        self.seen_after_a_panic(&st, st.path);
        self.passes_invariants(&st, &c.args, params)?;
        // One that was verified keeps every invariant, and by induction another call of the one
        // that is does.
        let by = if let Why::Said = why { Maker::ANYWHERE } else { Maker::KEEPER };
        let by = Maker { source: self.cx.source.get(), ..by };
        let measure = match why {
            Why::ByInduction(measure) => Some(measure),
            Why::Said | Why::Shown => None,
        };
        if !promises.requires.is_empty() {
            let (pre, needs) = self
                .holds(&promises.requires, names(None), &st.mem, None)
                .map_err(|e| format!("unreadable `requires` on the callee `{name}`: {e}"))?;
            st.absorb(self.cx);
            self.meaningful(st.path, &needs)?;
            let ask = |m: &Self, path| m.prove(path, pre.yes);
            let verdict = self.whatever_the_layout(st.path, smt::not(pre.yes), ask);
            let kind = match measure {
                Some(_) => ObligationKind::RecursivePrecondition,
                None => ObligationKind::CalleePrecondition,
            };
            self.oblige(kind, verdict);
            st.assume(pre.yes);
        }
        if let (Some(before), Some(clause)) = (&measure, &promises.decreases) {
            let less = match before {
                Size::Number(before) => {
                    let (now, needs) = self
                        .scope(names(None), &st.mem, None)
                        .measure(&clause.expr)
                        .map_err(|e| format!("unreadable `decreases`: {}", clause.blame(e)))?;
                    st.absorb(self.cx);
                    self.meaningful(st.path, &needs)?;
                    let less = before.is_more_than(now).ok_or(
                        "the measure at a recursive call has a different type than at entry",
                    )?;
                    Some(smt::and(before.is_not_negative(), less))
                }
                Size::Inside(names) => {
                    let less = self.is_smaller(&st, names, &values);
                    st.absorb(self.cx);
                    less.filter(|less| self.always(st.path, *less))
                }
            };
            let verdict = match less {
                Some(less) => {
                    let ask = |m: &Self, path| m.prove(path, less);
                    self.whatever_the_layout(st.path, smt::not(less), ask)
                }
                // It can be less all the same.
                None => Verdict::Unknown,
            };
            self.oblige(ObligationKind::RecursiveDecreases, verdict);
        }

        let entry = st.mem.clone();
        self.at_start = false;
        self.passes_all(&st, &c.args, &c.tys);
        // What the callee is given it can free.
        for (i, arg) in c.args.iter().enumerate() {
            st.mem.gives_away(self.cx, arg, c.tys.get(i));
        }
        self.changes_inside(&mut st, Some((&c.args, &c.tys)));
        self.may_be_copied(&mut st, c);
        self.others_run(&mut st, &c.args, false);
        for (i, at) in &written {
            let (param, ty) = &params[*i];
            let old = st.mem.read_target(self.cx, at);
            let owned = st.mem.held_target(self.cx, at);
            // The callee can put another value there. Only a slice keeps its length.
            let any = match ty {
                Ty::Ref { to, .. } if !matches!(**to, Ty::Slice(_)) => {
                    self.cx.any_at(to, param, None, by)
                }
                _ => {
                    let old = self.cx.as_seen_by(old, Some(ty.referent()));
                    self.cx.havoc(&old, None, param, Keeps::Shape(&st.mem))
                }
            };
            let changed = body.and_then(|f| self.changed_by(f, *i));
            let left = changed.and_then(|changed| self.but_for(&changed, &owned, &any));
            let is_left = left.is_some();
            let (gone, now) = left.unwrap_or((vec![(owned, ty.referent().clone())], any));
            for (gone, ty) in gone {
                st.mem.free(self.cx, &gone, Some(&ty), smt::truth(true), false);
            }
            st.mem
                .write_target(self.cx, at, now)
                .map_err(|_| format!("call to `{name}`: `{param}` could not be followed"))?;
            if let (true, Target::At(at)) = (is_left && by.kept, at) {
                // It was shown to keep that of the whole.
                let keeps = self.cx.keeps_its_own(&st.mem, at);
                keeps.into_iter().for_each(|keeps| st.assume(keeps));
            }
        }
        self.look_in_all(&mut st, &c.args);
        // The contract does not say who got to know where these are.
        let is_a_way = |(_, ty): &(String, Ty)| {
            self.cx.layouts.can_write_through(ty) || self.cx.layouts.reaches_a_cell(ty)
        };
        if self.env.gives_addresses && params.iter().any(is_a_way) {
            st.mem.all_abroad();
        }
        let ret = format!("{}(..)", Self::short_name(name));
        let ret = self.cx.any_at(&c.ret, &ret, None, by);
        self.cx.has_written(&st.mem);
        let (post, needs) = self
            .holds(&promises.ensures, names(Some((&values, &entry))), &st.mem, Some(&ret))
            .map_err(|e| format!("unreadable `ensures` on the callee `{name}`: {e}"))?;
        st.absorb(self.cx);
        self.meaningful(st.path, &needs)?;
        if smt::truth_of(post.yes) == Some(true) {
            // It says nothing but that the callee returns.
            if self.is_dead(st.path) {
                return Ok(Vec::new());
            }
        } else if measure.is_none() {
            // A postcondition nothing satisfies says the callee does not return, and
            // everything after the call would hold because it is never reached.
            let after = self.find_any(smt::and(st.path, post.yes));
            match after {
                Verdict::Unsat if self.never(st.path) => return Ok(Vec::new()),
                Verdict::Unsat => {
                    self.oblige(ObligationKind::CalleeDiverges, after);
                    return Ok(Vec::new());
                }
                Verdict::Unknown => {
                    return Err(format!(
                        "call to `{name}`: whether its `ensures` can hold was not decided"
                    ));
                }
                _ => {}
            }
        }
        st.assume(post.yes);
        // It says how many calls it makes of the code that it is given, and not how long they
        // take. Of what is given to this function that is just what is counted.
        let gives_code = gives_code || st.mem.is_code_of_ours_out();
        match taken {
            Some(_) if gives_code => {
                let f = Self::short_name(name);
                self.takes_unknown(
                    &mut st,
                    format!(
                        "`{f}` is given code of the crate, and how often it calls that is not known"
                    ),
                );
            }
            Some(n) => {
                for name in given {
                    self.one_step(&name);
                }
                self.takes(&mut st, plus(n, smt::word(1, 64)));
            }
            None if self.brings_it(&st, c) && self.is_one_call(&CalleeName::parse(name)) => {
                let one = number(self.one_step(&format!("`{name}`")));
                self.takes(&mut st, one);
            }
            None => {
                let f = Self::short_name(name);
                self.takes_unknown(
                    &mut st,
                    format!("how many steps `{f}` takes is not known: say it there in `steps:`"),
                );
            }
        }
        Ok(vec![(st, ret)])
    }
}
