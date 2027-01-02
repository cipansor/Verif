//! What gets less each time that a function calls itself, where nobody wrote it down, and what
//! its callers know of it then.
//!
//! With `decreases:` such a function is proved by induction. Without one, a few things that often
//! get less are tried in its place, each as if somebody had written it. That it does is shown at
//! each call like that of any other clause, so a wrong guess proves nothing.
//!
//! What was shown for whatever the function is given holds of each call to it, so the calls that
//! others make need not be run in as many calls as there may be.

use crate::mir::contract::{Expr, Measure};
use crate::mir::exec::attempts::verify_fn;
use crate::mir::exec::below::Below;
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::closed::Subject;
use crate::mir::exec::layout::{Layouts, Shape};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::obligation::{MirReport, ObligationKind};
use crate::mir::exec::root::RunOptions;
use crate::mir::exec::state::State;
use crate::mir::exec::times::{Times, takes_at_most};
use crate::mir::exec::trees::Pile;
use crate::mir::exec::value::{EnumValue, Loc, Step, Target, Value};
use crate::mir::link::{Bindings, Claim, Linked};
use crate::mir::parse::{BinOp, Int, MirFn, Ty};
use crate::mir::spec::FnContract;
use crate::mir::spec::krate::{Place, SourceFn};
use crate::smt::{self, Pred};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Something that may get less.
struct Guess {
    says: String,
    /// The same as a size, for a bound on the time.
    size: Option<String>,
}

/// What was found of a function that calls itself.
pub(crate) struct Found {
    /// The contract of the function, with what gets less.
    pub(crate) contract: FnContract,
    pub(crate) size: Option<String>,
    pub(crate) report: MirReport,
}

/// What is true of every call to a function, and what that rests on.
#[derive(Debug)]
pub(crate) struct Fact {
    pub(crate) contract: FnContract,
    /// The structs whose invariant was taken to be true of something, by their paths.
    pub(crate) relied: BTreeSet<String>,
    /// The loops that need not end, so that it is only true of a call that returns.
    pub(crate) may_not_end: BTreeSet<Place>,
    /// The functions that it calls, that can panic there and say when they do.
    pub(crate) may_panic: BTreeSet<String>,
}

/// A function that calls itself.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct About {
    /// The number of its body.
    pub(crate) body: usize,
    /// What its type parameters are, where that is not said for whatever they are.
    pub(crate) with: Bindings,
    /// Whether it matters how long it takes.
    pub(crate) timed: bool,
}

/// What was asked about the functions that call themselves.
#[derive(Clone, Debug, Default)]
pub(crate) struct Facts(Vec<(About, Option<Arc<Fact>>)>);

impl Facts {
    pub(crate) fn get(&self, of: &About) -> Option<&Option<Arc<Fact>>> {
        self.0.iter().find(|(other, _)| other == of).map(|(_, fact)| fact)
    }

    /// Keep what was found, unless somebody else was faster.
    pub(crate) fn keep(&mut self, of: &About, fact: Option<Arc<Fact>>) -> Option<Arc<Fact>> {
        if let Some(known) = self.get(of) {
            return known.clone();
        }
        self.0.push((of.clone(), fact.clone()));
        fact
    }

    /// Whether nothing was found.
    pub(crate) fn is_empty(&self) -> bool {
        self.0.iter().all(|(_, fact)| fact.is_none())
    }
}

/// How many are tried for one function.
const MAX_MEASURES: usize = 16;

thread_local! {
    /// The functions that something is being shown of, the one that was begun last at the end,
    /// and how far down there is one that was asked about once more.
    static ASKED: RefCell<(Vec<About>, usize)> = const { RefCell::new((Vec::new(), usize::MAX)) };
}

/// What is true of every call to a function that calls itself: that it returns, and what its
/// contract says. `None` where that was not shown.
///
/// Of functions of which each would need what is asked of the other, nothing is said.
pub(crate) fn fact(env: &Linked<'_>, of: &About, options: RunOptions) -> Option<Arc<Fact>> {
    let known = || env.facts.lock().expect("no thread panics with the lock");
    let earlier = known().get(of).cloned();
    if let Some(known) = earlier {
        return known;
    }
    let around = ASKED.with_borrow_mut(|(asked, low)| {
        let at = asked.iter().position(|b| b == of);
        if let Some(at) = at {
            *low = at.min(*low);
        } else {
            asked.push(of.clone());
        }
        at.is_none().then(|| (asked.len() - 1, std::mem::replace(low, usize::MAX)))
    });
    let (at, before) = around?;
    let found = prove(env, of, options);
    let is_in_a_circle = ASKED.with_borrow_mut(|(asked, low)| {
        asked.pop();
        let mine = *low;
        // One that is further down has still to come back to itself.
        *low = before.min(if mine < at { mine } else { usize::MAX });
        mine <= at
    });
    let found = found.filter(|_| !is_in_a_circle).map(Arc::new);
    known().keep(of, found)
}

/// What gets less when a function calls itself, as it was when the function was called.
#[derive(Clone, Debug)]
pub(crate) enum Size {
    /// A number.
    Number(Measure),
    /// How much there is in some arguments together, by their names.
    Inside(Vec<String>),
}

impl<'a> Machine<'_, 'a> {
    /// The arguments that a `decreases:` names, where it is about how much there is in them:
    /// `tree`, or `a + b`.
    pub(super) fn named_whole(&self, e: &Expr, mem: &Memory) -> Option<Size> {
        match e {
            Expr::Name(name) => {
                let v = self.cx.follow(mem, self.root.args.get(name)?);
                let is_whole = matches!(
                    v,
                    Value::Record(..)
                        | Value::Enum(_)
                        | Value::Boxed(_)
                        | Value::Owned(..)
                        | Value::Seq(_)
                );
                is_whole.then(|| Size::Inside(vec![name.clone()]))
            }
            Expr::Binary(BinOp::Add, a, b) => {
                match (self.named_whole(a, mem)?, self.named_whole(b, mem)?) {
                    (Size::Inside(a), Size::Inside(b)) => {
                        Some(Size::Inside(a.into_iter().chain(b).collect()))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether there is less in what a call to itself is given than in what the function was.
    pub(super) fn is_smaller(
        &self,
        st: &State,
        names: &[String],
        now: &BTreeMap<String, Value>,
    ) -> Option<Pred> {
        if let [name] = names {
            let whole = self.cx.force(self.root.args.get(name)?);
            let is_part = self.is_part_of(st, &whole, &self.cx.force(now.get(name)?));
            if let Some(part) = is_part.filter(|part| self.always(st.path, *part)) {
                return Some(part);
            }
        }
        let f = self.root.f?;
        let of = |values: &BTreeMap<String, Value>| {
            let one = |name: &String| {
                let at = self.root.param_names.iter().position(|n| n == name)?;
                Some((values.get(name)?.clone(), f.ty_of(*f.arg_locals.get(at)?)?.clone()))
            };
            names.iter().map(one).collect::<Option<Vec<_>>>()
        };
        let was = Pile::new(&self.root.entry, of(&self.root.args)?);
        let is = Pile::new(&st.mem, of(now)?);
        self.is_less(st.path, was, is).then(|| smt::truth(true))
    }

    /// Whether a reference leads to a part of what another one led to, that is still as it was
    /// then. What is owned has an end: there is no way back from there to where it came from.
    fn is_part_of(&self, st: &State, whole: &Value, now: &Value) -> Option<Pred> {
        match (whole, now) {
            (Value::Ref(whole), Value::Ref(now)) => Some(self.leads_into(st, whole, now)),
            (Value::Enum(a), Value::Enum(b)) if a.def.name == b.def.name => {
                self.is_part_of_what_it_leads_to(st, a, b)
            }
            _ => None,
        }
    }

    /// The same of an `Option<&Tree>` and its like, where nothing is less than something.
    fn is_part_of_what_it_leads_to(
        &self,
        st: &State,
        whole: &EnumValue,
        now: &EnumValue,
    ) -> Option<Pred> {
        let (mut all, mut was) = (smt::truth(true), smt::truth(false));
        for (k, variant) in whole.def.variants.iter().enumerate() {
            let k = k as u32;
            let (before, there) = (whole.is(k)?, now.is(k)?);
            match variant.payload.fields.as_slice() {
                [] => {}
                [_] => {
                    was = smt::or(was, before);
                    let led = |e: &EnumValue| e.payload.get(&k)?.first().map(|v| self.cx.force(v));
                    let part = match (led(whole), led(now)) {
                        (Some(Value::Ref(whole)), Some(Value::Ref(now))) => {
                            smt::and(before, self.leads_into(st, &whole, &now))
                        }
                        (Some(Value::Ref(_)), None) => smt::truth(false),
                        _ => return None,
                    };
                    all = smt::and(all, smt::implies(there, part));
                }
                _ => return None,
            }
        }
        Some(smt::and(was, all))
    }

    /// When a reference leads to something that is owned by what another one led to when the
    /// function was called, and nobody changed it since.
    fn leads_into(&self, st: &State, whole: &Target, now: &Target) -> Pred {
        let Target::At(whole) = whole else { return smt::truth(false) };
        let goes_down = |steps: &[Step]| {
            let is_down = |s: &Step| {
                matches!(s, Step::Field(_) | Step::Payload(_) | Step::Elem(_) | Step::Unbox)
            };
            let is_known = |s: &Step| is_down(s) || matches!(s, Step::Window(..));
            steps.iter().all(is_known) && steps.iter().any(is_down)
        };
        let is_as_it_was = |at: &Loc| {
            let then = self.root.entry.read(self.cx, at);
            self.cx.is_frozen(at.slot) || self.is_said(&then) && then == st.mem.read(self.cx, at)
        };
        let is_inside = |at: &Loc| {
            let same = at.slot == whole.slot;
            let rest = at.path.strip_prefix(whole.path.as_slice()).filter(|_| same);
            rest.is_some_and(goes_down) && is_as_it_was(at)
        };
        let each = now.cases().into_iter();
        let each = each.map(|(when, at)| smt::implies(when, smt::truth(is_inside(at))));
        each.fold(smt::truth(true), smt::and)
    }

    /// Whether a value is known as far as it was looked at, so that two that look the same are.
    fn is_said(&self, v: &Value) -> bool {
        match v {
            Value::Word(..) | Value::Bool(_) | Value::Ref(_) | Value::Lazy(_) | Value::Seq(_) => {
                true
            }
            Value::Record(_, parts) => parts.iter().all(|v| self.is_said(v)),
            Value::Enum(e) => {
                e.tag.is_some() && e.payload.values().flatten().all(|v| self.is_said(v))
            }
            Value::Boxed(v) => self.is_said(v),
            _ => false,
        }
    }
}

fn prove(env: &Linked<'_>, of: &About, options: RunOptions) -> Option<Fact> {
    let body = of.body;
    let subject = match of.with.is_empty() {
        true => Subject::of(env, body),
        false => Subject::instance(env, body, of.with.clone()),
    };
    let claim = env.claim(body).ok()?;
    let is_plain = |c: &Claim<'_>| !c.inherited && c.contract.unknown.is_empty();
    if !claim.as_ref().is_none_or(is_plain) {
        return None;
    }
    // Whoever calls one would take what it leaves behind to have every invariant that there is.
    let breaks = |c: &Claim<'_>| !c.contract.breaks.is_empty();
    if claim.as_ref().is_some_and(breaks) || !env.source(body)?.loosens.is_empty() {
        return None;
    }
    let Found { mut contract, size, report } = match &claim {
        Some(c) if !c.contract.decreases.is_empty() => {
            let report = verify_fn(env, &subject, Some(c), options.again()).ok()?;
            let report = Some(report).filter(MirReport::is_proved)?;
            Found { contract: c.contract.clone(), size: None, report }
        }
        _ if Below::of(env, body).circle.is_none() => {
            let mut contract = claim.as_ref().map(|c| c.contract.clone()).unwrap_or_default();
            if contract.ensures.is_empty() {
                contract.ensures.push("true".into());
            }
            let claim = Claim { contract: &contract, source: env.source(body)?, inherited: false };
            let report = verify_fn(env, &subject, Some(&claim), options.again()).ok()?;
            let report = Some(report).filter(MirReport::is_proved)?;
            Found { contract, size: None, report }
        }
        _ => find(env, &subject, body, claim.as_ref(), options)?,
    };
    let hangs = !report.brought.is_empty() || !report.one_step_each.is_empty();
    if hangs || !report.processor.is_empty() {
        return None;
    }
    if of.timed && !contract.ensures.iter().any(|e| e.contains("steps()")) {
        let source = env.source(body)?;
        let claim = Claim { contract: &contract, source, inherited: false };
        let times = Times::of(env, &subject, &claim, size.as_ref());
        let (bound, one_each) = times.first(env, &subject, &claim, options).ok()?.ok()?;
        if !one_each.is_empty() {
            return None;
        }
        contract.ensures.push(takes_at_most(&bound));
    }
    let MirReport { relied, may_not_end, may_panic, .. } = report;
    Some(Fact { contract, relied, may_not_end, may_panic })
}

/// How many of the calls in a body can be of a function: all of its name but those that certainly
/// go elsewhere, as a `new` that calls that of another type.
fn calls_of(env: &Linked<'_>, layouts: &Layouts<'_>, of: usize, within: &MirFn) -> usize {
    let can_be = |name: &&str| match env.resolve(layouts, name) {
        Resolved::Body(i, _) => i == of,
        Resolved::Unsure(_) => true,
        Resolved::Elsewhere => {
            CalleeName::parse(name).self_ty.is_some_and(|ty| layouts.is_open(&ty))
        }
    };
    within.namesakes(&env.at(of).name).filter(can_be).count()
}

/// How many calls of a function in its own body can be of itself.
pub(crate) fn own_calls(env: &Linked<'_>, f: &MirFn) -> usize {
    env.number(f).map_or(0, |body| calls_of(env, &Layouts::of(env), body, f))
}

/// Whether a function calls itself, or a closure in it does, and does not say why that ends.
pub(crate) fn is_open(env: &Linked<'_>, body: usize, claim: Option<&Claim<'_>>) -> bool {
    let (f, layouts) = (env.at(body), Layouts::of(env));
    let calls = |g: &MirFn| calls_of(env, &layouts, body, g) > 0 || g.mentions(&f.name);
    claim.is_none_or(|c| c.contract.decreases.is_empty())
        && (calls(f) || env.closures_in(f).any(calls))
}

/// What gets less each time, where the function is right with that.
pub(crate) fn find(
    env: &Linked<'_>,
    subject: &Subject<'_>,
    body: usize,
    claim: Option<&Claim<'_>>,
    options: RunOptions,
) -> Option<Found> {
    let options = options.again();
    let source = claim.map(|c| c.source).or_else(|| env.source(body))?;
    let given = claim.map(|c| c.contract.clone()).unwrap_or_default();
    let inherited = claim.is_some_and(|c| c.inherited);
    let layouts = Layouts::of(env);
    let is_a_number = |int: Int| !int.is_signed() && int.width() <= 64 && int != Int::Char;
    let gives_one = matches!(layouts.shape(&subject.f.ret_ty), Shape::Int(i) if is_a_number(i));
    let with = |measure: &Guess, ensures: Option<String>| {
        let mut contract = given.clone();
        contract.decreases = vec![measure.says.clone()];
        contract.ensures.extend(ensures);
        let claim = Claim { contract: &contract, source, inherited };
        let report = verify_fn(env, subject, Some(&claim), options).ok()?;
        Some(Found { contract, size: measure.size.clone(), report })
    };
    for measure in measures(env, subject, source).into_iter().take(MAX_MEASURES) {
        // A call is answered by what is promised of it, if that is only that it returns.
        let none = given.ensures.is_empty().then(|| "true".to_string());
        // What counts something gives no more than there is of it.
        let most = measure.size.as_ref().filter(|_| none.is_some() && gives_one);
        let most = most.map(|size| format!("ret as usize <= {size}"));
        let Some(found) = with(&measure, none) else { continue };
        let is_proved = |f: &Found| f.report.is_proved();
        if is_proved(&found) {
            return Some(found);
        }
        // Another one does not help with anything else.
        let of_measure = |k: &ObligationKind| *k == ObligationKind::RecursiveDecreases;
        let mut left = found.report.obligations.iter().filter(|o| !o.is_discharged());
        if !left.any(|o| of_measure(&o.kind)) {
            return with(&measure, Some(most?)).filter(is_proved);
        }
    }
    None
}

/// What may get less: a number, how long something is, and how far one number is from another.
fn measures(env: &Linked<'_>, subject: &Subject<'_>, source: &SourceFn) -> Vec<Guess> {
    let layouts = Layouts::of(env);
    let (mut lens, mut numbers, mut only_read) = (Vec::new(), Vec::new(), Vec::new());
    let mut wholes = Vec::new();
    for (p, l) in source.params.iter().flatten().zip(&subject.f.arg_locals) {
        let (Some(name), Some(ty)) = (&p.name, subject.f.ty_of(*l)) else { continue };
        let (at, held, mutable) = match ty {
            Ty::Ref { to, mutable } => (format!("*{name}"), &**to, *mutable),
            _ => (name.clone(), ty, false),
        };
        match layouts.shape(held) {
            Shape::Int(int) if int != Int::Char => numbers.push((at, int, mutable)),
            Shape::Slice(_) | Shape::Str | Shape::Vec(_) | Shape::String => {
                let says = format!("{name}.len()");
                only_read.extend((!mutable).then(|| says.clone()));
                lens.push(Guess { size: (!mutable).then(|| says.clone()), says });
            }
            _ => {}
        }
        // An `Option<&Tree>` too.
        let inner = match layouts.shape(held) {
            Shape::Enum(def) => def.variants.iter().flat_map(|v| &v.payload.fields).find_map(|f| {
                let Ty::Ref { to, .. } = &f.ty else { return None };
                Some((**to).clone())
            }),
            _ => None,
        };
        if layouts.has_a_tree(held) || inner.is_some_and(|to| layouts.has_a_tree(&to)) {
            wholes.push(Guess { says: name.clone(), size: None });
        }
    }
    let mut out = lens;
    let size = |says: &str, int: Int, mutable: bool| {
        let is_one = !int.is_signed() && int.width() <= 64 && !mutable;
        is_one.then(|| format!("({says} as usize)"))
    };
    for (says, int, mutable) in &numbers {
        out.push(Guess { says: says.clone(), size: size(says, *int, *mutable) });
    }
    let together: Vec<_> = wholes.iter().map(|w| w.says.clone()).collect();
    out.extend(wholes);
    if together.len() > 1 {
        out.push(Guess { says: together.join(" + "), size: None });
    }
    for (from, of, a) in &numbers {
        for (to, _, b) in numbers.iter().filter(|(to, other, _)| other == of && to != from) {
            let to = if to.starts_with('*') { format!("({to})") } else { to.clone() };
            let says = format!("{to}.saturating_sub({from})");
            out.push(Guess { size: size(&says, *of, *a || *b), says });
        }
    }
    if only_read.len() > 1 {
        let says = only_read.join(" + ");
        out.push(Guess { size: Some(format!("({says})")), says });
    }
    out
}
