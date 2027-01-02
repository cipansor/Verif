//! Functions that say when they may panic, with a `panics_if:`.
//!
//! Such a function is run where it is called, like any other. Where it can panic there, and its
//! contract says so of what it is given, nothing is wrong with the one that is verified, which goes
//! on with the inputs for which it does not. The report names the function, since the proof is only
//! good as long as it does not panic. Where it panics for all that can be given to it there, no proof
//! is left that could hang on that.
//!
//! For any other input a panic in it is one like all others. That can be a closure or a `drop` that
//! the caller gave it, of which its contract knows nothing.

use crate::mir::contract::{Clause, Words};
use crate::mir::exec::closed::Written;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::root::{Names, Promises, Whose};
use crate::mir::exec::state::State;
use crate::mir::exec::value::Value;
use crate::mir::parse::MirFn;
use crate::mir::spec::FnContract;
use crate::smt::{self, Pred};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// What the message of a panic begins with that such a function told a closure or a clause of. Its
/// name follows, up to the next of these.
const SAID: char = '\u{1}';

/// The message of a panic as somebody reads it.
pub(crate) fn without_a_name(message: &str) -> &str {
    message.rsplit(SAID).next().unwrap_or(message)
}

/// What a function says of when it may panic.
pub(super) struct Saying {
    /// How a report names it.
    name: Rc<str>,
    clauses: Vec<Clause>,
    words: Words,
    /// The names of what it is given, for the clauses.
    params: Vec<String>,
}

/// A function that is being run, and for which of the inputs it says there that it may panic.
pub(super) type May = (Rc<str>, Pred);

impl<'a> Machine<'_, 'a> {
    /// What the contract of a function says of when it panics, if that can be read.
    fn saying_of(&mut self, f: &'a MirFn) -> Option<Rc<Saying>> {
        if let Some(known) = self.say_when.get(&std::ptr::from_ref(f)) {
            return known.clone();
        }
        let saying = self.read_saying(f).map(Rc::new);
        self.say_when.insert(f, saying.clone());
        saying
    }

    fn read_saying(&mut self, f: &MirFn) -> Option<Saying> {
        let env = self.env;
        let body = env.origin(f)?;
        let claim = env.claim(body).ok()??;
        let of = env.source(body)?;
        let panics_if = claim.contract.panics_if.clone();
        if panics_if.is_empty() {
            return None;
        }
        let clauses = Promises::read(&FnContract { panics_if, ..FnContract::default() });
        let clauses = clauses.ok()?.panics_if;
        let params = claim.source.params.as_ref()?.iter().enumerate();
        let params = params.map(|(i, p)| p.name.clone().unwrap_or(format!("argument {i}")));
        let params: Vec<String> = params.collect();
        let bindings;
        let whose = match claim.inherited {
            true => {
                bindings = env.in_an_impl(claim.source, of);
                Whose::Inherited(claim.source, &bindings)
            }
            false => Whose::Another,
        };
        let known: BTreeSet<String> = params.iter().cloned().collect();
        let place = Written::for_a_function(claim.source);
        let words = self.words(&clauses.iter().collect::<Vec<_>>(), &known, place, whose).ok()?;
        let name = format!("`{}`", env.specs.krate.label(of)).into();
        Some(Saying { name, clauses, words, params })
    }

    /// When a function says that it may panic that is run with these arguments now. What cannot be
    /// read says nothing, and neither does one that is sure to.
    pub(super) fn may_panic_with(
        &mut self,
        f: &'a MirFn,
        args: &[Value],
        st: &mut State,
    ) -> Option<May> {
        // What a constant is made of has no value where something panics.
        if !self.env.has_panics_if || self.exact && self.owed.is_none() {
            return None;
        }
        let of = self.saying_of(f).filter(|s| s.params.len() == args.len())?;
        let values: BTreeMap<String, Value> =
            of.params.iter().cloned().zip(args.iter().cloned()).collect();
        let mut may = smt::truth(false);
        for clause in &of.clauses {
            let none = BTreeMap::new();
            let (values, words) = (&values, &of.words);
            let names = Names { values, unclear: &none, words, entry: None, steps: None };
            let is = self.holds(std::slice::from_ref(clause), names, &st.mem, None);
            let Ok((is, needs)) = is else { continue };
            may = smt::or(may, needs.iter().fold(is.yes, |is, need| smt::and(is, need.cond)));
        }
        st.absorb(self.cx);
        (!self.soon_always(st.path, may)).then(|| (of.name.clone(), may))
    }

    /// The functions that are being run and say so, the innermost first.
    fn who_may(&self) -> Vec<May> {
        self.active.iter().rev().filter_map(|n| self.may_panic.get(n).cloned()).collect()
    }

    /// Tell whoever asked for it what panics wherever `reached` holds.
    pub(super) fn tells_of(&mut self, mut reached: Pred, message: String) {
        let all = if message.starts_with(SAID) { Vec::new() } else { self.who_may() };
        let Some(owed) = &mut self.owed else { return };
        let mut tell = |reached, message| {
            if smt::truth_of(reached) != Some(false) {
                owed.push((reached, message));
            }
        };
        for (by, may) in all {
            tell(smt::and(reached, may), format!("{SAID}{by}{SAID}{message}"));
            reached = smt::and(reached, smt::not(may));
        }
        tell(reached, message);
    }

    /// The part of a path on which no contract says that there may be the panic that is reached
    /// when `reached` holds. `None` where there is none.
    pub(super) fn unsaid_on(
        &mut self,
        mut path: Pred,
        mut reached: Pred,
        message: &str,
    ) -> Option<Pred> {
        if let Some(told) = message.strip_prefix(SAID) {
            let by = told.split(SAID).next().unwrap_or_default().into();
            self.may_panic_in(reached, &by);
            return None;
        }
        let mut all = self.who_may();
        all.extend(self.root.may_panic.clone());
        for (by, may) in all {
            self.may_panic_in(smt::and(reached, may), &by);
            reached = smt::and(reached, smt::not(may));
            path = smt::and(path, smt::not(may));
        }
        Some(path)
    }

    fn may_panic_in(&mut self, reached: Pred, by: &Rc<str>) {
        if !self.never(reached) {
            self.report.may_panic.insert(by.to_string());
            self.times_it_may += 1;
        }
    }

    /// How a report names the function that is verified.
    pub(super) fn own_name(&self) -> Option<Rc<str>> {
        let of = self.env.source(self.env.origin(self.root.f?)?)?;
        Some(format!("`{}`", self.env.specs.krate.label(of)).into())
    }
}
