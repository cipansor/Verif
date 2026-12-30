//! What a processor has to have for the code that runs on it.
//!
//! A function with `#[target_feature(enable = "avx2")]` is undefined on a processor that has no
//! `avx2`, and so are the functions of `core::arch` that are for it. What the build is for and what
//! the function that is verified asks for itself is there. The rest is there where the program
//! found out that it is, with `is_x86_feature_detected!`. Any other is named in the verdict.

use crate::mir::exec::callee::Resolved;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::obligation::MirReport;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Show;
use crate::mir::exec::value::Value;
use crate::mir::parse::MirFn;
use crate::mir::parse::path::split_last;
use crate::mir::spec::krate::SourceFn;
use crate::smt::{self, Pred};
use std::collections::BTreeSet;

/// What each of them has with it, one step down: `avx2` has `avx`, and all that has.
const WITH: [(&str, &[&str]); 23] = [
    ("sse", &["fxsr"]),
    ("sse2", &["sse"]),
    ("sse3", &["sse2"]),
    ("ssse3", &["sse3"]),
    ("sse4.1", &["ssse3"]),
    ("sse4.2", &["sse4.1"]),
    ("popcnt", &[]),
    ("aes", &["sse2"]),
    ("pclmulqdq", &["sse2"]),
    ("sha", &["sse2"]),
    ("gfni", &["sse2"]),
    ("avx", &["sse4.2"]),
    ("fma", &["avx"]),
    ("f16c", &["avx"]),
    ("avx2", &["avx"]),
    ("vaes", &["avx2", "aes"]),
    ("vpclmulqdq", &["avx", "pclmulqdq"]),
    ("avx512f", &["avx2", "fma", "f16c"]),
    ("avx512cd", &["avx512f"]),
    ("avx512dq", &["avx512f"]),
    ("avx512vl", &["avx512f"]),
    ("avx512bw", &["avx512f"]),
    ("avx512vbmi", &["avx512bw"]),
];

/// Whether a processor that has one of them has the other.
fn has(this: &str, that: &str) -> bool {
    this == that
        || WITH.iter().any(|(of, with)| *of == this && with.iter().any(|below| has(below, that)))
}

/// The name of a feature, as `#[target_feature]` has it. That of the function which looks for it
/// has no dot.
fn dotted(name: &str) -> String {
    match name.strip_prefix("sse4_") {
        Some(minor) => format!("sse4.{minor}"),
        None => name.to_string(),
    }
}

impl MirReport {
    /// Say that the function is only for a processor that has this.
    pub(super) fn needs(&mut self, name: &str) {
        if !self.says_it_needs(name) {
            self.processor.retain(|of| !has(name, of));
            self.processor.insert(name.to_string());
        }
    }

    fn says_it_needs(&self, name: &str) -> bool {
        self.processor.iter().any(|of| has(of, name))
    }
}

impl Machine<'_, '_> {
    /// Whether the processor has something, as the program finds out when it runs.
    pub(crate) fn is_detected(&self, name: &str) -> Value {
        let name = dotted(name);
        let new = || self.cx.var(1, &format!("processor.{name}"), Show::Bool).eq_val(1);
        Value::Bool(*self.cx.detected.borrow_mut().entry(name.clone()).or_insert_with(new))
    }

    /// When the processor is known to have something.
    fn is_there(&self, name: &str) -> Pred {
        let given = self.root.source.into_iter().flat_map(|f| &f.needs);
        let given = given.filter(|n| n.sure).map(|n| n.name.as_str());
        let built = self.env.specs.krate.features.iter().map(String::as_str);
        if given.chain(built).any(|of| has(of, name)) {
            return smt::truth(true);
        }
        let found = self.cx.detected.borrow();
        let found = found.iter().filter(|(of, _)| has(of, name));
        found.fold(smt::truth(false), |any, (_, there)| smt::or(any, *there))
    }

    /// What the processor certainly has here of all that a function says it is for.
    pub(crate) fn has_for(&self, st: &State, name: &str) -> BTreeSet<String> {
        let source = match self.env.resolve(&self.cx.layouts, name) {
            Resolved::Body(i, _) => self.env.source(i),
            _ => None,
        };
        let all = source.into_iter().flat_map(|f| &f.needs).map(|n| n.name.clone());
        all.filter(|n| self.never(smt::and(st.path, smt::not(self.is_there(n))))).collect()
    }

    /// What the program has found out here that the processor has.
    pub(crate) fn has_found(&self, st: &State) -> BTreeSet<String> {
        let found: Vec<(String, Pred)> =
            self.cx.detected.borrow().iter().map(|(n, there)| (n.clone(), *there)).collect();
        let sure = |there: &Pred| self.never(smt::and(st.path, smt::not(*there)));
        found.into_iter().filter(|(_, there)| sure(there)).map(|(n, _)| n).collect()
    }

    /// Run code that is only for a processor which has this.
    pub(crate) fn runs_on(&mut self, st: &State, name: &str) {
        let missing = smt::and(st.path, smt::not(self.is_there(name)));
        // The first of these is there to not ask the solver again.
        if self.report.says_it_needs(name) || self.never(missing) {
            return;
        }
        match self.owed {
            Some(_) => self.unknown(format!("it runs what is only for a processor with `{name}`")),
            None => self.report.needs(name),
        }
    }

    /// Call a function that may say what the processor has to have.
    pub(crate) fn enters(&mut self, st: &State, f: &SourceFn) {
        for need in &f.needs {
            self.runs_on(st, &need.name);
        }
    }

    /// The same for a body. One that is not found in the source is not known to say nothing,
    /// except where a `#[derive(…)]` made it.
    pub(crate) fn enters_body(&mut self, st: &State, f: &MirFn) {
        let krate = &self.env.specs.krate;
        if !krate.minds_features {
            return;
        }
        let body = self.env.origin(f);
        if let Some(source) = body.and_then(|body| self.env.source(body)) {
            return self.enters(st, source);
        }
        if body.is_some_and(|body| self.env.is_derived(body)) {
            return;
        }
        let name = split_last(&f.name).1;
        let mut alike = krate.fns_named(name).iter().map(|&i| &krate.fns[i]);
        let unseen = krate.not_seen.files || krate.not_seen.words.contains("target_feature");
        if !f.name.contains("{closure#") && (unseen || alike.any(|f| !f.needs.is_empty())) {
            self.unknown(format!("whether `{}` is for every processor", f.name));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_feature_has_those_below_it() {
        assert!(has("avx2", "avx2") && has("avx2", "sse4.1") && has("avx512bw", "fma"));
        assert!(!has("avx", "avx2") && !has("avx2", "fma") && !has("sse4.1", "sse4.2"));
        assert!(has("vpclmulqdq", "pclmulqdq") && !has("avx2", "pclmulqdq"));
    }
}
