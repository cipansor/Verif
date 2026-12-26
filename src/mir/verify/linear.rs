//! Finding a bound on how long a function runs that is linear in the size of what it is given.

use crate::mir::exec::{self, Layouts, Subject, Times, takes_at_most};
use crate::mir::link::{Claim, Linked};
use crate::mir::spec::FnContract;
use crate::mir::verify::function::{Check, reasons};
use crate::mir::verify::report::Reason;

fn why(why: String) -> Vec<Reason> {
    vec![Reason { why, at: Vec::new() }]
}

/// A bound on the steps of a function that is right already, or why none was found. `None` for
/// one whose contract says a bound itself.
pub(super) fn bound(env: &Linked<'_>, check: Check) -> Result<Option<String>, Vec<Reason>> {
    let own = env.claim(check.body).map_err(why)?;
    let empty = FnContract::default();
    let claim = match (&own, env.source(check.body)) {
        (Some(c), _) => c.clone(),
        (None, Some(source)) => Claim { contract: &empty, source, inherited: false },
        // It is worked out once, by the compiler.
        (None, None) if env.is_fixed(check.body) => return Ok(None),
        (None, None) => return Err(why("its source was not found, and so not its size".into())),
    };
    if claim.contract.ensures.iter().any(|e| e.contains("steps()")) {
        return Ok(None);
    }
    let subject = Subject::of(env, check.body);
    // A call to itself takes as long as is promised of it, and that has to end.
    let own = exec::is_open(env, check.body, own.as_ref())
        .then(|| exec::find_measure(env, &subject, check.body, Some(&claim), check.options()));
    let own = own.flatten();
    let claim = match &own {
        Some(found) => Claim { contract: &found.contract, ..claim },
        None => claim,
    };
    let less = own.as_ref().and_then(|found| found.size.clone());
    let whole = of_one(env, &check, &subject, &claim, less.as_ref());
    if whole.is_ok() {
        return whole.map(Some);
    }
    // What is not known of every type can be of each that there is.
    let choices = env.choices(&Layouts::new(&env.specs.krate), check.body).unwrap_or_default();
    let mut found: Vec<(String, String)> = Vec::new();
    for c in &choices {
        let mut subject = Subject::with(env, check.body, c);
        // No clause that somebody writes can name these.
        subject.named = c.own.iter().map(|g| g.name.clone()).collect();
        match of_one(env, &check, &subject, &claim, less.as_ref()) {
            Ok(bound) => match found.iter_mut().find(|(b, _)| *b == bound) {
                Some((_, with)) => with.push_str(&format!(", {}", c.label)),
                None => found.push((bound, c.label.clone())),
            },
            Err(mut reasons) => {
                reasons.iter_mut().for_each(|r| r.why = format!("with {}: {}", c.label, r.why));
                return Err(reasons);
            }
        }
    }
    match found.as_slice() {
        [] => whole.map(Some),
        [(bound, _)] => Ok(Some(bound.clone())),
        all => {
            let all = all.iter().map(|(bound, with)| format!("{bound} with {with}"));
            Ok(Some(all.collect::<Vec<_>>().join("; ")))
        }
    }
}

/// The same with the types of the function as they are. `less` is a size that gets less each time
/// that it calls itself.
fn of_one(
    env: &Linked<'_>,
    check: &Check,
    subject: &Subject<'_>,
    claim: &Claim<'_>,
    less: Option<&String>,
) -> Result<String, Vec<Reason>> {
    let times = Times::of(env, subject, claim, less);
    let last = match times.first(env, subject, claim, check.options()).map_err(why)? {
        Ok(bound) => return Ok(bound),
        Err(last) => last.map(|report| reasons(env, &report)).unwrap_or_default(),
    };
    let none = match times.by.as_str() {
        "" => "no bound on its steps was found, and nothing it is given has a size".into(),
        size => format!("no bound on its steps was found that is linear in {size}"),
    };
    // An input that takes longer shows where to look.
    if let Some((input, low)) = times.longer(env, subject, claim, check.options()) {
        // What is in a sequence is long, and seldom what matters.
        let short: Vec<&str> = input.split(", ").filter(|v| !v.contains('[')).collect();
        let short = if short.is_empty() { input.clone() } else { short.join(", ") };
        return Err(why(format!("{none}; with {short} it can take more than {low}")));
    }
    let mut out = why(none);
    // Those about a bound say no more than that.
    out.extend(last.into_iter().filter(|r| !r.why.contains(&takes_at_most(""))));
    Err(out)
}
