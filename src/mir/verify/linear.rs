//! Finding a bound on how long a function runs that is linear in the size of what it is given.
//!
//! The size is the length of each sequence and each whole number among the arguments, taken
//! together. The bounds that are tried are clauses as somebody could have written them, over
//! those names, and are proved like any other.

use crate::mir::exec::{self, Layouts, Shape, Subject};
use crate::mir::link::{Claim, Linked};
use crate::mir::parse::{Int, Ty};
use crate::mir::spec::FnContract;
use crate::mir::verify::function::{Check, reasons};
use crate::mir::verify::report::Reason;
use crate::smt;

/// How often each part of the size, and how many besides. The first that holds is reported.
const LINES: [(u64, u64); 2] = [(2, 16), (16, 256)];
/// The bounds of a function that takes as long whatever it is given.
const CONSTANT: [u64; 2] = [16, 4096];
/// How deep a size is looked for in the fields of an argument.
const DEEP: usize = 3;
/// The most parts of a size.
const PARTS: usize = 8;

/// What the size of the arguments is made of, as a contract names it.
#[derive(Debug, Default)]
struct Sizes {
    lens: Vec<String>,
    numbers: Vec<String>,
}

impl Sizes {
    /// Add the parts of an argument. `left` is for one that the function can change: the size
    /// is that of what it was given.
    fn add(&mut self, of: &Layouts<'_>, ty: &Ty, at: &str, left: bool, deep: usize) {
        let then = |text: String| if left { format!("old({text})") } else { text };
        match of.shape(ty) {
            Shape::Int(int) if int.width() <= 64 && int != Int::Char => {
                let of = if at.starts_with('*') { format!("({at})") } else { at.to_string() };
                self.numbers.push(match int.is_signed() {
                    true => format!("{} as usize", then(format!("{of}.unsigned_abs()"))),
                    false => format!("{} as usize", then(at.to_string())),
                });
            }
            Shape::Slice(_) | Shape::Str | Shape::Vec(_) | Shape::String => {
                self.lens.push(then(format!("{at}.len()")));
            }
            Shape::Pointer { to, mutable, raw: false } => {
                let at = match of.shape(&to) {
                    Shape::Int(_) => format!("*{at}"),
                    _ => at.to_string(),
                };
                self.add(of, &to, &at, left || mutable, deep);
            }
            Shape::Box(to) if deep < DEEP => self.add(of, &to, at, left, deep + 1),
            Shape::Record(def) if deep < DEEP => {
                for (i, f) in def.fields.iter().enumerate() {
                    let name = f.name.clone().unwrap_or(i.to_string());
                    self.add(of, &f.ty, &format!("{at}.{name}"), left, deep + 1);
                }
            }
            _ => {}
        }
    }

    fn of(env: &Linked<'_>, subject: &Subject<'_>, claim: &Claim<'_>) -> Sizes {
        let of = Layouts::new(&env.specs.krate);
        let mut out = Sizes::default();
        let params = claim.source.params.iter().flatten();
        for (p, l) in params.zip(&subject.f.arg_locals) {
            if let (Some(name), Some(ty)) = (&p.name, subject.f.ty_of(*l)) {
                out.add(&of, ty, name, false, 0);
            }
        }
        let consts = subject.consts.iter().filter(|(_, ty)| *ty == Ty::Usize);
        out.lens.extend(consts.map(|(n, _)| n.clone()));
        out
    }

    /// The bounds to try, the lowest first.
    fn bounds(&self) -> Vec<String> {
        let mut out: Vec<String> = CONSTANT.iter().map(u64::to_string).collect();
        let all: Vec<String> = self.lens.iter().chain(&self.numbers).cloned().collect();
        for parts in [&self.lens, &all] {
            if parts.is_empty() || parts.len() > PARTS {
                continue;
            }
            let size = match parts.as_slice() {
                [one] if !one.contains(" as ") => one.clone(),
                _ => format!("({})", parts.join(" + ")),
            };
            let bounds = LINES.iter().map(|(each, more)| format!("{each} * {size} + {more}"));
            out.extend(bounds.filter(|b| !out.contains(b)).collect::<Vec<_>>());
        }
        out
    }

    /// The parts, for a message.
    fn text(&self) -> String {
        let all: Vec<String> =
            self.lens.iter().chain(&self.numbers).map(|p| format!("`{p}`")).collect();
        all.join(" and ")
    }
}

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
    let whole = of_one(env, &check, &Subject::of(env, check.body), &claim);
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
        match of_one(env, &check, &subject, &claim) {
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

/// The same with the types of the function as they are.
fn of_one(
    env: &Linked<'_>,
    check: &Check,
    subject: &Subject<'_>,
    claim: &Claim<'_>,
) -> Result<String, Vec<Reason>> {
    let sizes = Sizes::of(env, subject, claim);
    let bounds = sizes.bounds();
    let clause = |bound: &String| format!("steps() <= {bound}");
    // What the function gives back was asked before. Only where it calls itself is it needed.
    let recursive = !claim.contract.decreases.is_empty();
    let mut contract = claim.contract.clone();
    if !recursive {
        contract.ensures.clear();
    }
    let sets: Vec<&[String]> = match recursive {
        // A call to itself is answered by all that is promised, so each is asked alone.
        true => bounds.chunks(1).collect(),
        false => vec![&bounds],
    };
    let mut last = Vec::new();
    for set in sets {
        let mut contract = contract.clone();
        let clauses: Vec<String> = set.iter().map(clause).collect();
        contract.ensures.extend(clauses.iter().cloned());
        let claim = Claim { contract: &contract, ..claim.clone() };
        let found = smt::with_fresh(|| {
            let options = check.options();
            exec::find_bound(env, subject, &claim, options, &clauses).map(|r| match r {
                Ok(i) => Ok(set[i].clone()),
                Err(report) => Err(reasons(env, &report)),
            })
        });
        match found {
            Err(e) => return Err(why(e)),
            Ok(Ok(bound)) => return Ok(bound),
            Ok(Err(reasons)) => last = reasons,
        }
    }
    let none = match sizes.text().as_str() {
        "" => "no bound on its steps was found, and nothing it is given has a size".into(),
        size => format!("no bound on its steps was found that is linear in {size}"),
    };
    // The lowest over all there is. An input that takes longer shows where to look.
    let low = &bounds[bounds.len().saturating_sub(LINES.len())];
    contract.ensures.push(clause(low));
    let claim = Claim { contract: &contract, ..claim.clone() };
    if let Some(input) = smt::with_fresh(|| exec::find_slow(env, subject, &claim, check.options()))
    {
        // What is in a sequence is long, and seldom what matters.
        let short: Vec<&str> = input.split(", ").filter(|v| !v.contains('[')).collect();
        let short = if short.is_empty() { input.clone() } else { short.join(", ") };
        return Err(why(format!("{none}; with {short} it can take more than {low}")));
    }
    let mut out = why(none);
    // Those about a bound say no more than that.
    out.extend(last.into_iter().filter(|r| !r.why.contains("steps() <= ")));
    Err(out)
}
