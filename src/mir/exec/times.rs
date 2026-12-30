//! The size of what a function is given, and the times that are linear in it.
//!
//! The size is the length of each sequence and each whole number among the arguments, taken
//! together. The bounds that are tried are clauses as somebody could have written them, over
//! those names, and are proved like any other.

use crate::mir::exec::attempts::{find_bound, find_slow};
use crate::mir::exec::closed::Subject;
use crate::mir::exec::layout::{Layouts, Shape};
use crate::mir::exec::numbered::Tells;
use crate::mir::exec::obligation::MirReport;
use crate::mir::exec::root::RunOptions;
use crate::mir::link::{Claim, Linked};
use crate::mir::parse::{Int, Ty};
use crate::mir::spec::FnContract;
use std::collections::BTreeSet;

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
            _ if of.tells(ty).is_some() => self.lens.push(match of.tells(ty) {
                Some(Tells::All) => then(format!("{at}.len()")),
                Some(Tells::Text) => then(format!("{at}.as_str().len()")),
                _ => then(format!("{at}.size_hint().1.unwrap()")),
            }),
            Shape::Pointer { to, mutable, raw: false } => {
                let at = match of.shape(&to) {
                    Shape::Int(_) => format!("*{at}"),
                    _ => at.to_string(),
                };
                self.add(of, &to, &at, left || mutable, deep);
            }
            Shape::Box(to) if deep < DEEP => self.add(of, &to, at, left, deep + 1),
            Shape::Record(def) if def.is_shared() => {
                let held = def.args.first().filter(|_| !def.name.ends_with("Weak"));
                if let Some(to) = held.filter(|_| deep < DEEP) {
                    self.add(of, to, at, left, deep + 1);
                }
            }
            Shape::Record(def) if deep < DEEP && !def.is_walker() => {
                for (i, f) in def.fields.iter().enumerate() {
                    let name = f.name.clone().unwrap_or(i.to_string());
                    self.add(of, &f.ty, &format!("{at}.{name}"), left, deep + 1);
                }
            }
            _ => {}
        }
    }

    fn of(env: &Linked<'_>, subject: &Subject<'_>, claim: &Claim<'_>) -> Sizes {
        let of = Layouts::of(env);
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
            out.extend(lines(&size).filter(|b| !out.contains(b)).collect::<Vec<_>>());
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

/// The bounds that are linear in one size.
fn lines(size: &str) -> impl Iterator<Item = String> {
    LINES.iter().map(move |(each, more)| format!("{each} * {size} + {more}"))
}

/// A clause that says that a function takes no longer.
pub(crate) fn takes_at_most(bound: &str) -> String {
    format!("steps() <= {bound}")
}

/// A bound that a function keeps, and the code of which each call was counted as one step.
pub(crate) type Timed = (String, BTreeSet<String>);

/// The times that are tried for a function, the shortest first.
#[derive(Debug)]
pub(crate) struct Times {
    all: Vec<String>,
    /// What there is to measure them by, for a message.
    pub(crate) by: String,
}

impl Times {
    /// `less` is a size that gets less each time that the function calls itself.
    pub(crate) fn of(
        env: &Linked<'_>,
        subject: &Subject<'_>,
        claim: &Claim<'_>,
        less: Option<&String>,
    ) -> Times {
        let sizes = Sizes::of(env, subject, claim);
        let mut all = sizes.bounds();
        let by_less = less.into_iter().flat_map(|size| lines(size));
        let by_less: Vec<String> = by_less.filter(|b| !all.contains(b)).collect();
        // The one that counts all there is stays the last. It is looked at for an example.
        all.splice(CONSTANT.len()..CONSTANT.len(), by_less);
        Times { all, by: sizes.text() }
    }

    /// The contract without what need not be asked again: what the function gives back is of no
    /// matter where it does not call itself.
    fn bare(claim: &Claim<'_>) -> FnContract {
        let mut contract = claim.contract.clone();
        if contract.decreases.is_empty() {
            contract.ensures.clear();
        }
        contract
    }

    /// The first that the function keeps, with the code of which each call was counted as one step,
    /// or the report of the last that it was not shown to.
    pub(crate) fn first(
        &self,
        env: &Linked<'_>,
        subject: &Subject<'_>,
        claim: &Claim<'_>,
        options: RunOptions,
    ) -> Result<Result<Timed, Option<MirReport>>, String> {
        // A call to itself is answered by all that is promised, so each is asked alone.
        let at_once = if claim.contract.decreases.is_empty() { self.all.len() } else { 1 };
        let mut last = None;
        for set in self.all.chunks(at_once.max(1)) {
            let mut contract = Self::bare(claim);
            let clauses: Vec<String> = set.iter().map(|b| takes_at_most(b)).collect();
            contract.ensures.extend(clauses.iter().cloned());
            let claim = Claim { contract: &contract, ..claim.clone() };
            match find_bound(env, subject, &claim, options.again(), &clauses)? {
                Ok((i, one_each)) => return Ok(Ok((set[i].clone(), one_each))),
                Err(report) => last = Some(report),
            }
        }
        Ok(Err(last))
    }

    /// An input that takes longer than the shortest of the times that count all there is, and that
    /// time.
    pub(crate) fn longer(
        &self,
        env: &Linked<'_>,
        subject: &Subject<'_>,
        claim: &Claim<'_>,
        options: RunOptions,
    ) -> Option<(String, &str)> {
        let low = &self.all[self.all.len().saturating_sub(LINES.len())];
        let mut contract = Self::bare(claim);
        contract.ensures.push(takes_at_most(low));
        let claim = Claim { contract: &contract, ..claim.clone() };
        Some((find_slow(env, subject, &claim, options.again())?, low))
    }
}
