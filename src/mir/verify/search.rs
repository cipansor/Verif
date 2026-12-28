//! What is true of every value of a struct, where nobody wrote it down.
//!
//! A function that is given a struct is run with anything at all in its fields, and is then
//! wrong for a `Stack` whose `len` is more than it has room for. There is no such `Stack`, and
//! an `invariant:` can say so. Where there is none, clauses that are often true of such structs
//! are guessed from the types of the fields that are not `pub`. All of them are taken to be true
//! of what each function is given that could break one, and those are struck out that one of the
//! functions does not keep, until all of them keep all that is left. That is the same induction
//! that stands behind an invariant that is written, and rests on the same things.
//!
//! What a function has in between counts as well when it gives that to another one. Of an invariant
//! that is written, those who break it are checked in the same run, or named there. Nobody has to
//! look at the function that breaks what was found, so there must be none.
//!
//! A function that never returns leaves nothing behind, so none has to be shown to return. One
//! that panics may: somebody can catch the panic and look at what was behind a `&mut`. What is
//! found is true there as well.

use crate::mir::exec::invariant::unreadable;
use crate::mir::exec::{self, Kept, Layouts, Resolved, Shape, Subject};
use crate::mir::link::Linked;
use crate::mir::parse::{Callee, Len, MirFn, Operand, Place, Term, Ty};
use crate::mir::spec::Specs;
use crate::mir::spec::krate::{By, Item, Owner, SourceFn, StructDef};
use crate::mir::verify::driver::in_parallel;
use crate::mir::verify::function::Check;
use crate::mir::verify::report::Found;
use crate::mir::verify::targets::Target;
use crate::mir::verify::touches::{Bodies, Touches};
use crate::smt;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

/// How many clauses are tried for one struct.
const MAX_GUESSES: usize = 32;

/// A clause that may be true of every value of a struct.
#[derive(Clone, Debug)]
struct Guess {
    says: String,
    /// What it means nothing without: clauses before it, by what they say.
    needs: Vec<String>,
}

/// A search for what is true of the structs of a crate.
pub(super) struct Search<'p> {
    /// The crate as it is written.
    written: Linked<'p>,
    bodies: Bodies<'p>,
    /// The crate, with what was found so far.
    pub(super) specs: Specs,
    /// How each function is looked at.
    pub(super) how: Check,
    pub(super) jobs: usize,
    /// When it has to be over.
    pub(super) until: Option<Instant>,
}

/// What came of the search for one struct.
pub(super) struct Result {
    pub(super) found: Option<Found>,
    /// Whether more time would find no more.
    pub(super) settled: bool,
}

impl<'p> Search<'p> {
    pub(super) fn new(env: &Linked<'p>, how: Check, jobs: usize) -> Search<'p> {
        let written = env.with(env.specs);
        let bodies = Bodies::new(env);
        Search { written, bodies, specs: env.specs.clone(), how, jobs, until: None }
    }

    /// The crate with what was found so far.
    fn env(&self) -> Linked<'_> {
        self.written.with(&self.specs)
    }

    /// The structs without an invariant that some functions are given, or that they give to code
    /// that is not here to be written to, those first that are in others.
    pub(super) fn structs_of(&self, bodies: &[usize]) -> Vec<String> {
        let krate = &self.specs.krate;
        let layouts = Layouts::new(krate);
        let mut all = BTreeSet::new();
        let mut seen = BTreeSet::new();
        for f in bodies.iter().map(|b| self.written.at(*b)) {
            let given = f.arg_locals.iter().filter_map(|l| f.ty_of(*l));
            for ty in given.chain(self.lent(f, &layouts)) {
                if seen.insert(ty.label()) {
                    all.extend(layouts.structs_in(ty).into_iter().flatten());
                }
            }
        }
        let alone = |path: &String| match krate.type_named(path) {
            Ok(Some((_, Item::Struct(i)))) => krate.structs[i].invariant.is_none(),
            _ => false,
        };
        let size = |path: String| {
            let within = layouts.structs_in(&Ty::Other(path.clone()));
            (within.map_or(usize::MAX, |all| all.len()), path)
        };
        let mut all: Vec<_> = all.into_iter().filter(alone).map(size).collect();
        all.sort();
        all.into_iter().map(|(_, path)| path).collect()
    }

    /// The type of each `&mut` that a function passes to code that is not here. What is left
    /// there is known by nothing else than what is always true of it.
    fn lent<'f>(&self, f: &'f MirFn, layouts: &Layouts<'_>) -> Vec<&'f Ty> {
        let mut all = Vec::new();
        for b in f.blocks.iter().filter(|b| !b.cleanup) {
            let Term::Call { callee: Callee::Name(name), args, .. } = &b.term else { continue };
            let is_whole = |p: &&Place| p.proj.is_empty();
            let locals = args.iter().filter_map(Operand::place).filter(is_whole).map(|p| p.local);
            let lent = locals.filter_map(|l| f.ty_of(l));
            let lent = lent.filter(|ty| matches!(ty, Ty::Ref { mutable: true, .. }));
            let lent: Vec<&Ty> = lent.collect();
            if !lent.is_empty()
                && !matches!(self.written.resolve(layouts, name), Resolved::Body(..))
            {
                all.extend(lent);
            }
        }
        all
    }

    /// The functions that have a value of one of the structs in their hands, or could.
    pub(super) fn concerned(&self, found: &[Found], targets: &[Target]) -> BTreeSet<usize> {
        let layouts = Layouts::new(&self.specs.krate);
        let mut types: BTreeMap<String, bool> = BTreeMap::new();
        let mut has_one = |ty: &Ty| {
            *types.entry(ty.label()).or_insert_with(|| {
                let all = layouts.structs_in(ty);
                all.is_none_or(|all| found.iter().any(|f| all.contains(&f.of)))
            })
        };
        let bodies = targets.iter().map(|t| t.body).filter(|_| !found.is_empty());
        bodies.filter(|b| self.written.at(*b).locals.iter().any(|(_, ty)| has_one(ty))).collect()
    }

    fn number(&self, path: &str) -> Option<usize> {
        match self.specs.krate.type_named(path) {
            Ok(Some((_, Item::Struct(i)))) => Some(i),
            _ => None,
        }
    }

    /// Take over what an earlier search found.
    pub(super) fn take(&mut self, found: &Found) {
        if let Some(i) = self.number(&found.of) {
            self.specs.krate.set_invariant(i, found.says.clone(), By::Search);
            for f in &mut self.specs.krate.fns {
                if found.but_for.contains(&f.path) {
                    f.loosens.push(found.of.clone());
                }
            }
        }
    }

    /// How the next function is looked at, if there is any time for one.
    fn time_left(&self) -> Option<Check> {
        let Some((all, one)) = self.until.zip(self.how.time_budget) else { return Some(self.how) };
        let left = all.saturating_duration_since(Instant::now());
        (!left.is_zero()).then(|| Check { time_budget: Some(one.min(left)), ..self.how })
    }

    /// Look for what is true of every value of a struct.
    pub(super) fn find(&mut self, path: &str) -> Result {
        let mut settled = true;
        let nothing = |settled| Result { found: None, settled };
        let Some(of) = self.number(path) else { return nothing(true) };
        let mut guesses = self.guesses(of);
        let mut kept: BTreeMap<usize, Kept> = BTreeMap::new();
        // The functions that need not keep it, by their numbers in the source.
        let mut freed: BTreeSet<usize> = BTreeSet::new();
        // Those of them that are given some without it.
        let mut misgiven: BTreeSet<usize> = BTreeSet::new();
        while !guesses.is_empty() {
            let Some(how) = self.time_left() else {
                self.forget(of);
                return nothing(false);
            };
            self.guess(of, &guesses);
            // What a function is given has it, or the function takes nothing to be true of it.
            let (free, broken) = self.given_without(&guesses, &kept);
            if !broken.is_empty() {
                strike(&mut guesses, broken);
                kept.retain(|_, k| !k.relied.contains(path));
                for f in std::mem::take(&mut misgiven).difference(&freed) {
                    self.specs.krate.fns[*f].loosens.retain(|p| p != path);
                }
                continue;
            }
            // Whoever took one that is freed to keep the guess is looked at again.
            let is_new = |f: &usize| !self.specs.krate.fns[*f].loosens.iter().any(|p| p == path);
            if free.iter().any(is_new) {
                kept.retain(|_, k| !k.leans);
            }
            for f in free {
                self.loosen(f, path);
                misgiven.insert(f);
            }
            let bodies = self.touching(of, None);
            let env = self.env();
            if kept.is_empty()
                && smt::with_fresh(|| unreadable(&env, &self.specs.krate.structs[of])).is_some()
            {
                self.forget(of);
                return nothing(true);
            }
            let is_free =
                |b: usize| env.source(b).is_some_and(|f| f.loosens.iter().any(|p| p == path));
            let left = bodies.into_iter().filter(|b| !kept.contains_key(b) && !is_free(*b));
            // What makes a value and is given none is the first to know what is not true.
            let mut layouts = Layouts::new(&self.specs.krate);
            layouts.only = Some(of);
            let (later, first): (Vec<_>, Vec<_>) = left.partition(|b| {
                let f = env.at(*b);
                let mut types = f.arg_locals.iter().filter_map(|l| f.ty_of(*l));
                types.any(|ty| layouts.has_invariant(ty))
            });
            let now = if first.is_empty() { later } else { first };
            if now.is_empty() {
                break;
            }
            let results =
                in_parallel(&now, self.jobs, &|b: &usize| keeps(&env, Check { body: *b, ..how }));
            let mut gone: BTreeSet<String> = BTreeSet::new();
            let mut unknown = Vec::new();
            let before = freed.len();
            for (&b, k) in now.iter().zip(results) {
                if k.broken.as_ref().is_some_and(BTreeSet::is_empty) {
                    kept.insert(b, k);
                    continue;
                }
                let asks = env.source(b).filter(|f| env.can_ask_its_caller(f));
                let is_kept = k
                    .broken
                    .as_ref()
                    .is_some_and(|broken| asks_too_much(&env, b, broken.iter().cloned()));
                if let Some(f) = asks.filter(|_| !is_kept) {
                    freed.extend(self.specs.krate.fns.iter().position(|g| std::ptr::eq(f, g)));
                    continue;
                }
                match &k.broken {
                    Some(broken) => gone.extend(broken.iter().cloned()),
                    None => unknown.push(b),
                }
                kept.insert(b, k);
            }
            if !unknown.is_empty() {
                // What it does to a value is not known, but for the fields that it does not touch.
                settled = false;
                for g in &guesses {
                    let about = self.touching(of, Some(&g.says));
                    if unknown.iter().any(|b| about.contains(b)) {
                        gone.insert(g.says.clone());
                    }
                }
            }
            if freed.len() > before {
                kept.retain(|_, k| !k.leans);
            }
            for f in &freed {
                self.loosen(*f, path);
            }
            if !gone.is_empty() {
                strike(&mut guesses, gone);
                kept.retain(|_, k| !k.relied.contains(path));
            }
        }
        // One of which nobody here makes a value has none, and anything is true of it.
        let env = self.env();
        let one = Touches::of_one(&env, &self.bodies, of, None);
        let made = kept.iter().any(|(b, k)| !k.relied.contains(path) || one.makes_one(*b));
        if guesses.is_empty() || !made {
            self.forget(of);
            return nothing(settled);
        }
        freed.retain(|f| !misgiven.contains(f));
        self.bind_again(of, path, &mut freed);
        freed.extend(misgiven);
        let fns = &self.specs.krate.fns;
        let mut found = Found { of: path.to_string(), ..Found::default() };
        found.says = without_the_weaker(guesses);
        found.but_for = freed.iter().map(|f| fns[*f].path.clone()).collect();
        let asked = freed.iter().map(|f| &fns[*f]).filter(|f| f.exported);
        found.as_long_as = asked.map(|f| self.label(f)).collect();
        self.specs.krate.set_invariant(of, found.says.clone(), By::Search);
        Result { found: Some(found), settled }
    }

    /// The functions that are given a value without all that is guessed of it, where these can do
    /// without, and what is not true of the others.
    fn given_without(
        &self,
        guesses: &[Guess],
        kept: &BTreeMap<usize, Kept>,
    ) -> (BTreeSet<usize>, BTreeSet<String>) {
        let env = self.env();
        let (mut free, mut gone) = (BTreeSet::new(), BTreeSet::new());
        for (to, broken) in kept.values().flat_map(|k| &k.misgiven) {
            let still = |says: &&String| guesses.iter().any(|g| g.says == **says);
            let mut broken = broken.iter().filter(still).cloned().peekable();
            if broken.peek().is_none() {
                continue;
            }
            let f = env.source(*to).filter(|f| env.can_ask_its_caller(f));
            let f = f.filter(|_| !asks_too_much(&env, *to, broken.clone()));
            let at = |f: &SourceFn| self.specs.krate.fns.iter().position(|g| std::ptr::eq(f, g));
            match f.and_then(at) {
                Some(f) => drop(free.insert(f)),
                None => gone.extend(broken),
            }
        }
        (free, gone)
    }

    /// Let a function off what is guessed of a struct.
    fn loosen(&mut self, f: usize, path: &str) {
        let of_it = &mut self.specs.krate.fns[f].loosens;
        if !of_it.iter().any(|p| p == path) {
            of_it.push(path.to_string());
        }
    }

    /// Take back what a function need not keep, where it keeps all that was left.
    fn bind_again(&mut self, of: usize, path: &str, freed: &mut BTreeSet<usize>) {
        for f in freed.clone() {
            self.specs.krate.fns[f].loosens.retain(|p| p != path);
            let env = self.env();
            let keeps_it = env.body(f).zip(self.time_left()).is_some_and(|(body, how)| {
                let k = keeps(&env, Check { body, ..how });
                k.misgiven.is_empty() && k.broken.is_some_and(|b| b.is_empty())
            });
            if keeps_it {
                freed.remove(&f);
            } else {
                self.specs.krate.fns[f].loosens.push(path.to_string());
            }
        }
        debug_assert!(self.specs.krate.structs[of].invariant.is_some());
    }

    fn label(&self, f: &SourceFn) -> String {
        match f.owner {
            Owner::Impl(i) => format!("{}::{}", self.specs.krate.impls[i].label, f.name),
            _ => f.path.clone(),
        }
    }

    fn guess(&mut self, of: usize, guesses: &[Guess]) {
        let says = guesses.iter().map(|g| g.says.clone()).collect();
        self.specs.krate.set_invariant(of, says, By::Guess);
    }

    fn forget(&mut self, of: usize) {
        self.specs.krate.set_invariant(of, Vec::new(), By::Contract);
        let path = self.specs.krate.structs[of].path.clone();
        self.specs.krate.fns.iter_mut().for_each(|f| f.loosens.retain(|p| *p != path));
    }

    /// The bodies that can break the guess, or one clause of it.
    fn touching(&self, of: usize, clause: Option<&str>) -> Vec<usize> {
        Touches::of_one(&self.env(), &self.bodies, of, clause).bodies()
    }

    /// What may be true of every value of a struct, by the types of its fields.
    fn guesses(&self, of: usize) -> Vec<Guess> {
        let krate = &self.specs.krate;
        let item = &krate.structs[of];
        let layouts = Layouts::new(krate);
        let alike = krate.types_ending(&item.path).filter(|(p, _)| *p == item.path).count();
        if item.invariant.is_some() || alike > 1 || layouts.made_elsewhere(item).is_some() {
            return Vec::new();
        }
        guesses(&layouts, item)
    }
}

/// Whether a function is better kept to a guess without these clauses than freed of all of it. One
/// that is freed is run in each call to it, which a large one is too large for, and these are
/// those that seldom hold.
fn asks_too_much(env: &Linked<'_>, body: usize, mut gone: impl Iterator<Item = String>) -> bool {
    exec::is_large(env.at(body)) && gone.all(|g| g.contains(" != 0") || g.contains(" < "))
}

/// Take clauses out, and those that mean nothing without them.
fn strike(guesses: &mut Vec<Guess>, mut gone: BTreeSet<String>) {
    // Each needs only what is before it.
    guesses.retain(|g| {
        let out = gone.contains(&g.says) || g.needs.iter().any(|n| gone.contains(n));
        if out {
            gone.insert(g.says.clone());
        }
        !out
    });
}

/// What the clauses say without those that another one implies.
fn without_the_weaker(guesses: Vec<Guess>) -> Vec<String> {
    let all: BTreeSet<&str> = guesses.iter().map(|g| g.says.as_str()).collect();
    let weaker = |g: &Guess| {
        let less = |of: &str, by: &str| {
            let (n, len) = of.split_once(by).unwrap_or((of, ""));
            // `x < n || x == 0` says that it is at most `n` too.
            let field = n.trim_end_matches(" as usize");
            let forms = [format!("{n} < {len}"), format!("({n}) < {len}")];
            let or_none = |f: &String| all.contains(format!("{f} || {field} == 0").as_str());
            forms.iter().any(|f| all.contains(f.as_str()) || or_none(f))
        };
        let is_needed = guesses.iter().any(|h| h.needs.contains(&g.says));
        match g.says.split_once(" || ") {
            Some((strict, _)) => all.contains(strict),
            None => g.says.contains(" <= ") && !is_needed && less(&g.says, " <= "),
        }
    };
    guesses.iter().filter(|g| !weaker(g)).map(|g| g.says.clone()).collect()
}

fn guesses(layouts: &Layouts<'_>, item: &StructDef) -> Vec<Guess> {
    let args: Vec<&str> = item.params.iter().map(|p| p.name.as_str()).collect();
    let ty = match args.as_slice() {
        [] => Ty::parse(&item.path),
        args => Ty::parse(&format!("{}<{}>", item.path, args.join(", "))),
    };
    let Shape::Record(def) = layouts.shape(&ty) else { return Vec::new() };
    // A number with its type, and how it is written as a `usize`.
    let mut numbers: Vec<(String, String)> = Vec::new();
    // How many elements there are, and whether they are of a kind that need not be written.
    let mut rows: Vec<(String, bool)> = Vec::new();
    let mut texts: Vec<String> = Vec::new();
    for (i, f) in def.fields.iter().enumerate() {
        let name = f.name.clone().unwrap_or(i.to_string());
        if item.open.contains(&name) {
            continue;
        }
        let it = format!("self.{name}");
        let row = |ty: &Ty| match layouts.shape(ty) {
            Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) => Some(layouts.is_uninit(&t)),
            Shape::Str | Shape::String => Some(false),
            _ => None,
        };
        if matches!(layouts.shape(f.ty.referent()), Shape::Str | Shape::String) {
            texts.push(it.clone());
        }
        match layouts.shape(&f.ty) {
            Shape::Int(int) if !int.is_signed() && int.width() <= 64 => {
                numbers.push((it, int.name().to_string()));
            }
            Shape::Pointer { to, raw: false, .. } | Shape::Box(to) => {
                rows.extend(row(&to).map(|open| (it, open)));
            }
            _ => rows.extend(row(&f.ty).map(|open| (it, open))),
        }
    }
    let size = |(it, ty): &(String, String)| match ty.as_str() {
        "usize" => it.clone(),
        _ => format!("{it} as usize"),
    };
    let mut lengths: Vec<String> = rows.iter().map(|(it, _)| format!("{it}.len()")).collect();
    // One that is how long an array is says nothing new.
    let has_a_row = |name: &str| {
        def.fields.iter().enumerate().any(|(i, f)| {
            let open = item.open.contains(&f.name.clone().unwrap_or(i.to_string()));
            !open && matches!(layouts.shape(&f.ty), Shape::Array(_, Len::Param(n)) if n == name)
        })
    };
    let counts = item.params.iter().filter(|p| p.constant == Some(Ty::Usize));
    lengths.extend(counts.map(|p| p.name.clone()).filter(|n| !has_a_row(n)));

    let mut out: Vec<Guess> = Vec::new();
    let mut add = |says: String, needs: &[&String]| {
        out.push(Guess { says, needs: needs.iter().map(|n| n.to_string()).collect() });
    };
    let at_most = |n: &(String, String), len: &String| format!("{} <= {len}", size(n));
    let pairs = |i: usize| numbers.iter().enumerate().filter(move |(j, _)| *j != i);
    for (i, n) in numbers.iter().enumerate() {
        for len in &lengths {
            add(at_most(n, len), &[]);
        }
        for (_, m) in pairs(i).filter(|(_, m)| m.1 == n.1) {
            add(format!("{} <= {}", n.0, m.0), &[]);
        }
    }
    for it in &texts {
        for n in numbers.iter().filter(|n| n.1 == "usize") {
            add(format!("{it}.is_char_boundary({})", n.0), &[]);
        }
    }
    for (it, _) in rows.iter().filter(|(_, open)| *open) {
        let len = format!("{it}.len()");
        for (i, n) in numbers.iter().enumerate() {
            add(format!("written({it}[..{}])", size(n)), &[&at_most(n, &len)]);
            for (_, m) in pairs(i).filter(|(_, m)| m.1 == n.1) {
                let within = [&format!("{} <= {}", n.0, m.0), &at_most(m, &len)];
                add(format!("written({it}[{}..{}])", size(n), size(m)), &within);
            }
        }
    }
    for (i, n) in numbers.iter().enumerate() {
        for len in &lengths {
            let less = match n.1.as_str() {
                "usize" => format!("{} < {len}", n.0),
                _ => format!("({}) < {len}", size(n)),
            };
            add(less.clone(), &[]);
            add(format!("{less} || {} == 0", n.0), &[]);
            for (_, m) in pairs(i).filter(|(j, _)| *j > i) {
                let rest = match m.1.as_str() {
                    "usize" => m.0.clone(),
                    _ => format!("({})", size(m)),
                };
                add(format!("{} <= {len} - {rest}", size(n)), &[&at_most(m, len)]);
            }
        }
        add(format!("{} != 0", n.0), &[]);
    }
    for (i, a) in rows.iter().enumerate() {
        for b in &rows[i + 1..] {
            add(format!("{}.len() == {}.len()", a.0, b.0), &[]);
        }
    }
    out.truncate(MAX_GUESSES);
    out
}

/// Which clauses of a guess a body keeps.
fn keeps(env: &Linked<'_>, how: Check) -> Kept {
    smt::with_fresh(|| {
        let nothing = Kept::default();
        if env.specs.unreadable().is_some() {
            return nothing;
        }
        let Ok(claim) = env.claim(how.body) else { return nothing };
        if claim.as_ref().is_some_and(|c| !c.contract.unknown.is_empty()) {
            return nothing;
        }
        let run = |of: &Subject<'_>| exec::find_kept(env, of, claim.as_ref(), how.options());
        let whole = run(&Subject::of(env, how.body));
        if whole.misgiven.is_empty() && whole.broken.as_ref().is_some_and(BTreeSet::is_empty) {
            return whole;
        }
        // For each type that there is, where it was not decided for whatever they are.
        let choices = env.choices(&Layouts::of(env), how.body).unwrap_or_default();
        if choices.is_empty() {
            return whole;
        }
        let mut all = Kept {
            broken: Some(BTreeSet::new()),
            misgiven: BTreeMap::new(),
            relied: whole.relied.clone(),
            leans: whole.leans,
        };
        for c in &choices {
            let one = run(&Subject::with(env, how.body, c));
            all.relied.extend(one.relied);
            all.leans |= one.leans;
            for (to, broken) in one.misgiven {
                all.misgiven.entry(to).or_default().extend(broken);
            }
            match (&mut all.broken, one.broken) {
                (Some(all), Some(broken)) => all.extend(broken),
                _ => return whole,
            }
        }
        all
    })
}
