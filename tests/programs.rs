//! Random programs, run on every input and compared with what [`verify`] says of them.
//!
//! A program has three variables of two or three bits, so every state it can start in is
//! tried. What is looked for is a program that is said to be right and is not: a run that
//! breaks a promise, that ends with the postcondition false, or that does not end. For a
//! program without a loop and a call the other way round is checked too: one that is not
//! said to be right has a run that shows why.

use std::collections::BTreeMap;
use verif::smt::{self, Pred, Var, truth, word};
use verif::wp::{Established, Proc, Rule, Stmt, may_write, verify, verify_proc, wp};

/// A repeatable stream of numbers.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 33) % n as u64) as usize
    }

    fn chance(&mut self, one_in: usize) -> bool {
        self.below(one_in) == 0
    }

    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len())]
    }
}

/// What every variable is, by its index.
type State = BTreeMap<u32, u128>;

fn number(v: Var, s: &State) -> u128 {
    smt::evaluate(v, |i| Some(s[&i])).expect("a number")
}

fn holds(p: Pred, s: &State) -> bool {
    smt::evaluate_pred(p, |i| Some(s[&i])).expect("a truth value")
}

/// Why a run did not get to its end.
#[derive(Debug, PartialEq, Eq)]
enum Stop {
    /// What it assumes was false, so nothing is said of it.
    Excluded,
    /// It broke a promise.
    Broken(Rule),
    /// It was still going when there were more steps than states.
    Endless,
}

/// How a call is run.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Calls {
    /// By its body: arguments are copied in, and what it writes is copied out.
    Run,
    /// Not at all. This is wrong, and shows that a mistake would be seen.
    Ignored,
}

fn run(s: &Stmt<'_>, at: &mut State, calls: Calls) -> Result<(), Stop> {
    let promise = |p, at: &State, rule| if holds(p, at) { Ok(()) } else { Err(Stop::Broken(rule)) };
    match s {
        Stmt::Skip => {}
        Stmt::Assign { var, expr } => {
            let v = number(*expr, at);
            at.insert(smt::index(*var), v);
        }
        Stmt::AssignMany { binds } => {
            let values: Vec<u128> = binds.iter().map(|(_, e)| number(*e, at)).collect();
            at.extend(binds.iter().map(|(v, _)| smt::index(*v)).zip(values));
        }
        Stmt::Assume(p) => return if holds(*p, at) { Ok(()) } else { Err(Stop::Excluded) },
        Stmt::Assert(p) => promise(*p, at, Rule::Assertion)?,
        Stmt::Seq { first, second } => {
            run(first, at, calls)?;
            run(second, at, calls)?;
        }
        Stmt::If { cond, then_, else_ } => {
            run(if holds(*cond, at) { then_ } else { else_ }, at, calls)?;
        }
        Stmt::While { cond, invariant, body, .. } => {
            promise(*invariant, at, Rule::LoopEntry)?;
            let mut rounds = 0;
            while holds(*cond, at) {
                run(body, at, calls)?;
                promise(*invariant, at, Rule::LoopPreserve)?;
                rounds += 1;
                if rounds > 600 {
                    return Err(Stop::Endless);
                }
            }
        }
        Stmt::Call { .. } if calls == Calls::Ignored => {}
        Stmt::Call { proc_, actuals } => {
            let mut inside = at.clone();
            inside.extend(actuals.iter().map(|(v, a)| (smt::index(*v), number(*a, at))));
            promise(proc_.requires, &inside, Rule::CallRequires)?;
            run(proc_.body, &mut inside, calls)?;
            for (&i, &v) in &inside {
                let there = smt::var_named(i, smt::var_width(i));
                if may_write(proc_.body, there) {
                    let here = actuals.iter().find(|(v, _)| *v == there).map_or(there, |a| a.1);
                    at.insert(smt::index(here), v);
                }
            }
        }
    }
    Ok(())
}

/// Leaked on purpose: a statement borrows its parts, and a test ends soon.
fn keep<T>(t: T) -> &'static T {
    Box::leak(Box::new(t))
}

fn seq(all: Vec<Stmt<'static>>) -> Stmt<'static> {
    let join = |second, first| Stmt::Seq { first: keep(first), second: keep(second) };
    all.into_iter().rev().reduce(join).unwrap_or(Stmt::Skip)
}

/// Makes programs over some variables.
struct Maker {
    r: Random,
    w: u8,
    vars: [Var; 3],
    procs: Vec<Proc<'static>>,
    /// What the program that is being made has in it.
    loops: usize,
    calls: usize,
}

impl Maker {
    fn new(seed: u64) -> Maker {
        let mut r = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let w = 2 + u8::from(r.chance(4));
        let vars = [0; 3].map(|_| smt::var(w));
        let procs = procedures(w, vars);
        Maker { r, w, vars, procs, loops: 0, calls: 0 }
    }

    fn var(&mut self) -> Var {
        self.r.pick(&self.vars)
    }

    fn constant(&mut self) -> Var {
        word(self.r.below(1 << self.w) as u128, self.w)
    }

    fn expr(&mut self, depth: usize) -> Var {
        if depth == 0 || self.r.chance(3) {
            return if self.r.chance(2) { self.constant() } else { self.var() };
        }
        const OPS: [fn(Var, Var) -> Var; 6] =
            [smt::add, smt::sub, smt::mul, smt::band, smt::bxor, smt::udiv];
        let op = self.r.pick(&OPS);
        let (x, y) = (self.expr(depth - 1), self.expr(depth - 1));
        if self.r.chance(6) { smt::ite(smt::ult(x, y), x, y) } else { op(x, y) }
    }

    fn pred(&mut self, depth: usize) -> Pred {
        let of = [smt::eq, smt::ult, smt::ule, smt::slt];
        if depth == 0 || self.r.chance(3) {
            let (op, x, y) = (self.r.pick(&of), self.var(), self.expr(1));
            return op(x, y);
        }
        let (p, q) = (self.pred(depth - 1), self.pred(depth - 1));
        match self.r.below(5) {
            0 => smt::not(p),
            1 => smt::and(p, q),
            2 => smt::iff(p, q),
            _ => smt::or(p, q),
        }
    }

    fn block(&mut self, depth: usize) -> Stmt<'static> {
        let n = 1 + self.r.below(3);
        seq((0..n).map(|_| self.stmt(depth)).collect())
    }

    fn stmt(&mut self, depth: usize) -> Stmt<'static> {
        match self.r.below(if depth == 0 { 10 } else { 15 }) {
            0..=4 => Stmt::Assign { var: self.var(), expr: self.expr(2) },
            5 => {
                let [a, b, _] = self.vars;
                let binds = [(a, self.expr(1)), (b, self.expr(1))];
                Stmt::AssignMany { binds: keep(binds) }
            }
            6 => {
                // Often one that is true: of a variable that was just given a value.
                let (v, e) = (self.var(), self.expr(0));
                let set = Stmt::Assign { var: v, expr: e };
                let p = if self.r.chance(2) { smt::ule(v, smt::bor(v, e)) } else { self.pred(1) };
                seq(vec![set, Stmt::Assert(p)])
            }
            7 => Stmt::Assume(self.pred(1)),
            8 | 9 => self.call(),
            10..=12 => Stmt::If {
                cond: self.pred(1),
                then_: keep(self.block(depth - 1)),
                else_: keep(self.block(depth - 1)),
            },
            _ => self.count(depth - 1),
        }
    }

    /// A loop that counts, with more in it, and an invariant that may be wrong.
    fn count(&mut self, depth: usize) -> Stmt<'static> {
        self.loops += 1;
        let (i, end) = (self.var(), self.constant());
        let step = word(1 + self.r.below(4) as u128 / 3, self.w);
        let next = Stmt::Assign { var: i, expr: smt::add(i, step) };
        let more = match self.r.below(5) {
            0 | 1 => Stmt::Skip,
            2 | 3 => Stmt::Assign { var: self.var(), expr: self.expr(1) },
            _ => self.block(depth),
        };
        let cond = if self.r.chance(8) { truth(true) } else { smt::ult(i, end) };
        let invariant = match self.r.below(6) {
            0..=2 => smt::ule(i, end),
            3 => truth(true),
            4 => smt::or(smt::ule(i, end), self.pred(0)),
            _ => self.pred(1),
        };
        let variant = match self.r.below(5) {
            0 => None,
            1 => Some(self.expr(1)),
            _ => Some(smt::sub(end, i)),
        };
        let body = keep(seq(vec![more, next]));
        let count = Stmt::While { cond, invariant, variant, body };
        if self.r.chance(3) {
            return count;
        }
        seq(vec![Stmt::Assign { var: i, expr: word(0, self.w) }, count])
    }

    /// A call, whose arguments may be anything, in and out of the same variable included.
    fn call(&mut self) -> Stmt<'static> {
        self.calls += 1;
        let p = self.r.below(self.procs.len());
        let proc_ = keep(self.procs[p]);
        let mut actuals = Vec::new();
        for i in 0..smt::var_width(100).max(4) as u32 {
            let there = smt::var_named(100 + i, self.w);
            let written = may_write(proc_.body, there);
            let here = if written { self.var() } else { self.expr(1) };
            actuals.push((there, here));
        }
        Stmt::Call { proc_, actuals: keep(actuals) }
    }
}

/// Procedures that keep their contracts. The parameters are the variables 100 to 103, and
/// some use the caller's variables too.
fn procedures(w: u8, [g, h, _]: [Var; 3]) -> Vec<Proc<'static>> {
    let [x, y, r, q] = [100, 101, 102, 103].map(|i| smt::var_named(i, w));
    let one = word(1, w);
    let set = |var, expr| Stmt::Assign { var, expr };
    let proc_ = |name, requires, ensures, body: Stmt<'static>| {
        let body = keep(body);
        Proc { name, requires, ensures, body }
    };
    let next = proc_(
        "next",
        smt::ult(x, smt::all_ones(w)),
        smt::and(smt::eq(r, smt::add(x, one)), smt::ult(x, r)),
        set(r, smt::add(x, one)),
    );
    let through = Stmt::Call { proc_: keep(next), actuals: keep([(x, y), (r, q)]) };
    let end = smt::all_ones(w);
    vec![
        next,
        // Both a parameter and a result.
        proc_("swap", truth(true), smt::ule(r, q), {
            let order = Stmt::AssignMany { binds: keep([(r, q), (q, r)]) };
            Stmt::If { cond: smt::ult(q, r), then_: keep(order), else_: keep(Stmt::Skip) }
        }),
        // A contract that says less than what is done.
        proc_("some", truth(true), smt::ule(r, x), set(r, smt::band(x, y))),
        // It writes a variable of the caller, and says so.
        proc_("mark", truth(true), smt::eq(g, x), set(g, x)),
        // It does and does not say so.
        proc_("hide", smt::ule(x, y), truth(true), set(h, y)),
        // It reads one: what it gives depends on that and not on where that goes.
        proc_("read", truth(true), smt::eq(r, smt::bxor(g, x)), {
            seq(vec![set(q, x), set(r, smt::bxor(g, q))])
        }),
        // It calls another.
        proc_("again", smt::ult(y, end), smt::and(smt::ult(y, r), smt::eq(q, r)), {
            seq(vec![through, set(r, q)])
        }),
        // It has a loop that ends, and one that may not.
        proc_("climb", truth(true), smt::eq(r, end), {
            let body = keep(set(r, smt::add(r, one)));
            let variant = Some(smt::sub(end, r));
            Stmt::While { cond: smt::ult(r, end), invariant: truth(true), variant, body }
        }),
        proc_("wait", truth(true), smt::eq(x, end), {
            let cond = smt::not(smt::eq(x, end));
            Stmt::While { cond, invariant: truth(true), variant: None, body: keep(Stmt::Skip) }
        }),
    ]
}

/// Every state, with the parameters of the procedures holding anything.
fn states(m: &mut Maker) -> Vec<State> {
    let w = u32::from(m.w);
    let mut all = Vec::new();
    for bits in 0..1u128 << (3 * w) {
        let mask = (1 << w) - 1;
        let mut s: State = (0..3).map(|i| (i, bits >> (i * w) & mask)).collect();
        s.extend((100..104).map(|i| (i, m.r.below(1 << w) as u128)));
        all.push(s);
    }
    all
}

#[derive(Default, Debug)]
struct Seen {
    total: usize,
    partial: usize,
    refused: usize,
    with_loop: usize,
    with_call: usize,
}

/// Make a program from a seed and compare. Gives how it went wrong, if it did.
fn compare(seed: u64, calls: Calls, seen: &mut Seen) -> Option<String> {
    smt::with_fresh(|| {
        let mut m = Maker::new(seed);
        let program = m.block(2);
        let pre = if m.r.chance(3) { truth(true) } else { m.pred(1) };
        let mut post = m.pred(2);
        if m.r.chance(2) {
            // One that has a better chance of being true.
            let v = m.var();
            post = smt::or(post, smt::ule(v, m.constant()));
        }
        let report = verify(&program, pre, post);
        let whole = smt::prove_implies(pre, wp(post, &program));
        let starts: Vec<State> = states(&mut m).into_iter().filter(|s| holds(pre, s)).collect();
        let wrong = starts.iter().find_map(|start| {
            let mut at = start.clone();
            let end = run(&program, &mut at, calls);
            let fine = match &end {
                Ok(()) => holds(post, &at),
                Err(Stop::Excluded) => true,
                Err(Stop::Broken(_)) => false,
                Err(Stop::Endless) => !report.terminates(),
            };
            (!fine).then(|| format!("from {start:?} to {at:?}: {end:?}"))
        });
        let shown = format!("seed {seed}\n{program:#?}\npre {pre:?} post {post:?}\n{report:?}");
        match report.establishes() {
            Established::Nothing => seen.refused += 1,
            shows => {
                *(if shows == Established::Total { &mut seen.total } else { &mut seen.partial }) +=
                    1;
                seen.with_loop += usize::from(m.loops > 0);
                seen.with_call += usize::from(m.calls > 0);
                if let Some(wrong) = wrong {
                    return Some(format!("{wrong}\n{shown}"));
                }
            }
        }
        // The one formula says no more than the claims, and no less, except that it is
        // about runs that end.
        let empty = [Rule::VacuousPrecondition, Rule::VacuousAssume, Rule::DivergentCall];
        let nothing_shown = report.claims().any(|(r, _)| empty.contains(&r));
        let right = report.claims().all(|(r, proved)| proved || r == Rule::LoopVariant);
        if whole.is_proved() && !right && !nothing_shown {
            return Some(format!("`wp` alone proves it\n{shown}"));
        }
        if report.is_verified() && !whole.is_proved() {
            return Some(format!("`wp` alone does not prove it\n{shown}"));
        }
        let exact = m.loops == 0 && m.calls == 0 && !nothing_shown;
        if exact && !report.is_verified() && wrong.is_none() {
            return Some(format!("no run is wrong\n{shown}"));
        }
        None
    })
}

fn sweep(seeds: std::ops::Range<u64>) {
    let mut seen = Seen::default();
    for seed in seeds.clone() {
        if let Some(wrong) = compare(seed, Calls::Run, &mut seen) {
            panic!("{wrong}");
        }
    }
    // A sweep in which nothing is proved would find nothing.
    let some = (seeds.end - seeds.start) as usize / 100;
    let enough = [seen.total, seen.partial, seen.refused, seen.with_loop, seen.with_call];
    assert!(enough.iter().all(|n| *n > some), "{seen:?}");
}

#[test]
fn what_is_verified_is_right_1() {
    sweep(0..1500);
}

#[test]
fn what_is_verified_is_right_2() {
    sweep(1500..3000);
}

#[test]
fn what_is_verified_is_right_3() {
    sweep(3000..4500);
}

/// Where calls do nothing the comparison finds a difference, so it would find a mistake
/// about them.
#[test]
fn the_comparison_can_fail() {
    let mut seen = Seen::default();
    let wrong = (0..1000).filter(|&s| compare(s, Calls::Ignored, &mut seen).is_some()).count();
    assert!(wrong > 0);
}

#[test]
fn the_procedures_keep_their_contracts() {
    for w in [2, 3] {
        smt::with_fresh(|| {
            let vars = [0; 3].map(|_| smt::var(w));
            for p in procedures(w, vars) {
                let shows = verify_proc(&p).establishes();
                let want = if p.name == "wait" { Established::Partial } else { Established::Total };
                assert_eq!(shows, want, "{}", p.name);
            }
        });
    }
}
