//! One function against its contract.

use crate::mir::contract::{Clause, Need, Scope, Truth};
use crate::mir::exec::budget::TimeBudget;
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::obligation::{MirReport, Obligation, ObligationKind};
use crate::mir::exec::state::{Region, State};
use crate::mir::exec::symbols::{Show, Witness};
use crate::mir::exec::value::Value;
use crate::mir::link::{Claim, Linked};
use crate::mir::parse::{Int, MirFn, Ty};
use crate::mir::spec::FnContract;
use crate::mir::spec::krate::SourceFn;
use crate::smt::{self, Pred, Var, Verdict};
use std::collections::{BTreeMap, BTreeSet};

/// What a function promises, read.
#[derive(Clone, Debug, Default)]
pub(crate) struct Promises {
    pub(crate) requires: Vec<Clause>,
    pub(crate) ensures: Vec<Clause>,
    pub(crate) invariant: Option<Clause>,
    pub(crate) variant: Option<Clause>,
    pub(crate) decreases: Option<Clause>,
    pub(crate) unwind: Option<u32>,
}

impl Promises {
    /// Read a contract, or say why it cannot be checked.
    pub(crate) fn read(c: &FnContract) -> Result<Promises, String> {
        let one = |texts: &[String], what: &str| -> Result<Option<Clause>, String> {
            match texts {
                [] => Ok(None),
                [t] => Clause::read(t).map(Some).map_err(|e| format!("unreadable `{what}`: {e}")),
                _ => Err(match what {
                    "invariant" => "several `invariant:` clauses, and there is no way to say \
                                    which loop each belongs to"
                        .into(),
                    _ => "several `decreases:` clauses, and there is no way to say which measure \
                          the recursion counts down"
                        .into(),
                }),
            }
        };
        let all = |texts: &[String], what: &str| {
            Clause::read_all(texts).map_err(|e| format!("unreadable `{what}`: {e}"))
        };
        let variant: Vec<String> = c.variant.iter().cloned().collect();
        let p = Promises {
            requires: all(&c.requires, "requires")?,
            ensures: all(&c.ensures, "ensures")?,
            invariant: one(&c.invariants, "invariant")?,
            variant: one(&variant, "variant")?,
            decreases: one(&c.decreases, "decreases")?,
            unwind: c.unwind,
        };
        if p.variant.is_some() && p.invariant.is_none() {
            return Err("a `variant:` was declared with no `invariant:`; the measure needs the \
                        loop the invariant locates"
                .into());
        }
        Ok(p)
    }

    fn clauses(&self) -> impl Iterator<Item = &Clause> {
        self.requires
            .iter()
            .chain(&self.ensures)
            .chain(&self.invariant)
            .chain(&self.variant)
            .chain(&self.decreases)
    }
}

/// The function being verified.
pub(crate) struct Root<'a> {
    pub(crate) f: &'a MirFn,
    pub(crate) promises: Promises,
    pub(crate) unwind: Option<u32>,
    /// The header of the loop its `invariant:` describes.
    pub(crate) cut: Option<usize>,
    /// The arguments as they were passed, under the contract's names for them.
    pub(crate) args: BTreeMap<String, Value>,
    /// Those names, in the order of the parameters.
    pub(crate) param_names: Vec<String>,
    /// Its const parameters. They are inputs like the arguments: any value of the type.
    pub(crate) params: BTreeMap<String, Value>,
    /// The constants its contract names.
    pub(crate) consts: BTreeMap<String, Value>,
    pub(crate) entry: Memory,
    /// Its `decreases:` measure at entry.
    pub(crate) measure: Option<(Var, Int)>,
}

/// What a clause is read against.
pub(crate) struct Names<'n> {
    pub(crate) values: &'n BTreeMap<String, Value>,
    pub(crate) ambiguous: &'n BTreeSet<String>,
    pub(crate) consts: &'n BTreeMap<String, Value>,
}

/// The time a run may take, and the build it is about.
#[derive(Clone, Copy, Debug)]
pub struct RunOptions {
    pub clock: Option<TimeBudget>,
    /// False when the build has its overflow checks off.
    pub overflow_checks: bool,
}

/// The outcome of a run: what it found, and how to show a counterexample.
#[derive(Debug)]
pub struct Run {
    pub report: MirReport,
    pub witness: Witness,
}

/// Run a function against its contract. `Err` says why the contract cannot be
/// checked at all.
pub(crate) fn verify_fn(
    env: &Linked<'_>,
    f: &MirFn,
    claim: Option<&Claim<'_>>,
    options: RunOptions,
) -> Result<Run, String> {
    let promises = claim.map(|c| Promises::read(c.contract)).transpose()?.unwrap_or_default();
    let root = Root {
        f,
        unwind: promises.unwind,
        cut: None,
        args: BTreeMap::new(),
        param_names: Vec::new(),
        params: BTreeMap::new(),
        consts: BTreeMap::new(),
        entry: Memory::default(),
        measure: None,
        promises,
    };
    let mut m = Machine::new(env, root, options.clock, options.overflow_checks);
    m.verify(claim)?;
    Ok(Run { report: m.report, witness: m.cx.witness() })
}

impl<'a> Machine<'a> {
    fn verify(&mut self, claim: Option<&Claim<'_>>) -> Result<(), String> {
        let f = self.root.f;
        if self.out_of_budget() {
            return Ok(());
        }
        let inherited = claim.filter(|c| c.inherited);
        let mut locals = Vec::new();
        for (i, &l) in f.arg_locals.iter().enumerate() {
            // A trait's contract calls the parameters what the trait does. The two lists
            // are one, position by position.
            let name = match inherited {
                Some(c) => {
                    let params = c.source.params.as_ref().filter(|p| p.len() == f.arg_locals.len());
                    let params = params.ok_or_else(|| {
                        format!("the parameters of `{}` could not be read", c.source.path)
                    })?;
                    params[i].name.clone().unwrap_or(format!("_{l}"))
                }
                None => f.name_of(l),
            };
            let ty = f.ty_of(l).cloned().unwrap_or(Ty::Other("?".into()));
            let value = match self.cx.layouts.shape(&ty) {
                Shape::Int(int) => {
                    self.cx.word(self.cx.argument(l, int.width(), &name, Show::Int(int)), int)
                }
                Shape::Bool => Value::Bool(self.cx.argument(l, 1, &name, Show::Bool).eq_val(1)),
                _ => self.cx.any(&ty, &name),
            };
            locals.push((l, value.clone()));
            self.root.param_names.push(name.clone());
            if self.root.args.insert(name.clone(), value).is_some() {
                return Err(format!("two parameters are both called `{name}`"));
            }
        }
        if inherited.is_none() {
            // `let k = i;` of a `Copy` argument makes no local: the dump records `k` as
            // another name of `i`.
            for (alias, l) in f.alias_locals() {
                if let Some((_, v)) = locals.iter().find(|(m, _)| *m == l) {
                    self.root.args.entry(alias).or_insert_with(|| v.clone());
                }
            }
        }
        for (name, ty) in self.env.number(f).map_or(Vec::new(), |i| self.env.const_params(i)) {
            let value = match self.env.is_constant_too(name) {
                false => self.cx.any(ty, name),
                true => Value::Unknown,
            };
            self.root.params.insert(name.to_string(), value);
        }
        let promises = self.root.promises.clone();
        let clauses: Vec<&Clause> = promises.clauses().collect();
        let known: BTreeSet<String> = self
            .root
            .args
            .keys()
            .cloned()
            .chain(f.local_names.values().cloned())
            .chain(["ret".to_string(), "result".to_string()])
            .collect();
        if let Some(c) = claim {
            self.root.consts = self.contract_consts(&clauses, &known, c.source)?;
        }

        // The precondition. A subscript or a division in it has to be meaningful
        // wherever the precondition itself holds.
        let mem = Memory::default();
        let mut st = State::new(smt::truth(true), mem.clone());
        let pre = self.at_entry(&promises.requires, None);
        let (pre, mut needs) = pre.map_err(|e| format!("unreadable `requires`: {e}"))?;
        st.assume(pre.yes);
        st.absorb(&self.cx);

        // Read the other clauses once against arbitrary values of the right types,
        // so one that cannot be read is refused even if no path gets to it.
        if !promises.ensures.is_empty() {
            let ret = self.cx.any(&f.ret_ty, "ret");
            let post = self.at_entry(&promises.ensures, Some(&ret));
            let (_, more) = post.map_err(|e| format!("unreadable `ensures`: {e}"))?;
            needs.extend(more.into_iter().filter(|n| n.of_entry));
        }
        if let Some(c) = &promises.decreases {
            let names = BTreeSet::new();
            let scope = self.scope(&self.root.args, &names, &self.root.consts, &mem, None, None);
            let m = scope.measure(&c.expr);
            let (v, int, more) =
                m.map_err(|e| format!("unreadable `decreases`: {}", c.blame(e)))?;
            needs.extend(more);
            self.root.measure = Some((v, int));
        }
        st.absorb(&self.cx);

        let mut pins = [(0u32, 0u64); smt::MAX_PINS];
        let n = smt::pinned_vars(st.path, &mut pins);
        self.pins = pins[..n].to_vec();
        self.cx.pin(&self.pins);

        for need in needs {
            if self.out_of_budget() {
                return Ok(());
            }
            if self.prove(st.path, need.cond) != Verdict::Valid {
                return Err(format!(
                    "a symbolic index is not known to be in range: the precondition does not \
                     imply {}, and the clause means nothing without it",
                    need.what
                ));
            }
        }
        if self.out_of_budget() {
            return Ok(());
        }
        if !promises.requires.is_empty() && self.find(st.path) == Verdict::Unsat {
            self.oblige(ObligationKind::VacuousPrecondition, Verdict::Unsat);
            return Ok(());
        }
        let Some(entry) = f.blocks.first().map(|b| b.id) else {
            self.unknown("function has no basic blocks");
            return Ok(());
        };
        if promises.invariant.is_some() {
            self.root.cut = self.cfg(f).first_loop();
            if self.root.cut.is_none() {
                self.unknown("an `invariant:` was declared but no loop was found to attach it to");
                return Ok(());
            }
        }
        let frame = crate::mir::exec::state::Frame { f, call: 0, depth: 0, cfg: self.cfg(f) };
        for (l, value) in locals {
            let _ = st.mem.write(&self.cx, &frame.local(l), value, || Value::Unknown);
        }
        self.root.entry = st.mem.clone();
        let mut region = Region::body(entry, st);
        self.run(&frame, &mut region);
        for st in region.returned {
            self.returned(st);
        }
        Ok(())
    }

    /// Check the postcondition on a path that returned.
    pub(crate) fn returned(&mut self, mut st: State) {
        self.report.returned_paths += 1;
        if self.root.promises.ensures.is_empty() || self.out_of_budget() {
            return;
        }
        let ret = crate::mir::exec::value::Loc::slot(crate::mir::exec::value::Slot::Local {
            call: 0,
            local: 0,
        });
        let ret = st.mem.read(&self.cx, &ret);
        st.absorb(&self.cx);
        let entry = self.root.entry.clone();
        let none = BTreeSet::new();
        let names = Names { values: &self.root.args, ambiguous: &none, consts: &self.root.consts };
        let post =
            self.holds(&self.root.promises.ensures, names, &st.mem, Some(&entry), Some(&ret));
        match post {
            Err(e) => self.unknown(format!("unreadable `ensures`: {e}")),
            Ok((post, needs)) => {
                st.absorb(&self.cx);
                if let Err(why) = self.meaningful(st.path, &needs) {
                    self.unknown(why);
                    return;
                }
                let verdict = self.prove(st.path, post.yes);
                self.report
                    .obligations
                    .push(Obligation { kind: ObligationKind::Postcondition, verdict });
            }
        }
    }

    /// The contract's clauses at entry, with `ret` standing for `ret` when given.
    fn at_entry(
        &self,
        clauses: &[Clause],
        ret: Option<&Value>,
    ) -> Result<(Truth, Vec<Need>), String> {
        let mem = Memory::default();
        let none = BTreeSet::new();
        let names = Names { values: &self.root.args, ambiguous: &none, consts: &self.root.consts };
        let entry = ret.map(|_| &mem);
        self.holds(clauses, names, &mem, entry, ret)
    }

    pub(crate) fn scope<'s>(
        &'s self,
        values: &'s BTreeMap<String, Value>,
        ambiguous: &'s BTreeSet<String>,
        consts: &'s BTreeMap<String, Value>,
        now: &'s Memory,
        entry: Option<&'s Memory>,
        ret: Option<&'s Value>,
    ) -> Scope<'s, 'a> {
        Scope { cx: &self.cx, names: values, ambiguous, consts, now, entry, ret }
    }

    /// When every one of these clauses is true, and what they need to mean anything.
    pub(crate) fn holds(
        &self,
        clauses: &[Clause],
        names: Names<'_>,
        now: &Memory,
        entry: Option<&Memory>,
        ret: Option<&Value>,
    ) -> Result<(Truth, Vec<Need>), String> {
        let scope = self.scope(names.values, names.ambiguous, names.consts, now, entry, ret);
        let mut all = Truth::of(true);
        let mut needs = Vec::new();
        for c in clauses {
            let (t, more) = scope.truth(&c.expr).map_err(|e| c.blame(e))?;
            all = all.and(t);
            needs.extend(more);
        }
        Ok((all, needs))
    }

    /// Whether what a clause needs holds on a path.
    pub(crate) fn meaningful(&self, path: Pred, needs: &[Need]) -> Result<(), Stuck> {
        for need in needs {
            if self.prove(path, need.cond) != Verdict::Valid {
                return Err(format!(
                    "a symbolic index is not known to be in range: {} does not follow on this \
                     path, and the clause means nothing without it",
                    need.what
                ));
            }
        }
        Ok(())
    }

    /// The constants these clauses name, looked up from where they are written.
    pub(crate) fn contract_consts(
        &mut self,
        clauses: &[&Clause],
        known: &BTreeSet<String>,
        f: &SourceFn,
    ) -> Result<BTreeMap<String, Value>, String> {
        let mut out = BTreeMap::new();
        let root = self.env.number(self.root.f).and_then(|i| self.env.source(i));
        let source = root.map_or(std::ptr::null(), |s| s as *const SourceFn);
        for name in clauses.iter().flat_map(|c| c.expr.names()) {
            if known.contains(name) || out.contains_key(name) {
                continue;
            }
            // A parameter hides a constant of its name.
            let params = &self.env.specs.krate.const_params(f.scope);
            let own = f.generics.iter().any(|g| g.name == name);
            if own || params.iter().any(|(n, _)| *n == name) {
                let value = self.root.params.get(name).filter(|_| std::ptr::eq(f, source));
                out.insert(name.to_string(), value.cloned().unwrap_or(Value::Unknown));
                continue;
            }
            match self.env.contract_const(&self.cx.layouts, f.scope, name) {
                Ok(Some(c)) => {
                    out.insert(name.to_string(), self.defined(c));
                }
                Ok(None) => {}
                Err(()) => {
                    return Err(format!("the constant `{name}` could not be told from another"));
                }
            }
        }
        Ok(out)
    }
}
