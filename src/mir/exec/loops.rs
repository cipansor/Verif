//! Loops: finding the head, cutting at an invariant, and what the head must forget.

use crate::mir::exec::callee::resolve_callee;
use crate::mir::exec::env::Env;
use crate::mir::exec::obligation::{MirReport, Obligation, ObligationKind, prove_obligation};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{Callee, MirFn, MirProgram, Operand, Place, Rvalue, Stmt, Term, Ty};
use crate::smt;
use crate::smt::{Pred, Var};
use std::collections::{BTreeMap, BTreeSet};

/// Locate the loop a function's invariant is about.
///
/// Returns the header and the blocks that jump back to it. The header is taken
/// to be the target of a back edge, and every edge into it is an induction
/// obligation, so the choice only has to be *a* loop head rather than the
/// canonical one rustc would name: for a single loop they coincide, and for a
/// function with more than one the contract is refused by the caller.
///
/// A "back edge" is an edge to a block that appears earlier in the block order.
/// MIR prints blocks in layout order and a loop body comes after its header, so
/// the edge from the latch back to the header is the one that goes backwards.
/// An edge that goes forward is a branch, not a back edge.
pub(super) fn detect_loop(f: &MirFn) -> Option<(usize, Vec<usize>)> {
    let position: BTreeMap<usize, usize> =
        f.blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();
    let mut header: Option<usize> = None;
    let mut back_edges: Vec<usize> = Vec::new();
    for b in &f.blocks {
        for target in successors(&b.term) {
            let (Some(&from), Some(&to)) = (position.get(&b.id), position.get(&target)) else {
                continue;
            };
            // `to <= from` is the whole test. It excludes the entry edge, whose
            // source precedes the header, and includes a header that loops to
            // itself. A block listed here can only ever be asked "is this a back
            // edge" when its edge targets the chosen header, and the chosen
            // header is the earliest backward target -- so a block with a
            // backward edge is never earlier than it, and a forward edge into the
            // header from an earlier block is never misclassified.
            if to <= from {
                // The header is the earliest block a back edge returns to, so
                // the choice stays stable when a latch closes two loops.
                match header {
                    Some(h) if position[&h] <= to => {}
                    _ => header = Some(target),
                }
                if !back_edges.contains(&b.id) {
                    back_edges.push(b.id);
                }
            }
        }
    }
    header.map(|h| (h, back_edges))
}

/// Every block a terminator can jump to.
pub(super) fn successors(t: &Term) -> Vec<usize> {
    match t {
        Term::Goto(b) => vec![*b],
        Term::SwitchInt { cases, otherwise, .. } => {
            let mut v: Vec<usize> = cases.iter().map(|(_, b)| *b).collect();
            v.push(*otherwise);
            v
        }
        // A diverging call has no normal successor. Reporting `target` (which the
        // parser leaves at `usize::MAX`) would send the walk to a block that does
        // not exist and turn the path into a "missing block" unknown; reporting
        // none says what is true -- the path ends here.
        Term::Call { diverges: true, .. } => Vec::new(),
        Term::Call { target, .. } => vec![*target],
        Term::Assert { target, .. } => vec![*target],
        Term::Drop { target, .. } => vec![*target],
        Term::Return | Term::Unreachable | Term::Unknown(_) => Vec::new(),
    }
}

/// The locals a loop can write: every local assigned in a block reachable from
/// the header without leaving the loop.
///
/// Reachability is taken over the whole function rather than the loop body,
/// because a precise loop-body extraction is a dominator computation and this
/// only needs an over-approximation: havocing a local the loop never writes
/// loses information but cannot make an unsound proof sound.
///
/// `_0`, the return place, is always included. A loop is allowed to write the
/// return value (`s` in `sum_to` is `_0`), and leaving it out would leave the
/// exit edge holding the *pre-loop* return value -- which is precisely the hole
/// this set exists to close.
///
/// "Write" is an *effect*, not a syntax: a write through a reference reaches the
/// referent, and a call reaches whatever the callee writes through its reference
/// arguments. The header havoc replaces every local in this set with a fresh
/// value, so an under-approximation keeps the entry value in the header state and
/// the exit guard can fold -- a false proof. Two ways that happened, both fixed
/// here: a `&mut` destination (`*p = v`) whose referent was not followed, and a
/// call (`bump(x)` where `bump(c: &mut u8)`) whose write-through was invisible
/// because only the call's *destination* was collected.
///
/// A callee is looked up through `resolve_callee` (the same rule the inliner uses)
/// and, if found, every local it writes is folded back onto the argument the call
/// passed it -- an argument that is a reference (`&mut u8`) is modelled as its
/// referent, so the caller local that argument names is the one to havoc. A callee
/// that is not in this program (a `core` intrinsic, an unmodelled call) contributes
/// nothing here: its effects are the executor's to model, and the loop's own writes
/// are still collected. Recursion is bounded by the `visited` set.
pub(super) fn loop_writes(prog: &MirProgram, f: &MirFn, header: usize) -> Vec<u32> {
    let mut visiting: BTreeSet<usize> = BTreeSet::new();
    if let Some(i) = prog.fns.iter().position(|g| std::ptr::eq(g, f)) {
        visiting.insert(i);
    }
    collect_writes(prog, f, header, &mut visiting)
}

/// The body of [`loop_writes`], threading the set of functions on the *call
/// stack*.
///
/// The block walk is bounded by `seen` (per function), but the interprocedural
/// step -- following a callee to find what it writes through a reference -- needs
/// its own guard: a loop that calls a *recursive* function would otherwise follow
/// the self-call forever. Each `collect_writes` invocation allocates a fresh
/// `seen`, which stops a CFG cycle within one function and cannot stop a call
/// cycle between invocations, so `loop_calls_recursive` overflowed the stack.
/// `visiting` is what makes the traversal terminate.
///
/// A function already on the stack is a cycle we cannot summarise exactly. Rather
/// than skip it (which *could* drop reference writes propagated around the cycle),
/// the call's *reference arguments* are added directly: a callee can only affect
/// caller storage through a reference, so those are exactly the caller locals a
/// cycle could reach. A recursive callee with no reference argument (`count_down(n:
/// u8)`) therefore contributes nothing.
///
/// Measured: this inclusion is a *conservative superset*, not the load-bearing
/// path. For every fixture in the corpus the reference write is already carried by
/// the callee's own direct scan (the deref store names the argument local) folded
/// back positionally below; deleting the inclusion changes no verdict, while
/// deleting the *termination* guard reproduces the overflow. It is kept because it
/// is the sound direction (it can only add locals to havoc) and because it holds
/// for a cycle whose write the fold cannot map back.
fn collect_writes(
    prog: &MirProgram,
    f: &MirFn,
    header: usize,
    visiting: &mut BTreeSet<usize>,
) -> Vec<u32> {
    let mut writes: BTreeMap<u32, ()> = BTreeMap::new();
    writes.insert(0, ());
    let mut seen: BTreeMap<usize, ()> = BTreeMap::new();
    let mut stack = vec![header];
    while let Some(b) = stack.pop() {
        if seen.insert(b, ()).is_some() {
            continue;
        }
        let Some(block) = f.block(b) else { continue };
        for s in &block.stmts {
            if let Stmt::Assign(dest, rv) = s {
                writes.insert(dest.local, ());
                // A reference taken inside the loop may be written *through*:
                // `let p = &mut x; *p += 1` writes `x`, but the syntactic
                // destination is `p`. Treat the referent as written so the havoc
                // reaches it. This is an over-approximation -- a shared `&x` is
                // included too -- which is the safe direction: havocing a local
                // the loop never writes loses information, never soundness.
                if let Rvalue::Ref(place) = rv {
                    writes.insert(place.local, ());
                }
            }
        }
        // A call writes its destination too, and that write is not a statement:
        // rustc spells `x = f(..)` as a `Call` terminator whose `dest` is `x`. Reading
        // only `Stmt::Assign` missed it, so a counter advanced by a call
        // (`i = i.wrapping_add(1)`) stayed out of the havoc set and kept the value it
        // had when the header was first entered. The induction step then proved the
        // invariant for that one value rather than for the loop, and a postcondition
        // that only holds on the first iteration came back `Verified`.
        if let Term::Call { callee, args, dest, .. } = &block.term {
            writes.insert(dest.local, ());
            // ...and whatever the callee writes *through* a reference argument.
            // `while i < 3 { bump(x); i += 1 }` with `bump(c: &mut u8)` writes
            // `x` on every iteration, but the call's destination is `bump`'s
            // return local, not `x`: the write-through was invisible, `x` kept
            // its entry value, the exit guard folded and `ensures: ret == 0`
            // was `Verified` for a body returning 3.
            if let Callee::Name(name) = callee {
                if let Some(k) = resolve_callee(prog, name) {
                    if visiting.contains(&k) {
                        // A call cycle: this traversal cannot summarise the callee
                        // exactly, so add its reference arguments directly -- the
                        // only caller storage a callee can reach. A conservative
                        // superset: it can only add locals to havoc. See the note
                        // on `collect_writes` for why it is not the load-bearing
                        // path but is kept anyway.
                        for a in args {
                            if let Operand::Copy(p) | Operand::Move(p) = a {
                                if matches!(f.ty_of(p.local), Some(Ty::Ref(_))) {
                                    writes.insert(p.local, ());
                                }
                            }
                        }
                    } else {
                        let callee_fn = &prog.fns[k];
                        let Some(entry) = callee_fn.blocks.first().map(|b| b.id) else {
                            continue;
                        };
                        visiting.insert(k);
                        let callee_writes = collect_writes(prog, callee_fn, entry, visiting);
                        visiting.remove(&k);
                        for w in callee_writes {
                            // The callee local `w` is written; the call passed it
                            // `args[i]`, so the caller local that argument names is
                            // what the write reaches. The mapping is positional:
                            // `callee_fn.arg_locals[i]` is the callee's local for
                            // the call's `args[i]`.
                            if let Some(i) = callee_fn.arg_locals.iter().position(|&l| l == w) {
                                if let Some(Operand::Copy(p) | Operand::Move(p)) = args.get(i) {
                                    // Only a *reference* argument shares storage
                                    // with the caller; a by-value argument is the
                                    // callee's own copy and its writes die with
                                    // the frame -- the boundary the inliner's
                                    // `by_value_indexed` keeps.
                                    if matches!(f.ty_of(p.local), Some(Ty::Ref(_))) {
                                        writes.insert(p.local, ());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for t in successors(&block.term) {
            stack.push(t);
        }
    }
    writes.into_keys().collect()
}

/// The names an invariant may use: every local with a `debug` name, mapped to the
/// symbolic value that local holds.
///
/// Built from the *current* environment rather than from the types, because the
/// invariant is evaluated in the middle of a walk and has to name what the
/// variables hold there.
fn invariant_names(f: &MirFn, env: &Env) -> BTreeMap<String, Var> {
    let mut out = BTreeMap::new();
    for (&local, name) in &f.local_names {
        if let Some(Val::Sym(v, _)) = env.locals.get(&local) {
            out.insert(name.clone(), *v);
        }
    }
    out
}

/// The source names of signed locals, so an invariant's comparisons use the
/// signed relation for them.
fn signed_names(f: &MirFn) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    for (&local, name) in &f.local_names {
        if f.ty_of(local).map(|t| t.is_signed()).unwrap_or(false) {
            out.insert(name.clone());
        }
    }
    out
}

/// Evaluate the invariant in the current state, as a predicate.
///
/// An error means a name in the invariant does not resolve to a symbolic value --
/// a local still holding an aggregate, say. That is reported as an unmodelled
/// path rather than folded into `true`, because an invariant that silently became
/// `true` would discharge both induction obligations and prove nothing.
fn eval_invariant_here(f: &MirFn, env: &Env, text: &str) -> Result<Pred, String> {
    let names = invariant_names(f, env);
    crate::mir::spec::eval_invariant(text, &names, &signed_names(f), &env.consts)
        .map_err(|e| e.to_string())
}

/// Push the successor states of an edge to `target`, applying the loop cut when
/// this edge enters the invariant's header.
///
/// Every edge in the walk goes through here so the cut cannot be bypassed by a
/// terminator that happens to be spelled differently -- a `goto` and a `switchInt`
/// arm into the same header are the same induction case.
pub(super) fn advance(
    prog: &MirProgram,
    mut st: State,
    target: usize,
    report: &mut MirReport,
    work: &mut Vec<State>,
    pins: &[(u32, u64)],
) {
    let cut = match st.cut.clone() {
        Some(c) if c.func == st.frame.func && c.header == target => c,
        _ => {
            work.push(State { block: target, ..st });
            return;
        }
    };
    let cur = &prog.fns[st.frame.func];
    let inv = match eval_invariant_here(cur, &st.env, &cut.text) {
        Ok(p) => p,
        Err(e) => {
            report.unknown_paths.push(format!("unreadable `invariant`: {e}"));
            return;
        }
    };
    let back = cut.back_edges.contains(&st.block);
    let kind = if back {
        ObligationKind::LoopInvariantPreserve
    } else {
        ObligationKind::LoopInvariantInit
    };
    report.obligations.push(Obligation { kind, verdict: prove_obligation(st.path, inv, pins) });
    // Termination, at the back edge and only there. The measure is read *now*,
    // after the body has run, and compared against the value at the head: the
    // obligation is `path => V' < V`, where `V'` came out of the body's own
    // symbolic execution and `V` was evaluated over a havoced header state. That
    // is what makes it an induction step rather than a restatement. The relation
    // is strict and, on a fixed bit width, that is enough on its own: a strictly
    // decreasing sequence in a finite domain cannot be infinite, so no separate
    // lower-bound check is needed -- and one would be *wrong* here, because the
    // measure is a machine word, where "going negative" is just a smaller word,
    // which is exactly the descent that proves termination.
    if back {
        if let Some(vtext) = cut.variant.clone() {
            match st.variant_entry {
                None => report.unknown_paths.push(
                    "a loop `variant:` was declared but the loop head was never entered, so \
                     there is no measure at the head to compare against"
                        .into(),
                ),
                Some((v_entry, entry_signed)) => match eval_measure_here(cur, &st.env, &vtext) {
                    Ok((after, after_signed)) => {
                        if after_signed != entry_signed || smt::bits(after) != smt::bits(v_entry) {
                            report.unknown_paths.push(
                                "the loop `variant:` measure changed type across an iteration"
                                    .into(),
                            );
                        } else {
                            let decreases = if entry_signed {
                                smt::slt(after, v_entry)
                            } else {
                                smt::ult(after, v_entry)
                            };
                            report.obligations.push(Obligation {
                                kind: ObligationKind::LoopVariant,
                                verdict: prove_obligation(st.path, decreases, pins),
                            });
                        }
                    }
                    Err(e) => {
                        report.unknown_paths.push(format!("unreadable `variant`: {e}"));
                    }
                },
            }
        }
    }
    // The cut closes here. A back edge is not followed: the assertion above is
    // the induction step, and re-entering the header would be the unwinding this
    // replaces.
    if back {
        return;
    }
    // An entry edge continues, but not with the values the path arrived with.
    // The loop is about to run, and the invariant says what is true of the header
    // *whenever* it is reached -- not what happens to be true the first time. So
    // the locals the loop can write are replaced by fresh values and the
    // invariant is assumed over those. Only then does the exit edge carry
    // `I && !guard`, which is what lets a postcondition be proved for every state
    // the loop can leave rather than for the one state the first pass produced.
    // Resolve each written place through the run's reference map first: a loop
    // that writes `*p` (where `p = &mut x` was taken *before* the loop) writes
    // `x`, but the syntactic destination is `p`. Without this the header kept
    // `x`'s entry-state value, the exit guard `x > 100` folded to `false`, the
    // exit edge was pruned as unreachable, and the postcondition was never
    // checked -- a false proof. `place.local` and `resolve`'s target are the same
    // local for every non-reference write, so this only widens the set.
    let mut havoc: BTreeSet<u32> = BTreeSet::new();
    for &l in &cut.havoc {
        havoc.insert(l);
        // The referent of a reference the loop wrote through. `pointee` follows
        // one level of value indirection (`_2 = &mut _1` records `2 -> _1`), which
        // `resolve` does not for a bare local: the write `(*_2) = v` names `_2`,
        // and without this the havoc missed `_1` and its entry-state value kept
        // the exit guard folded to `false` -- a false proof.
        let resolved = st.env.pointee(&Place { local: l, proj: Vec::new() });
        havoc.insert(resolved.local);
    }
    for &l in &havoc {
        if let Some(ty) = cur.ty_of(l) {
            // A reference local's value *is* its referent's (`Ty::Ref` is modelled
            // as the referent), so it is havoced at the referent's width -- the
            // width it was seeded at. Reading `ty.width()` on the `Ty::Ref` itself
            // gives `None`, which sent a written-through reference argument to the
            // aggregate branch and left its referent at the entry value: the exit
            // guard then folded and a false postcondition was `Verified` (`w_false`
            // below). A `&mut u8` argument is the commonest shape of this.
            let inner = ty.referent();
            if let Some(w) = inner.width() {
                // `var`, not `var_named`: a fresh variable is the point. A named
                // one would return the very variable being replaced, and the
                // havoc would be a no-op.
                let fresh = if w == 1 {
                    Val::Bool(smt::var(1).eq_val(1))
                } else {
                    // A havoced local is a fresh *input* of the same type, so it
                    // keeps the type's sign.
                    Val::Sym(smt::var(w), Sign::of(inner))
                };
                st.env.locals.insert(l, fresh);
            } else {
                // A local with no bit width is an aggregate (a struct, tuple or
                // array), whose value lives in the parts stores rather than in
                // `locals`. A loop that writes it -- the `RangeInclusive` a `for`
                // loop advances through `&mut`, or a `c.lo = ..` field write --
                // left those parts at the value they had at entry, so the header
                // state was over-constrained, the exit guard folded, and the
                // postcondition was never checked: a false proof. Replacing the
                // whole value is what "an arbitrary value of this type" means, and
                // dropping the parts is the sound direction -- a word part is
                // replaced by a fresh variable of its own width so a model that
                // reads it (a range's `start`/`end`) still resolves, while a
                // non-word part is dropped to `Unknown`.
                st.env.havoc_parts(l);
            }
        }
    }
    let inv = match eval_invariant_here(cur, &st.env, &cut.text) {
        Ok(p) => p,
        Err(e) => {
            report.unknown_paths.push(format!("unreadable `invariant`: {e}"));
            return;
        }
    };
    st.path = smt::and(st.path, inv);
    // The measure at the head, over the same havoced state the invariant was
    // assumed on. Reading it here rather than from the arriving state is what
    // makes the back-edge comparison an induction step: the head is *any* state
    // satisfying `I`, not the one the first pass happened to produce.
    if let Some(vtext) = &cut.variant {
        st.variant_entry = match eval_measure_here(cur, &st.env, vtext) {
            Ok(v) => Some(v),
            Err(e) => {
                report.unknown_paths.push(format!("unreadable `variant`: {e}"));
                return;
            }
        };
    }
    work.push(State { block: target, ..st });
}

/// Evaluate a `variant:` measure in the current state, as a value with its sign.
///
/// The loop counterpart of [`eval_invariant_here`]: a measure is an expression
/// rather than a proposition, so it is read with the measure parser and returns
/// the term and its signedness together. Sharing the parse with
/// [`measure_signed`] is what keeps the value and its relation consistent.
fn eval_measure_here(f: &MirFn, env: &Env, text: &str) -> Result<(Var, bool), String> {
    let names = invariant_names(f, env);
    crate::mir::spec::eval_measure(text, &names, &signed_names(f), &env.consts)
        .map_err(|e| e.to_string())
}
