//! Reasoning about a call: from its contract, by induction, or by inlining its body.

use crate::mir::exec::callee::{CalleeContract, resolve_callee};
use crate::mir::exec::env::Env;
use crate::mir::exec::loops::advance;
use crate::mir::exec::obligation::{
    MirReport, Obligation, ObligationKind, find_obligation, prove_obligation,
};
use crate::mir::exec::rvalue::operand;
use crate::mir::exec::state::{RecCtx, State};
use crate::mir::exec::types::{arg_is_ref, type_of_place};
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{MirFn, MirProgram, Operand, Place, Proj, Ty};
use crate::mir::spec;
use crate::mir::spec::FieldEnv;
use crate::smt;
use crate::smt::{Pred, Var, Verdict};
use std::collections::BTreeMap;

/// Answer a call from the callee's *contract* when the callee's body is not in
/// the dump.
///
/// The call is *always* handled, so this returns `()`. There is no body to inline
/// and so no fall-through: the alternative to a verdict here is the generic
/// "unmodelled function" message, and every branch below has something more
/// specific to say -- a decided call, or a refusal naming what stopped it.
///
/// The two obligations are the standard modular pair, and the *order* between
/// them is what keeps the assumption sound. The precondition is proved of the
/// arguments first; only then is the postcondition assumed of the result. A route
/// that assumed the postcondition without proving the precondition would be
/// assuming the conclusion, which is the whole reason a contract is not a free
/// pass.
///
/// The divergence check is the third piece and it is not optional. `ensures
/// false` describes a callee that never returns, so a caller's claims *after* the
/// call are vacuously true -- and a report that counted them would say "verified"
/// about a function that does not run. `find_model` on the postcondition answers
/// this: `Unsat` means no input satisfies it, so the call diverges. This is the
/// MIR twin of [`crate::wp::Rule::DivergentCall`], and it is a *refutation* query,
/// so its discharge is `Unsat` rather than `Valid`.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_callee_contract(
    prog: &MirProgram,
    st: &mut State,
    name: &str,
    cc: &CalleeContract,
    args: &[Operand],
    dest: &Place,
    target: usize,
    report: &mut MirReport,
    work: &mut Vec<State>,
    pins: &[(u32, u64)],
) {
    let cur = &prog.fns[st.frame.func];
    // The names have to line up positionally with the arguments, and there is no
    // second signal to fall back on: a callee outside the dump has no `debug`
    // bindings, so the source signature is the only source of names. A mismatch
    // means the scanner and the call disagree about the arity, and binding the
    // names it did read would attach `requires: n <= 10` to whatever argument
    // happens to be first. Refusing is the only safe answer.
    if !cc.sig_readable {
        report.unknown_paths.push(format!(
            "call to `{name}`: the callee's signature was not read whole, so the contract's \
             parameters and return type cannot be bound to the call"
        ));
        return;
    }
    if cc.params.len() != args.len() {
        report.unknown_paths.push(format!(
            "call to `{name}`: the callee's contract names {} parameter(s) but the call has {} \
             argument(s), so the precondition cannot be attached to them",
            cc.params.len(),
            args.len()
        ));
        return;
    }
    // A reference argument is refused. `Ty::Ref` is modelled as its referent, so
    // the callee's write through `&mut` would be a write to a value the caller
    // passed *by value* here -- the mutation would not reach the caller's local,
    // and a postcondition about it would be checked against the wrong state. A
    // contract over reference parameters needs the aliasing model this frontend
    // does not have, so the call stays unknown rather than being assumed.
    let by_ref = args.iter().any(|a| match a {
        Operand::Copy(p) | Operand::Move(p) => {
            matches!(cur.ty_of(p.local), Some(Ty::Ref(_)))
        }
        Operand::Const(_) => false,
    });
    if by_ref {
        report.unknown_paths.push(format!(
            "call to `{name}` passes a reference, and a callee outside the dump has no \
             aliasing model to reason about it through its contract"
        ));
        return;
    }
    let mut names: BTreeMap<String, Var> = BTreeMap::new();
    for (param, a) in cc.params.iter().zip(args) {
        match operand(&mut st.env, a) {
            Val::Sym(v, _) => {
                names.insert(param.clone(), v);
            }
            Val::Bool(p) => {
                names.insert(param.clone(), smt::ite(p, smt::word(1, 1), smt::word(0, 1)));
            }
            _ => {
                report.unknown_paths.push(format!(
                    "call to `{name}`: argument `{param}` is not a modelled value, so the \
                     contract cannot be evaluated at the call site"
                ));
                return;
            }
        }
    }
    let fields = FieldEnv::with_consts(prog.consts.clone());

    // `Pre`: the callee's precondition, proved of the call's arguments.
    let mut pre: Option<Pred> = None;
    for r in &cc.requires {
        match spec::eval_requires(r, &names, &cc.signed, &fields) {
            Ok(p) => {
                pre = Some(match pre {
                    None => p,
                    Some(prev) => smt::and(prev, p),
                })
            }
            Err(e) => {
                report
                    .unknown_paths
                    .push(format!("unreadable `requires` on the callee `{name}`: {e}"));
                return;
            }
        }
    }
    if let Some(p) = pre {
        report.obligations.push(Obligation {
            kind: ObligationKind::CalleePrecondition,
            verdict: prove_obligation(st.path, p, pins),
        });
    }

    // The return width comes from the *caller's* destination, which is the one
    // place the return type is available without the callee's MIR.
    let Some(w) = type_of_place(cur, dest).and_then(|t| t.width()) else {
        report.unknown_paths.push(format!(
            "call to `{name}` returns an aggregate, which is not modelled through a contract"
        ));
        return;
    };
    let ret_v = smt::var(w);

    // The postcondition, over a fresh `ret` and the call's arguments. Built once
    // and used twice: refuted to detect divergence, then assumed.
    let mut post: Option<Pred> = None;
    for e in &cc.ensures {
        match spec::eval_ensures(
            e,
            &names,
            Some(ret_v),
            spec::RET_IS_UNKNOWN,
            &cc.signed,
            cc.ret_signed,
            &fields,
            &BTreeMap::new(),
        ) {
            Ok(p) => {
                post = Some(match post {
                    None => p,
                    Some(prev) => smt::and(prev, p),
                })
            }
            Err(e) => {
                report
                    .unknown_paths
                    .push(format!("unreadable `ensures` on the callee `{name}`: {e}"));
                return;
            }
        }
    }
    let Some(post) = post else {
        // No postcondition is not "postcondition `true`". With nothing to assume
        // the result is unknown, and there is no body to inline, so the call is
        // reported rather than guessed.
        report.unknown_paths.push(format!(
            "call to `{name}`: the callee has no `ensures`, so there is nothing to assume \
             about its result and no body in the dump to execute"
        ));
        return;
    };

    // An unreachable call site proves nothing about the callee. When the path
    // condition is already unsatisfiable the call is never executed, so the
    // divergence query below would be asking about inputs the program cannot
    // reach -- and its `Unsat` would be saying "this path is dead", not "the callee
    // diverges". Reporting divergence there is a false failure about a call that
    // cannot happen, so a dead path is dropped instead.
    if matches!(find_obligation(st.path, pins), Verdict::Unsat) {
        return;
    }
    // Divergence: can any input satisfy the postcondition? `Unsat` says no, so the
    // call never returns and every claim after it would be vacuous.
    let diverges = matches!(find_obligation(smt::and(st.path, post), pins), Verdict::Unsat);
    if diverges {
        report.obligations.push(Obligation {
            kind: ObligationKind::CalleeDiverges,
            verdict: find_obligation(smt::and(st.path, post), pins),
        });
        return;
    }

    // Assume the postcondition for the result.
    st.path = smt::and(st.path, post);
    let ret_val = if w == 1 {
        Val::Bool(ret_v.eq_val(1))
    } else {
        Val::Sym(ret_v, Sign::of_bool(cc.ret_signed))
    };
    st.env.set(dest, ret_val);
    advance(prog, st.clone(), target, report, work, pins);
}

/// Answer a self-recursive call by its contract instead of inlining it.
///
/// Returns `Some(())` when the call was handled (the caller must then continue at
/// its own `target`, or stop when the obligation failed), `None` when it was not a
/// recursive call or recursion is not licensed, so the caller falls through to the
/// inliner.
///
/// # Why this is sound
///
/// A self-call inlined once is the *first* unrolling, and `DEFAULT_INLINE_DEPTH`
/// stops the second. The contract route replaces the unrolling with an induction:
///
/// * the callee's precondition is *proved* of the call's arguments (`Pre`), so the
///   assumption only applies to calls the function itself admits;
/// * the `decreases:` measure is *proved* to be non-negative at entry and strictly
///   smaller at the call (`Dec`), which is the well-founded basis; and
/// * the postcondition is *assumed* of the result.
///
/// The measure is what makes this an induction rather than a circular argument: a
/// strictly decreasing sequence in a well-founded order is finite, so there is a
/// base case, and at the base case the body must establish the postcondition on
/// its own. Nothing here *assumes* the postcondition at the base case -- the
/// `return` obligations still have to be discharged by the body -- so a body that
/// does not establish it is still a failure.
///
/// Every check is an obligation, so a wrong measure or a precondition the
/// arguments do not meet is a *finding*, not a silent fallback.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_recursive_call(
    prog: &MirProgram,
    st: &mut State,
    root: usize,
    name: &str,
    args: &[Operand],
    dest: &Place,
    target: usize,
    rec: &Option<RecCtx>,
    report: &mut MirReport,
    work: &mut Vec<State>,
    pins: &[(u32, u64)],
) -> Option<()> {
    // Only a self-call, and only the function under verification: an inlined
    // callee's frame has a different `func`, and its own recursion is not this
    // function's induction.
    //
    // The name is resolved with the same rule the inliner uses (exact match, else
    // a unique tail match that also agrees on the method's `self` type), and the
    // result has to be the root itself. A name that resolves to nothing, or
    // ambiguously, is not this function calling itself.
    //
    // This must run *before* the intrinsic dispatch below, but it must not
    // swallow an intrinsic call. A function named `wrapping_add` that calls
    // `u8::wrapping_add` is calling the *intrinsic*, not itself; treating the
    // call as recursive would assume the function's own postcondition in place of
    // evaluating the intrinsic, which is a false proof. `resolve_callee` refuses
    // that name because the intrinsic's `self` type (`u8`) is not the local
    // function's, so the check falls through to the intrinsic model.
    if st.frame.func != root || resolve_callee(prog, name) != Some(root) {
        return None;
    }
    // The root frame has no caller, so a self-call is recursion by construction.
    // A frame with a caller is an inlined callee, and reaching the root's name
    // from there is not the root calling itself.
    if st.frame.caller.is_some() {
        return None;
    }
    let Some(rc) = rec else { return None };
    // No postcondition means nothing to assume, so the call has no contract route
    // and falls back to inlining (which will report the depth cutoff).
    if rc.rec.ensures.is_empty() {
        return None;
    }
    let f = &prog.fns[root];
    // The contract is evaluated over the call's arguments, so the field bindings
    // are the call site's and are rebuilt below. The `const` table is not: a
    // constant has the same value at the call as at entry, and the entry state
    // already carries it in `rc.rec.consts`. Handing the reader an empty table
    // here made a contract that names a constant -- `requires: n <= LIMIT` --
    // unreadable at the self-call, which turned a decidable proof into a refusal.
    let fields = FieldEnv::with_consts(rc.rec.consts.clone());

    // The argument bindings at the call site: name -> the value the caller holds.
    // A name that has no value there (an unmodelled operand) makes the whole call
    // unmodelled, which is the same refusal the inliner would give.
    let mut names: BTreeMap<String, Var> = BTreeMap::new();
    for (i, a) in args.iter().enumerate() {
        let Some(&l) = f.arg_locals.get(i) else { continue };
        match operand(&mut st.env, a) {
            Val::Sym(v, _) => {
                names.insert(f.name_of(l), v);
            }
            Val::Bool(p) => {
                names.insert(f.name_of(l), smt::ite(p, smt::word(1, 1), smt::word(0, 1)));
            }
            _ => {
                report
                    .unknown_paths
                    .push(format!("unmodelled argument to a recursive call to `{name}`"));
                return Some(());
            }
        }
    }

    // `Pre`: the callee's precondition, proved of the call's arguments. This is a
    // proof obligation, so an unreadable precondition is a refusal rather than a
    // silently skipped check -- assuming a postcondition without the matching
    // precondition would be assuming the conclusion.
    let mut pre_ok = true;
    let mut pre: Option<Pred> = None;
    for r in &rc.rec.requires {
        match spec::eval_requires(r, &names, &rc.rec.signed, &fields) {
            Ok(p) => {
                pre = Some(match pre {
                    None => p,
                    Some(prev) => smt::and(prev, p),
                })
            }
            Err(e) => {
                report
                    .unknown_paths
                    .push(format!("unreadable `requires` at a recursive call: {e}"));
                pre_ok = false;
                break;
            }
        }
    }
    if !pre_ok {
        return Some(());
    }
    if let Some(p) = pre {
        report.obligations.push(Obligation {
            kind: ObligationKind::RecursivePrecondition,
            verdict: prove_obligation(st.path, p, pins),
        });
    }

    // `Dec`: the measure at the call is non-negative and strictly below its value
    // at entry. Both halves are needed. Non-negativity is what makes the order
    // well-founded (a signed measure that goes negative would otherwise
    // "decrease" forever); strictness is the progress.
    if let Some((m_entry, signed)) = rc.measure_entry {
        match spec::eval_measure(&rc.rec.decreases, &names, &rc.rec.signed, &rc.rec.consts) {
            Ok((m_call, call_signed)) => {
                if call_signed != signed || smt::bits(m_call) != smt::bits(m_entry) {
                    report.unknown_paths.push(
                        "the measure at a recursive call has a different type than at entry".into(),
                    );
                    return Some(());
                }
                let zero = smt::word(0, smt::bits(m_entry));
                let nonneg = if signed { smt::sge(m_entry, zero) } else { smt::truth(true) };
                let decreases =
                    if signed { smt::slt(m_call, m_entry) } else { smt::ult(m_call, m_entry) };
                report.obligations.push(Obligation {
                    kind: ObligationKind::RecursiveDecreases,
                    verdict: prove_obligation(st.path, smt::and(nonneg, decreases), pins),
                });
            }
            Err(e) => {
                report.unknown_paths.push(format!("unreadable `decreases`: {e}"));
                return Some(());
            }
        }
    } else {
        report.unknown_paths.push(
            "a recursive call has no `decreases:` measure at entry to compare against".into(),
        );
        return Some(());
    }

    // Assume the postcondition for the result: a fresh variable for `ret`, the
    // conjuncts of every `ensures`, then write it to the call's destination. The
    // postcondition is *assumed*, never proved, here -- proving it is the `return`
    // obligations' job.
    let Some(w) = f.ret_ty.width() else {
        report
            .unknown_paths
            .push("a recursive call returns an aggregate, which is not modelled".into());
        return Some(());
    };
    let ret_v = smt::var(w);
    let ret_signed = rc.rec.ret_signed;
    let mut post_assumed: Option<Pred> = None;
    for e in &rc.rec.ensures {
        match spec::eval_ensures(
            e,
            &names,
            Some(ret_v),
            spec::RET_IS_UNKNOWN,
            &rc.rec.signed,
            ret_signed,
            &fields,
            &BTreeMap::new(),
        ) {
            Ok(p) => {
                post_assumed = Some(match post_assumed {
                    None => p,
                    Some(prev) => smt::and(prev, p),
                })
            }
            Err(e) => {
                report.unknown_paths.push(format!("unreadable `ensures` at a recursive call: {e}"));
                return Some(());
            }
        }
    }
    let assumed = post_assumed.unwrap_or_else(|| smt::truth(true));
    st.path = smt::and(st.path, assumed);
    let ret_val = if w == 1 {
        Val::Bool(ret_v.eq_val(1))
    } else {
        Val::Sym(ret_v, Sign::of_bool(ret_signed))
    };
    st.env.set(dest, ret_val);
    advance(prog, st.clone(), target, report, work, pins);
    Some(())
}

/// Seed a callee's environment from a call's arguments.
///
/// Shared by the inliner and by a `drop` of a user `impl Drop` -- both hand a
/// place over to a callee's frame and need the same carried-in state, so a
/// second copy would be a second chance to forget one of the stores.
pub(super) fn seed_callee_env(
    prog: &MirProgram,
    caller_env: &mut Env,
    callee_fn: &MirFn,
    args: &[Operand],
) -> (Env, Vec<(Place, u32)>) {
    let mut env = Env::with_prog(prog);
    // Which caller locals were handed over through a reference, so the
    // return path knows whose store the callee's post-state belongs to.
    let mut by_ref: Vec<(Place, u32)> = Vec::new();
    for (i, a) in args.iter().enumerate() {
        let v = operand(caller_env, a);
        let Some(&l) = callee_fn.arg_locals.get(i) else { continue };
        env.locals.insert(l, v);
        // A reference argument may be dereferenced inside the callee
        // (`*_1 = 5`), and `Ty::Ref` is modelled as its referent, so `_1`
        // *is* the value `*_1` names. `verify_fn` marks the root's
        // reference arguments this way; the inliner builds the callee's
        // env itself, so it has to mark them too, or the callee's
        // `(*_1) = v` is treated as a deref with no recorded referent and
        // the write is dropped -- which is how a `&mut u8` helper's write
        // was lost and a false `ret == 0` contract was proved.
        if matches!(callee_fn.ty_of(l), Some(Ty::Ref(_))) {
            env.deref_ok.insert(l, ());
        }
        let Place { local: cl, proj } = match a {
            Operand::Copy(p) | Operand::Move(p) => p,
            Operand::Const(_) => continue,
        };
        if !proj.is_empty() {
            continue;
        }
        // The *storage* the argument denotes, which is the caller's local
        // itself for a by-value argument and the pointee for a reference.
        //
        // `pointee`, not `resolve`: `resolve` only follows an explicit
        // `*_p` projection, and `set5(&mut x)` hands the callee a *temp*
        // (`_5 = &mut _2; set5(_5)`) whose place has no projection at all.
        // `pointee` follows the recorded address of an empty-projection
        // local, which is what turns `_5` into the `_2` the caller reads.
        //
        // The whole argument's state -- its element store *and* its parts
        // -- is carried in, keyed on the callee's local. A reference shares
        // the caller's storage, so the callee's `a[0]`, `c.lo` and `o.i.v`
        // must read the caller's values; without them a helper that indexes
        // or reads a field has an unmodelled operand and the caller's
        // contract stays unproved, while a read-modify-write helper
        // (`c.lo = c.lo + d`) cannot be modelled at all.
        //
        // The state is *cloned*, never shared: the callee must not be able
        // to write the caller's copy directly, or a by-value argument would
        // behave like a reference. Only a reference argument's post-state
        // is copied back (see the return path).
        let is_ref = arg_is_ref(callee_fn, i);
        let source = if is_ref {
            caller_env.pointee(&Place { local: *cl, proj: Vec::new() })
        } else {
            Place { local: *cl, proj: Vec::new() }
        };
        let sl = source.local;
        // The value *at the target*, and the target's parts. The value is
        // read through `get`, not out of `locals`, because a sub-place
        // target has no whole-local entry: `&mut c.lo` targets `c.0`, whose
        // value lives in `fields`. Reading `locals[source.local]` there
        // returned the *struct's* absent value, so the callee's `*v` was
        // `Unknown` and a helper that *reads* through its argument (`*v`,
        // `*v = *v + 1`, a two-reference `swap`) had an unmodelled operand --
        // while a helper that only *wrote* (`*v = 5`) worked, because the
        // write creates the value the copy-back then reads. `Ty::Ref` is
        // modelled as its referent, so the callee's local *is* the target's
        // value and this is a copy of what the caller holds, not an
        // assumption about it.
        //
        // The part stores are copied only for a *whole-local* target, and
        // they are keyed by `source.local` because that is the local that
        // owns them. For a sub-place target the parts belong to the target's
        // own type, which the value copy above already covers for a scalar;
        // copying the enclosing local's parts instead would hand the callee
        // a sibling field it does not own.
        if is_ref {
            let v = caller_env.get(&source);
            env.locals.insert(l, v);
        }
        if source.proj.is_empty() {
            if let Some(store) = caller_env.indexed.get(&sl).cloned() {
                env.indexed.insert(l, store);
            }
            // A `Vec` is an `indexed` entry, so the clone above already carried its
            // length and elements in; nothing extra is needed for a helper that
            // reads `v.len()` or `v[0]` through its argument.
            for ((l0, f), v) in caller_env.fields.iter() {
                if *l0 == sl {
                    env.fields.insert((l, *f), *v);
                }
            }
            // An enum-typed field's tag travels with the field. Without it a helper
            // that matches on a struct argument reported "unmodelled switch
            // discriminant" while the very same match verified inline -- a lost
            // proof, and a confusing one, since the callee's body is the caller's.
            for ((l0, f), t) in caller_env.field_tags.iter() {
                if *l0 == sl {
                    env.field_tags.insert((l, *f), *t);
                }
            }
            for ((l0, chain), v) in caller_env.nested.iter() {
                if *l0 == sl {
                    env.nested.insert((l, chain.clone()), *v);
                }
            }
            for ((l0, k), v) in caller_env.elems.iter() {
                if *l0 == sl {
                    env.elems.insert((l, *k), *v);
                }
            }
            // Elements of field-path arrays (`o.a[0]`) are carried in for the
            // same reason the plain elements are: the callee's `(_1.0)[k]` is
            // the caller's `o.a[k]`, so a helper that *reads* one has to see
            // the caller's seed. Without this the callee read `Unknown`, and a
            // helper that wrote the element had its write die with the frame --
            // the caller read its own seed, so `requires: x.a[0] == 5;
            // ensures: ret == 5` on `set_first(x); x.a[0]` was **proved**
            // against a body that returns 9.
            for ((l0, chain, k), v) in caller_env.elems_path.iter() {
                if *l0 == sl {
                    env.elems_path.insert((l, chain.clone(), *k), *v);
                }
            }
            // The leaves *inside* those elements (`o.a[0].v`), keyed
            // index-first. A helper that reads a leaf through its argument
            // (`a[0].v`) otherwise saw `Unknown`; and one that wrote it had
            // the write die with the frame, so the caller read the leaf its
            // literal had before the call.
            for ((l0, k, chain), v) in caller_env.elem_parts.iter() {
                if *l0 == sl {
                    env.elem_parts.insert((l, *k, chain.clone()), *v);
                }
            }
            // An already-poisoned array stays poisoned in the callee: its
            // elements are unknown, so carrying them in would hand over
            // values the caller's own write already invalidated.
            if caller_env.poisoned_elems.contains(&sl) {
                env.poisoned_elems.insert(l);
            }
            // An enum's tag and payloads are part of its value, so they cross the
            // boundary with it. Without this a helper that takes `&Value` and
            // matches on it -- `eq_str(v: &Value, s: &str)`, the shape serde_json's
            // `PartialEq` impls are built from -- found no tag for its argument,
            // and every `match` inside it reported "unmodelled switch discriminant".
            // The tag is a *value* of the argument (an enum has no bit-vector
            // payload of its own), so copying it in is the same kind of copy as
            // `locals`: a by-value argument gets its own copy, a reference reads
            // the caller's storage.
            if let Some(tag) = caller_env.discriminants.get(&sl) {
                env.discriminants.insert(l, *tag);
                if let Some(w) = caller_env.tag_widths.get(&sl) {
                    env.tag_widths.insert(l, *w);
                }
            }
            for ((l0, variant), val) in caller_env.payloads.iter() {
                if *l0 == sl {
                    env.payloads.insert((l, *variant), *val);
                }
            }
        } else if is_ref {
            // A sub-place target whose own type is an aggregate: `&mut
            // o.i`. The callee's `i.v` is the caller's `o.i.v`, so the
            // target's parts are carried in *re-based* -- the target's
            // chain is dropped from the front of each key and the callee's
            // local takes its place. This is the exact inverse of the
            // re-based copy-back, and it is what lets a helper *read* a
            // nested aggregate it was handed (`read_inner(&o.i)`), which is
            // otherwise an unmodelled operand.
            let mut rc = Vec::with_capacity(source.proj.len());
            let ok = source.proj.iter().all(|p| match p {
                Proj::Field(i) => {
                    rc.push(*i);
                    true
                }
                _ => false,
            });
            if ok {
                // A remainder of one step is a *field* in this store's
                // spelling (`fields` is keyed by a single index, `nested` by
                // a chain of two or more), so the two lengths have to be
                // routed apart or the callee's `_1.0` -- a lone field read --
                // would consult `fields` and miss.
                for ((l0, chain), v) in caller_env.nested.iter() {
                    if *l0 != sl || !chain.starts_with(&rc) {
                        continue;
                    }
                    let rem = &chain[rc.len()..];
                    match rem {
                        [f] => {
                            env.fields.insert((l, *f), *v);
                        }
                        [] => {}
                        _ => {
                            env.nested.insert((l, rem.to_vec()), *v);
                        }
                    }
                }
                // Elements of field-path arrays under a sub-place target, the
                // same re-basing as the nested parts above: `&mut o.i` makes the
                // caller's `o.i.a[0]` the callee's `_1.a[0]`, so the chain has
                // the target's prefix dropped. Without this a helper that only
                // *reads* the element through its argument (`read_inner(&o.i)` ->
                // `i.a[0]`) saw `Unknown` and its contract was unreadable -- an
                // incompleteness where the true contract should decide.
                for ((l0, chain, k), v) in caller_env.elems_path.iter() {
                    if *l0 != sl || !chain.starts_with(&rc) {
                        continue;
                    }
                    let rem = &chain[rc.len()..];
                    if rem.is_empty() {
                        // The target *is* the array (`peek_of(&x.a)`): in the
                        // callee's terms its argument is a whole local, so the
                        // callee's `_1[k]` read consults the *plain* element store,
                        // not the field-path one. Without this the callee read
                        // `Unknown` and a read-only helper's contract was
                        // unreadable -- an incompleteness where the true contract
                        // should decide. This is the exact inverse of the write-back
                        // arm that re-bases a whole-array target's element.
                        env.elems.insert((l, *k), *v);
                    } else {
                        env.elems_path.insert((l, rem.to_vec(), *k), *v);
                    }
                }
            }
        }
        if is_ref {
            by_ref.push((source.clone(), l));
        }
        // The origin local of a reference argument, in the *caller's*
        // frame, so a reference the callee returns can be resolved once it
        // is back in the caller. A `&mut x` argument is passed through a
        // temp (`_5 = &mut _2; set5(_5)`), so the origin is `_5`'s origin --
        // `_2` -- not `_5` itself.
        if matches!(callee_fn.ty_of(l), Some(Ty::Ref(_))) {
            // The argument denotes `source` in the caller's frame, and
            // inside the callee it is the local `l` itself. Recording both
            // is what lets a reference the callee returns be translated
            // back: the callee's `_0` names `l` (or a projection of it),
            // and `arg_source` turns that into the caller's place.
            env.arg_source.insert(l, source.clone());
            env.ref_origin.insert(l, Place { local: l, proj: Vec::new() });
        }
    }
    (env, by_ref)
}
