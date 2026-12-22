//! The path explorer: walk the blocks, fork at branches, record obligations.

use crate::mir::exec::budget::{DEFAULT_INLINE_DEPTH, DEFAULT_UNWIND, TimeBudget, path_budget};
use crate::mir::exec::call::{seed_callee_env, try_callee_contract, try_recursive_call};
use crate::mir::exec::callee::{CalleeEnv, resolve_callee};
use crate::mir::exec::drop_glue::{
    drop_destructor, drop_is_noop, has_field_glue, std_container_glue_free,
};
use crate::mir::exec::env::{Env, Indexed, field_steps};
use crate::mir::exec::format::{lookup_promoted, panic_message, try_fmt_call};
use crate::mir::exec::loops::{advance, detect_loop, loop_writes};
use crate::mir::exec::models::container::vec_elem_ty_loose;
use crate::mir::exec::models::intrinsic::try_intrinsic;
use crate::mir::exec::obligation::{
    Divergence, MirReport, Obligation, ObligationKind, find_obligation, prove_obligation,
};
use crate::mir::exec::rvalue::{eval_rvalue, operand};
use crate::mir::exec::state::{Cut, Frame, LoopSpec, RecCtx, Recursion, Seeds, State};
use crate::mir::exec::types::{ty_label, type_of_place};
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{
    Block, Callee, Const, MirFn, MirProgram, Operand, Place, Proj, Rvalue, Stmt, Term, Ty,
};
use crate::mir::spec;
use crate::smt;
use crate::smt::{Pred, Var, Verdict};
use std::collections::{BTreeMap, BTreeSet};

/// Verify one function from a parsed program.
///
/// `pre` is the declared precondition (or `None` for `true`); `post` is the
/// declared postcondition over the return value, or `None` to check only panic
/// freedom. Both are built by the caller, which is where the source-level
/// `#[requires]` / `#[ensures]` attributes become symbolic predicates.
///
/// The postcondition is fallible on purpose. An `ensures` the parser cannot read
/// must not become `true`, because then the function would verify with no
/// postcondition checked at all -- a false contract passing as a true one. An
/// error here is turned into an unmodelled path, which is reported rather than
/// discharged.
///
/// `invariant` is the loop induction hypothesis, when the source supplied one.
/// It is the *text* of the `invariant:` clause; the executor resolves the names
/// against the current symbolic values itself, because only it knows what each
/// local holds at the loop head. Passing text rather than a pre-built predicate
/// is what makes preservation expressible: the same text is evaluated a second
/// time in the post-state of one iteration, and a predicate built once could not
/// see that state. Without an invariant a loop is unwound, as before.
#[allow(clippy::too_many_arguments)]
pub fn verify_fn<F>(
    prog: &MirProgram,
    f: &MirFn,
    pre: Option<Pred>,
    post: Option<F>,
    loops: LoopSpec<'_>,
    callees: &CalleeEnv<'_>,
    seeds: &Seeds,
    rec: Option<Recursion>,
    clock: Option<TimeBudget>,
) -> MirReport
where
    F: Fn(Option<Var>, &[(u32, Var)], &[(u64, Var)], &[(u32, Var)], &[u32]) -> Result<Pred, String>,
{
    let mut report = MirReport { function: f.name.clone(), ..Default::default() };

    let root = match prog.fns.iter().position(|g| std::ptr::eq(g, f)) {
        Some(i) => i,
        None => {
            report.unknown_paths.push("function is not part of the parsed program".into());
            return report;
        }
    };

    let mut env = Env::with_prog(prog);
    // A pinned variable takes the literal its precondition fixes it to, so the
    // body's operations fold instead of building a circuit over an input that has
    // only one value. The pin is keyed by *variable index*, so it applies wherever
    // that variable is seeded -- an argument (whose index is its local) and an
    // aggregate part (a field, a nested path, an element) alike. See
    // [`crate::smt::pinned_vars`].
    let pin_of = |v: Var| -> Option<u64> {
        let idx = smt::index(v);
        seeds.pins.iter().find(|(i, _)| *i == idx).map(|(_, k)| *k)
    };
    // The literal for a pinned variable, masked to the variable's own width: the
    // value a precondition writes is signed (`-7`), and the pattern the seed needs
    // is two's complement at that width (`249` at eight bits).
    let lit_of = |v: Var, k: u64| -> Var {
        let w = smt::bits(v);
        let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
        smt::word(k & mask, w)
    };
    for &l in &f.arg_locals {
        let decl = f.ty_of(l).cloned().unwrap_or(Ty::Other("?".into()));
        // `Ty::Ref` is modelled as its referent, so a `&u16` argument is seeded at
        // the *referent's* width and sign -- the same variable the contract's `c`
        // binds to (see `arg_vars_named`). Seeding it `Unknown` instead made a
        // contract that names a scalar reference argument unreadable, which is the
        // C9 exit shape (`bump(c: &mut u16)` with `ensures: c == old(c) + 1`).
        let ty = decl.referent().clone();
        let v = match ty.width() {
            Some(w) => {
                let sym = smt::var_named(l, w);
                match pin_of(sym) {
                    Some(k) if w == 1 => Val::Bool(smt::truth(k & 1 != 0)),
                    Some(k) => Val::Sym(lit_of(sym, k), Sign::of(&ty)),
                    None if w == 1 => Val::Bool(sym.eq_val(1)),
                    // The argument's own type declares its sign, so the value
                    // carries it rather than a later site having to look it up.
                    None => Val::Sym(sym, Sign::of(&ty)),
                }
            }
            None => Val::Unknown,
        };
        env.locals.insert(l, v);
        // A `&T` argument may be dereferenced: `Ty::Ref` is modelled as its
        // referent, so `*_1` names the same value `_1` does.
        if matches!(decl, Ty::Ref(_)) {
            env.deref_ok.insert(l, ());
        }
    }
    // Struct fields the contract names. The contract's `c.lo` is bound to this
    // variable, and the body's `((*_1).0)` reads it from here, so the two are the
    // same symbolic input rather than two that merely look alike.
    for &(local, field, v, signed) in &seeds.fields {
        let val = match pin_of(v) {
            Some(k) => Val::Sym(lit_of(v, k), Sign::of_bool(signed)),
            None => Val::Sym(v, Sign::of_bool(signed)),
        };
        env.fields.insert((local, field), val);
    }
    // Nested field paths the contract names, keyed by the whole projection chain
    // so the body's `(((*_1).0).0)` reads the same variable the contract's `o.i.v`
    // was rewritten to.
    for &(local, ref chain, v, signed) in &seeds.nested {
        let val = match pin_of(v) {
            Some(k) => Val::Sym(lit_of(v, k), Sign::of_bool(signed)),
            None => Val::Sym(v, Sign::of_bool(signed)),
        };
        env.nested.insert((local, chain.clone()), val);
    }
    // Slice lengths and elements the contract names. The contract's `xs.len()` and
    // `xs[0]` and the body's `PtrMetadata(_1)` and `(*_1)[0]` must be one value,
    // so the *same* variables are seeded here. An element the contract does not
    // name is not seeded; the first body read creates it (see `slice_elem`), and
    // a contract that names it later would then disagree — which is why
    // `bind_slice_refs` runs over every contract text before the run, so a name a
    // contract uses always has a binding here.
    for &(local, len, elem_w, elem_signed) in &seeds.lens {
        let fixed_len = seeds.array_lens.iter().find(|(l, _)| *l == local).map(|(_, n)| *n);
        // A slice's chain length comes from the *contract*, which established
        // `len <= MAX_INDEX_CHAIN` before the run; an array's is its type length.
        // The two are separate lists because they mean different things: the first
        // is proved, the second is a fact about the type.
        let slice_steps = seeds.slice_steps.iter().find(|(l, _)| *l == local).map(|(_, n)| *n);
        // A `Vec` argument's length is mutable (`push`/`pop` change it); a slice's
        // or an array's is fixed. The type is the only place the distinction lives,
        // so it is read here rather than carried in a second seed list.
        let len_mutable = f
            .ty_of(local)
            .map(|t| matches!(t.referent(), Ty::Other(n) if vec_elem_ty_loose(n).is_some()))
            .unwrap_or(false);
        env.indexed.insert(
            local,
            Indexed {
                len,
                len_mutable,
                elem_w,
                elem_signed,
                elems: BTreeMap::new(),
                fixed_len,
                slice_steps,
                poisoned: false,
            },
        );
    }
    for &(local, index, v, _) in &seeds.elems {
        if let Some(s) = env.indexed.get_mut(&local) {
            let v = match pin_of(v) {
                Some(k) => lit_of(v, k),
                None => v,
            };
            s.elems.insert(index, v);
        }
    }
    // Elements of field-path arrays the contract names, keyed by the whole path. The body's
    // `(_1.0)[k]` write lands on the same key, so a contract's `o.a[0]` and the body's write are
    // one value. Pins apply here as elsewhere: a pinned element is a *literal*, not an input.
    for &(local, ref chain, index, v, _signed) in &seeds.path_elems {
        let val = match pin_of(v) {
            Some(k) => Val::Sym(lit_of(v, k), Sign::of_bool(_signed)),
            None => Val::Sym(v, Sign::of_bool(_signed)),
        };
        env.elems_path.insert((local, chain.clone(), index), val);
    }
    // Enum tags a contract names a variant of. The tag is seeded so the body's
    // `discriminant(_1)` reads the same variable the contract's `m` does, and the
    // payloads are seeded so a downcast read names the same one too.
    // A slice- or `str`-typed *field*'s length: a fresh input per path, so
    // `self.slice.len()` inside the body is the same variable a contract's
    // `self.slice.len()` names. See [`Seeds::field_lens`].
    for (local, chain, len) in &seeds.field_lens {
        env.field_lens.insert((*local, chain.clone()), *len);
    }
    for &(local, tag, width, _) in &seeds.tags {
        env.set_discriminant(local, Val::Sym(smt::truncate(tag, width), Sign::Unsigned));
    }
    // An enum-typed *field*: the field's value is its tag, and the tag is also
    // recorded so a `match` that copies the field into a temp carries it.
    for &(local, field, tag, width, _) in &seeds.field_tags {
        let tag = smt::truncate(tag, width);
        env.fields.insert((local, field), Val::Sym(tag, Sign::Unsigned));
        env.field_tags.insert((local, field), (tag, width));
    }
    for &(local, variant, v, width, signed) in &seeds.payload_seeds {
        env.set_payload(local, variant, Val::Sym(v, Sign::of_bool(signed)), width);
    }
    // The tag's domain is the set of variant discriminants. Assuming it is sound
    // because it is a fact about the *type*: a value of the enum always has one of
    // its variants' tags, so no caller could falsify it. It is also necessary:
    // without it the `otherwise` arm of an exhaustive `match` looks reachable, and
    // since rustc lowers that arm to `unreachable`, every `match` would report a
    // panic.
    //
    // A disjunction of the discriminants, not a `tag < count` bound. The two agree
    // only when the numbering is `0..count`; with `A, B = 3, C` the real tags are
    // `0`, `3` and `4`, and `tag < 3` would exclude `4` -- excluding a value the
    // type admits, which is the unsound direction. The disjunction is exact for any
    // numbering.
    let mut pre = pre;
    for &(_, tag, width, ref discs) in &seeds.tags {
        if discs.is_empty() {
            continue;
        }
        // A discriminant too large for the tag's width cannot be represented, so
        // the domain cannot be assumed as written; refusing to assume is the safe
        // direction (the `otherwise` arm then looks reachable and the run reports
        // it, rather than a wrong domain being taken as fact).
        let max = *discs.iter().max().unwrap_or(&0);
        if width < 64 && max > (1u64 << width) - 1 {
            continue;
        }
        let mut bound: Option<Pred> = None;
        for d in discs {
            let p = smt::eq_const(tag, *d);
            bound = Some(match bound {
                None => p,
                Some(prev) => smt::or(prev, p),
            });
        }
        if let Some(bound) = bound {
            pre = Some(match pre {
                None => bound,
                Some(p) => smt::and(p, bound),
            });
        }
    }
    // The same domain for an enum-typed *field*: a value of the field's type always
    // has one of its variants' tags, so assuming the disjunction is a fact about
    // the type. Without it the `otherwise` arm of an exhaustive `match` on the
    // field looks reachable, and rustc lowers that arm to `unreachable`.
    for &(_, _, tag, width, ref discs) in &seeds.field_tags {
        if discs.is_empty() {
            continue;
        }
        let max = *discs.iter().max().unwrap_or(&0);
        if width < 64 && max > (1u64 << width) - 1 {
            continue;
        }
        let mut bound: Option<Pred> = None;
        for d in discs {
            let p = smt::eq_const(tag, *d);
            bound = Some(match bound {
                None => p,
                Some(prev) => smt::or(prev, p),
            });
        }
        if let Some(bound) = bound {
            pre = Some(match pre {
                None => bound,
                Some(p) => smt::and(p, bound),
            });
        }
    }
    // Does the precondition even describe an input? An unsatisfiable `requires`
    // makes every downstream proof vacuous, which is a finding, not a success.
    //
    // This runs *after* the type facts above are conjoined, and the ordering is
    // the point: an enum tag's domain is a fact about its type, so a `requires`
    // that names a tag outside that domain (`requires: c.op == 3` for a two-variant
    // field) is unsatisfiable only once the domain is part of the predicate.
    // Checking earlier reported such a contract as proved -- the vacuity this
    // check exists to catch, one conjunct away from being visible.
    // The clock is checked before the *first* query, not only between paths: the
    // vacuity check below is a solver call, and a budget that starts after it does
    // not bound the function it names.
    if let Some(c) = clock {
        if c.expired() {
            report.unknown_paths.push(c.reason(0));
            return report;
        }
    }
    if let Some(p) = pre {
        if smt::find_model(p) == Verdict::Unsat {
            report.obligations.push(Obligation {
                kind: ObligationKind::VacuousPrecondition,
                // `Unsat` is exactly the finding: the engine reports that no
                // input satisfies the precondition.
                verdict: Verdict::Unsat,
            });
            return report;
        }
    }
    let start = match f.blocks.first() {
        Some(b) => b.id,
        None => {
            report.unknown_paths.push("function has no basic blocks".into());
            return report;
        }
    };

    // A loop carried by an invariant is not unwound. The loop is located before
    // the walk starts, and a function with an invariant but no detectable back
    // edge is refused rather than silently unwound: the contract made a claim
    // and the tool must either honour it or say it could not.
    let unwind = loops.unwind.unwrap_or(DEFAULT_UNWIND);
    let cut = match loops.invariant {
        None => None,
        Some(text) => match detect_loop(f) {
            Some((header, back_edges)) => {
                let havoc = loop_writes(prog, f, header);
                Some(Cut {
                    func: root,
                    header,
                    back_edges,
                    havoc,
                    text: text.to_string(),
                    variant: loops.variant.map(str::to_string),
                })
            }
            None => {
                report.unknown_paths.push(
                    "an `invariant:` was declared but no loop was found to attach it to".into(),
                );
                return report;
            }
        },
    };

    // The recursion context: the measure evaluated in the *entry* state, which
    // every recursive call's decrease test compares against. Evaluated here,
    // once, because the entry state is the one the walk starts from and the walk
    // itself only ever sees later states. `names` is the entry binding of the
    // arguments, which is exactly the state the measure is about.
    let rec_ctx = rec.map(|rec| {
        let entry_names = spec::arg_vars(f);
        let measure_entry =
            spec::eval_measure(&rec.decreases, &entry_names, &rec.signed, &rec.consts).ok();
        RecCtx { rec, measure_entry }
    });
    // A `decreases:` clause that cannot be read at entry is a refusal, not a
    // silently-absent measure: without it every recursive call would be reported
    // unknown, and saying so once here is clearer than at each call.
    if let Some(rc) = &rec_ctx {
        if rc.measure_entry.is_none() {
            report.unknown_paths.push("unreadable `decreases:` measure at entry".into());
        }
    }

    let mut work = vec![State {
        frame: Frame {
            func: root,
            ret_target: usize::MAX,
            ret_dest: None,
            saved_env: None,
            saved_cut: None,
            saved_variant: None,
            by_ref: Vec::new(),
            caller: None,
        },
        block: start,
        path: pre.unwrap_or_else(|| smt::truth(true)),
        env,
        visits: BTreeMap::new(),
        depth: 0,
        cut,
        variant_entry: None,
    }];

    let mut explored: usize = 0;
    // The path budget grows with a *declared* bound: a caller who asks for more
    // iterations is asking for more paths. See [`path_budget`].
    let budget = path_budget(loops.unwind);
    // The *time* budget, checked before each path: each `run_state` is itself
    // bounded by the engine's step budgets, so the total is the allowance plus one
    // unit of solver work. The clock itself was started by the caller, before the
    // contract's queries. See [`DEFAULT_TIME_BUDGET`].
    while let Some(st) = work.pop() {
        if let Some(c) = clock {
            if c.expired() {
                report.unknown_paths.push(c.reason(explored));
                break;
            }
        }
        // Bound the *number of paths*, not just each loop. A branch inside an
        // unwound loop multiplies paths without any single loop exceeding
        // `DEFAULT_UNWIND`, so this is the guard that makes the search
        // terminate; see [`DEFAULT_PATH_BUDGET`]. Stopping here is reported, not
        // hidden: the function becomes incomplete and says why.
        if explored >= budget {
            report.unknown_paths.push(format!(
                "path budget exhausted after {budget} paths; the remainder was not explored"
            ));
            break;
        }
        explored += 1;
        run_state(
            prog,
            st,
            &post,
            &mut report,
            &mut work,
            &seeds.pins,
            root,
            &rec_ctx,
            callees,
            unwind,
            loops.unwind.is_some(),
        );
    }
    report
}

#[allow(clippy::too_many_arguments)]
fn run_state<F>(
    prog: &MirProgram,
    mut st: State,
    post: &Option<F>,
    report: &mut MirReport,
    work: &mut Vec<State>,
    pins: &[(u32, u64)],
    root: usize,
    rec: &Option<RecCtx>,
    callees: &CalleeEnv<'_>,
    unwind: u32,
    unwind_declared: bool,
) where
    F: Fn(Option<Var>, &[(u32, Var)], &[(u64, Var)], &[(u32, Var)], &[u32]) -> Result<Pred, String>,
{
    let cur = &prog.fns[st.frame.func];
    // A path that cannot be taken is not a path. Pruning it is what lets
    // unwinding stop at a loop's real trip count instead of at the bound: once a
    // guard folds to a constant, the impossible edge is dropped rather than
    // explored. It is sound -- an unsatisfiable path condition describes no
    // execution -- and it keeps dead paths from spending the path budget and from
    // reporting spurious "unmodelled" reasons. A feasible path is untouched, so
    // every obligation a real run reaches is still recorded.
    if matches!(find_obligation(st.path, pins), Verdict::Unsat) {
        return;
    }
    let block: Block = match cur.block(st.block) {
        Some(b) => b.clone(),
        None => {
            report.unknown_paths.push(format!("missing block bb{}", st.block));
            return;
        }
    };

    // Unwind bound: count *back-edge traversals*, and stop the path rather than
    // assume exit.
    //
    // Counting entries to a block counts the loop header once more than the loop
    // runs -- the last entry evaluates the guard and takes the exit -- so a loop
    // that runs exactly `N` iterations needs `N + 1` header entries, and
    // `unwind: N` was rejected: `for i in 0..3` under `unwind: 3` came back
    // `FAILED` (the `while` spelling only passed by accident, because its header
    // ends in a `switchInt` that zeroes its own count). The *latch* -- the block
    // holding the edge back to the header -- is executed exactly once per
    // iteration, so it is the quantity the bound is about.
    if let Some(header) = callees.latch_header(st.frame.func, st.block) {
        // Count by the *loop* (its header), not by the source block, so a loop
        // whose body reaches its back edge from two different latches is counted
        // once per iteration rather than once per latch. Keying by block let the
        // combined trip count exceed a declared bound while neither latch's own
        // count did.
        let key = (st.frame.func, header);
        let n = st.visits.entry(key).or_insert(0);
        *n += 1;
        if *n > unwind {
            if unwind_declared {
                // A *declared* bound is a claim ("this loop finishes within N
                // iterations"), so running off the end of it is Kani's *unwinding
                // assertion*: a failure, not an incompleteness. Recording it as a
                // failure rather than an `unknown_paths` entry is what stops a
                // too-small bound from turning into a weaker proof: `verified` under
                // `unwind: 3` would be a statement about the first three iterations
                // only, which is exactly the soundness hole the clause exists to
                // avoid. The verdict is the reachability of the cutoff -- the same
                // query shape as a diverging call, and for the same reason -- so a
                // reachable cutoff comes back as a `Counterexample` naming an input
                // that runs off the bound, and one reached on every input as `Valid`.
                // `Unsat` would be a discharge, but the path was already pruned when
                // unsatisfiable, so the cutoff is a failure on every input that reaches
                // it.
                report.obligations.push(Obligation {
                    kind: ObligationKind::UnwindBound { bound: unwind },
                    verdict: find_obligation(st.path, pins),
                });
            } else {
                // No bound was declared, so the cutoff is the default, which is not a
                // claim anyone made. It stays an honest incompleteness -- but it is a
                // *missing loop contract*, not an unmodelled construct, and the
                // message says so: the loop is understood, and the tool is declining
                // to unwind it past the default because assuming an exit would be
                // unsound. A reader who wants a verdict here declares an `invariant:`
                // (which cuts the loop at the header) or an `unwind:` bound.
                report.unknown_paths.push(format!(
                    "loop unwound past {unwind} at bb{} of {}; assuming it exited would be \
                     unsound -- this is a missing loop contract, not an unmodelled \
                     construct: declare `invariant:` or `unwind:` to decide it",
                    st.block, cur.name
                ));
            }
            return;
        }
    }

    // Statements.
    for s in &block.stmts {
        match s {
            Stmt::Nop => {}
            Stmt::Unknown(text) => {
                report.unknown_paths.push(format!("unmodelled statement: {text}"));
                return;
            }
            Stmt::Assign(dest, rv) => {
                let v = eval_rvalue(cur, &mut st.env, dest, rv);
                // A reference *copied* between locals (`let r = identity(&mut x)`
                // lowers to `_4 = move _3` where `_3` is the returned `&mut u8`)
                // addresses the same place `_3` did, and `resolve` is what turns
                // `*_4` into that place. Only `Rvalue::Ref` and a reference `Cast`
                // recorded the mapping, so the copy lost it: `*_4 = 5` was then a
                // write to a local no caller reads, the write was dropped, and
                // `requires: x == 0` / `ensures: ret == 0` was **proved** against a
                // body that returns 5 -- while the true contract `ret == 5` was
                // refuted. The mapping is carried only for a reference *type*, so a
                // numeric copy cannot invent one.
                // The *source* is the guard, not the destination: a copy of a
                // reference local is a reference copy, and `q.proj.is_empty()`
                // keeps a copy *through* a reference (`_3 = copy (*_1)`, where `_3`
                // is a `u8`) out -- carrying the address there would give a scalar
                // an address, and in a two-reference `swap` both scalar copies then
                // claimed the same storage, which broke the swap and proved a false
                // contract.
                if let Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) = rv {
                    if q.proj.is_empty() && matches!(cur.ty_of(q.local), Some(Ty::Ref(_))) {
                        if let Some(o) = st.env.ref_origin.get(&q.local).cloned() {
                            st.env.addressed.insert(dest.local, o.clone());
                            st.env.ref_origin.insert(dest.local, o);
                        }
                    } else if q.proj.first() == Some(&Proj::Deref)
                        && matches!(cur.ty_of(dest.local), Some(Ty::Ref(_)))
                    {
                        // A reference read *through* another reference: `**rr = 5`
                        // lowers to `_4 = no_retag copy (*_3); (*_4) = 5`, where `_4`
                        // is a `&mut u8`. The copy is a *reference*, so it addresses
                        // what `_3` points to. Neither branch above fires -- the
                        // source is not a bare reference local, and its projection is
                        // a deref -- so `_4` got no address, `(*_4) = 5` was dropped,
                        // and `requires: x == 0` / `ensures: ret == 0` was **proved**
                        // against a body that returns 5, while the true `ret == 5` was
                        // refuted. The destination's *type* is what separates this from
                        // `_3 = copy (*_1)` with `_3: u8`, which copies a scalar and
                        // must carry no address (both are a deref; only the type
                        // differs).
                        //
                        // The place is `_3`'s referent, not `_3`: aiming at `_3` would
                        // make `(*_4) = 5` write to the reference local rather than to
                        // what it points at.
                        //
                        // The deref need not be the *whole* projection: a reference
                        // stored in a *field* is read as `((*_1).0)`, so the head is a
                        // deref and a field step follows it. Requiring the projection
                        // to be exactly `[Deref]` left that shape with no address, so
                        // `_2 = copy ((*_1).0: &[u8]); PtrMetadata(_2)` read `Unknown`
                        // -- `self.slice.len()` on `serde_json`'s `SliceRead`, the
                        // length every bounds check in its reader is built from.
                        let p = st.env.pointee(q);
                        st.env.addressed.insert(dest.local, p.clone());
                        st.env.ref_origin.insert(dest.local, p);
                    }
                }
                st.env.set(dest, v);
                // An enum-typed *field* copied into a temp: `match c.op` lowers to
                // `_2 = ((*_1).0); _3 = discriminant(_2)`, and `discriminant` reads
                // the tag of a *local*. The field's tag was seeded, the temp's was
                // not, so the copy is where the two have to meet -- without it the
                // switch reports "unmodelled switch discriminant" and the whole
                // function is undecided. Whole-local destinations only: a
                // `discriminant` of a projected place is refused on purpose (a
                // nested enum's outer tag is not the inner one).
                if dest.proj.is_empty() {
                    if let Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) = rv {
                        if let Some((tag, w)) = st.env.field_tag(q) {
                            st.env.set_discriminant(
                                dest.local,
                                Val::Sym(smt::truncate(tag, w), Sign::Unsigned),
                            );
                        }
                    }
                }
                // A promoted `&[&str]` constant (`_4 = const f::promoted[0]`) is the
                // format-piece array a `panic!`/`assert!` message is built from on
                // edition 2024. Its pieces are recorded *here*, after `set`, because
                // a whole-place write forgets the destination's parts -- recording
                // them inside `eval_rvalue` would have them cleared by the very
                // `set` that follows. The value itself is not a bit-vector.
                if let Rvalue::Use(Operand::Const(Const::Other(n))) = rv {
                    if let Some(pieces) = lookup_promoted(&st.env.promoted, n) {
                        st.env.piece_sets.insert(dest.local, pieces);
                    }
                }
                // The `b"…"` template of `Arguments::new` reaches the call through a
                // local (`_9 = const b"…"` then `new::<7, 1>(move _9, …)`), so it is
                // recorded the same way and for the same reason.
                if let Rvalue::Use(Operand::Const(Const::Bytes(b))) = rv {
                    st.env.tmpl_bytes.insert(dest.local, b.clone());
                }
                // A `&str` literal reaches `str::len`/`String::from`/`push_str` through
                // a local (`_4 = const "ab"`), so its byte length is kept in the string
                // store -- recorded *after* `set`, because a whole-place write forgets
                // the destination's parts. `length_of` reads it back as the length.
                if let Rvalue::Use(Operand::Const(Const::Str(text))) = rv {
                    st.env.strs.insert(dest.local, text.clone());
                }
                // A *nested* aggregate assignment moves the source's parts under the
                // destination's path. Two shapes need it: a struct literal into a nested field
                // (`o.i = Inner { v: 9 }` -> `(_1.0) = move _2`), and a nested-to-nested move
                // (`o.i = o.j` -> `_2 = move (_1.1); (_1.0) = move _2`, so a *nested source*
                // into a whole temp, then a whole source into a nested destination).
                //
                // `copy_parts` in `eval_rvalue` handles only whole-to-whole, and a nested
                // source is one it refuses, so this runs whenever *either* side is nested.
                // It is done *after* `set` because the field arm of `set` forgets the nested
                // paths beneath the destination -- correct, since they are stale -- and this
                // is what puts the source's parts back. Without it the temp's `v` never lands
                // under `_1.0`, and `(_1.0).0` reads `Unknown`.
                if let Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) = rv {
                    if !q.proj.is_empty() || !dest.proj.is_empty() {
                        st.env.rebase_parts(q, dest);
                    }
                    // An element *write* of a whole aggregate: `b[0] = Inner { v: 7 }`
                    // lowers to `_4[_6] = move _5`. The operand's leaves live in its
                    // own parts, and the element slot is keyed index-first, which
                    // `rebase_parts` refuses (it re-roots field chains only). Without
                    // this the write stores the element's scalar (there is none) and
                    // the leaf reads `Unknown`, so `b[0].v` after the write stayed
                    // unreadable. Gated on the operand's type, as the literal path is.
                    //
                    // The subscript is a *local* (`_6`), so it is `IndexVar`; only an
                    // index the run can pin names one element, and a symbolic one has
                    // no slot to re-root onto.
                    if matches!(type_of_place(cur, q), Some(Ty::Other(_))) {
                        if let Some(k) = st.env.elem_index_of(&dest.proj) {
                            st.env.rebase_elem_parts(q, dest.local, k);
                        }
                    }
                }
                // A `Box`'s pointer, recorded *last* in the arm because every step
                // above may forget the destination's parts (`set` drops them, and
                // `rebase_parts` drops them again) -- and `forget_parts` also clears
                // `box_refs`. Two spellings name the box's pointer, and both must
                // link `dest -> box` so a later `*dest` reads the boxed value:
                //
                // * current stable: `_3 = (_2.0) as *const u8` (`BoxDerefTransmute`);
                // * the MSRV (1.85): `_3 = copy (((_2.0).0).0)` -- `Box`'s
                //   `Unique`/`NonNull`/`*const` fields walked one by one, no cast.
                //
                // An all-field chain rooted at a boxed local is that pointer
                // whichever spelling reaches it. Without the `Use` form the MSRV's
                // `box_new_reads_its_value` was `incomplete` (the return value was
                // not known) while stable verified it -- a toolchain-shaped gap gate
                // 14 (the suite on 1.85) caught.
                match rv {
                    Rvalue::Cast(Operand::Copy(q) | Operand::Move(q), _)
                        if q.proj.as_slice() == [Proj::Field(0)] =>
                    {
                        if st.env.boxed.contains_key(&q.local) {
                            // Set the pointer's *value* to the box's field-0 token too,
                            // not only the deref link: the null-check assert reads the
                            // pointer as a usize (`Eq(ptr_as_usize, 0)`), and without the
                            // value that `Eq` is `Unknown`, so `assert(!null)` is
                            // `unmodelled` and the box write/read is never reached (a
                            // lost proof, and the reason the Box write test had no teeth).
                            if let Some(tok) = st.env.fields.get(&(q.local, 0)).copied() {
                                st.env.set(dest, tok);
                            }
                            st.env.box_refs.insert(dest.local, q.local);
                        }
                    }
                    Rvalue::Use(Operand::Copy(q) | Operand::Move(q))
                        if st.env.boxed.contains_key(&q.local)
                            && !q.proj.is_empty()
                            && q.proj.iter().all(|p| matches!(p, Proj::Field(_))) =>
                    {
                        // The MSRV also emits an *alignment* assert (`AlignOf`,
                        // `BitAnd`, `Eq`) reading the pointer's address, so `dest`
                        // needs the pointer token's *value* (not just the deref link)
                        // or the check is `unmodelled assert condition`. The token is
                        // the box's field 0.
                        if let Some(tok) = st.env.fields.get(&(q.local, 0)).copied() {
                            st.env.set(dest, tok);
                        }
                        st.env.box_refs.insert(dest.local, q.local);
                    }
                    _ => {}
                }
            }
        }
    }

    // Terminator. Every successor goes through `advance`, which is where a loop
    // edge into the invariant's header is checked instead of followed.
    match &block.term {
        Term::Goto(b) => advance(prog, st, *b, report, work, pins),
        Term::Return => {
            let ret = st.env.get(&Place::new(0));
            match st.frame.caller.take() {
                // The root returned: check the postcondition here.
                None => {
                    report.returned_paths += 1;
                    if let Some(post) = post {
                        // The components of a tuple return, so a postcondition can
                        // name `ret.0`. They are read through the *same* place read
                        // the body uses, rather than from one store directly.
                        //
                        // That is not a convenience: a tuple local's component is
                        // written under `Proj::Index` by a literal (`_0 = (a, b)`) and
                        // under `Proj::Field` by a modelled call (`overflowing_add`
                        // writes field 0 and field 1), while `Env::get` consults
                        // `fields` and falls back to `elems` so both spellings of
                        // "component `k`" meet. Collecting from `elems` alone missed
                        // every call-written component, and the symptom was a
                        // postcondition about `ret.1` reported unreadable -- an
                        // aggregate with no such component -- rather than checked.
                        // Going through `get` makes the two agree by construction.
                        //
                        // The candidate indices are the union of the two stores, and
                        // an unwritten component stays out of the list: binding a
                        // *fresh* variable for it would make a postcondition about
                        // `ret.1` pass vacuously, which is why the filter drops
                        // anything that is not a readable value.
                        //
                        // A `bool` component is widened to a one-bit word for the
                        // same reason a `bool` *return* is: a postcondition
                        // `ret.0 == true` compares against a word, and dropping the
                        // component would leave the name unbound, so the parser
                        // refuses the whole contract. `(bool, u8)` returns are
                        // common (every `checked_*` is `(T, bool)`), so refusing
                        // them silently loses the proof.
                        let mut components: BTreeSet<u32> = BTreeSet::new();
                        for (l, k) in st.env.elems.keys() {
                            if *l == 0 {
                                components.insert(*k as u32);
                            }
                        }
                        for (l, k) in st.env.fields.keys() {
                            if *l == 0 {
                                components.insert(*k);
                            }
                        }
                        let projs: Vec<(u32, Var)> = components
                            .into_iter()
                            .filter_map(|k| {
                                let p = Place { local: 0, proj: vec![Proj::Field(k)] };
                                match st.env.get(&p) {
                                    Val::Sym(x, _) => Some((k, x)),
                                    Val::Bool(p) => {
                                        Some((k, smt::ite(p, smt::word(1, 1), smt::word(0, 1))))
                                    }
                                    _ => None,
                                }
                            })
                            .collect();
                        // What the postcondition is evaluated against. A scalar
                        // return hands over its word; a bool is widened to a one-bit
                        // word (proving `path => rp` alone would check only that the
                        // bool is *true*, which is not the contract — `ensures: ret
                        // == false` would be ignored). An aggregate has no single
                        // word, so `ret` itself is passed as `None` and a contract
                        // that uses bare `ret` is refused by the parser; the
                        // components are still available as `ret.0`, `ret.1`.
                        let rv = match ret {
                            Val::Sym(rv, _) => Some(rv),
                            Val::Bool(rp) => Some(smt::ite(rp, smt::word(1, 1), smt::word(0, 1))),
                            _ => None,
                        };
                        // An enum return: the *tag* is what `ret.is_ok()` and
                        // friends read, so it is passed as the return word. The
                        // tag lives in the discriminant store (written by a variant
                        // construction, or seeded for an enum argument), not in the
                        // local's value -- `_0` for `Some(x)` has no whole-local
                        // entry at all. Reading it here is what makes the method
                        // read the discriminant the body's `switchInt` compares.
                        let rv = st.env.tag_value(0).or(rv);
                        // An enum return's payloads, keyed by their *discriminant*,
                        // so a contract can name `ret.Ok` / `ret.Some`. A payload is
                        // stored by a variant construction or a modelled call under
                        // the variant's discriminant, and a payload *read* through a
                        // downcast lands in `fields` keyed by the same number. A
                        // `bool` payload is widened to a one-bit word, like any
                        // other boolean value handed to the postcondition.
                        let ret_payloads: Vec<(u64, Var)> = st
                            .env
                            .payloads
                            .iter()
                            .filter(|((l, _), _)| *l == 0)
                            .filter_map(|((_, k), (v, _))| match v {
                                Val::Sym(x, _) => Some((*k, *x)),
                                Val::Bool(p) => {
                                    Some((*k, smt::ite(*p, smt::word(1, 1), smt::word(0, 1))))
                                }
                                _ => None,
                            })
                            .chain(st.env.fields.iter().filter(|((l, _), _)| *l == 0).filter_map(
                                |((_, k), v)| match v {
                                    Val::Sym(x, _) => Some((*k as u64, *x)),
                                    Val::Bool(p) => Some((
                                        *k as u64,
                                        smt::ite(*p, smt::word(1, 1), smt::word(0, 1)),
                                    )),
                                    _ => None,
                                },
                            ))
                            .collect();
                        // The *final* value of each reference argument, so an
                        // `ensures` that names one means what the body left there
                        // and `old(name)` reaches the entry value. A reference
                        // shares the caller's storage, so the value at return is
                        // the post-state one. Only reference-to-scalar arguments
                        // are collected: a reference to an aggregate has no single
                        // word, and a by-value argument cannot be written by the
                        // body, so neither needs a second binding.
                        // A `&mut Vec` argument that the body *rebinds* (`v = w`) aliases
                        // the new target, and the model tracks no alias: a later push
                        // through `v` would grow `w`'s storage without updating `w`'s
                        // length, so any Vec length is unreliable once one is rebound. In
                        // that case every `&mut Vec` length in the postcondition is
                        // *refused* (unbound), never read back from the entry value -- the
                        // entry fallback was a false proof for `v.push(1); v = w`.
                        let any_mut_vec_rebound = cur.arg_locals.iter().any(|&l| {
                            st.env.indexed.get(&l).is_some_and(|s| s.len_mutable)
                                && st.env.whole_writes.contains(&l)
                        });
                        let ref_len_unknown: Vec<u32> = if any_mut_vec_rebound {
                            cur.arg_locals
                                .iter()
                                .copied()
                                .filter(|&l| st.env.indexed.get(&l).is_some_and(|s| s.len_mutable))
                                .collect()
                        } else {
                            Vec::new()
                        };
                        let mut ref_final: Vec<(u32, Var)> = Vec::new();
                        for &l in &cur.arg_locals {
                            let Some(ty) = cur.ty_of(l) else { continue };
                            if !matches!(ty, Ty::Ref(_)) {
                                continue;
                            }
                            // A `&Vec`/`&mut Vec`/`&[T]` argument: the postcondition's
                            // `v.len()` must read the *post-state* length, not the entry
                            // length. A `&mut Vec` the body pushes to has a final length
                            // the entry value does not describe, so reading the entry
                            // length was a false proof (`requires: v.len() == 0` /
                            // `ensures: v.len() == 0` over `v.push(1)` verified though
                            // the length is 1). A slice/array's length cannot change, so
                            // this is a no-op for it.
                            let pointee = st.env.pointee(&Place::new(l)).local;
                            if let Some(s) = st.env.indexed.get(&pointee) {
                                // Only a `Vec`'s length can change (`push`/`pop`), so only a
                                // Vec rebinds to the final length -- unless a Vec was
                                // rebound (aliased), when every Vec length is refused.
                                if s.len_mutable && !any_mut_vec_rebound {
                                    ref_final.push((l, s.len));
                                }
                                continue;
                            }
                            // A reference-to-scalar argument: its *value* is the
                            // post-state value.
                            if ty.referent().width().is_none() {
                                continue;
                            }
                            // A `&mut bool` target is a `Val::Bool` predicate, not a
                            // `Val::Sym` word. Dropping it left `c` unbound, so
                            // `ensures: c == true` after `*c = true` was refused as an
                            // unknown name -- the same final-value loss the `Sym` arm
                            // exists to prevent. Widen the predicate to a one-bit
                            // word, exactly as the return word does for a `bool` `ret`.
                            match st.env.get(&Place::new(l)) {
                                Val::Sym(v, _) => ref_final.push((l, v)),
                                Val::Bool(p) => ref_final
                                    .push((l, smt::ite(p, smt::word(1, 1), smt::word(0, 1)))),
                                _ => {}
                            }
                        }
                        match post(rv, &projs, &ret_payloads, &ref_final, &ref_len_unknown) {
                            Ok(p) => {
                                report.obligations.push(Obligation {
                                    kind: ObligationKind::Postcondition,
                                    verdict: prove_obligation(st.path, p, pins),
                                });
                            }
                            Err(e) => {
                                report.unknown_paths.push(format!("unreadable `ensures`: {e}"))
                            }
                        }
                    }
                }
                // A callee returned: hand its value to the caller's destination
                // and continue at the call site. This continuation is what makes
                // an inlined call mean what the real call means.
                Some(caller) => {
                    // Resume in the *caller's* environment, not the callee's. The
                    // two number their locals independently, so carrying the
                    // callee's env back would hand the caller the callee's
                    // values under the caller's local numbers. Only the return
                    // value crosses the boundary, written to the call's
                    // destination.
                    let mut env = caller.saved_env.clone().unwrap_or_else(Env::new);
                    // The callee ran in its own `Env`, seeded from a copy of each
                    // indexed argument's store. What happens to that store now
                    // depends on how the argument was passed, and the two cases
                    // are opposites:
                    //
                    // * A by-value `[T; N]` is the callee's *own copy*. Its writes
                    //   die with the frame, so the caller's array is still the one
                    //   it passed and must not be overwritten from the callee.
                    //   Nothing is copied back.
                    // * A `&mut [T]`/`&mut [T; N]` is the caller's storage. The
                    //   frontend models `&T` as its referent (the single-owner
                    //   reading, not an aliasing model), so the callee's local and
                    //   the caller's local denote the same value: the callee's
                    //   post-state *is* the caller's post-state, and is copied
                    //   back. That is what makes a helper that writes through a
                    //   reference visible to the caller, and a callee that wrote
                    //   nothing leaves the caller's store as it was.
                    for (target, cal) in &caller.by_ref {
                        let cl = target.local;
                        // The target's projection *below* its leading deref. A
                        // reference argument arrives as `_5 = &mut _2; set5(_5)`,
                        // so `pointee` has already collapsed the temp and the target
                        // is a plain place on the caller's local -- `c` for `&mut c`,
                        // `c.0` for `&mut c.lo`. Stripping the deref (when a caller
                        // ever hands one over) leaves the chain every re-key below
                        // is prefixed with.
                        let rest: &[Proj] = match target.proj.first() {
                            Some(Proj::Deref) => &target.proj[1..],
                            _ => &target.proj,
                        };
                        // An indexed referent (`&mut [T]` / `&mut [T; N]`): the
                        // callee's element store *is* the caller's post-state.
                        //
                        // Only when the target is the *whole* local. For a
                        // sub-place target (`set5(&mut a[0])`) the callee's local
                        // is a scalar `&mut u8`, and the store the callee holds for
                        // it is the caller's array carried in for the read -- which
                        // the callee's whole-place write *poisoned*. Copying that
                        // poison back would make the caller's untouched `a[0]` read
                        // unknown, turning a decidable contract into an incomplete
                        // one.
                        if rest.is_empty() {
                            if let Some(s) = st.env.indexed.get(cal) {
                                env.indexed.insert(cl, s.clone());
                            }
                        }
                        // A whole-referent write (`*v = x`). The whole place was
                        // replaced, so the caller's derived parts are dropped
                        // before the callee's value is copied in -- otherwise a
                        // stale field the callee overwrote would survive. A
                        // sub-place target (`&mut _1.0`) is coarser: every part of
                        // `_1` is dropped, which loses precision but never keeps a
                        // stale value.
                        if st.env.whole_writes.contains(cal) {
                            if let Some(v) = st.env.locals.get(cal) {
                                // The callee's whole-place value lands *at the
                                // target*, which is the caller's local only when
                                // the target has no projection. For `&mut c.lo` the
                                // target is `c.0`, so the write belongs in the
                                // field store, not on `c` itself -- writing it to
                                // `c` would put a bit-vector where a struct lives.
                                // `set` keys the projection for us, and it drops
                                // the parts the write replaces.
                                env.set(&target.clone(), *v);
                                // A *whole-local* target additionally supersedes
                                // the whole local, which is what the parts drop
                                // above needs to see.
                                if target.proj.is_empty() {
                                    env.whole_writes.insert(cl);
                                }
                            } else {
                                env.forget_parts(cl);
                            }
                        }
                        // A write to a *part* of the referent (`(*v).0 = x`,
                        // `(*v).a.b = x`, `(*v)[0] = x`). Only the callee's
                        // entries exist for its argument local (a reference is
                        // seeded as `Unknown`, never as parts), so every entry
                        // here is a write and is safe to carry back. A part the
                        // callee did not touch keeps the caller's seed, which is
                        // the same storage the callee read.
                        //
                        // Every key is re-based on the *target's* projection, not
                        // copied onto the caller's local. For a whole-local target
                        // (`&mut c`) `rest` is empty and the keys are unchanged, so
                        // `c.lo` lands on `c`'s field as before. For a sub-place
                        // target (`&mut o.i`) the callee's `_1.v` is `o.i.v`, so the
                        // key has to become the chain `rest ++ [v]` -- copying it to
                        // `o`'s field `v` would put a leaf where no leaf lives, and
                        // *dropping* it (what a whole-local-only guard did) lost the
                        // write entirely: `set_inner(&mut o.i); o.i.v` read the
                        // caller's seed, so the true contract `ret == 5` was refuted
                        // and the false `ret == 0` was **proved**.
                        // `nested` is keyed by a chain of *field* indices, so the
                        // target's projection is usable as a prefix exactly when it
                        // is itself a field chain. A target that is not one (an
                        // element, `&mut o.a[0]`) is a scalar in the callee, so it
                        // has no parts to carry and the loops below see nothing --
                        // the `None` arm exists only so an unrepresentable key is
                        // never invented.
                        let rest_chain: Option<Vec<u32>> = {
                            let mut c = Vec::with_capacity(rest.len());
                            let ok = rest.iter().all(|s| match s {
                                Proj::Field(i) => {
                                    c.push(*i);
                                    true
                                }
                                _ => false,
                            });
                            if ok { Some(c) } else { None }
                        };
                        let mut dropped = false;
                        for ((l, f), v) in st.env.fields.iter() {
                            if *l != *cal {
                                continue;
                            }
                            match &rest_chain {
                                Some(rc) if rc.is_empty() => {
                                    env.fields.insert((cl, *f), *v);
                                }
                                Some(rc) => {
                                    let mut key = rc.clone();
                                    key.push(*f);
                                    env.nested.insert((cl, key), *v);
                                }
                                None => dropped = true,
                            }
                        }
                        // A helper's write to an enum-typed field must carry its
                        // *tag* back as well as the value. Copying only the value
                        // left the caller's seeded tag in place, so the caller's
                        // next `match c.op` took the arm the field held before the
                        // call -- a false proof of the pre-call arm. A tag the
                        // callee *dropped* (its write left the value unknown) must
                        // not survive in the caller either, which is why the
                        // caller's own entries for this local are cleared first.
                        if st.env.whole_writes.contains(cal) {
                            if let Some(rc) = rest_chain.as_ref() {
                                if rc.is_empty() {
                                    env.field_tags.retain(|(l, _), _| l != &cl);
                                    for ((l, f), t) in st.env.field_tags.iter() {
                                        if *l == *cal {
                                            env.field_tags.insert((cl, *f), *t);
                                        }
                                    }
                                }
                            }
                        }
                        for ((l, chain), v) in st.env.nested.iter() {
                            if *l != *cal {
                                continue;
                            }
                            match &rest_chain {
                                Some(rc) => {
                                    let mut key = rc.clone();
                                    key.extend_from_slice(chain);
                                    env.nested.insert((cl, key), *v);
                                }
                                None => dropped = true,
                            }
                        }
                        for ((l, k), v) in st.env.elems.iter() {
                            if *l != *cal {
                                continue;
                            }
                            if rest.is_empty() {
                                env.elems.insert((cl, *k), *v);
                            } else if let Some(rc) = &rest_chain {
                                // An array *argument* handed over as a whole field-path
                                // target (`&mut x.a`): the callee's `_1` is the array, so
                                // its element `k` is the caller's `<target>[k]`, which lives
                                // in `elems_path` under the target's field chain. Without
                                // this the element was dropped and the caller read its own
                                // seed (`set_first_of(&mut x.a); x.a[0]` was `Incomplete` in
                                // *both* directions). The chain is non-empty here -- the
                                // empty one is the whole-local arm above -- and the entry
                                // exists only because the argument is an array: a struct or
                                // tuple argument's parts live in `fields`/`nested`, never
                                // here, so this cannot re-base a scalar onto an array key.
                                env.elems_path.insert((cl, rc.clone(), *k), *v);
                            } else {
                                // An element under a sub-place target that is not a field
                                // chain (`&mut x.a[0]`) has no key in this store. Leaving the
                                // caller's element would be a stale value, so the caller's
                                // parts go instead -- precision lost, never a wrong value
                                // kept.
                                dropped = true;
                            }
                        }
                        // Elements of field-path arrays (`x.a[0]`) the callee wrote.
                        // These live in their own store, keyed by the whole chain, so
                        // the loop above never sees them: without this one a helper's
                        // `x.a[0] = 9` died with the frame and the caller read its own
                        // seed, so the false `ret == 5` was **proved** against a body
                        // returning 9. A whole-local target re-bases the callee's chain
                        // under the caller's local unchanged; a sub-place target whose
                        // chain is a field chain prefixes it (`&mut o.i` makes the
                        // callee's `_1.a[0]` the caller's `o.i.a[0]`), and one that is
                        // not (an element target, `&mut x.a[0]`) has no representable
                        // key, so the caller's parts go rather than a stale value being
                        // kept.
                        for ((l, chain, k), v) in st.env.elems_path.iter() {
                            if *l != *cal {
                                continue;
                            }
                            match &rest_chain {
                                Some(rc) => {
                                    let mut full = rc.clone();
                                    full.extend_from_slice(chain);
                                    env.elems_path.insert((cl, full, *k), *v);
                                }
                                None => dropped = true,
                            }
                        }
                        // The leaves *inside* those elements (`x.a[0].v`), keyed
                        // index-first. Only a whole-local target is carried: this
                        // store is keyed by an *element index* on a local that is
                        // itself an array, and a sub-place target's array is reached
                        // through a field path, which this store has no key for --
                        // `elems_path` holds those elements' own values, not their
                        // leaves. Inventing a prefixed key here would write an entry
                        // no read consults, so the caller's leaves go instead (the
                        // `dropped` path), which loses precision and never keeps a
                        // stale value.
                        //
                        // The caller's own leaves for that local are dropped *before*
                        // the callee's are copied in, because a whole-local target is
                        // replaced by the callee's post-state. A callee that wrote
                        // through an index it could not pin poisoned its array and
                        // holds *no* leaves for it; keeping the caller's would leave
                        // the pre-call leaf readable, which is a stale *wrong* value.
                        let leaves_match = matches!(&rest_chain, Some(rc) if rc.is_empty());
                        if leaves_match {
                            env.elem_parts.retain(|(l, _, _), _| *l != cl);
                        }
                        // A callee that wrote through an index it could not pin
                        // poisoned its array, so it holds *no* element for the
                        // caller to take: every element is unknown. Dropping the
                        // caller's own elements is what keeps the pre-call leaf from
                        // surviving the call -- keeping it would be a stale *wrong*
                        // value, and the loops above would have inserted nothing.
                        if leaves_match && st.env.poisoned_elems.contains(cal) {
                            env.elems.retain(|(l, _), _| *l != cl);
                            env.nested.retain(|(l, _), _| *l != cl);
                            env.elem_parts.retain(|(l, _, _), _| *l != cl);
                            env.poisoned_elems.insert(cl);
                        }
                        for ((l, k, chain), v) in st.env.elem_parts.iter() {
                            if *l != *cal {
                                continue;
                            }
                            match &rest_chain {
                                Some(rc) if rc.is_empty() => {
                                    env.elem_parts.insert((cl, *k, chain.clone()), *v);
                                }
                                _ => dropped = true,
                            }
                        }
                        // An enum's tag and payloads are part of the referent's
                        // value, so a callee that wrote `*v = E::B` has to reach the
                        // caller. Only a *whole-local* target: the tag stores are
                        // keyed by a local, not by a path, so a sub-place target
                        // (`&mut o.i` where `i` is an enum) has no key to write and
                        // the caller's tag is left alone -- precision lost, never a
                        // stale value presented as the callee's.
                        if target.proj.is_empty() {
                            if let Some(tag) = st.env.discriminants.get(cal) {
                                env.set_discriminant(cl, *tag);
                            }
                            for ((l, variant), val) in st.env.payloads.iter() {
                                if *l == *cal {
                                    env.payloads.insert((cl, *variant), *val);
                                }
                            }
                        }
                        if dropped {
                            env.forget_parts(cl);
                        }
                    }
                    if let Some(dest) = &caller.ret_dest {
                        // A reference the callee *returned*: `identity(_3) -> _2`
                        // where the callee's `_0` addressed its argument. The
                        // callee's local indices mean nothing in the caller's
                        // frame, but `ref_origin` records which caller local the
                        // reference was built from, so the caller's destination can
                        // be pointed at that storage. Without this the returned
                        // reference had no address in the caller, `*r = 5` was
                        // dropped, and the false `ret == 0` was **proved**.
                        // The callee's returned reference names a place in the
                        // *callee's* terms. Translate its head through
                        // `arg_source`: a head that is a reference argument becomes
                        // the caller's place, and the returned projection is
                        // appended -- `&mut self.lo` returns `_1.0`, and `_1` is the
                        // caller's `c`, so the caller's destination is `c.lo`. A
                        // head that is *not* an argument is the callee's own
                        // storage, which dies at return; nothing is recorded and a
                        // write through the returned reference is dropped rather
                        // than aimed at a foreign place.
                        if let Some(o) = st.env.ref_origin.get(&0).cloned() {
                            if let Some(src) = st.env.arg_source.get(&o.local).cloned() {
                                // Two rewrites turn the callee's origin into a place in
                                // the caller, and both are needed for an *element*:
                                //
                                // `resolve` collapses a deref of a local whose address
                                // was recorded; then a leading deref is stripped
                                // outright, because the head here is a reference
                                // *argument* (`arg_source` holds only those) and `src`
                                // already names its referent. `&mut a[0]` on a
                                // whole-array argument is `(*_1)[_2]`, and `_1` is that
                                // argument, so without the strip the deref lands in the
                                // middle of the caller's place where no store is keyed
                                // -- the write is dropped and a false contract about the
                                // seed is *proved*.
                                //
                                // `pin_index_vars` then resolves the `IndexVar` the dump
                                // prints (`_2` for the literal `0`), which dies at the
                                // call boundary. Only the callee's own projection is
                                // pinned: the caller's `src.proj` names *caller* locals,
                                // so resolving it against this frame would read the
                                // wrong local and is carried through as it is.
                                let mut o = st.env.resolve(&o);
                                if matches!(o.proj.first(), Some(Proj::Deref)) {
                                    o.proj.remove(0);
                                }
                                let o = st.env.pin_index_vars(&o);
                                // An `IndexVar` that is *not* pinned -- a symbolic index
                                // the contract does not fix -- names a callee local that
                                // means nothing in the caller. Carried across, the caller
                                // reads it as *its own* local of that number, which is a
                                // different argument, and the write lands on whatever
                                // element that happens to hold: `*x.nth_mut(i) = 9` with a
                                // parameter before `i` aimed the write at `x.a[zero]` --
                                // the seed element -- so the false `ret == 5` was
                                // *proved*.
                                //
                                // Dropping the reference alone is not enough: the write
                                // may hit *any* element, so a later read of `x.a[0]` must
                                // not fall back to its seed (that turned the false proof
                                // around rather than removing it -- `ret == 5` became
                                // provable). The array's elements are poisoned instead, so
                                // every read is unknown: the write is lost, never
                                // mis-aimed, and no stale seed survives it.
                                if o.proj.iter().any(|s| matches!(s, Proj::IndexVar(_))) {
                                    // The array's field chain is the `Field` steps that
                                    // lead up to the index; the index step and anything
                                    // past it are not part of the path.
                                    let mut chain = field_steps(&src.proj).unwrap_or_default();
                                    for step in &o.proj {
                                        match step {
                                            Proj::Field(f) => chain.push(*f),
                                            _ => break,
                                        }
                                    }
                                    env.poison_array_under(src.local, &chain);
                                } else {
                                    let mut proj = src.proj.clone();
                                    proj.extend_from_slice(&o.proj);
                                    let place = Place { local: src.local, proj };
                                    env.addressed.insert(dest.local, place.clone());
                                    env.ref_origin.insert(dest.local, place);
                                }
                            }
                        }
                        env.set(dest, ret);
                        // A returned `Vec` carries its length and elements in the
                        // callee's `_0` as an `indexed` entry, and the value itself
                        // is `Val::Unknown` (a `Vec`'s fields are not printed), so
                        // this is *not* inside the `Val::Agg` guard below. Without
                        // the transfer `let v = mk(); v.len()` reads a receiver with
                        // no modelled length -- the same hole the move path
                        // (`copy_parts`) had. Only a whole-local destination can hold
                        // a `Vec`, and a returned value replaces what the destination
                        // held, so the destination's old entry is dropped first.
                        if dest.proj.is_empty() {
                            env.forget_parts(dest.local);
                            if let Some(s) = st.env.indexed.get(&0) {
                                env.indexed.insert(dest.local, s.clone());
                            }
                        }
                        // A tuple return has components, and the callee stored
                        // them in its *own* return place (`_0.0`, `_0.1`). The
                        // caller's `min2(a, b).0` reads `_2.0`, so the components
                        // have to cross the boundary with the return value.
                        // Carrying only the aggregate loses them, and a contract
                        // about `min2(a, b).0` is then unreadable rather than
                        // checked. They are copied under the *destination's*
                        // local, which is the place the caller actually reads.
                        //
                        // Only the components the callee wrote are copied, so a
                        // path that left `_0.1` unwritten leaves the caller's
                        // `dest.1` unknown rather than inventing a value.
                        if matches!(ret, Val::Agg) {
                            for ((l, k), v) in st.env.elems.iter() {
                                if *l != 0 {
                                    continue;
                                }
                                let p = Place { local: dest.local, proj: vec![Proj::Index(*k)] };
                                env.set(&p, *v);
                            }
                            // A *struct* return keeps its fields and nested paths in the
                            // field stores, not in `elems`: `_0 = _1` copies `_1`'s parts
                            // through `copy_parts`, which writes `fields`/`nested`. Copying
                            // only `elems` lost them, so `id_inner(o.i).v` -- a nested
                            // aggregate handed to a helper by value and read back -- read
                            // `Unknown` while the contract was true of the body. This runs
                            // after the `elems` loop because clearing the destination's old
                            // fields must not also clear the tuple components just written;
                            // the nested paths are set last so the intermediate field write
                            // (which forgets the paths beneath it) cannot drop a leaf.
                            //
                            // Only when the destination is a whole local, which is the shape
                            // a call's destination has. A returned whole value replaces every
                            // part, so the destination's old fields and nested paths are
                            // dropped first: keeping one the callee did not write would be a
                            // *wrong* value rather than a missing one.
                            if dest.proj.is_empty() {
                                env.fields.retain(|(l, _), _| *l != dest.local);
                                env.nested.retain(|(l, _), _| *l != dest.local);
                                env.elems_path.retain(|(l, _, _), _| *l != dest.local);
                                env.elem_parts.retain(|(l, _, _), _| *l != dest.local);
                                // The elements' own values (`_0[k]`) cross first, as
                                // `elems` entries above; their *leaves* cross here, in
                                // the index-first key the caller's `mk()[0].v` read
                                // consults. A returned array of aggregates otherwise
                                // lost every leaf and the contract stayed unreadable --
                                // `incomplete` where the true contract should decide.
                                for ((l, k, chain), v) in st.env.elem_parts.iter() {
                                    if *l != 0 {
                                        continue;
                                    }
                                    env.elem_parts.insert((dest.local, *k, chain.clone()), *v);
                                }
                                for ((l, f), v) in st.env.fields.iter() {
                                    if *l != 0 {
                                        continue;
                                    }
                                    let p =
                                        Place { local: dest.local, proj: vec![Proj::Field(*f)] };
                                    env.set(&p, *v);
                                }
                                for ((l, chain, k), v) in st.env.elems_path.iter() {
                                    if *l != 0 {
                                        continue;
                                    }
                                    env.elems_path.insert((dest.local, chain.clone(), *k), *v);
                                }
                                for ((l, chain), v) in st.env.nested.iter() {
                                    if *l != 0 {
                                        continue;
                                    }
                                    let p = Place {
                                        local: dest.local,
                                        proj: chain.iter().map(|i| Proj::Field(*i)).collect(),
                                    };
                                    env.set(&p, *v);
                                }
                            }
                        }
                    }
                    // Restore the caller's loop cut, which entering the callee
                    // cleared. Without this the resumed caller has no cut, so the
                    // next edge into its loop header is unwound rather than
                    // checked against the invariant -- and a loop whose step is a
                    // same-dump call is reported as a cutoff once it passes
                    // `DEFAULT_UNWIND`, even when the invariant was sufficient.
                    // The callee's `cut` is discarded: it named the callee's loop,
                    // if any, and the callee has returned.
                    let cut = caller.saved_cut.clone();
                    let variant_entry = caller.saved_variant;
                    work.push(State {
                        block: caller.ret_target,
                        frame: *caller,
                        path: st.path,
                        env,
                        visits: st.visits,
                        depth: st.depth.saturating_sub(1),
                        cut,
                        variant_entry,
                    });
                }
            }
        }
        Term::Drop { place, target } => {
            // `drop(place)` runs `place`'s destructor, then continues. Three
            // cases, and the middle one is the soundness boundary:
            //
            // * A type with no drop glue -- an integer, `bool`, `()`, a reference,
            //   or a plain aggregate of such -- runs nothing, so the terminator is
            //   a no-op. rustc does not emit a `drop` for such a type, so this arm
            //   is *defensive*: it is kept so that a malformed or future dump shape
            //   is answered correctly rather than refused, not because it is the
            //   common case. Measured over `realistic.rs`: 0 of 6 `drop` terms are
            //   glue-free; the other six are a user `Drop` or a container.
            // * A *user* `impl Drop` has a body in the dump, so it is executed in
            //   the place's own frame -- the same inliner a method call uses, so a
            //   destructor that reads or writes its `self` fields is modelled.
            // * A container whose destructor this tool cannot represent (`Vec`,
            //   `String`, `Box`, a `MutexGuard`) has no `Drop` body in the dump, so
            //   it is refused. Assuming such a `drop` changes nothing is a *false
            //   proof* whenever the destructor is observable, which is the one
            //   outcome this crate must never produce -- and the dump cannot tell a
            //   container apart from a struct that holds a user-`Drop` field, since
            //   both print `drop(_x) -> [return: …]`.
            //
            // A projected place (`drop(_2.0)`) is refused for the same reason: the
            // write-back a reference argument performs is keyed on a whole local, so
            // a projection would land the destructor's post-state on the wrong
            // storage. rustc does not emit that shape for a glue-bearing place, so
            // the refusal loses no proof.
            let f = &prog.fns[st.frame.func];
            let Some(ty) = type_of_place(f, place) else {
                report.unknown_paths.push("drop of a place with no modelled type".into());
                return;
            };
            if drop_is_noop(&ty) || std_container_glue_free(&ty, callees.structs()) {
                let next = State { block: *target, ..st };
                advance(prog, next, *target, report, work, pins);
                return;
            }
            // rustc's `drop` destroys the *whole* value: the user destructor, then
            // the fields. Running only the user destructor skips a field's, and an
            // empty outer destructor then hides a panicking inner one -- a false
            // proof. A field that itself has glue (its own `Drop`, or a field of
            // one) is refused unless it can be destroyed; only an all-glue-free
            // field set is continued as a no-op.
            match has_field_glue(prog, callees.structs(), &ty) {
                Ok(true) => {
                    report.unknown_paths.push(format!(
                        "drop of `{}` destroys a field with its own destructor, which is not modelled",
                        ty_label(&ty)
                    ));
                    return;
                }
                Ok(false) => {}
                Err(e) => {
                    report.unknown_paths.push(format!("drop of `{}`: {e}", ty_label(&ty)));
                    return;
                }
            }
            let Some(idx) = (if place.proj.is_empty() { drop_destructor(prog, &ty) } else { None })
            else {
                report.unknown_paths.push(format!("drop of `{}` is not modelled", ty_label(&ty)));
                return;
            };
            let callee_fn = &prog.fns[idx];
            let Some(b0) = callee_fn.blocks.first() else {
                report.unknown_paths.push("destructor has no body".into());
                return;
            };
            // The same width guard the call path applies: a destructor's body is
            // *executed* here, and its 128-bit locals are invisible to the root's
            // `first_unrepresentable_type`. Without this a `Drop` impl that casts to
            // `u128` panics in `smt::truncate` and takes the run down, which is a
            // crash rather than a refusal.
            if let Some(wide) = callee_fn.first_unrepresentable_type() {
                report.unknown_paths.push(format!(
                    "destructor of `{}` has a local of type `{wide:?}`, which is past the 64-bit engine",
                    ty_label(&ty)
                ));
                return;
            }
            // The destructor's `self` is `&mut T`, and the place being dropped is
            // the storage it borrows, so the argument is that place itself.
            let arg = Operand::Copy(place.clone());
            let (env, by_ref) =
                seed_callee_env(prog, &mut st.env, callee_fn, std::slice::from_ref(&arg));
            let caller = Frame {
                func: st.frame.func,
                ret_target: *target,
                // A destructor returns `()`: there is no value to hand back, only
                // the writes through `self`, which the `by_ref` copy-back carries.
                ret_dest: None,
                saved_env: Some(st.env.clone()),
                saved_cut: st.cut.clone(),
                saved_variant: st.variant_entry,
                by_ref,
                caller: st.frame.caller.clone(),
            };
            let mut visits = st.visits;
            visits.insert((idx, b0.id), 0);
            work.push(State {
                frame: Frame {
                    func: idx,
                    ret_target: usize::MAX,
                    ret_dest: None,
                    saved_env: None,
                    saved_cut: None,
                    saved_variant: None,
                    by_ref: Vec::new(),
                    caller: Some(Box::new(caller)),
                },
                block: b0.id,
                path: st.path,
                env,
                visits,
                depth: st.depth + 1,
                cut: None,
                variant_entry: None,
            });
        }
        Term::Unreachable => {
            report.obligations.push(Obligation {
                kind: ObligationKind::Unreachable,
                verdict: find_obligation(st.path, pins),
            });
        }
        Term::Assert { cond, negated, msg, target, .. } => {
            // `assert(c)` panics when `c` is false, so a panic is possible
            // exactly when `path ∧ ¬c` is satisfiable. rustc prints the
            // overflow and divide-by-zero checks as `assert(!bit)`, so `negated`
            // flips which polarity is the failing one.
            let c = operand(&mut st.env, cond);
            let holds = match c {
                Val::Bool(p) => p,
                // A bit-vector condition is true when it is non-zero. An assert
                // condition is a `bool` in Rust, so the sign here is irrelevant;
                // it is carried for uniformity, not used.
                Val::Sym(v, _) => smt::not(smt::eq_const(v, 0)),
                Val::Agg | Val::Unknown => {
                    report.unknown_paths.push(format!("unmodelled assert condition: {msg}"));
                    return;
                }
            };
            let satisfied = if *negated { smt::not(holds) } else { holds };
            let bad = smt::and(st.path, smt::not(satisfied));
            report.obligations.push(Obligation {
                kind: ObligationKind::Panic { message: msg.clone() },
                verdict: find_obligation(bad, pins),
            });
            // An assert that did *not* fire is an assumption, and the fall-through
            // path has to carry it. Without this the guard is discarded, which is
            // merely *imprecise* when the guard is what keeps the code safe, but
            // still wrong: `x << n` is only meaningful under `n < w`, and a caller
            // that writes the guard itself expects it to be assumed here too.
            // Sound because the guard is proved separately above: a path where it
            // fails is reported as a panic, and assuming it on this path cannot
            // hide one. Both asserts and `debug_assert`s are lowered to this
            // terminator, so the guard is assumed for either.
            let path = smt::and(st.path, satisfied);
            let next = State { block: *target, path, ..st };
            advance(prog, next, *target, report, work, pins);
        }
        Term::SwitchInt { discr, cases, otherwise } => {
            let d = operand(&mut st.env, discr);
            let arm = |k: u128, positive: bool| -> Option<Pred> {
                match d {
                    Val::Bool(p) => Some(if (k != 0) == positive { p } else { smt::not(p) }),
                    // A `switchInt` compares against a discriminant, which is an
                    // integer: equality does not depend on the sign.
                    Val::Sym(v, _) => {
                        let eq = smt::eq_const(v, k as u64);
                        Some(if positive { eq } else { smt::not(eq) })
                    }
                    _ => None,
                }
            };
            for (k, target) in cases {
                let Some(cond) = arm(*k, true) else {
                    report.unknown_paths.push("unmodelled switch discriminant".into());
                    return;
                };
                // The visit counts carry through the switch unchanged. They used to
                // be reset for this block here, which cleared a latch's count on every
                // branch it took: a `switchInt` block can itself hold the back edge
                // (an `if` whose arms both loop), and clearing the count on each arm
                // let the loop re-enter with a fresh count, so a declared `unwind:`
                // never fired.
                let next = State {
                    block: *target,
                    path: smt::and(st.path, cond),
                    env: st.env.clone(),
                    visits: st.visits.clone(),
                    frame: st.frame.clone(),
                    depth: st.depth,
                    cut: st.cut.clone(),
                    variant_entry: st.variant_entry,
                };
                advance(prog, next, *target, report, work, pins);
            }
            let mut negs = Vec::new();
            for (k, _) in cases {
                let Some(n) = arm(*k, false) else {
                    report.unknown_paths.push("unmodelled switch discriminant".into());
                    return;
                };
                negs.push(n);
            }
            let next = State {
                block: *otherwise,
                path: smt::and(st.path, smt::all(&negs)),
                env: st.env.clone(),
                visits: st.visits.clone(),
                frame: st.frame.clone(),
                depth: st.depth,
                cut: st.cut.clone(),
                variant_entry: st.variant_entry,
            };
            advance(prog, next, *otherwise, report, work, pins);
        }
        Term::Call { callee, args, dest, diverges, target } => {
            let Callee::Name(name) = callee else {
                report.unknown_paths.push("indirect call not modelled".into());
                return;
            };
            // A call that never returns is a reachable failure, not a line to skip.
            //
            // `panic!`, `assert!`, `unwrap`, and the bounds and slice checks rustc
            // inserts lower to a diverging call into `core::panicking`: the path
            // ends there, with no normal successor. What the caller must prove is
            // that the call cannot be reached -- `assert!(x <= 200)` is a promise,
            // and dropping the path silently would let a caller keep a postcondition
            // the assert was there to guarantee. So the obligation is `path` itself,
            // "is this call reachable", discharged by `Unsat`: the same polarity as
            // an `assert` terminator and for the same reason. Nothing is assumed
            // afterwards, because there is no afterwards. The block the `switchInt`
            // routes here already carries `!guard` in its path, so the guard is what
            // the query is really about.
            if *diverges {
                report.obligations.push(Obligation {
                    kind: ObligationKind::DivergingCall {
                        kind: Divergence::of(name),
                        message: panic_message(name, args, &st.env),
                    },
                    verdict: find_obligation(st.path, pins),
                });
                return;
            }
            // A self-call is answered by the function's own contract when it
            // carries a `decreases:` measure, rather than inlined: inlining it
            // would only unroll once and hit the depth bound. See
            // [`try_recursive_call`]. It returns `Some` when it handled the call
            // (including the failure case), and `None` when the call is not
            // recursive, so the inliner below still sees every other call.
            if try_recursive_call(
                prog, &mut st, root, name, args, dest, *target, rec, report, work, pins,
            )
            .is_some()
            {
                return;
            }
            // The same-dump lookup runs *first*, and on the full name. A `core::num`
            // name is only an intrinsic when the dump has no body for it: the model in
            // `intrinsics` is a definition of `core`'s function, and a user function
            // that happens to be called `wrapping_add` is a different function.
            // Answering from `intrinsics` first let such a function shadow the
            // intrinsic, so a `wrapping_add` that returns `0` had its *actual* body
            // ignored and was modelled as `a + b` -- a false proof of `ret == 3` for
            // `a == 1, b == 2`.
            //
            // Matching the full name, not the suffix, is what keeps the other
            // direction honest too. rustc prints the intrinsic as the qualified path
            // `core::num::<impl u8>::wrapping_add`, which never equals a plain
            // same-dump name, so a user `wrapping_add` and `u8::wrapping_add` can
            // coexist: the first is inlined by the exact match, the second falls
            // through to the model.
            //
            // The same-dump lookup has to run on the *resolved* name, not only on the
            // exact one, and the model is only a fallback once that fails. A local
            // trait impl prints its *call* as `<u8 as Trait>::is_power_of_two` but its
            // *definition* as `<impl at FILE:L:C: L:C>::is_power_of_two`, so the exact
            // name never matches and the suffix classifies -- answering the call from
            // `core`'s model instead of the user's body. A `Trait::is_power_of_two`
            // for `u8` that returns `false` then *proves* `ensures: ret == true` at
            // `x == 1`, a false proof of a trait implementation that disagrees with
            // `core`. So [`resolve_callee`] is consulted first (it already refuses a
            // name that carries `<impl`, which is every real intrinsic call, and
            // requires the method's `self` type to agree), and the model answers only
            // when no same-dump body was found. See [`try_intrinsic`] for the second
            // half of the guard.
            let same_dump = resolve_callee(prog, name);
            if same_dump.is_none() {
                // The `core::fmt` chain behind a `panic!`/`assert!` message. It
                // runs before `try_intrinsic` because these are not integer
                // intrinsics, and it answers only the exact shapes it knows; every
                // other `core::fmt` call still falls through to "unmodelled".
                if let Some(done) =
                    try_fmt_call(name, args, dest, &mut st.env, type_of_place(cur, dest).as_ref())
                {
                    let next = match done {
                        Ok(()) => State { block: *target, ..st },
                        Err(e) => {
                            report.unknown_paths.push(e);
                            return;
                        }
                    };
                    advance(prog, next, *target, report, work, pins);
                    return;
                }
                if let Some(done) = try_intrinsic(
                    prog,
                    st.frame.func,
                    name,
                    args,
                    dest,
                    &mut st.env,
                    st.path,
                    pins,
                    callees,
                ) {
                    let next = match done {
                        // A modelled call can contribute obligations of its own:
                        // `iN::abs` and `Ord::clamp` panic on some inputs, and
                        // that panic is a reachable failure, exactly like the
                        // `assert` terminator rustc inserts. The obligations are
                        // discharged inside `try_intrinsic` (where the operand
                        // terms are live) and pushed here.
                        Ok(obligations) => {
                            report.obligations.extend(obligations);
                            State { block: *target, ..st }
                        }
                        Err(e) => {
                            report.unknown_paths.push(e);
                            return;
                        }
                    };
                    advance(prog, next, *target, report, work, pins);
                    return;
                }
            }
            // A callee whose body is *not* in the dump, but whose contract is,
            // is answered by that contract instead of being refused. This is the
            // modular case, and it is the only one where a call can be decided
            // without the callee's body: the body is what the dump would have
            // inlined, so with no body the alternative is "unmodelled function".
            //
            // It runs *after* the same-dump lookup on purpose. When the body is
            // there, inlining it is strictly more precise than assuming a contract
            // about it -- it proves the callee's actual behaviour rather than what
            // the callee promised -- so the contract route must not shadow it.
            if same_dump.is_none() {
                if let Some(cc) = callees.get(name) {
                    try_callee_contract(
                        prog, &mut st, name, &cc, args, dest, *target, report, work, pins,
                    );
                    return;
                }
            }
            if st.depth + 1 >= DEFAULT_INLINE_DEPTH {
                report.unknown_paths.push(format!("call depth limit reached at `{name}`"));
                return;
            }
            // Only same-dump calls can be inlined. Assuming a return value for
            // anything else would be assuming the conclusion, so it is unknown.
            //
            // An exact match is the free-function case: rustc prints a same-crate
            // free function's call and its definition by the same bare name.
            // Otherwise the call is a method (`Type::m`) whose definition rustc
            // prints as `<impl at …>::m`, so only the tail is shared -- but the
            // tail alone is not enough, because `Vec2::push` and `Vec::<u8>::push`
            // (or a free `wrapping_add` and `core::num::<impl u8>::wrapping_add`)
            // share one. Inlining the wrong body is a false proof, so the tail
            // match also requires the same method `self` type and a unique
            // candidate; see [`resolve_callee`].
            let inline_idx = same_dump;
            let Some(idx) = inline_idx else {
                report.unknown_paths.push(format!("call to unmodelled function `{name}`"));
                return;
            };
            let callee_fn = &prog.fns[idx];
            // A callee taking `&mut &mut T` is refused. Its `**v = x` writes
            // through two levels: the outer reference's referent lives in the
            // *caller's* frame, and the callee reaches it through its own `(*_1)`,
            // whose local index means something else in each frame. One level of
            // that is modelled (the referent's parts are carried in and the
            // post-state copied back); two is not, and `relay(&mut r)` with
            // `relay(v: &mut &mut u8) { **v = 5 }` had its write dropped -- so
            // `requires: x == 0` / `ensures: ret == 0` was **proved** against a
            // body that returns 5. Refusing the call leaves the true contract
            // unproved instead of proving the false one, which is the honest
            // failure mode. `&mut T` is unaffected: its argument is not a
            // reference to a reference.
            if callee_fn
                .arg_locals
                .iter()
                .any(|l| matches!(callee_fn.ty_of(*l), Some(Ty::Ref(inner)) if matches!(**inner, Ty::Ref(_))))
            {
                report.unknown_paths.push(
                    "call to a function taking `&mut &mut T` is not modelled".into(),
                );
                return;
            }
            let Some(b0) = callee_fn.blocks.first() else {
                report.unknown_paths.push(format!("callee `{name}` has no body"));
                return;
            };
            // The root's 128-bit guard (`first_unrepresentable_type`) cannot see an
            // inlined callee's locals, and the callee's body is executed here: a
            // `u128` local in it reaches a width-taking constructor and panics, which
            // takes the whole run down instead of refusing one path. Refuse the call.
            if let Some(ty) = callee_fn.first_unrepresentable_type() {
                report.unknown_paths.push(format!(
                    "callee `{name}` has a local of type `{ty:?}`, which is past the 64-bit engine"
                ));
                return;
            }
            let (env, by_ref) = seed_callee_env(prog, &mut st.env, callee_fn, args);
            let caller = Frame {
                func: st.frame.func,
                ret_target: *target,
                ret_dest: Some(dest.clone()),
                // The caller's locals are put aside here and restored on return.
                // `env` below is the callee's, freshly built from the arguments.
                saved_env: Some(st.env.clone()),
                // The caller's loop cut is put aside for the same reason: it
                // describes the caller's loop, and the caller is still inside it
                // when this call returns.
                saved_cut: st.cut.clone(),
                saved_variant: st.variant_entry,
                by_ref: by_ref.clone(),
                caller: st.frame.caller.clone(),
            };
            let mut visits = st.visits;
            visits.insert((idx, b0.id), 0);
            work.push(State {
                frame: Frame {
                    func: idx,
                    ret_target: usize::MAX,
                    ret_dest: None,
                    saved_env: None,
                    saved_cut: None,
                    saved_variant: None,
                    by_ref: Vec::new(),
                    caller: Some(Box::new(caller)),
                },
                block: b0.id,
                path: st.path,
                env,
                visits,
                depth: st.depth + 1,
                // A callee is a different function with its own locals, so the
                // caller's loop cut does not apply inside it.
                cut: None,
                variant_entry: None,
            });
        }
        Term::Unknown(text) => {
            report.unknown_paths.push(format!("unmodelled terminator: {text}"));
        }
    }
}
