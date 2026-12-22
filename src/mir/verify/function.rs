//! One function against its contract.

use crate::mir::parse::{MirFn, MirProgram, Ty, USIZE_WIDTH};
use crate::mir::spec::Specs;
use crate::mir::verify::report::FnOutcome;
use crate::mir::{exec, parse, spec};
use crate::smt;
use crate::smt::Verdict;
use std::collections::BTreeMap;

/// Verify one function from a parsed program plus its source contracts.
pub fn verify_function(prog: &MirProgram, f: &MirFn, specs: &Specs) -> FnOutcome {
    // No wall-clock budget: a verdict must not depend on how fast the machine is.
    // The whole-crate tools pass one through `MirOptions::time_budget`.
    verify_function_budgeted(prog, f, specs, None)
}

/// [`verify_function`] with an explicit exploration budget (`None` = none).
///
/// The budget only ever turns a would-be verdict into `Incomplete`; it cannot
/// produce one. See [`DEFAULT_TIME_BUDGET`](crate::mir::exec::DEFAULT_TIME_BUDGET).
pub fn verify_function_budgeted(
    prog: &MirProgram,
    f: &MirFn,
    specs: &Specs,
    time_budget: Option<std::time::Duration>,
) -> FnOutcome {
    // One clock for the whole function, started *before* the contract's solver
    // calls (the symbolic index bounds below, then the executor's vacuity query):
    // a budget that began at the first explored path left those queries
    // unbudgeted, so a "10 s" function could run for 10 s plus their cost.
    let budget = time_budget.map(exec::TimeBudget::new);

    // A 128-bit type is wider than the engine, whose every width-taking
    // constructor asserts `1..=64`. Refusing here, before any of them runs, is
    // what keeps the refusal whole: the argument seeding, the loop havoc and the
    // contract bindings all consult a type's width, and a 128-bit local would be a
    // panic in whichever came first. A panic is not a refusal -- it takes the run
    // down and reports nothing -- so this guard must precede them all.
    if let Some(ty) = f.first_unrepresentable_type() {
        return FnOutcome::Skipped {
            reason: format!(
                "`{ty:?}` is wider than the engine's 64-bit words, so the function is not modelled"
            ),
        };
    }
    // Resolved by tail as well as exactly: the dump names an inherent method
    // `<impl at …>::f` while the contract is keyed by the source's `f`. An
    // unresolved contract is not "no contract" here -- it is the false-proof
    // case, where the body would be checked against `true` and no `ensures`.
    //
    // An *inherited* trait contract comes with a rename, because the declaration
    // and the implementation may name their parameters differently and the
    // contract means the declaration's names. Binding it by the implementation's
    // own names would attach `ret == a` to the wrong argument -- a false proof.
    let (contract, rename) = match specs.contract_for_fn(f) {
        Ok(x) => x,
        Err(reason) => return FnOutcome::Skipped { reason },
    };
    // A clause the frontend does not take is refused rather than ignored. This
    // is the silent-loss direction: `/// ensuers: ret == 99` was dropped, so the
    // function had no postcondition, was checked against `true`, and came back
    // `Verified` with zero obligations -- a green report for a claim nobody read.
    // A `variant:` is the same shape from the other side: the reader wrote a
    // termination measure and the tool ignored it, so a total-correctness claim
    // would rest on nothing. Refusing names the line and the keyword it looks
    // like, which is what a typo needs, and it is the same discipline as an
    // unreadable `requires`.
    if let Some(c) = contract {
        if let Some((line, text)) = c.unknown.first() {
            return FnOutcome::Skipped {
                reason: format!(
                    "line {line}: `{text}` is not a clause this frontend takes; refusing \
                     rather than verifying the function without it"
                ),
            };
        }
    }
    // Two contracts for one function: the impl's own and the trait's it inherits.
    // `resolve` can only return one, so the other would be dropped without a word.
    // Refused, naming both, because a claim the source wrote must not vanish.
    if let Some(reason) = specs.contract_conflict(&f.name) {
        return FnOutcome::Skipped { reason };
    }
    let arg_vars = spec::arg_vars_named(f, rename.as_ref());
    // The *entry* value of each reference argument, keyed by the contract's name
    // for it, for `old(c)` in a postcondition. A bare `c` in an `ensures` is the
    // value at *return* (see the `post` closure), so this is the only route back to
    // the input. Built once, from the same bindings `arg_vars` uses, so a name and
    // its entry value cannot disagree.
    let old_args_for_post: BTreeMap<String, smt::Var> = f
        .arg_locals
        .iter()
        .filter_map(|&l| {
            if !matches!(f.ty_of(l), Some(Ty::Ref(_))) {
                return None;
            }
            let name = spec::arg_name_of(f, rename.as_ref(), l)?;
            let v = *arg_vars.get(&name)?;
            Some((name, v))
        })
        .collect();
    let signed = spec::signed_args_named(f, rename.as_ref());
    // Fields of struct-typed arguments, bound to their own symbolic inputs. The
    // same bindings are handed to the executor as seeds, so `c.lo` in a contract
    // and `((*_1).0)` in the body name one variable.
    let mut fields = spec::field_env_named(f, rename.as_ref(), &specs.structs, &specs.enums);
    // Named `const` items the contract may name, from the program's own table --
    // the same one the executor folds a body's `const LIMIT` from, so a contract's
    // `LIMIT` and the body's `LIMIT` are one value. The executor's `Env` carries
    // this table for the invariant path already; this is the contract path's copy.
    fields.consts = prog.consts.clone();
    // Slice element references a contract names, bound before the rewrite runs so
    // each `xs[k]` has a binding to rewrite to. Done here, once, rather than on
    // demand, because the postcondition is evaluated inside a closure that cannot
    // hold a `&mut`.
    if let Some(c) = contract {
        for text in c.requires.iter().chain(c.ensures.iter()).chain(c.invariants.iter()) {
            fields.bind_index_refs(text, &arg_vars);
        }
    }
    let ret_signed = f.ret_ty.is_signed();

    // A loop invariant. The clause carries no loop label, so it can only be
    // attached when there is exactly one to attach it to. A function with
    // several `invariant:` lines is refused rather than guessed at: pairing the
    // wrong text with the wrong loop would check a preservation obligation that
    // does not mean what the source says, which is the one failure this crate
    // exists to avoid.
    let invariant: Option<&str> = match contract {
        None => None,
        Some(c) => match c.invariants.len() {
            0 => None,
            1 => Some(c.invariants[0].as_str()),
            _ => {
                return FnOutcome::Skipped {
                    reason: "several `invariant:` clauses, and there is no way to say which \
                             loop each belongs to"
                        .to_string(),
                };
            }
        },
    };

    // The loop termination measure, if the contract carries one. A `variant:`
    // without an `invariant:` is refused rather than ignored: the measure has no
    // loop head to be evaluated at (the invariant is what locates the loop), so
    // taking it would mean guessing which loop it is about. Ignoring it silently
    // would be worse still -- the reader wrote a termination claim and the tool
    // would report partial correctness as if it were total.
    let variant: Option<&str> = match contract {
        None => None,
        Some(c) => match c.variant.as_deref() {
            None => None,
            Some(v) => {
                if c.invariants.is_empty() {
                    return FnOutcome::Skipped {
                        reason: "a `variant:` was declared with no `invariant:`; the measure \
                                 needs the loop the invariant locates"
                            .to_string(),
                    };
                }
                Some(v)
            }
        },
    };

    // The loop-unwinding bound, if the contract carries one. It applies to a
    // function's loops whether or not it also has an `invariant:`: an invariant
    // decides a loop by induction (no unwinding), but a *second* loop with no
    // invariant is still unwound, and the bound governs it. It is not tied to the
    // invariant the way `variant:` is, so a lone `unwind:` is honoured rather than
    // refused.
    let unwind: Option<u32> = contract.and_then(|c| c.unwind);

    // Build the precondition. No contract means `true`, which is the right
    // default: a function with no `requires` is checked for panic freedom on
    // every input.
    let mut pre = None;
    if let Some(c) = contract {
        for r in &c.requires {
            match spec::eval_requires(r, &arg_vars, &signed, &fields) {
                Ok(p) => {
                    pre = Some(match pre {
                        None => p,
                        Some(prev) => smt::and(prev, p),
                    })
                }
                Err(e) => {
                    return FnOutcome::Skipped { reason: format!("unreadable `requires`: {e}") };
                }
            }
        }
    }

    // A symbolic subscript is modelled as an ite chain, which is an honest model
    // of the element only where the index is in range. The chain cannot make that
    // true on its own, so the *precondition* has to establish it: if `requires`
    // does not imply the bound, the subscript is refused rather than checked
    // against a chain that quietly returned the wrong element for an
    // out-of-range index.
    //
    // Conjoining the bound into the precondition instead would be unsound in the
    // direction that matters: it would strengthen what the source asked to be
    // checked, so a contract proved under `i < 4` would claim to hold without it.
    //
    // A slice needs *two* facts. `i < len` says the named index is in range, and
    // `len <= MAX_INDEX_CHAIN` says the enumeration covers the whole slice -- so
    // a read at some *other* index the body uses is also covered rather than
    // falling through the chain to a wrong value. The second is a fact about the
    // length, not the index, which is why bounding the index alone is not enough.
    for (idx, bound) in fields.index_guards() {
        // Each iteration is a `prove`, so the clock is consulted here as well:
        // an expired budget stops the contract checks and lets the executor
        // report the timeout, which is one message and one code path. The
        // function cannot then be explored with an unchecked chain, because the
        // expired clock refuses the first path too -- so this loses a proof and
        // never invents one.
        if budget.is_some_and(|b| b.expired()) {
            break;
        }
        // Two facts, checked separately so the refusal names the one that is
        // missing. A combined message would leave a user who wrote one of the two
        // bounds unable to tell which one the checker wanted.
        let (cond, what) = match bound {
            spec::IndexBound::Const(n) => (smt::ult_const(idx, n), format!("`i < {n}`")),
            spec::IndexBound::Len(len) => (
                smt::and(smt::ult(idx, len), smt::ule_const(len, spec::MAX_INDEX_CHAIN)),
                format!("`i < xs.len()` and `xs.len() <= {}`", spec::MAX_INDEX_CHAIN),
            ),
        };
        let established = match pre {
            Some(p) => smt::prove(smt::implies(p, cond)) == smt::Verdict::Valid,
            None => false,
        };
        if established {
            continue;
        }
        // Which half is missing, for a slice. An array has only the one fact, so
        // it keeps the plain message.
        let detail = match bound {
            spec::IndexBound::Const(_) => String::new(),
            spec::IndexBound::Len(len) => {
                let in_range = match pre {
                    Some(p) => {
                        smt::prove(smt::implies(p, smt::ult(idx, len))) == smt::Verdict::Valid
                    }
                    None => false,
                };
                let bounded = match pre {
                    Some(p) => {
                        smt::prove(smt::implies(p, smt::ule_const(len, spec::MAX_INDEX_CHAIN)))
                            == smt::Verdict::Valid
                    }
                    None => false,
                };
                match (in_range, bounded) {
                    (false, false) => " (neither `i < xs.len()` nor `xs.len() <= 64` holds)",
                    (false, true) => " (`i < xs.len()` does not hold)",
                    (true, false) => {
                        " (`xs.len() <= 64` does not hold: the slice may be longer than the \
                         enumeration covers)"
                    }
                    (true, true) => "",
                }
                .to_string()
            }
        };
        return FnOutcome::Skipped {
            reason: format!(
                "a symbolic index is not known to be in range: the precondition does not \
                 imply {what}{detail}, and the subscript is only modelled there"
            ),
        };
    }

    // Build the postcondition as a closure over the return value.
    //
    // An unreadable `ensures` must not be quietly dropped: folding it into `true`
    // would verify the function with no postcondition checked. The closure
    // returns a `Result` for that reason, and `exec` turns an error into an
    // unmodelled path. The parse is also checked *here*, up front, so that a
    // function with no reachable `return` cannot leave the error unmentioned.
    //
    // The check reuses `arg_vars` and the return local's own index and width, so
    // it declares exactly the handles the run itself will declare. It must not
    // reset the arena to get "throwaway" variables: `pre` and `arg_vars` are
    // already live handles in this context, and a reset would invalidate them,
    // which would drop the precondition from every path and make the whole run
    // unsound in the other direction.
    let ensures: Vec<String> = contract.map(|c| c.ensures.clone()).unwrap_or_default();
    if !ensures.is_empty() {
        // Local `_0` is the return place; `Ty::width` is `Some` for a scalar
        // return, which is the only case where a bare `ret` can be read. For an
        // aggregate there is no single word, so the probe must pass `None` here
        // exactly as the run does -- a fabricated one-bit word would let a bare
        // `ret` in an aggregate contract parse against it, and the width then
        // comes out as 1, so `ret <= 5` is refused with a message about a
        // "1-bit width" that has nothing to do with the function.
        let probe_ret = f.ret_ty.width().map(|w| smt::var_named(0, w.clamp(1, 64)));
        // The probe must resolve exactly what the real postcondition will, so
        // `ret.N` is bound here too. Leaving it out would make the probe fail on a
        // contract the run could have handled, and the function would be skipped
        // for a reason that is not true of it.
        //
        // Only the components a contract *names* are probed. Binding every
        // declared component made a `(u8, &u8)` return unprobeable -- component 1
        // is a reference with no bit-vector width -- so a contract about `ret.0`
        // alone skipped the whole function. A component the contract does name and
        // that has no width is still refused, because then the name really cannot
        // be resolved.
        let mut probe_fields = fields.clone();
        let named_components = spec::named_ret_components(&ensures);
        if let Ty::Tuple(ts) = &f.ret_ty {
            for i in &named_components {
                match ts.get(*i as usize) {
                    Some(ty) if probe_fields.probe_ret_slot(*i, ty).is_some() => {}
                    _ => {
                        return FnOutcome::Skipped {
                            reason: format!(
                                "cannot bind `ret.{i}`: the component's type has no bit-vector width"
                            ),
                        };
                    }
                }
            }
        }
        // The probe's `ret` is `None` exactly when the return type has no single
        // word, so the aggregate message is the honest one here.
        let probe_absent =
            if probe_ret.is_some() { spec::RET_IS_UNKNOWN } else { spec::RET_IS_AGGREGATE };
        // An enum return: bind the discriminant so `ret.is_ok()` and friends parse
        // in the probe exactly as they will in the run. The tag is a `usize`-wide
        // word (the enum's discriminant type), which is the width the run passes.
        // The probe discards its result, so a throwaway variable is enough; it must
        // only be the right *width* for `eq_const` to be well-formed.
        //
        // The *payload* bindings (`ret.Ok`, `ret.Run`) are probed too, and they are
        // gated on the enum layout rather than on the success/failure pair: a user
        // enum with neither `Ok` nor `Some` has no `is_ok`, but its payloads are
        // still meaningful.
        if spec::ret_enum_def(&f.ret_ty, &specs.enums).is_some() {
            // A throwaway tag, above every slot the run will use so it cannot
            // collide with a live variable (see `probe_ret_enum_slot`). The probe
            // discards its result; it only has to be the right *width* for
            // `eq_const` to be well-formed.
            if let Some(tag) = probe_fields.probe_ret_enum_slot(USIZE_WIDTH) {
                if let Some((ok, err)) = spec::enum_ret_discriminants(&f.ret_ty, &specs.enums) {
                    probe_fields.bind_ret_enum(tag, ok, err);
                }
                // A contract naming a payload (`ret.Ok`, `ret.Some`, `ret.Err`,
                // `ret.None`, `ret.Run`) binds a variable of the payload's own width
                // and sign, guarded on the discriminant. The payload type comes from
                // the enum's layout (`Result<u8, u8>` gives `Ok: u8`, `Err: u8`),
                // which is the same table the run reads.
                probe_fields.probe_ret_payloads(&f.ret_ty, &specs.enums, tag, &ensures);
            }
        }
        if let Some(err) = ensures.iter().find_map(|e| {
            spec::eval_ensures(
                e,
                &arg_vars,
                probe_ret,
                probe_absent,
                &signed,
                ret_signed,
                &probe_fields,
                &old_args_for_post,
            )
            .err()
        }) {
            return FnOutcome::Skipped { reason: format!("unreadable `ensures`: {err}") };
        }
    }
    let args_for_post = arg_vars.clone();
    let fields_for_post = fields.clone();
    // The names bound to a reference-to-scalar argument. A bare one in an `ensures`
    // means its value at *return*, so the `post` closure must rebind it to the final
    // value -- and, when the final value is not known on this path, *remove* it, so
    // the name is refused rather than silently read as the entry value. Falling back
    // to the entry value is the false proof this shape closed.
    let ref_arg_names: Vec<String> = f
        .arg_locals
        .iter()
        .filter(|&&l| matches!(f.ty_of(l), Some(Ty::Ref(_))))
        .filter_map(|&l| spec::arg_name_of(f, rename.as_ref(), l))
        .collect();
    // The return type's components, for a postcondition that names `ret.N`. The
    // type comes from the MIR (`-> (u8, u8)`), so the binding is to the declared
    // shape rather than to whichever elements a particular path happened to
    // write: a path that leaves `_0.1` unwritten must make `ret.1` a refusal, not
    // a silently dropped conjunct.
    let ret_components: Vec<Ty> = match &f.ret_ty {
        Ty::Tuple(ts) => ts.clone(),
        _ => Vec::new(),
    };
    // Which refusal to give when a bare `ret` is unbound. It is decided from the
    // return *type*: a scalar return can only be unbound because its value is
    // unknown on this path, while an aggregate has no single word to bind at all.
    let ret_absent =
        if f.ret_ty.width().is_some() { spec::RET_IS_UNKNOWN } else { spec::RET_IS_AGGREGATE };
    // The recursion contract: when the function declares a `decreases:` measure,
    // a self-call is answered by the contract instead of being inlined. The
    // measure is required -- without it there is no induction principle and the
    // assumption would be circular -- so its absence leaves `rec` as `None` and
    // the call falls back to inlining. See `exec::Recursion`. Built here, before
    // `signed` is moved into the `post` closure below.
    let rec = match contract {
        Some(c) if !c.decreases.is_empty() => {
            if c.decreases.len() > 1 {
                return FnOutcome::Skipped {
                    reason: "several `decreases:` clauses, and there is no way to say which \
                             measure the recursion counts down"
                        .to_string(),
                };
            }
            Some(exec::Recursion {
                requires: c.requires.clone(),
                ensures: c.ensures.clone(),
                decreases: c.decreases[0].clone(),
                signed: signed.clone(),
                consts: prog.consts.clone(),
                ret_signed,
            })
        }
        _ => None,
    };

    let post = if ensures.is_empty() {
        None
    } else {
        let enum_ret = spec::enum_ret_discriminants(&f.ret_ty, &specs.enums);
        Some(
            move |ret: Option<smt::Var>,
                  projs: &[(u32, smt::Var)],
                  ret_payloads: &[(u64, smt::Var)],
                  ref_final: &[(u32, smt::Var)],
                  ref_len_unknown: &[u32]| {
                // A reference argument's name denotes the value the body left at the
                // target, so a bare `c` in the postcondition is bound to the *final*
                // value. Binding it to the entry value instead (which `arg_vars` holds)
                // was a false proof: `ensures: c == 0` on `*c = 5` verified, because
                // `c` still named the input. The entry value stays reachable through
                // `old(c)`, which is why the two maps are handed over separately.
                //
                // A reference argument whose final value is not known on this path is
                // *removed* from the map rather than left at its entry value: a bare
                // name that could not be read at return must be refused, never quietly
                // resolved to the input. `old(name)` still works -- the entry value is
                // known regardless of what the body did.
                let mut args = args_for_post.clone();
                let mut fields = fields_for_post.clone();
                for name in &ref_arg_names {
                    args.remove(name);
                }
                for (l, v) in ref_final {
                    // The argument's source name. `arg_name_of` only covers *width-
                    // bearing* args (a `Vec`/slice has no single word), so the name is
                    // taken from the debug binding directly, with the contract's
                    // rename applied -- the same rule `arg_bindings` uses.
                    let Some(name) = spec::arg_name_any(f, rename.as_ref(), *l) else {
                        continue;
                    };
                    // A Vec/slice/array argument's length is the post-state length (a
                    // slice or array's is unchanged, so this is a no-op; a `&mut Vec`'s
                    // is the pushed length). Reading the entry length was a false proof.
                    let len_name = format!("{name}__len");
                    match fields.vars.get_mut(&len_name) {
                        Some(slot) => *slot = *v,
                        None => {
                            args.insert(name, *v);
                        }
                    }
                }
                // A `&mut Vec` argument whose length is unknown on this path (the body
                // rebound a Vec reference, aliasing the storage): *remove* the length
                // binding so `v.len()` in the postcondition is refused, rather than read
                // back from the entry value (a false proof for `v.push(1); v = w`).
                for l in ref_len_unknown {
                    if let Some(name) = spec::arg_name_any(f, rename.as_ref(), *l) {
                        let len_name = format!("{name}__len");
                        fields.vars.remove(&len_name);
                        // The refused length must not fall through to a crate constant of the
                        // same *generated* name (`const out__len = 0`), which would resolve the
                        // postcondition to the wrong value -- a false proof. Remove it from the
                        // const table too, so the name is genuinely unbound (refused).
                        fields.consts.remove(&len_name);
                    }
                }
                // Bind each declared component that this path actually produced.
                for (i, ty) in ret_components.iter().enumerate() {
                    let i = i as u32;
                    // Declared but unwritten on this path: binding a *fresh*
                    // unconstrained variable would be wrong, because a postcondition
                    // about `ret.1` would then pass vacuously. Leaving it unbound makes
                    // the parser refuse the name instead.
                    if let Some((_, v)) = projs.iter().find(|(k, _)| *k == i) {
                        fields.bind_ret(i, ty, *v);
                    }
                }
                // An enum return: bind the discriminant, so `ret.is_ok()` and friends
                // read the tag the body produced. `ret` here is the tag variable the
                // executor passed (the return word for an enum-returning function), and
                // the discriminants are the same ones the body's `switchInt` compares.
                if let Some(tag) = ret {
                    // `ret.is_ok()`/`is_some()` need a success/failure pair, which only
                    // `Result`/`Option` and a user enum with `Ok`/`Some` have. A user
                    // enum with neither is refused those methods, but its *payloads*
                    // (`ret.Run`) are still bound below: a payload is meaningful
                    // whenever the layout names the variant, regardless of the
                    // success/failure reading.
                    if let Some((ok, err)) = enum_ret {
                        fields.bind_ret_enum(tag, ok, err);
                    }
                    // The payloads a contract names (`ret.Ok`, `ret.Some`, `ret.Run`),
                    // each bound to the variable the executor holds for it and guarded
                    // on the discriminant. The payload values come from `ret_payloads`,
                    // keyed by the payload's *discriminant* -- the executor writes a
                    // downcast payload under the variant's own number, so the two agree
                    // by construction.
                    spec::bind_ret_payloads(
                        &mut fields,
                        &f.ret_ty,
                        &specs.enums,
                        tag,
                        ret_payloads,
                        &ensures,
                    );
                }
                // `ret` is `None` when the return value is an aggregate: there is no
                // single word to stand for it, and the parser refuses a bare `ret`
                // rather than checking it against a fabricated value. Components are
                // still reachable as `ret.0`, `ret.1` through `fields`.
                let mut acc: Option<crate::smt::Pred> = None;
                for e in &ensures {
                    let p = spec::eval_ensures(
                        e,
                        &args,
                        ret,
                        ret_absent,
                        &signed,
                        ret_signed,
                        &fields,
                        &old_args_for_post,
                    )
                    .map_err(|err| err.to_string())?;
                    acc = Some(match acc {
                        None => p,
                        Some(prev) => smt::and(prev, p),
                    });
                }
                Ok(acc.unwrap_or_else(|| smt::truth(true)))
            },
        )
    };

    // Arguments the precondition pins to a constant. The executor seeds those
    // arguments with their literal, which is sound -- every model of `pre` has the
    // argument equal to it -- and is what makes a body whose operand is pinned build
    // its operations on a literal, where the constant folds collapse them. Without
    // it a pinned 64-bit divider is built symbolically and the query is refused for
    // the size of its own diagram even though the precondition leaves one input.
    let mut pin_buf = [(0u32, 0u64); smt::MAX_PINS];
    let n_pins = match pre {
        Some(p) => smt::pinned_vars(p, &mut pin_buf),
        None => 0,
    };
    let pins: Vec<(u32, u64)> = pin_buf[..n_pins].to_vec();

    // The callees a call may be answered from a contract rather than a body. A
    // name the dump already contains is not in here: its body is inlined, which
    // is strictly more precise than assuming what it promised.
    let callees = exec::CalleeEnv::new(prog, specs);
    let report = exec::verify_fn(
        prog,
        f,
        pre,
        post,
        exec::LoopSpec { invariant, variant, unwind },
        &callees,
        &exec::Seeds {
            fields: fields.seeds.clone(),
            nested: fields.nested_seeds.clone(),
            lens: fields.len_seeds.clone(),
            field_lens: fields.path_len_seeds.clone(),
            array_lens: fields.array_lens.clone(),
            slice_steps: fields.slice_chain_steps(),
            elems: fields.elem_seeds.clone(),
            path_elems: fields.path_elem_seeds.clone(),
            tags: fields.tag_seeds.clone(),
            payload_seeds: fields.payload_seeds.clone(),
            field_tags: fields.field_tag_seeds.clone(),
            pins,
        },
        rec,
        budget,
    );

    // A definite failure outranks incompleteness: a counterexample is a result.
    // The polarity is per-kind, so this cannot just look for `Counterexample`:
    // a postcondition fails on a `Counterexample` or an `Unsat`, and a panic
    // fails on a `Counterexample` or a `Valid` (a panic that happens on *every*
    // input, which has no witness to show).
    if let Some(ob) = report.first_failure() {
        // The diagnosis is per-kind: an `Unsat` postcondition holds for *no*
        // input, while a `Valid` panic fires on *every* input. Both leave no
        // witness, so the detail cannot be one shared string.
        //
        // The witness is rendered with the source names the `debug` bindings
        // recorded, so a report says `x = 224` rather than `v1:u8 = 224`. A
        // variable with no source name -- a temporary, a promoted constant --
        // keeps its `v{index}:u{width}` spelling, so the fallback is exactly the
        // old rendering.
        let names: Vec<(&str, u32)> = f.local_names.iter().map(|(&l, n)| (n.as_str(), l)).collect();
        return FnOutcome::Failed {
            kind: ob.kind.to_string(),
            detail: ob.failure_detail_named(&names),
        };
    }
    if report.undecided() > 0 {
        let mut reasons = report.unknown_paths.clone();
        reasons.push(format!("{} obligation(s) the engine could not decide", report.undecided()));
        return FnOutcome::Incomplete { report: Box::new(report), reasons };
    }
    if !report.unknown_paths.is_empty() {
        return FnOutcome::Incomplete {
            reasons: report.unknown_paths.clone(),
            report: Box::new(report),
        };
    }
    FnOutcome::Verified {
        obligations: report.obligations.len(),
        panics_ruled_out: report.panics_ruled_out(),
    }
}

/// Map from name to parsed function, for callers that want to inspect the IR.
pub fn functions(mir: &str) -> BTreeMap<String, MirFn> {
    parse::parse_program(mir).fns.into_iter().map(|f| (f.name.clone(), f)).collect()
}

/// The `Verdict` for a predicate, as a convenience for callers that want to ask
/// a one-off question of the engine under the same arena discipline.
pub fn decide(p: crate::smt::Pred) -> Verdict {
    smt::with_fresh(|| smt::prove(p))
}
