//! Whole dumps: function headers, bodies and the program-level tables.

use crate::mir::parse::const_eval::fold_const_block;
use crate::mir::parse::const_items::{
    block_const_value, claimed_bare_const_uses, claimed_bare_paths, const_key, const_mentions,
    parse_const_item,
};
use crate::mir::parse::constant::{parse_const, parse_str_literal};
use crate::mir::parse::ir::{
    Block, Const, EnumLayout, LocalIdx, MirFn, MirProgram, Stmt, Term, Ty,
};
use crate::mir::parse::place::parse_local;
use crate::mir::parse::statement::parse_stmt_or_term;
use crate::mir::parse::text::{find_top_level_colon, matching_paren, split_top_level};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type FnHeader = (String, Vec<(LocalIdx, Ty)>, Ty);

fn parse_fn_header(line: &str) -> Option<FnHeader> {
    let t = line.trim();
    let rest = t.strip_prefix("fn ")?;
    let open = rest.find('(')?;
    let name = rest[..open].trim().to_string();
    let close = matching_paren(rest, open)?;
    let args_text = &rest[open + 1..close];
    let after = rest[close + 1..].trim();
    let ret_ty = match after.strip_prefix("->") {
        Some(r) => Ty::parse(r.trim().trim_end_matches('{').trim()),
        None => Ty::Unit,
    };
    let mut args = Vec::new();
    for a in split_top_level(args_text, ',') {
        // `_1: u32` or `mut _1: u32`
        let a = a.trim().trim_start_matches("mut ").trim();
        if let Some(i) = find_top_level_colon(a) {
            if let Some(idx) = parse_local(&a[..i]) {
                args.push((idx, Ty::parse(&a[i + 1..])));
            }
        }
    }
    Some((name, args, ret_ty))
}

/// Parse a whole MIR dump.
pub fn parse_program(text: &str) -> MirProgram {
    parse_program_with(text, &BTreeMap::new())
}

/// [`parse_program_with`] with the crate-level `const` names the source declared.
///
/// The dump prints a crate-level `const` and a function-local one identically, so
/// the bare-use test in [`const_mentions`] is the only in-dump tell -- and it is
/// silent for a crate-level constant that only a *contract* names. This variant
/// takes the names the source says are module-scoped, so those definitions are
/// kept as well. See [`crate::mir::spec::crate_level_consts`].
#[allow(clippy::too_many_arguments)]
pub fn parse_program_scoped(
    text: &str,
    enums: &BTreeMap<String, EnumLayout>,
    crate_consts: &std::collections::BTreeSet<String>,
    const_generics: &std::collections::BTreeSet<String>,
    impl_owners: &BTreeMap<(usize, usize), String>,
    impl_traits: &BTreeMap<(usize, usize), String>,
    impl_trait_args: &BTreeMap<(usize, usize), String>,
    declared_traits: &std::collections::BTreeSet<String>,
) -> MirProgram {
    parse_program_impl(
        text,
        enums,
        crate_consts,
        const_generics,
        impl_owners,
        impl_traits,
        impl_trait_args,
        declared_traits,
    )
}

/// [`parse_program`] with the enum layouts from the source.
///
/// A `match` lowers to `(base as Variant)` downcasts whose *variant names* the
/// MIR dump prints and whose *discriminants* it does not. Resolving a name to its
/// index needs the declaration order, which lives in the source rather than the
/// dump, so it is passed in. An empty map is the old behaviour: `Option`/`Result`
/// resolve from their built-in numbering and every other enum refuses a downcast.
pub fn parse_program_with(text: &str, enums: &BTreeMap<String, EnumLayout>) -> MirProgram {
    parse_program_impl(
        text,
        enums,
        &std::collections::BTreeSet::new(),
        &std::collections::BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &std::collections::BTreeSet::new(),
    )
}

#[allow(clippy::too_many_arguments)]
fn parse_program_impl(
    text: &str,
    enums: &BTreeMap<String, EnumLayout>,
    crate_consts: &std::collections::BTreeSet<String>,
    const_generics: &std::collections::BTreeSet<String>,
    impl_owners: &BTreeMap<(usize, usize), String>,
    impl_traits: &BTreeMap<(usize, usize), String>,
    impl_trait_args: &BTreeMap<(usize, usize), String>,
    declared_traits: &std::collections::BTreeSet<String>,
) -> MirProgram {
    let lines: Vec<&str> = text.lines().collect();
    let mut prog = MirProgram {
        enums: enums.clone(),
        impl_owners: impl_owners.clone(),
        impl_traits: impl_traits.clone(),
        impl_trait_args: impl_trait_args.clone(),
        declared_traits: declared_traits.clone(),
        ..MirProgram::default()
    };
    // Which bare names are ever used as a `const` at a use site, so a definition
    // can be told a crate-level item from a function-local one. See
    // [`const_mentions`]. A `const` generic parameter's uses print bare too but
    // are not items at all, so its names are removed: otherwise a function-local
    // `const N` in some other function would keep a bare program-wide key. See
    // [`crate::mir::spec::const_generic_params`].
    let mentions = const_mentions(text);
    let mut bare_uses = mentions.bare_uses.clone();
    for name in const_generics {
        bare_uses.remove(name);
    }
    // A function-local `const` whose crate-level twin the compiler removed -- a
    // `#[cfg]`-disabled item -- prints its definition bare (`const K: u8 = const
    // 3_u8;`) but keeps its *use* qualified (`const owner::K`), and there is no
    // qualified definition of that path to match. The source set still names `K`
    // (the scanner reads the `#[cfg]`-disabled item), so without this the bare
    // definition would take the crate key and a contract on another function could
    // name it -- a false proof. Only a qualified use whose path names a *function*
    // is such a local; an associated constant (`Foo::K`, defined `<impl at …>::K`)
    // and a module constant (`a::K`, defined and used qualified) are not, so a
    // compiled crate constant those paths name keeps its bare key. See
    // [`claimed_bare_const_uses`].
    let claimed_bare = claimed_bare_const_uses(&mentions);
    let claimed_paths = claimed_bare_paths(&mentions);

    // --- `const` items -----------------------------------------------------
    // Collected *before* the function loop, and in two stages, so an expression
    // body can name a constant the dump prints *after* it. rustc keeps source
    // declaration order in the dump, and Rust lets a constant refer to a later
    // one (`const NEXT: u8 = LIMIT + 1;` above `const LIMIT: u8 = 10;`), so a
    // single in-order pass would leave `NEXT` unresolved -- an unmodelled item
    // and a lost proof. Stage 1 reads every literal (and every CTFE block that
    // folds to one) into the table; stage 2 folds the expression bodies to a
    // fixpoint, each round seeing the constants the previous one resolved. A
    // cycle resolves nothing and stops the loop, leaving those items unmodelled
    // as before.
    //
    // The scan mirrors the function loop's skip of a `// MIR FOR CTFE` copy, so a
    // duplicate body is not read a second time.
    let mut pending: Vec<(String, usize, Ty)> = Vec::new();
    let mut idx = 0;
    while idx < lines.len() {
        let line = lines[idx];
        if line.trim() == "// MIR FOR CTFE" {
            let mut k = idx + 1;
            while k < lines.len() && lines[k].trim().is_empty() {
                k += 1;
            }
            if k < lines.len() && parse_fn_header(lines[k]).is_some() {
                let mut m = k + 1;
                while m < lines.len() && !lines[m].starts_with('}') {
                    m += 1;
                }
                idx = m + 1;
                continue;
            }
        }
        if let Some((name, ret_ty, body)) = parse_const_item(line) {
            if let Some(key) =
                const_key(&name, &claimed_bare, &claimed_paths, &bare_uses, crate_consts)
            {
                if let Some(rest) = body.strip_prefix("const ") {
                    prog.consts.insert(key, parse_const(rest));
                } else if body.starts_with('{') {
                    match block_const_value(&lines[idx + 1..]) {
                        Some(lit) => {
                            prog.consts.insert(key, parse_const(lit));
                        }
                        None => {
                            if let Some(rt) = ret_ty {
                                pending.push((key, idx + 1, rt));
                            }
                        }
                    }
                }
            }
        }
        idx += 1;
    }
    loop {
        let mut progressed = false;
        pending.retain(|(key, start, ty)| {
            let folded = fold_const_block(&lines, *start, ty.clone(), enums, &prog.consts);
            match folded {
                Some(c) => {
                    prog.consts.insert(key.clone(), c);
                    progressed = true;
                    false
                }
                None => true,
            }
        });
        if !progressed {
            break;
        }
    }
    // --- promoted `&[&str]` pieces -----------------------------------------
    // A `panic!`/`assert!` message on edition 2024 is a *promoted* constant: the
    // format pieces are an array of `&str` in a `const NAME::promoted[0]` item, and
    // the call passes a reference to it. The item prints outside any function, so
    // the executor cannot reach it by walking a body -- it is collected here, next
    // to the other `const` items, so the `Arguments` model can read the pieces back.
    for (li, line) in lines.iter().enumerate() {
        let Some(rest) = line.trim_end().strip_prefix("const ") else { continue };
        let Some((name_ty, body)) = rest.split_once(" = ") else { continue };
        // The name/type separator is the *last* `: ` before the type: a promoted
        // constant inside an `impl` names the impl by location, and on the MSRV that
        // marker contains a `: ` of its own (`<impl at FILE:L:C: L:C>::m::promoted[0]`),
        // so the first `: ` would cut the name short and drop the item.
        let Some((name, _ty)) = name_ty.rsplit_once(": ") else { continue };
        if !name.ends_with(']') || body.trim() != "{" {
            continue;
        }
        // The array literal is the `_1 = [const "a", const "b"];` statement of the
        // body; `_0 = &_1;` is the borrow and carries no string.
        let mut strs = Vec::new();
        // A *scalar* promoted constant is how rustc lowers `x.eq(&5)` in
        // unoptimised MIR: the literal `5` is promoted to its own item
        // (`const F::promoted[0]: &u8 = { _1 = const 5_u8; _0 = &_1; }`) and the
        // call passes a reference to it. The use site reads
        // `const F::promoted[0]`, so recording the scalar under the promoted name
        // lets `operand` resolve it, exactly as a named `const` item does. Only a
        // body whose sole value statement is a scalar literal is recorded: an
        // array body has no single word to store (the `&[&str]` case above), and
        // a body that computes its value is left unmodelled rather than guessed.
        let mut scalar: Option<Const> = None;
        for l in lines[li + 1..].iter().take_while(|l| !l.starts_with('}')) {
            let t = l.trim();
            if let Some(rest) = t.strip_prefix("_1 = [") {
                let inner = rest.strip_suffix("];").unwrap_or(rest);
                for piece in split_top_level(inner, ',') {
                    if let Some(s) = piece.trim().strip_prefix("const ") {
                        if let Some(text) = parse_str_literal(s) {
                            strs.push(text);
                        }
                    }
                }
            }
            // `_1 = const <scalar>;` -- the promoted value. The value local is
            // always `_1` (the return `_0` is `&_1`), so only that local is read:
            // a body that computes its value (`_2 = AddWithOverflow(…)`) has no
            // `_1 = const` statement and is left unmodelled, and no other local's
            // literal can be mistaken for the value.
            if let Some(rhs) = t.strip_prefix("_1 = ").map(|r| r.trim_end_matches(';')) {
                if let Some(c) = rhs.strip_prefix("const ") {
                    scalar = Some(parse_const(c));
                }
            }
        }
        if let Some(c) = scalar {
            prog.consts.insert(name.to_string(), c);
        }
        prog.promoted_strs.insert(name.to_string(), strs);
    }
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        // rustc prints a second, `// MIR FOR CTFE`-marked body for an item it
        // const-evaluates -- a tuple-variant constructor called in a `let`, for
        // one. It is a *copy* of an item already printed above it, and the typed
        // MIR has one body per item, so parsing it as well would count the
        // function twice and leave `MirProgram::get` with two candidates for one
        // name. The marker names the copy, so it is skipped together with its
        // body.
        if line.trim() == "// MIR FOR CTFE" {
            let mut k = i + 1;
            while k < lines.len() && lines[k].trim().is_empty() {
                k += 1;
            }
            if k < lines.len() && parse_fn_header(lines[k]).is_some() {
                let mut m = k + 1;
                while m < lines.len() && !lines[m].starts_with('}') {
                    m += 1;
                }
                i = m + 1;
                continue;
            }
        }
        if let Some((name, args, ret_ty)) = parse_fn_header(line) {
            let impl_loc = crate::mir::spec::impl_location(&name);
            let mut f = MirFn {
                name,
                arg_locals: args.iter().map(|(l, _)| *l).collect(),
                ret_ty: ret_ty.clone(),
                locals: BTreeMap::new(),
                local_names: BTreeMap::new(),
                debug_bindings: Vec::new(),
                blocks: Vec::new(),
                written: std::collections::BTreeSet::new(),
                impl_loc,
                impl_snap: None,
            };
            // Local `_0` is the return place, so it carries the return type.
            f.locals.insert(0, ret_ty);
            for (l, t) in &args {
                f.locals.insert(*l, t.clone());
            }
            let j = parse_fn_body(&lines, i + 1, &mut f, enums);
            prog.fns.push(f);
            i = j + 1;
            continue;
        }
        i += 1;
    }
    prog
}

/// Parse a body of basic blocks into `f`, from the line after a header.
///
/// `lines` is the whole dump and `start` is the first body line; the returned
/// index is the line that closes the body, so the caller resumes after it. A
/// function body and a `const` item's const-evaluated body print in the same
/// shape, so both go through here rather than through two copies of the reader.
/// See [`fold_const_block`].
pub(super) fn parse_fn_body(
    lines: &[&str],
    start: usize,
    f: &mut MirFn,
    enums: &BTreeMap<String, EnumLayout>,
) -> usize {
    // Body runs until the closing brace in column 0.
    let mut j = start;
    let mut cur_block: Option<Block> = None;
    while j < lines.len() {
        let l = lines[j];
        if l.starts_with('}') {
            if let Some(b) = cur_block.take() {
                f.blocks.push(b);
            }
            break;
        }
        let t = l.trim();
        // Locals and debug names, wherever they appear (scope blocks too).
        if let Some(rest) = t.strip_prefix("let ") {
            let rest = rest.trim_start_matches("mut ").trim();
            if let Some(c) = find_top_level_colon(rest) {
                if let Some(idx) = parse_local(&rest[..c]) {
                    f.locals.insert(idx, Ty::parse(rest[c + 1..].trim().trim_end_matches(';')));
                }
            }
            j += 1;
            continue;
        }
        if let Some(rest) = t.strip_prefix("debug ") {
            if let Some((n, p)) = rest.split_once("=>") {
                let name = n.trim().to_string();
                let target = p.trim().trim_end_matches(';');
                // Recorded before the local check, so a binding to a
                // constant is visible as a shadowing. `let k = i; let k =
                // 0;` prints `debug k => _2;` then `debug k => const
                // 0_usize;`, and dropping the second (as keeping only
                // local targets would) leaves the stale `_2` looking like
                // the only binding, so a contract's `k` would be checked
                // against `i` while the body used the constant.
                f.debug_bindings.push((name.clone(), parse_local(target)));
                if let Some(idx) = parse_local(target) {
                    // First binding wins, and it must. A `debug` line at
                    // function level names the *parameter*; a later one
                    // inside a `scope` block names whatever value has
                    // since moved into that local (`let s = a;` prints
                    // `debug s => _1;` inside `scope 1`). Overwriting
                    // with the scoped alias renames the parameter, so a
                    // contract that says `requires: a <= 127` would look
                    // up `a`, find only `s`, and be skipped as unreadable
                    // -- the function would go unverified because a
                    // local borrowed the parameter's slot.
                    f.local_names.entry(idx).or_insert_with(|| name.clone());
                }
            }
            j += 1;
            continue;
        }
        if t.starts_with("scope ") || t == "{" {
            j += 1;
            continue;
        }
        // A block header: `bbN: {` (or `bbN (cleanup): {`)
        if let Some(rest) = t.strip_prefix("bb") {
            if let Some(colon) = rest.find(':') {
                let header = &rest[..colon];
                if let Ok(id) = header.split_whitespace().next().unwrap_or("").parse::<usize>() {
                    if let Some(b) = cur_block.take() {
                        f.blocks.push(b);
                    }
                    cur_block = Some(Block {
                        id,
                        stmts: Vec::new(),
                        term: Term::Unknown("missing".into()),
                        cleanup: header.contains("cleanup"),
                    });
                    j += 1;
                    continue;
                }
            }
        }
        if t == "}" {
            if let Some(b) = cur_block.take() {
                f.blocks.push(b);
            }
            j += 1;
            continue;
        }
        if t.is_empty() || t.starts_with("//") {
            j += 1;
            continue;
        }
        // A statement or terminator.
        if let Some(b) = cur_block.as_mut() {
            match parse_stmt_or_term(t, enums) {
                Ok(s) => b.stmts.push(s),
                Err(term) => {
                    b.term = term;
                    let done = b.clone();
                    f.blocks.push(done);
                    cur_block = None;
                }
            }
        }
        j += 1;
    }
    // Keep the locals map from losing the return slot's real type.
    //
    // Every local the body assigns is recorded, so `alias_locals` can
    // refuse to alias an argument that is reassigned. A `let mut i = …`
    // argument that the body writes is exactly the case where a scoped
    // `debug k => _2;` stops being an alias, so this is collected from the
    // parsed blocks rather than from the text: the parser is the only
    // thing that knows which lines were statements.
    for b in &f.blocks {
        for s in &b.stmts {
            if let Stmt::Assign(p, _) = s {
                f.written.insert(p.local);
            }
        }
        if let Term::Call { dest, .. } = &b.term {
            f.written.insert(dest.local);
        }
    }
    // A call whose destination is a never-typed local (`let mut _4: !;`) and whose
    // only successor is a `(cleanup)` block is the *cleanup* form of a diverging
    // call: the callee returns `!`, so the edge into the cleanup block is its
    // unwind path, and the path ends there. The parser cannot tell this at the
    // line, because the destination's type is declared above and the target's
    // `(cleanup)` marker is below, so the two facts are combined here, once both
    // are known.
    //
    // The guard is deliberately narrow. The destination must be declared `!`, and
    // the target must be a cleanup block -- an ordinary call, which always prints
    // `-> [return: bbN, unwind …]`, has neither and is untouched. A `!`-typed
    // destination is the *only* thing a diverging call writes, so this cannot
    // reclassify a returning call.
    let cleanup_blocks: BTreeMap<usize, bool> =
        f.blocks.iter().map(|b| (b.id, b.cleanup)).collect();
    let never_locals: BTreeSet<LocalIdx> = f
        .locals
        .iter()
        .filter(|(_, ty)| matches!(ty, Ty::Other(s) if s == "!"))
        .map(|(&l, _)| l)
        .collect();
    for b in &mut f.blocks {
        let Term::Call { dest, diverges, target, .. } = &mut b.term else { continue };
        if *diverges || *target == usize::MAX {
            continue;
        }
        if never_locals.contains(&dest.local)
            && cleanup_blocks.get(target).copied().unwrap_or(false)
        {
            *diverges = true;
            *target = usize::MAX;
        }
    }
    j
}
