//! From a whole dump to its functions and constants.

use crate::mir::parse::const_items::{ConstNames, parse_const_header};
use crate::mir::parse::constant::parse_const;
use crate::mir::parse::ir::{Block, ConstItem, LocalIdx, MirFn, MirProgram, Stmt, Term, Ty};
use crate::mir::parse::place::parse_local;
use crate::mir::parse::statement::parse_stmt_or_term;
use crate::mir::parse::text::{find_top_level_colon, matching_paren, split_top_level};
use std::collections::{BTreeMap, BTreeSet};

/// `fn NAME(_1: T, …) -> R {`
fn parse_fn_header(line: &str) -> Option<MirFn> {
    let rest = line.trim_end().strip_prefix("fn ")?;
    // The argument list opens at the first parenthesis a local or a closing
    // parenthesis follows; a type in the path may hold others.
    let open = rest.match_indices('(').map(|(i, _)| i).find(|&i| {
        let after = rest[i + 1..].trim_start();
        after.starts_with('_') || after.starts_with(')') || after.starts_with("mut _")
    })?;
    let close = matching_paren(rest, open)?;
    let ret_ty = match rest[close + 1..].trim().strip_prefix("->") {
        Some(r) => Ty::parse(r.trim().trim_end_matches('{').trim()),
        None => Ty::Unit,
    };
    let mut f = MirFn::new(rest[..open].trim().to_string(), ret_ty);
    for a in split_top_level(&rest[open + 1..close], ',') {
        let a = a.trim_start_matches("mut ").trim();
        let i = find_top_level_colon(a)?;
        let local = parse_local(&a[..i])?;
        f.arg_locals.push(local);
        f.locals.insert(local, Ty::parse(&a[i + 1..]));
    }
    Some(f)
}

/// What the source says about constant names a dump alone cannot settle.
///
/// The dump prints a crate-level `const K` and one declared inside a function the
/// same way. The source reader knows which is which.
#[derive(Clone, Debug, Default)]
pub struct ConstScope {
    /// Constants declared at the crate root.
    pub crate_level: BTreeSet<String>,
    /// Names of `const` generic parameters, whose uses print like a constant's.
    pub generics: BTreeSet<String>,
}

/// Parse every function and constant in a dump.
pub fn parse_program(text: &str) -> MirProgram {
    parse_program_scoped(text, &ConstScope::default())
}

/// [`parse_program`], told which bare constant names are the crate's own.
pub fn parse_program_scoped(text: &str, scope: &ConstScope) -> MirProgram {
    let lines: Vec<&str> = text.lines().collect();
    let names = ConstNames::read(text, scope);
    let mut prog = MirProgram::default();
    let mut i = 0;
    // rustc prints a second body for a function it also evaluates at compile time,
    // under this marker. It is a copy of one printed already.
    let mut ctfe_copy = false;
    while i < lines.len() {
        let line = lines[i];
        i += 1;
        if line.trim() == "// MIR FOR CTFE" {
            ctfe_copy = true;
            continue;
        }
        if let Some(mut f) = parse_fn_header(line) {
            i = parse_fn_body(&lines, i, &mut f);
            if !std::mem::take(&mut ctfe_copy) {
                f.impl_loc = crate::mir::spec::impl_location(&f.name);
                prog.fns.push(f);
            }
            continue;
        }
        let Some((name, ty, body)) = parse_const_header(line) else { continue };
        let item = match body.strip_prefix("const ") {
            Some(value) => ConstItem::Value(parse_const(value.trim_end_matches(';'))),
            None if body == "{" => {
                let mut f = MirFn::new(name.to_string(), ty);
                i = parse_fn_body(&lines, i, &mut f);
                ConstItem::Body(Box::new(f))
            }
            None => continue,
        };
        let Some(key) = names.key(name) else { continue };
        match prog.consts.get(&key) {
            // Two definitions one use site cannot tell apart.
            Some(other) if *other != item => {
                prog.ambiguous_consts.insert(key);
            }
            _ => {
                prog.consts.insert(key, item);
            }
        }
    }
    for name in &prog.ambiguous_consts {
        prog.consts.remove(name);
    }
    prog
}

/// Read a body, starting after its header line, and return the line after it.
fn parse_fn_body(lines: &[&str], start: usize, f: &mut MirFn) -> usize {
    let mut j = start;
    let mut cur: Option<Block> = None;
    while j < lines.len() {
        let line = lines[j];
        j += 1;
        // Only the brace that closes the item stands in the first column.
        if line.starts_with('}') {
            break;
        }
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("let ") {
            let rest = rest.trim_start_matches("mut ").trim();
            if let Some(c) = find_top_level_colon(rest) {
                if let Some(idx) = parse_local(&rest[..c]) {
                    f.locals.insert(idx, Ty::parse(rest[c + 1..].trim().trim_end_matches(';')));
                }
            }
            continue;
        }
        if let Some((name, target)) = t.strip_prefix("debug ").and_then(|r| r.split_once("=>")) {
            let name = name.trim().to_string();
            // A name can be bound to a constant (`debug k => const 0_usize;`), which
            // is recorded as shadowing whatever `k` meant before.
            let local = parse_local(target.trim().trim_end_matches(';'));
            if let Some(idx) = local {
                f.local_names.entry(idx).or_insert_with(|| name.clone());
            }
            f.debug_bindings.push((name, local));
            continue;
        }
        if let Some((id, cleanup)) = parse_block_header(t) {
            f.blocks.extend(cur.take());
            let term = Term::Unknown("missing".into());
            cur = Some(Block { id, stmts: Vec::new(), term, cleanup });
            continue;
        }
        if t == "}" {
            f.blocks.extend(cur.take());
            continue;
        }
        if t.is_empty() || t.starts_with("//") {
            continue;
        }
        if let Some(b) = cur.as_mut() {
            match parse_stmt_or_term(t) {
                Ok(s) => b.stmts.push(s),
                Err(term) => {
                    b.term = term;
                    f.blocks.extend(cur.take());
                }
            }
        }
    }
    f.blocks.extend(cur.take());
    for b in &f.blocks {
        f.written.extend(b.stmts.iter().filter_map(|s| match s {
            Stmt::Assign(p, _) => Some(p.local),
            _ => None,
        }));
        if let Term::Call { dest, .. } = &b.term {
            f.written.insert(dest.local);
        }
    }
    mark_diverging_calls(f);
    j
}

/// `bb3: {` or `bb4 (cleanup): {`
fn parse_block_header(t: &str) -> Option<(usize, bool)> {
    let header = t.strip_prefix("bb")?.strip_suffix(": {")?;
    let (id, mark) = header.split_once(' ').unwrap_or((header, ""));
    Some((id.parse().ok()?, mark == "(cleanup)"))
}

/// Turn a call whose only successor is a cleanup block into a diverging one.
///
/// With a live `Drop` local, rustc prints a call that never returns with its cleanup
/// edge as the single successor (`_4 = core::panicking::panic(…) -> bb4`). The
/// destination's type is `!`, which no returning call has.
fn mark_diverging_calls(f: &mut MirFn) {
    let cleanup: BTreeMap<usize, bool> = f.blocks.iter().map(|b| (b.id, b.cleanup)).collect();
    let never: BTreeSet<LocalIdx> =
        f.locals.iter().filter(|(_, ty)| **ty == Ty::Never).map(|(&l, _)| l).collect();
    for b in &mut f.blocks {
        if let Term::Call { dest, diverges, target, .. } = &mut b.term {
            if !*diverges
                && never.contains(&dest.local)
                && cleanup.get(target).copied().unwrap_or(false)
            {
                *diverges = true;
                *target = usize::MAX;
            }
        }
    }
}
