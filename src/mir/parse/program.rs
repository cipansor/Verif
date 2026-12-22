//! From a whole dump to its functions and constants.

use crate::mir::parse::constant::parse_const;
use crate::mir::parse::ir::{Block, ConstDef, ConstItem, LocalIdx, MirFn, MirProgram, Stmt, Term};
use crate::mir::parse::place::field_types;
use crate::mir::parse::place::parse_local;
use crate::mir::parse::statement::parse_stmt_or_term;
use crate::mir::parse::text::{find_top_level_colon, matching_paren, split_top_level};
use crate::mir::parse::ty::Ty;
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

/// Split `const NAME: TYPE = BODY` into its three parts.
///
/// `NAME` may hold an `<impl at f.rs:1:2: 1:9>`, so the type starts at the last `: `
/// before a `=` that is outside it. An array length's `{constant#0}` is left out: nothing
/// refers to it by name, and the length is in the array's type already.
fn parse_const_header(line: &str) -> Option<(&str, Ty, &str)> {
    let rest = line.trim_end().strip_prefix("const ")?;
    let (head, body) = rest.split_once(" = ")?;
    let from = head.rfind("<impl at ").map_or(0, |i| i + head[i..].find('>').unwrap_or(0));
    let colon = from + head[from..].find(": ")?;
    let name = &head[..colon];
    let kept = name.contains("::promoted[") || !name.contains('{');
    kept.then(|| (name, Ty::parse(&head[colon + 2..]), body.trim()))
}

/// Parse every function and constant in a dump.
pub fn parse_program(text: &str) -> MirProgram {
    let lines: Vec<&str> = text.lines().collect();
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
        prog.consts.push(ConstDef { name: name.to_string(), item });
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
            for field in field_types(t) {
                if !f.field_types.contains(&field) {
                    f.field_types.push(field);
                }
            }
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
