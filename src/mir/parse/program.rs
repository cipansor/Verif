//! From a whole dump to its functions and constants.

use crate::mir::parse::captures::complete;
use crate::mir::parse::closures::tell_apart;
use crate::mir::parse::constant::parse_const;
use crate::mir::parse::ir::{
    At, Binding, Block, ConstDef, ConstItem, LocalIdx, MirFn, MirProgram, Operand, Stmt, Term,
};
use crate::mir::parse::place::field_types;
use crate::mir::parse::place::{parse_local, parse_place};
use crate::mir::parse::statement::parse_stmt_or_term;
use crate::mir::parse::text::{find_top_level_colon, matching_paren, split_top_level};
use crate::mir::parse::ty::Ty;
use std::collections::{BTreeMap, BTreeSet};

/// rustc prints a second body for a function that it also evaluates at compile time, under
/// this line. It is a copy of one printed already.
pub(super) const COPY: &str = "// MIR FOR CTFE";

/// Where the argument list of `NAME(_1: T, …) -> R {` opens: at the first parenthesis that a
/// local or a closing one follows. A type in the path may hold others.
pub(super) fn arguments_from(rest: &str) -> Option<usize> {
    rest.match_indices('(').map(|(i, _)| i).find(|&i| {
        let after = rest[i + 1..].trim_start();
        after.starts_with('_') || after.starts_with(')') || after.starts_with("mut _")
    })
}

/// `fn NAME(_1: T, …) -> R {`
fn parse_fn_header(line: &str) -> Option<MirFn> {
    let rest = line.trim_end().strip_prefix("fn ")?;
    let open = arguments_from(rest)?;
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
/// before a `=` that is outside it.
pub(super) fn parse_const_header<'t>(line: &'t str, word: &str) -> Option<(&'t str, Ty, &'t str)> {
    let rest = line.trim_end().strip_prefix(word)?;
    let (head, body) = rest.split_once(" = ")?;
    let from = head.rfind("<impl at ").map_or(0, |i| i + head[i..].find('>').unwrap_or(0));
    let colon = from + head[from..].find(": ")?;
    Some((&head[..colon], Ty::parse(&head[colon + 2..]), body.trim()))
}

/// The word before the name of a constant. A `const { … }` has none, and is the
/// `{constant#0}` of the function that it is in.
pub(super) fn const_word(line: &str) -> &'static str {
    let nameless = line.split_once("::{constant#").is_some_and(|(_, rest)| {
        let number = rest.trim_start_matches(|c: char| c.is_ascii_digit());
        number.starts_with("}: ") && number.ends_with(" = {")
    });
    if nameless { "" } else { "const " }
}

/// `alloc1 (static: NAME, size: 8, align: 8) {`
fn parse_address(line: &str) -> Option<(&str, &str)> {
    let (address, rest) = line.split_once(" (static: ")?;
    let (name, _) = rest.rsplit_once(", size: ")?;
    (address.starts_with("alloc") && !address.contains(' ')).then_some((address, name))
}

/// Split a line into its text and the place that the comment at its end gives:
/// `_3 = const 0_u8;  // scope 0 at src/lib.rs:3:17: 3:18`
fn split_place<'t>(line: &'t str, files: &mut Vec<String>) -> (&'t str, At) {
    let comment = line.rfind("// ").filter(|&i| !line[..i].trim().is_empty());
    let place = comment.and_then(|i| {
        let words = &line[i + 3..];
        let known = ["scope ", "in scope ", "return place in scope "];
        let rest = known.iter().find_map(|k| words.strip_prefix(k))?;
        let (scope, place) = rest.split_once(" at ")?;
        Some((&line[..i], scope.parse().ok()?, place))
    });
    let Some((text, scope, place)) = place else { return (line, At::default()) };
    let mut at = || {
        let (start, _end) = place.rsplit_once(": ")?;
        let (start, col) = start.rsplit_once(':')?;
        let (file, line) = start.rsplit_once(':')?;
        let known = files.iter().rposition(|f| f == file);
        let file = known.unwrap_or_else(|| {
            files.push(file.to_string());
            files.len() - 1
        });
        Some(At { file: file as u32, line: line.parse().ok()?, col: col.parse().ok()?, scope })
    };
    (text.trim_end(), at().unwrap_or_default())
}

/// Parse every function and constant in a dump.
pub fn parse_program(text: &str) -> MirProgram {
    let mut prog = MirProgram::default();
    let text = tell_apart(text);
    let text = &*complete(&text);
    let lines: Vec<(&str, At)> = text.lines().map(|l| split_place(l, &mut prog.files)).collect();
    let mut i = 0;
    let mut ctfe_copy = false;
    while i < lines.len() {
        let line = lines[i].0;
        i += 1;
        if line.trim() == COPY {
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
        if let Some((address, name)) = parse_address(line) {
            let known = prog.addresses.entry(address.into()).or_insert(Some(name.into()));
            if known.as_deref() != Some(name) {
                *known = None;
            }
            continue;
        }
        if let Some((name, ty, "{")) = parse_const_header(line, "static ") {
            let mut f = MirFn::new(name.to_string(), ty);
            i = parse_fn_body(&lines, i, &mut f);
            let item = ConstItem::Body(Box::new(f));
            prog.statics.push(ConstDef { name: name.to_string(), item });
            continue;
        }
        let Some((name, ty, body)) = parse_const_header(line, const_word(line)) else {
            if ["fn ", "const "].iter().any(|w| line.starts_with(w)) {
                prog.unread.push(line.to_string());
            }
            continue;
        };
        let item = match body.strip_prefix("const ") {
            Some(value) => ConstItem::Value(parse_const(value.trim_end_matches(';'))),
            None if body == "{" => {
                let mut f = MirFn::new(name.to_string(), ty);
                i = parse_fn_body(&lines, i, &mut f);
                ConstItem::Body(Box::new(f))
            }
            None => {
                prog.unread.push(line.to_string());
                continue;
            }
        };
        prog.consts.push(ConstDef { name: name.to_string(), item });
    }
    prog
}

/// Read a body, starting after its header line, and return the line after it.
fn parse_fn_body(lines: &[(&str, At)], start: usize, f: &mut MirFn) -> usize {
    let mut j = start;
    let mut cur: Option<Block> = None;
    // The scopes whose brace is open.
    let mut scopes = vec![0];
    while j < lines.len() {
        let (line, at) = lines[j];
        j += 1;
        // Only the brace that closes the item stands in the first column.
        if line.starts_with('}') {
            break;
        }
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("let ") {
            let (rest, fixed) = match rest.strip_prefix("mut ") {
                Some(rest) => (rest, false),
                None => (rest, true),
            };
            if let Some(c) = find_top_level_colon(rest) {
                if let Some(idx) = parse_local(&rest[..c]) {
                    f.locals.insert(idx, Ty::parse(rest[c + 1..].trim().trim_end_matches(';')));
                    if fixed {
                        f.fixed.insert(idx);
                    }
                }
            }
            continue;
        }
        if let Some((name, target)) = t.strip_prefix("debug ").and_then(|r| r.split_once("=>")) {
            let name = name.trim().to_string();
            // A name can be bound to a constant (`debug k => const 0_usize;`), which
            // is recorded as shadowing whatever `k` meant before.
            let target = target.trim().trim_end_matches(';');
            let value = match target.strip_prefix("const ") {
                Some(value) => Some(Operand::Const(parse_const(value))),
                None => parse_place(target).map(Operand::Copy),
            };
            if let Some(local) = value.as_ref().and_then(Operand::as_local) {
                f.local_names.entry(local).or_insert_with(|| name.clone());
            }
            f.debug_bindings.push(Binding { name, value, at });
            continue;
        }
        if let Some(id) = t.strip_prefix("scope ").and_then(|t| t.split([' ', ':']).next()) {
            if let (Ok(id), true) = (id.parse(), t.ends_with('{')) {
                f.scopes.insert(id, *scopes.last().unwrap_or(&0));
                scopes.push(id);
                continue;
            }
        }
        if let Some((id, cleanup)) = parse_block_header(t) {
            f.blocks.extend(cur.take());
            let term = Term::Unknown("missing".into());
            cur = Some(Block { id, stmts: Vec::new(), term, at: Vec::new(), cleanup });
            continue;
        }
        if t == "}" {
            if cur.is_none() {
                scopes.pop();
            }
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
            b.at.push(at);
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
    f.find_fleeting();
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
