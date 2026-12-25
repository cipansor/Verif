//! Rvalues, statements and terminators.
//!
//! Everything here fails closed: a line, or one operand of a line, that is not
//! understood becomes `Unknown`, which the executor turns into an unmodelled path
//! and never into a verdict.

use crate::mir::parse::ir::{BinOp, Callee, Const, Operand, Place, Rvalue, Stmt, Term, UnOp};
use crate::mir::parse::place::{parse_local, parse_operand, parse_operands, parse_place};
use crate::mir::parse::text::{
    code_chars, find_assign_eq, find_top_level_as, find_top_level_colon, has_top_level_space,
    split_field_name, split_top_level, take_until_close, unquote,
};
use crate::mir::parse::ty::{Len, Ty};

/// `rest` is what follows `assert(`.
fn parse_assert(rest: &str) -> Option<Term> {
    let (inner, after) = take_until_close(rest)?;
    let parts = split_top_level(inner, ',');
    let raw_cond = parts.first()?.trim();
    // rustc prints the *failing* polarity of its arithmetic checks as
    // `assert(!move (_3.1: bool), …)`. Dropping the `!` would invert every overflow
    // check in the tool.
    let (negated, cond) = match raw_cond.strip_prefix('!') {
        Some(r) => (true, parse_operand(r)?),
        None => (false, parse_operand(raw_cond)?),
    };
    Some(Term::Assert {
        cond,
        negated,
        msg: parts.get(1).map(|m| unquote(m.trim())).unwrap_or_default(),
        msg_args: parts.iter().skip(2).filter_map(|p| parse_operand(p)).collect(),
        target: parse_target(after, "success:")?,
    })
}

/// The block a `[key: bbN, …]` successor list names under `key`.
fn parse_target(s: &str, key: &str) -> Option<usize> {
    let rest = &s[s.find(key)? + key.len()..];
    let end = rest.find([',', ']']).unwrap_or(rest.len());
    parse_bb_ref(&rest[..end])
}

fn parse_bb_ref(s: &str) -> Option<usize> {
    s.trim().strip_prefix("bb")?.trim().parse().ok()
}

/// Split `callee(args)` at the parenthesis that opens the argument list.
///
/// A callee may hold parentheses of its own, inside a type (`<(u8, u8) as T>::m`) or
/// a place (`move (_1.0: fn(u8) -> u8)`), and an argument may be a string holding
/// any of them, so the list is the last group standing outside every `<…>`.
fn split_call(call: &str) -> Option<(&str, &str)> {
    if !call.ends_with(')') {
        return None;
    }
    let (mut paren, mut angle, mut open, mut before) = (0i32, 0i32, None, ' ');
    for (i, c) in code_chars(call) {
        match c {
            '(' => {
                if paren == 0 && angle == 0 {
                    open = Some(i);
                }
                paren += 1;
            }
            ')' => paren -= 1,
            '<' if paren == 0 => angle += 1,
            '>' if paren == 0 && before != '-' => angle -= 1,
            _ => {}
        }
        before = c;
    }
    let open = open?;
    Some((call[..open].trim(), &call[open + 1..call.len() - 1]))
}

/// `dest = callee(args)`, the part of a call before its successors.
fn parse_call_head(head: &str) -> Option<(Callee, Vec<Operand>, Place)> {
    let (dest, call) = head.trim().split_once(" = ")?;
    let dest = parse_place(dest)?;
    let (name, args) = split_call(call.trim())?;
    let args = parse_operands(args)?;
    let callee = match name.strip_prefix("copy ").or_else(|| name.strip_prefix("move ")) {
        Some(place) => Callee::Indirect(parse_place(place)?),
        None if name.is_empty() => return None,
        None => Callee::Name(name.to_string()),
    };
    Some((callee, args, dest))
}

/// The kind a cast prints after its type: `u32 (IntToInt)` is `("u32", "IntToInt")`.
fn split_cast_kind(s: &str) -> (&str, &str) {
    let s = s.trim();
    if let Some(i) = s.rfind(" (").filter(|_| s.ends_with(')')) {
        let kind = &s[i + 2..s.len() - 1];
        if kind.starts_with(|c: char| c.is_ascii_uppercase()) {
            return (s[..i].trim(), kind);
        }
        // `PointerCoercion(Unsize, Implicit)` holds a group of its own.
        if let Some(j) = s[..i].rfind(" (") {
            return (s[..j].trim(), &s[j + 2..s.len() - 1]);
        }
    }
    if let Some(i) = s.find(" (PointerCoercion(").filter(|_| s.ends_with(')')) {
        return (s[..i].trim(), &s[i + 2..s.len() - 1]);
    }
    (s, "")
}

/// Parse the right-hand side of an assignment.
pub(crate) fn parse_rvalue(s: &str) -> Rvalue {
    let t = s.trim();
    try_rvalue(t).unwrap_or_else(|| Rvalue::Unknown(t.to_string()))
}

fn try_rvalue(t: &str) -> Option<Rvalue> {
    // A copy with a borrow-checker marker in front of it is still a copy. Only the
    // copy form is peeled: `no_retag &mut _1` marks a reborrow and is read as one.
    for marker in ["no_retag ", "deref_copy "] {
        if let Some(rest) = t.strip_prefix(marker).map(str::trim) {
            return match parse_place(rest) {
                Some(p) => Some(Rvalue::Use(Operand::Copy(p))),
                None => try_rvalue(rest),
            };
        }
    }
    // The cast is recognised first: `copy _1 as u8 (IntToInt)` also starts like a
    // copy. `find_top_level_as` does not see the ` as ` of a downcast place or of a
    // `<T as Trait>` path, both of which sit inside brackets.
    if let Some(i) = find_top_level_as(t) {
        let (ty, kind) = split_cast_kind(&t[i + 4..]);
        return Some(Rvalue::Cast(parse_operand(&t[..i])?, Ty::parse(ty), kind.to_string()));
    }
    if t.starts_with("copy ") || t.starts_with("move ") || t.starts_with("const ") {
        return parse_operand(t).map(Rvalue::Use);
    }
    if let Some(r) = t.strip_prefix('&') {
        let r = ["raw const ", "raw mut ", "mut ", "fake shallow ", "fake "]
            .iter()
            .find_map(|k| r.strip_prefix(k))
            .unwrap_or(r);
        // `(fake)` marks a reborrow taken only to read a length. It names the same
        // place its operand does.
        let r = r.trim_start();
        return parse_place(r.strip_prefix("(fake)").unwrap_or(r)).map(Rvalue::Ref);
    }
    if t.starts_with('[') && t.ends_with(']') {
        let inner = &t[1..t.len() - 1];
        let parts = split_top_level(inner, ';');
        if let [elem, count] = parts.as_slice() {
            return Some(Rvalue::Repeat(parse_operand(elem)?, Len::parse(count)?));
        }
        return parse_operands(inner).map(Rvalue::Array);
    }
    if t.starts_with('(') && t.ends_with(')') {
        return parse_operands(&t[1..t.len() - 1]).map(Rvalue::Tuple);
    }
    if t.ends_with('}') {
        // `Config { lo: .., hi: .. }`, and `{closure@f.rs:1:2: 1:5} { k: .. }`, whose
        // name holds a brace group of its own.
        let Some(open) = t.find(" { ").or_else(|| t.ends_with(" {}").then(|| t.len() - 3)) else {
            return Some(Rvalue::Adt(t.to_string(), Vec::new()));
        };
        let fields = split_top_level(t[open + 2..t.len() - 1].trim(), ',');
        let args = fields
            .iter()
            .map(|f| split_field_name(f).and_then(|(_, v)| parse_operand(v)))
            .collect::<Option<Vec<_>>>()?;
        return Some(Rvalue::Adt(t[..open].trim().to_string(), args));
    }
    if let Some((name, inner)) = split_call(t) {
        return parse_operation(name, inner);
    }
    // A unit struct or a variant with no payload prints as its bare path.
    (!has_top_level_space(t) && t.starts_with(|c: char| c.is_alphabetic() || c == '<'))
        .then(|| Rvalue::Adt(t.to_string(), Vec::new()))
}

/// `name(operands)`: a MIR operation, or a tuple struct or variant built by name.
fn parse_operation(name: &str, inner: &str) -> Option<Rvalue> {
    match name {
        "Len" => return parse_place(inner).map(Rvalue::Len),
        "discriminant" => return parse_place(inner).map(Rvalue::Discriminant),
        "PtrMetadata" => {
            // The length of what the pointer names, so the place is its referent.
            return match parse_operand(inner)? {
                Operand::Copy(mut p) | Operand::Move(mut p) => {
                    p.proj.push(crate::mir::parse::ir::Proj::Deref);
                    Some(Rvalue::Len(p))
                }
                Operand::Const(_) => None,
            };
        }
        "SizeOf" | "AlignOf" => {
            // As the constant that a newer compiler reads it from.
            let item = if name == "SizeOf" { "SIZE" } else { "ALIGN" };
            let path = format!("<{inner} as std::mem::SizedTypeProperties>::{item}");
            return Some(Rvalue::Use(Operand::Const(Const::Other(path))));
        }
        _ => {}
    }
    if name == "ShallowInitBox" {
        // Its second argument is a type.
        let at = parse_operand(split_top_level(inner, ',').first()?)?;
        return Some(Rvalue::Adt(name.to_string(), vec![at]));
    }
    let mut args = parse_operands(inner)?;
    let mut binary = |op: BinOp, checked: bool| {
        let b = args.pop()?;
        let a = args.pop()?;
        if !args.is_empty() {
            return None;
        }
        Some(if checked { Rvalue::CheckedBinary(op, a, b) } else { Rvalue::Binary(op, a, b) })
    };
    if let Some(op) = BinOp::parse(name) {
        return binary(op, false);
    }
    if let Some(op) = name.strip_suffix("WithOverflow").and_then(BinOp::parse) {
        return binary(op, true);
    }
    match (name, args.as_slice()) {
        ("Not", [a]) => Some(Rvalue::Unary(UnOp::Not, a.clone())),
        ("Neg", [a]) => Some(Rvalue::Unary(UnOp::Neg, a.clone())),
        // Any other name is a constructor. It is resolved against the declared types
        // by the executor, which refuses a name that is neither a struct nor a
        // variant -- an operation this reader does not know yet, for one.
        _ if !has_top_level_space(name) => Some(Rvalue::Adt(name.to_string(), args)),
        _ => None,
    }
}

fn parse_switch(rest: &str) -> Option<Term> {
    let (inner, after) = take_until_close(rest)?;
    let discr = parse_operand(inner)?;
    let list = &after[after.find('[')? + 1..after.rfind(']')?];
    let mut cases = Vec::new();
    let mut otherwise = None;
    for part in split_top_level(list, ',') {
        let i = find_top_level_colon(part)?;
        let target = parse_bb_ref(&part[i + 1..])?;
        match part[..i].trim() {
            "otherwise" => otherwise = Some(target),
            value => cases.push((value.parse().ok()?, target)),
        }
    }
    Some(Term::SwitchInt { discr, cases, otherwise: otherwise? })
}

fn parse_call(t: &str) -> Option<Term> {
    let build = |head: &str, target: Option<usize>| {
        let (callee, args, dest) = parse_call_head(head)?;
        let diverges = target.is_none();
        Some(Term::Call { callee, args, dest, diverges, target: target.unwrap_or(usize::MAX) })
    };
    if let Some(i) = t.rfind(" -> [return:") {
        return build(&t[..i], Some(parse_target(&t[i..], "return:")?));
    }
    // No `[return: …]` arm: the call never comes back. That is how `panic!`,
    // `assert!` and `unwrap` lower.
    if let Some(i) = t.rfind(" -> unwind") {
        return build(&t[..i], None);
    }
    // A single successor. Whether it is a return or a cleanup edge is decided once
    // the block it names has been read; see `mark_diverging_calls`.
    let i = t.rfind(" -> bb")?;
    build(&t[..i], Some(parse_bb_ref(&t[i + 4..])?))
}

/// Parse one body line. `Err` is a terminator, which ends the block.
pub(super) fn parse_stmt_or_term(line: &str) -> Result<Stmt, Term> {
    let t = line.trim().trim_end_matches(';').trim();
    let or_unknown = |term: Option<Term>| Err(term.unwrap_or_else(|| Term::Unknown(t.to_string())));
    if t.is_empty()
        || t == "nop"
        || t == "ConstEvalCounter"
        || t.starts_with("StorageLive(")
        || t.starts_with("PlaceMention(")
        || t.starts_with("FakeRead(")
        || t.starts_with("AscribeUserType(")
        || t.starts_with("Coverage::")
    {
        return Ok(Stmt::Nop);
    }
    if let Some(r) = t.strip_prefix("StorageDead(") {
        let local = r.strip_suffix(')').and_then(parse_local);
        return Ok(local.map_or_else(|| Stmt::Unknown(t.to_string()), Stmt::Dead));
    }
    if let Some(r) = t.strip_prefix("assume(") {
        let cond = r.strip_suffix(')').and_then(parse_operand);
        return Ok(cond.map_or_else(|| Stmt::Unknown(t.to_string()), Stmt::Assume));
    }
    if let Some(r) = t.strip_prefix("goto ->") {
        return or_unknown(parse_bb_ref(r).map(Term::Goto));
    }
    if t == "return" {
        return Err(Term::Return);
    }
    if t == "unreachable" {
        return Err(Term::Unreachable);
    }
    // Where unwinding goes on, or ends. No path that is followed leads there.
    if t == "resume" || t.starts_with("terminate(") {
        return Err(Term::Unknown(t.to_string()));
    }
    if let Some(r) = t.strip_prefix("switchInt(") {
        return or_unknown(parse_switch(r));
    }
    if let Some(r) = t.strip_prefix("assert(") {
        return or_unknown(parse_assert(r));
    }
    // A `drop(place)` prints with the successors a call has, so it is read before
    // the call is tried.
    if let Some(r) = t.strip_prefix("drop(") {
        return or_unknown(take_until_close(r).and_then(|(inner, after)| {
            let target = parse_target(after, "return:")?;
            Some(Term::Drop { place: parse_place(inner)?, target })
        }));
    }
    if t.contains(" -> [return:") || t.contains(" -> unwind") || t.contains(" -> bb") {
        if let Some(term) = parse_call(t) {
            return Err(term);
        }
    }
    if let Some(eq) = find_assign_eq(t) {
        if let Some(place) = parse_place(&t[..eq]) {
            return Ok(Stmt::Assign(place, parse_rvalue(&t[eq + 1..])));
        }
    }
    Ok(Stmt::Unknown(t.to_string()))
}
