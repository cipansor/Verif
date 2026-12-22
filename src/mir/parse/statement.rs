//! Right-hand sides, statements and terminators.

use crate::mir::parse::constant::parse_const;
use crate::mir::parse::ir::{
    BinOp, Callee, Const, EnumLayout, Operand, Place, Rvalue, Stmt, Term, Ty, UnOp,
};
use crate::mir::parse::place::{parse_operand, parse_place};
use crate::mir::parse::text::{
    close_paren, find_assign_eq, find_top_level_as, find_top_level_colon, has_top_level_space,
    split_field_name, split_top_level, strip_cast_kind, strip_copy, take_until_close, unquote,
};
use std::collections::BTreeMap;

/// Parse the body of an `assert(...)` terminator, given everything after
/// `assert(`.
fn parse_assert(
    rest: &str,
    enums: &BTreeMap<String, EnumLayout>,
) -> Option<(Operand, bool, String, Vec<Operand>, usize)> {
    let (inner, after) = take_until_close(rest)?;
    let parts = split_top_level(inner, ',');
    if parts.is_empty() {
        return None;
    }
    let raw_cond = parts[0].trim();
    let (negated, cond) = match raw_cond.strip_prefix('!') {
        Some(r) => (true, parse_operand(r, enums)),
        None => (false, parse_operand(raw_cond, enums)),
    };
    let mut msg = String::new();
    let mut args = Vec::new();
    if parts.len() > 1 {
        let raw = parts[1].trim();
        msg = unquote(raw);
        for p in &parts[2..] {
            args.push(parse_operand(p, enums));
        }
    }
    let target = parse_success_target(after)?;
    Some((cond, negated, msg, args, target))
}

/// Find the `success: bbN` target in `-> [success: bb1, unwind continue]`.
fn parse_success_target(s: &str) -> Option<usize> {
    let i = s.find("success:")?;
    let rest = s[i + "success:".len()..].trim();
    let tok: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    tok.strip_prefix("bb")?.parse().ok()
}

/// `[return: bb1, unwind continue]`
/// Parse the `dest = callee(args)` head of a call terminator, up to the ` -> `.
///
/// Shared by the two call shapes: the ordinary one with a `[return: bbN]` arm and
/// the diverging one without. Only the arrow and what follows it differ between
/// them, so the head is read once here rather than twice.
fn parse_call_head(
    head: &str,
    enums: &BTreeMap<String, EnumLayout>,
) -> Option<(Callee, Vec<Operand>, Place)> {
    let lhs = head.trim();
    let eq = lhs.find(" = ")?;
    let dest_text = lhs[..eq].trim();
    let call = lhs[eq + 3..].trim();
    let dest = parse_place(dest_text, enums).unwrap_or(Place::new(u32::MAX));
    let open = call.find('(')?;
    if !call.ends_with(')') {
        return None;
    }
    let name = call[..open].trim();
    let inner = &call[open + 1..call.len() - 1];
    let args: Vec<Operand> =
        split_top_level(inner, ',').iter().map(|a| parse_operand(a, enums)).collect();
    let callee = if name.is_empty() {
        Callee::Indirect(dest.clone())
    } else {
        Callee::Name(name.to_string())
    };
    Some((callee, args, dest))
}

fn parse_return_target(s: &str) -> Option<usize> {
    let i = s.find("return:")?;
    let rest = s[i + "return:".len()..].trim();
    let tok: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    tok.strip_prefix("bb")?.parse().ok()
}

fn parse_bb_ref(s: &str) -> Option<usize> {
    let t = s.trim();
    t.strip_prefix("bb")?.trim().parse().ok()
}

/// Parse an rvalue appearing after `place = `.
pub(super) fn parse_rvalue(s: &str, enums: &BTreeMap<String, EnumLayout>) -> Rvalue {
    let t = s.trim();
    // A copy of a reference *through* another reference is printed with a retag
    // marker: `_4 = no_retag copy (*_3)` on 1.99+, and `_4 = deref_copy (*_3)` on
    // 1.85 (the MSRV). Leaving either prefix on made the whole rvalue unparseable,
    // and that is not a harmless loss: `_4` then became `Rvalue::Unknown`, got no
    // address, and `(*_4) = 5` was dropped -- so `requires: x == 0` / `ensures: ret
    // == 0` was **proved** against a body that returns 5, while the true `ret == 5`
    // was refuted. Both markers are peeled to a plain copy of the inner place.
    //
    // Only the `copy`/`move` forms are peeled. Stripping the marker from *every*
    // rvalue also rewrote `no_retag &mut _1` and `no_retag (*_1)` in method receiver
    // lowering, which changed where a `&mut self` receiver pointed and lost the
    // callee's write -- 114 corpus verdicts moved, most of them to the wrong answer.
    // The retag-copy is the one form that was broken; the rest keep the meaning they
    // had.
    for prefix in ["no_retag ", "deref_copy "] {
        if let Some(rest) = t.strip_prefix(prefix).map(str::trim) {
            let as_copy = if rest.starts_with("copy ") || rest.starts_with("move ") {
                rest.to_string()
            } else {
                format!("copy {rest}")
            };
            return parse_rvalue(&as_copy, enums);
        }
    }
    // A cast is checked *before* the `copy`/`move`-place attempt, using the
    // depth-aware [`find_top_level_as`]. A downcast place's ` as ` sits inside
    // parentheses (`copy ((_2 as Some).0: u8)`) and is therefore invisible to it,
    // so this ordering does not mis-read a place as a cast -- and it *does* catch a
    // cast whose left side is an *annotated* place (`copy (_2.0: Unique<u8>) as
    // *const u8`), which the place parser would otherwise swallow whole, dropping
    // the cast and the pointer the `Box` deref needs.
    if let Some(i) = find_top_level_as(t) {
        let (src, dst) = (t[..i].trim(), t[i + 4..].trim());
        let ty_text = strip_cast_kind(dst);
        let ty = if ty_text.starts_with("*const") || ty_text.starts_with("*mut") {
            // A raw pointer is a 64-bit word in this model (the `Box` deref's
            // `(_2.0) as *const u8` and the `as *const ()` / `as usize` chain).
            Ty::U64
        } else {
            Ty::parse(ty_text)
        };
        return Rvalue::Cast(parse_operand(src, enums), ty);
    }
    // A call is handled by the caller (it is a terminator).
    //
    // `copy`/`move` of a place is tried *before* the cast check, because a
    // downcast place contains the word `as`: `copy ((_2 as Some).0: u8)` has an
    // ` as ` inside its parentheses, and matching the cast first would read it as
    // a cast of `copy ((_2` and throw the payload away. A real cast does not
    // parse as a place -- `_1 as u32 (IntToInt)` fails at the ` as ` -- so the
    // place attempt is the discriminator, and the cast check below is the
    // fallback for exactly the strings that fail it.
    if t.starts_with("copy ") || t.starts_with("move ") {
        if let Some(rest) = t.split_once(' ').map(|(_, r)| r) {
            if parse_place(rest, enums).is_some() {
                return Rvalue::Use(parse_operand(t, enums));
            }
        }
    }
    // `&_1`, `&mut _1`, `&raw const _1`, `&raw mut _1`
    //
    // The raw forms appear for a `&mut [T]` argument's bounds check: rustc
    // materialises the metadata through a raw borrow, `_3 = &raw const (fake)
    // (*_1); _4 = PtrMetadata(move _3)`, where the immutable `&[T]` reads
    // `PtrMetadata(copy _1)` directly. Both name the same place, so both are a
    // `Ref`.
    //
    // The reference check comes *before* the cast check, because a borrow of an
    // enum payload contains ` as `: `_4 = &((_1 as Run).0: u8)` is the address of
    // a downcast place, and the cast arm's `find(" as ")` would split it into a
    // cast of the string `&((_1` -- which parses as neither a place nor an operand,
    // so the rvalue became a cast of `Unknown`, `_4` got no address, and the
    // `copy (*_4)` that reads the guard read `Unknown`. That made every `match`
    // with a `Variant(n) if guard` arm report "unmodelled switch discriminant" --
    // the guard's own payload read was the thing that failed, not the switch. The
    // cast arm cannot mis-take a reference, because `&…` is not a place, so trying
    // the reference form first is safe for a real cast.
    let raw = t.strip_prefix("&raw const ").or_else(|| t.strip_prefix("&raw mut "));
    if let Some(r) = raw.or_else(|| t.strip_prefix("&mut ")).or_else(|| t.strip_prefix('&')) {
        // `(fake)` is the marker rustc prints on the *place* of a `&mut [T]`
        // argument's metadata borrow; it names the same place as its operand.
        // It is stripped here rather than in `parse_place`, because `strip_annot`
        // would otherwise read the whole `(fake) (*_1)` as an annotated place and
        // strip the outer parentheses, leaving `fake) (*_1`.
        let r = r.strip_prefix("(fake)").map(str::trim_start).unwrap_or(r);
        if let Some(p) = parse_place(r, enums) {
            return Rvalue::Ref(p);
        }
    }
    // The cast check has to come *before* the `const ` check, because rustc prints
    // a cast constant as `const 3_i32 as u32 (IntToInt)`. Matching `const ` first
    // hands the whole string to `parse_const`, which reads `i32 as u32 (IntToInt)`
    // as a type name and produces a constant with no width -- an `Unknown` that
    // then makes every guard written against it unmodelled.
    if let Some(rest) = t.strip_prefix("const ") {
        return Rvalue::Use(Operand::Const(parse_const(rest)));
    }
    if t.starts_with("copy ") || t.starts_with("move ") {
        return Rvalue::Use(parse_operand(t, enums));
    }
    if let Some(rest) = t.strip_prefix("Len(") {
        if let Some(p) = parse_place(strip_copy(close_paren(rest)), enums) {
            return Rvalue::Len(p);
        }
    }
    if let Some(rest) = t.strip_prefix("PtrMetadata(") {
        if let Some(p) = parse_place(strip_copy(close_paren(rest)), enums) {
            return Rvalue::PtrMetadata(p);
        }
    }
    if let Some(rest) = t.strip_prefix("discriminant(") {
        // `close_paren`, not `trim_end_matches(')')`: the operand may itself end in
        // a parenthesised place, and `discriminant((*_1))` has two closing parens.
        // Trimming *all* of them left `(*_1`, which no place parser reads, so the
        // tag came back `Unknown` and every `match` on an enum *reference* reported
        // "unmodelled switch discriminant" -- 172 of serde_json's 1078 functions,
        // the frontend's largest single refusal on a real crate. This is the same
        // defect the `Len((*_1))` arm already fixed one shape over.
        if let Some(p) = parse_place(close_paren(rest), enums) {
            return Rvalue::Discriminant(p);
        }
    }
    // A struct literal: `Config { lo: const 7_u8, hi: const 9_u8 }`.
    //
    // This arm is *before* the `Name(args)` arm and guarded on a closing brace,
    // because a struct literal's fields are operands and an operand is a place
    // or a constant -- never a call -- so a `(` inside one would be a shape this
    // frontend does not produce. Matching on the brace keeps the two apart.
    //
    // The fields are printed in declaration order, so their printed *position* is
    // the `Field(N)` index the reads use: `_1.0` is the first operand here. That
    // is what makes a positional store sound -- the order is not a convention
    // this parser is inventing, it is the same order the index projections count
    // in. (rustc does not reorder the fields for layout here; the field indices
    // are declaration indices even when the layout does reorder the bytes.)
    if t.ends_with('}') {
        if let Some(open) = t.find('{') {
            let inner = &t[open + 1..t.len() - 1];
            let mut args = Vec::new();
            for field in split_top_level(inner, ',') {
                let field = field.trim();
                if field.is_empty() {
                    continue;
                }
                // `lo: const 7_u8` -> `const 7_u8`. The name is an identifier,
                // so the first top-level `:` separates it from the value; a `::`
                // inside the value is not that separator.
                let Some((_, val)) = split_field_name(field) else {
                    return Rvalue::Unknown(t.to_string());
                };
                args.push(parse_operand(val, enums));
            }
            return Rvalue::Struct(args);
        }
    }
    // An operator call: `Name(args)`.
    if let Some(open) = t.find('(') {
        if t.ends_with(')') {
            let name = t[..open].trim();
            let inner = &t[open + 1..t.len() - 1];
            let args: Vec<Operand> =
                split_top_level(inner, ',').iter().map(|a| parse_operand(a, enums)).collect();
            // A tuple/array literal, printed as a bare list.
            if name.is_empty() {
                return Rvalue::Aggregate(args);
            }
            if let Some(op) = BinOp::parse(name) {
                if args.len() == 2 {
                    return Rvalue::Binary(op, args[0].clone(), args[1].clone());
                }
            }
            if let Some(op) = name.strip_prefix('!').and_then(BinOp::parse) {
                if args.len() == 2 {
                    return Rvalue::Binary(op, args[0].clone(), args[1].clone());
                }
            }
            if let Some(base) = name.strip_suffix("WithOverflow") {
                if let Some(op) = BinOp::parse(base) {
                    if args.len() == 2 {
                        return Rvalue::CheckedBinary(op, args[0].clone(), args[1].clone());
                    }
                }
            }
            if name == "Not" && args.len() == 1 {
                return Rvalue::Unary(UnOp::Not, args[0].clone());
            }
            if name == "Neg" && args.len() == 1 {
                return Rvalue::Unary(UnOp::Neg, args[0].clone());
            }
            // An enum variant construction with a payload. The `::` is what
            // separates it from a plain call; the executor resolves the variant
            // against the program's enum layouts, which is the only place the
            // declaration order is known.
            //
            // The space check ignores spaces *inside* a generic list, so
            // `Result::<u8, u8>::Ok(x)` -- which rustc prints with a space after
            // the comma -- is recognised. A top-level space would mean something
            // else (a call expression this parser does not produce), so it still
            // refuses.
            if name.contains("::") && !has_top_level_space(name) {
                return Rvalue::Variant(name.to_string(), args);
            }
        }
    }
    // An array literal: `[const 1_u32, const 2_u32]`
    if t.starts_with('[') && t.ends_with(']') {
        let inner = &t[1..t.len() - 1];
        let args: Vec<Operand> =
            split_top_level(inner, ',').iter().map(|a| parse_operand(a, enums)).collect();
        return Rvalue::Aggregate(args);
    }
    // A tuple literal: `(move _5, move _4)`
    if t.starts_with('(') && t.ends_with(')') {
        let inner = &t[1..t.len() - 1];
        if !inner.trim().is_empty() {
            let args: Vec<Operand> =
                split_top_level(inner, ',').iter().map(|a| parse_operand(a, enums)).collect();
            if args.len() > 1 {
                return Rvalue::Aggregate(args);
            }
        }
    }
    // An enum variant *construction*, printed as a bare path: `_1 = Mode::Idle;`.
    // Unlike an integer constant it carries no `const ` prefix, so without this
    // arm it fell through to `Rvalue::Unknown` and the local's tag was never
    // written -- which is why `let m = Mode::Idle; match m` stayed unmodelled
    // even once a tag read from an argument worked. A `::` with no spaces or
    // parens is the shape; the discriminant is resolved by the executor, which
    // is the only place the enum's layout is known.
    if t.contains("::") && !has_top_level_space(t) && !t.contains('(') {
        return Rvalue::Use(Operand::Const(Const::Other(t.to_string())));
    }
    // `AlignOf(T)` — the alignment of `T` in bytes. The MSRV (1.85) emits this
    // for a `Box` deref's alignment check (`_6 = AlignOf(u32)`); current stable
    // const-folds it into a `SizedTypeProperties::SIZE` literal. For every
    // primitive Rust's alignment *is* its size in bytes (`u8`..`u64`, `i8`..`i64`,
    // `usize`, `bool`, `char`), so the alignment is the width rounded up to bytes.
    // A type whose width the model does not hold stays `Unknown`, which refuses the
    // assert rather than guessing an alignment.
    if let Some(inner) = t.strip_prefix("AlignOf(").and_then(|r| r.strip_suffix(')')) {
        if let Some(w) = Ty::parse(inner.trim()).width() {
            let bytes = w.div_ceil(8);
            if bytes > 0 {
                return Rvalue::Use(Operand::Const(Const::UInt(u128::from(bytes), Some(Ty::U64))));
            }
        }
    }
    Rvalue::Unknown(t.to_string())
}

/// Parse one statement or terminator line.
pub(super) fn parse_stmt_or_term(
    line: &str,
    enums: &BTreeMap<String, EnumLayout>,
) -> Result<Stmt, Term> {
    let t = line.trim().trim_end_matches(';').trim();
    if t.is_empty() || t == "nop" {
        return Ok(Stmt::Nop);
    }
    if let Some(rest) = t.strip_prefix("StorageLive(").or_else(|| t.strip_prefix("StorageDead(")) {
        let _ = rest;
        return Ok(Stmt::Nop);
    }
    // Terminators ----------------------------------------------------------
    if let Some(r) = t.strip_prefix("goto ->") {
        return Err(match parse_bb_ref(r) {
            Some(b) => Term::Goto(b),
            None => Term::Unknown(t.to_string()),
        });
    }
    if t == "return" {
        return Err(Term::Return);
    }
    if t == "unreachable" {
        return Err(Term::Unreachable);
    }
    if let Some(r) = t.strip_prefix("switchInt(") {
        let Some((inner, after)) = take_until_close(r) else {
            return Err(Term::Unknown(t.to_string()));
        };
        let discr = parse_operand(inner, enums);
        let lb = match after.find('[') {
            Some(i) => i,
            None => return Err(Term::Unknown(t.to_string())),
        };
        let rb = match after.rfind(']') {
            Some(i) => i,
            None => return Err(Term::Unknown(t.to_string())),
        };
        let mut cases = Vec::new();
        let mut otherwise = usize::MAX;
        for part in split_top_level(&after[lb + 1..rb], ',') {
            if let Some(v) = part.trim().strip_prefix("otherwise:") {
                otherwise = parse_bb_ref(v).unwrap_or(usize::MAX);
            } else if let Some(i) = find_top_level_colon(&part) {
                if let Ok(k) = part[..i].trim().parse::<u128>() {
                    if let Some(b) = parse_bb_ref(&part[i + 1..]) {
                        cases.push((k, b));
                    }
                }
            }
        }
        if otherwise == usize::MAX {
            return Err(Term::Unknown(t.to_string()));
        }
        return Err(Term::SwitchInt { discr, cases, otherwise });
    }
    if let Some(r) = t.strip_prefix("assert(") {
        return Err(match parse_assert(r, enums) {
            Some((cond, negated, msg, msg_args, target)) => {
                Term::Assert { cond, negated, msg, msg_args, target }
            }
            None => Term::Unknown(t.to_string()),
        });
    }
    // A `drop(place) -> [return: bbN, …]` terminator. It prints with the same
    // `-> [return:` shape as a call, so without this arm the call arm below claims
    // it: `parse_call_head` finds no ` = ` and returns `None`, and the arm's
    // fallback turns the whole line into `Unknown`, reported as "unmodelled
    // terminator" and dropping the path. Every RAII local lowers to a `drop`, so
    // any function with a `Vec`, a guard or a lock was `incomplete` on this -- a
    // refusal, never a false proof. The arm has to come *before* the call arm,
    // which would otherwise claim the line.
    if let Some(r) = t.strip_prefix("drop(") {
        if let Some((inner, after)) = take_until_close(r) {
            let place = parse_place(inner, enums);
            let target = parse_return_target(after).unwrap_or(usize::MAX);
            if let Some(place) = place {
                return Err(Term::Drop { place, target });
            }
        }
        return Err(Term::Unknown(t.to_string()));
    }
    // A call terminator: `dest = callee(args) -> [return: bbN, …]`
    if let Some(i) = t.find(" -> [return:") {
        let target = parse_return_target(&t[i..]).unwrap_or(usize::MAX);
        if let Some((callee, args, dest)) = parse_call_head(&t[..i], enums) {
            return Err(Term::Call { callee, args, dest, diverges: false, target });
        }
        return Err(Term::Unknown(t.to_string()));
    }
    // A *diverging* call: `_3 = core::panicking::panic(…) -> unwind continue`, with
    // no `[return: bbN]` arm because the call never returns. `panic!`, `assert!`,
    // `unwrap` and an out-of-bounds index all lower this way, and it is the only
    // shape where a call has no normal successor. The guard is the absence of
    // `[return:` before the arrow: a call with both arms is the ordinary kind above.
    if let Some(i) = t.find(" -> unwind") {
        if !t[..i].contains("[return:") {
            if let Some((callee, args, dest)) = parse_call_head(&t[..i], enums) {
                return Err(Term::Call { callee, args, dest, diverges: true, target: usize::MAX });
            }
        }
    }
    // The *cleanup* form of a diverging call: `_4 = core::panicking::panic(…) -> bb4;`
    // with `bb4 (cleanup)`. With a live `Drop` local, rustc prints the call's single
    // successor as its cleanup edge (`-> bbN`), not the `-> unwind continue` arm
    // above -- the call still never returns, but the shape differs. The bare
    // `-> bbN` (no `[`) is what tells it apart: an ordinary call always prints
    // `-> [return: bbN, unwind …]`. The head is parsed here; the block is marked
    // diverging *after* the body is read, because the `!`-typed destination and the
    // `(cleanup)` marker are only both known then. See the fix-up in `parse_fn_body`.
    if let Some(i) = t.find(" -> bb") {
        let after = t[i + 4..].trim();
        if !t[..i].contains("[return:") && !after.starts_with('[') {
            if let Some(target) = parse_bb_ref(after.trim_end_matches(';')) {
                if let Some((callee, args, dest)) = parse_call_head(&t[..i], enums) {
                    return Err(Term::Call { callee, args, dest, diverges: false, target });
                }
            }
        }
    }
    // A plain assignment ----------------------------------------------------
    if let Some(eq) = find_assign_eq(t) {
        let dest_text = t[..eq].trim();
        let rhs = t[eq + 1..].trim();
        if let Some(place) = parse_place(dest_text, enums) {
            return Ok(Stmt::Assign(place, parse_rvalue(rhs, enums)));
        }
    }
    Ok(Stmt::Unknown(t.to_string()))
}
