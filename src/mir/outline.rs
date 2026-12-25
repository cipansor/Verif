//! What the reader of the dump understood, one line for each thing in it.
//!
//! `tools/mir-oracle` writes the same lines from the compiler's own data and compares the two,
//! so every place, operand, number, operation and jump that the reader gets wrong is found.
//! The oracle needs a nightly compiler with its internals, and this crate must not, so the
//! lines are all that they share. What the reader refuses is written as `?`.

use crate::mir::parse::{Callee, Const, MirFn, Num, Operand, Place, Proj, Rvalue, Stmt, Term, Ty};
use crate::mir::parse::{UnOp, parse_program};

/// The outline of a function: its name without its path, and its lines.
pub type Outline = (String, Vec<String>);

/// The outlines of the functions of a dump, in the order that they are in.
pub fn outlines(mir: &str) -> Vec<Outline> {
    parse_program(mir).fns.iter().map(|f| (last_name(&f.name), lines(f))).collect()
}

/// What the message of an `assert` is about.
pub fn guard(message: &str) -> &'static str {
    const KNOWN: [(&str, &str); 14] = [
        ("a divisor of zero", "remainder by zero"),
        ("by zero", "division by zero"),
        ("negate", "negation"),
        ("shift left", "<<"),
        ("shift right", ">>"),
        ("index out of bounds", "index"),
        ("misaligned pointer", "misaligned"),
        ("null pointer", "null"),
        ("invalid value", "invalid enum"),
        ("{} + {}", "+"),
        ("{} - {}", "-"),
        ("{} * {}", "*"),
        ("{} / {}", "/"),
        ("{} % {}", "%"),
    ];
    KNOWN.iter().find(|(text, _)| message.contains(text)).map_or("?", |(_, name)| name)
}

/// The last name of a path, without the generic arguments that are anywhere in it.
pub fn last_name(path: &str) -> String {
    let (mut depth, mut before, mut kept) = (0, ' ', String::new());
    for c in path.trim().chars() {
        match c {
            '<' => depth += 1,
            '>' if before != '-' => depth -= 1,
            _ if depth == 0 => kept.push(c),
            _ => {}
        }
        before = c;
    }
    kept.trim_end_matches(':').rsplit("::").next().unwrap_or("").to_string()
}

fn lines(f: &MirFn) -> Vec<String> {
    let mut out = vec![format!("{} arguments", f.arg_locals.len())];
    out.extend(f.locals.iter().map(|(l, ty)| format!("_{l}: {}", type_text(ty))));
    for b in &f.blocks {
        for s in &b.stmts {
            match s {
                Stmt::Nop | Stmt::Dead(_) => {}
                Stmt::Assign(p, r) => {
                    out.push(format!("bb{}: {} = {}", b.id, place(p), rvalue(r)));
                }
                Stmt::Assume(o) => out.push(format!("bb{}: assume {}", b.id, operand(o))),
                Stmt::Unknown(_) => out.push(format!("bb{}: ?", b.id)),
            }
        }
        out.push(format!("bb{}: {}", b.id, terminator(&b.term)));
    }
    out
}

/// A type as far as it matters. A named one is its name, and `_` is one that this does not say.
fn type_text(ty: &Ty) -> String {
    match ty {
        Ty::Tuple(parts) => {
            let parts: Vec<String> = parts.iter().map(type_text).collect();
            format!("({})", parts.join(", "))
        }
        Ty::Array(of, n) => format!("[{}; {n}]", type_text(of)),
        Ty::Slice(of) => format!("[{}]", type_text(of)),
        Ty::Unit => "()".into(),
        Ty::Ref { to, mutable: false } => format!("&{}", type_text(to)),
        Ty::Ref { to, mutable: true } => format!("&mut {}", type_text(to)),
        Ty::Ptr { to, .. } => format!("*{}", type_text(to)),
        Ty::Never => "!".into(),
        Ty::Other(name) => {
            let plain = |c: char| c.is_alphanumeric() || matches!(c, '_' | ':');
            let path = name.split('<').next().unwrap_or("");
            let named = !path.is_empty() && path.chars().all(plain) && path != "str";
            if named { last_name(name) } else { "_".into() }
        }
        Ty::Bool => "bool".into(),
        Ty::U128 => "u128".into(),
        Ty::I128 => "i128".into(),
        number => Num::of(number).map_or("_", Num::name).into(),
    }
}

fn place(p: &Place) -> String {
    let mut out = format!("_{}", p.local);
    for step in &p.proj {
        out += &match step {
            Proj::Field(n) => format!(".{n}"),
            Proj::Index(l) => format!("[_{l}]"),
            Proj::ConstIndex { offset, from_end } => {
                format!("[{}{offset}]", if *from_end { "-" } else { "" })
            }
            Proj::Subslice { from, to, from_end } => {
                format!("[{from}..{}{to}]", if *from_end { "-" } else { "" })
            }
            Proj::Downcast(variant) => format!("@{variant}"),
            Proj::Deref => "^".into(),
        };
    }
    out
}

fn operand(o: &Operand) -> String {
    match o {
        Operand::Copy(p) => format!("copy {}", place(p)),
        Operand::Move(p) => format!("move {}", place(p)),
        Operand::Const(Const::UInt(n, Some(ty))) => {
            let kept = 128 - ty.width().map_or(128, u32::from);
            format!("{}{}", n << kept >> kept, type_text(ty))
        }
        Operand::Const(Const::Float(bits, real)) => format!("{bits:#x}{}", real.name()),
        Operand::Const(Const::Bool(b)) => format!("{b}"),
        Operand::Const(_) => "const".into(),
    }
}

fn operands(of: &[Operand]) -> String {
    of.iter().map(operand).collect::<Vec<_>>().join(", ")
}

fn rvalue(r: &Rvalue) -> String {
    match r {
        Rvalue::Use(o) => operand(o),
        Rvalue::Binary(op, a, b) => format!("{} {} {}", operand(a), op.symbol(), operand(b)),
        Rvalue::CheckedBinary(op, a, b) => {
            format!("checked {} {} {}", operand(a), op.symbol(), operand(b))
        }
        Rvalue::Unary(UnOp::Not, o) => format!("!{}", operand(o)),
        Rvalue::Unary(UnOp::Neg, o) => format!("-{}", operand(o)),
        Rvalue::Cast(o, ty, kind) => {
            let kind = kind.split('(').next().unwrap_or("");
            format!("{} as {} {kind}", operand(o), type_text(ty))
        }
        Rvalue::Array(of) => format!("[{}]", operands(of)),
        Rvalue::Repeat(o, n) => format!("[{}; {n}]", operand(o)),
        Rvalue::Tuple(of) => format!("({})", operands(of)),
        Rvalue::Adt(path, of) if path.starts_with('{') => format!("closure({})", operands(of)),
        Rvalue::Adt(path, of) => format!("{}({})", last_name(path), operands(of)),
        Rvalue::Ref(p) => format!("&{}", place(p)),
        Rvalue::Len(p) => format!("len {}", place(p)),
        Rvalue::Discriminant(p) => format!("tag {}", place(p)),
        Rvalue::Unknown(_) => "?".into(),
    }
}

fn terminator(t: &Term) -> String {
    match t {
        Term::Goto(to) => format!("goto {to}"),
        Term::SwitchInt { discr, cases, otherwise } => {
            let cases: String = cases.iter().map(|(n, to)| format!("{n}: {to}, ")).collect();
            format!("switch {} {cases}else {otherwise}", operand(discr))
        }
        Term::Return => "return".into(),
        Term::Call { callee, args, dest, diverges, target } => {
            let callee = match callee {
                Callee::Name(path) => last_name(path),
                Callee::Indirect(p) => format!("*{}", place(p)),
            };
            let to = if *diverges { "!".into() } else { target.to_string() };
            format!("{} = {callee}({}) then {to}", place(dest), operands(args))
        }
        Term::Assert { cond, negated, msg, target, .. } => {
            let not = if *negated { "!" } else { "" };
            format!("assert {not}{} for {} then {target}", operand(cond), guard(msg))
        }
        Term::Drop { place: p, target } => format!("drop {} then {target}", place(p)),
        Term::Unreachable => "unreachable".into(),
        Term::Unknown(_) => "?".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_last_name_of_a_path_has_no_arguments() {
        for (path, name) in [
            ("f", "f"),
            ("a::b::f", "f"),
            ("core::num::<impl u8>::wrapping_add", "wrapping_add"),
            ("<impl at src/lib.rs:3:1: 3:9>::get", "get"),
            ("<Vec<u8> as Index<usize>>::index", "index"),
            ("Option::<u8>", "Option"),
            ("std::option::Option<(u8, m::A)>", "Option"),
            ("Vec::<u8>::new", "new"),
            ("f::{closure#0}", "{closure#0}"),
            ("Box::<dyn Fn(u8) -> u8>::new", "new"),
        ] {
            assert_eq!(last_name(path), name, "{path}");
        }
    }

    /// Each thing in the text is in the outline, so another one gives another outline.
    #[test]
    fn a_change_of_any_part_shows() {
        let text = "fn f(_1: &[u8], _2: usize) -> u8 {
    let mut _0: u8;
    let mut _3: usize;
    let mut _4: bool;

    bb0: {
        _3 = PtrMetadata(copy _1);
        _4 = Lt(copy _2, copy _3);
        assert(move _4, \"index out of bounds: the length is {} but the index is {}\", move _3, copy _2) -> [success: bb1, unwind continue];
    }

    bb1: {
        _0 = Add(copy (*_1)[_2], const 1_u8);
        switchInt(copy _0) -> [7: bb2, otherwise: bb0];
    }

    bb2: {
        _0 = helper(copy _2, const 3_i8) -> [return: bb3, unwind continue];
    }

    bb3: {
        return;
    }
}
";
        let plain = outlines(text);
        assert_eq!(plain.len(), 1);
        assert!(!plain[0].1.iter().any(|l| l.contains('?')), "{plain:#?}");
        for (from, to) in [
            ("copy _2, copy _3)", "copy _3, copy _2)"),
            ("Lt(", "Le("),
            ("assert(move", "assert(!move"),
            ("index out of bounds", "attempt to divide by zero"),
            ("success: bb1", "success: bb2"),
            ("(*_1)[_2]", "(*_1)[_3]"),
            ("const 1_u8", "const 2_u8"),
            ("const 3_i8", "const 3_u8"),
            ("7: bb2", "8: bb2"),
            ("otherwise: bb0", "otherwise: bb3"),
            ("helper(", "other("),
            ("return: bb3", "return: bb0"),
            ("_4: bool", "_4: u8"),
            ("PtrMetadata(copy _1)", "const 4_usize"),
        ] {
            assert!(text.contains(from), "{from}");
            assert_ne!(outlines(&text.replace(from, to)), plain, "{from} to {to}");
        }
    }
}
