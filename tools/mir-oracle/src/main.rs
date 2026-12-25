//! Compares how `verif` reads the MIR that `rustc` prints with the MIR itself.
//!
//! `verif` reads a dump, which is text, so that it builds on a stable compiler and has no
//! dependency. This tool links a nightly compiler, takes the same functions out of it as data
//! (`rustc_public`), and writes each as the lines of `verif::mir::outline`. Every line has to
//! be the same: the types of the locals, and each place, operand, number, operation and jump.
//! A line that the reader refused is counted and is no difference, since what is refused is
//! not used for a proof.
//!
//! ```text
//! VERIF_RUSTC=$(rustup which --toolchain nightly rustc) tools/mir-oracle/run.sh FILE...
//! ```
//!
//! It exits with 0 when there is no difference, 1 when there is one, and 2 when it could not
//! run. It is a crate of its own that nothing depends on.

#![feature(rustc_private)]
#![deny(missing_docs)]

extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_public;

use rustc_public::mir::{
    AggregateKind, AssertMessage, BinOp, Body, ConstOperand, NonDivergingIntrinsic, Operand,
    Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind, UnOp,
};
use rustc_public::ty::{ConstantKind, IntTy, RigidTy, Ty, TyKind, UintTy};
use rustc_public::{CrateDef, ItemKind};
use std::collections::BTreeMap;
use std::path::Path;
use verif::mir::outline::{self, last_name};

/// The lines of one function, from the data of the compiler.
struct Lines<'a> {
    body: &'a Body,
    out: Vec<String>,
}

fn outline_of(body: &Body) -> Vec<String> {
    let mut l = Lines { body, out: vec![format!("{} arguments", body.arg_locals().len())] };
    for (i, local) in body.locals().iter().enumerate() {
        l.out.push(format!("_{i}: {}", type_text(local.ty)));
    }
    for (i, block) in body.blocks.iter().enumerate() {
        for s in &block.statements {
            let line = match &s.kind {
                StatementKind::Assign(p, r) => format!("{} = {}", l.place(p), l.rvalue(r)),
                StatementKind::SetDiscriminant { .. } => "?".into(),
                StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => {
                    format!("assume {}", l.operand(o))
                }
                StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => "?".into(),
                _ => continue,
            };
            l.out.push(format!("bb{i}: {line}"));
        }
        let end = l.terminator(&block.terminator.kind);
        l.out.push(format!("bb{i}: {end}"));
    }
    l.out
}

fn type_text(ty: Ty) -> String {
    let TyKind::RigidTy(rigid) = ty.kind() else {
        return match ty.kind() {
            TyKind::Param(p) => p.name,
            _ => "_".into(),
        };
    };
    match rigid {
        RigidTy::Bool => "bool".into(),
        RigidTy::Char => "char".into(),
        RigidTy::Int(i) => match i {
            IntTy::Isize => "isize",
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::I128 => "i128",
        }
        .into(),
        RigidTy::Uint(u) => match u {
            UintTy::Usize => "usize",
            UintTy::U8 => "u8",
            UintTy::U16 => "u16",
            UintTy::U32 => "u32",
            UintTy::U64 => "u64",
            UintTy::U128 => "u128",
        }
        .into(),
        RigidTy::Never => "!".into(),
        RigidTy::Tuple(parts) => {
            let parts: Vec<String> = parts.into_iter().map(type_text).collect();
            format!("({})", parts.join(", "))
        }
        RigidTy::Array(of, n) => match n.eval_target_usize() {
            Ok(n) => format!("[{}; {n}]", type_text(of)),
            // The length is a parameter, so this is no array to the reader.
            Err(_) => "_".into(),
        },
        RigidTy::Slice(of) => format!("[{}]", type_text(of)),
        RigidTy::Ref(_, to, m) => {
            let m = if matches!(m, rustc_public::mir::Mutability::Mut) { "mut " } else { "" };
            format!("&{m}{}", type_text(to))
        }
        RigidTy::RawPtr(to, _) => format!("*{}", type_text(to)),
        RigidTy::Adt(def, _) => last_name(&def.name()),
        RigidTy::Float(_) => last_name(&ty.to_string()),
        _ => "_".into(),
    }
}

impl Lines<'_> {
    fn place(&self, p: &Place) -> String {
        let mut out = format!("_{}", p.local);
        let mut ty = self.body.locals()[p.local].ty;
        for step in &p.projection {
            out += &match step {
                ProjectionElem::Deref => "^".into(),
                ProjectionElem::Field(n, _) => format!(".{n}"),
                ProjectionElem::Index(l) => format!("[_{l}]"),
                ProjectionElem::ConstantIndex { offset, from_end, .. } => {
                    format!("[{}{offset}]", if *from_end { "-" } else { "" })
                }
                ProjectionElem::Subslice { from, to, from_end } => {
                    format!("[{from}..{}{to}]", if *from_end { "-" } else { "" })
                }
                ProjectionElem::Downcast(variant) => {
                    let TyKind::RigidTy(RigidTy::Adt(def, _)) = ty.kind() else {
                        panic!("a variant of {ty}");
                    };
                    format!("@{}", def.variant(*variant).expect("a variant").name())
                }
                ProjectionElem::OpaqueCast(_) => "?".into(),
            };
            ty = step.ty(ty).expect("a place has a type");
        }
        out
    }

    fn constant(&self, c: &ConstOperand) -> String {
        let ty = c.const_.ty();
        let (bits, signed) = match ty.kind() {
            TyKind::RigidTy(RigidTy::Bool) => (1, false),
            TyKind::RigidTy(RigidTy::Char) => (32, false),
            TyKind::RigidTy(RigidTy::Uint(u)) => (8 * u.num_bytes(), false),
            TyKind::RigidTy(RigidTy::Int(i)) => (8 * i.num_bytes(), true),
            // By its bits, so that a decimal that was rounded the other way is seen.
            TyKind::RigidTy(RigidTy::Float(_)) => match c.const_.kind() {
                ConstantKind::Allocated(bytes) => {
                    let bits = bytes.read_uint().expect("a number");
                    return format!("{bits:#x}{}", type_text(ty));
                }
                _ => return "const".into(),
            },
            _ => return "const".into(),
        };
        let all = u128::MAX >> (128 - bits);
        let value = match c.const_.kind() {
            ConstantKind::Allocated(bytes) => bytes.read_uint().expect("a number"),
            ConstantKind::Ty(n) => match n.eval_target_usize() {
                Ok(n) => u128::from(n),
                Err(_) => return "const".into(),
            },
            // The reader knows the limits of the integers by name.
            ConstantKind::Unevaluated(c) => match c.def.name().as_str() {
                n if n.ends_with("<impl char>::MAX") => 0x10_ffff,
                n if n.ends_with("<impl char>::MIN") => 0,
                n if !n.starts_with("core::num::") => return "const".into(),
                n if n.ends_with("::MAX") => all >> u32::from(signed),
                n if n.ends_with("::MIN") => u128::from(signed) << (bits - 1),
                _ => return "const".into(),
            },
            _ => return "const".into(),
        };
        match bits {
            1 => format!("{}", value == 1),
            _ => format!("{value}{}", type_text(ty)),
        }
    }

    fn operand(&self, o: &Operand) -> String {
        match o {
            Operand::Copy(p) => format!("copy {}", self.place(p)),
            Operand::Move(p) => format!("move {}", self.place(p)),
            Operand::Constant(c) => self.constant(c),
            _ => "?".into(),
        }
    }

    fn operands(&self, of: &[Operand]) -> String {
        of.iter().map(|o| self.operand(o)).collect::<Vec<_>>().join(", ")
    }

    fn rvalue(&self, r: &Rvalue) -> String {
        match r {
            Rvalue::Use(o, _) => self.operand(o),
            Rvalue::CopyForDeref(p) => format!("copy {}", self.place(p)),
            Rvalue::BinaryOp(op, a, b) => match symbol(op) {
                Some(op) => format!("{} {op} {}", self.operand(a), self.operand(b)),
                None => format!("{op:?}({}, {})", self.operand(a), self.operand(b)),
            },
            Rvalue::CheckedBinaryOp(op, a, b) => {
                let op = symbol(op).expect("a checked operation");
                format!("checked {} {op} {}", self.operand(a), self.operand(b))
            }
            Rvalue::UnaryOp(UnOp::Not, o) => format!("!{}", self.operand(o)),
            Rvalue::UnaryOp(UnOp::Neg, o) => format!("-{}", self.operand(o)),
            Rvalue::UnaryOp(UnOp::PtrMetadata, o) => match o {
                Operand::Copy(p) | Operand::Move(p) => format!("len {}^", self.place(p)),
                _ => "?".into(),
            },
            Rvalue::Cast(kind, o, ty) => {
                let kind = format!("{kind:?}");
                let kind = kind.split('(').next().unwrap();
                format!("{} as {} {kind}", self.operand(o), type_text(*ty))
            }
            Rvalue::Repeat(o, n) => match n.eval_target_usize() {
                Ok(n) => format!("[{}; {n}]", self.operand(o)),
                Err(_) => "?".into(),
            },
            Rvalue::Aggregate(kind, of) => {
                let of = self.operands(of);
                match kind {
                    AggregateKind::Array(_) => format!("[{of}]"),
                    AggregateKind::Tuple => format!("({of})"),
                    AggregateKind::Adt(def, variant, ..) => {
                        let variant = def.variant(*variant).expect("a variant");
                        format!("{}({of})", variant.name())
                    }
                    AggregateKind::RawPtr(..) => "?".into(),
                    _ => format!("closure({of})"),
                }
            }
            Rvalue::AddressOf(_, p) | Rvalue::Ref(_, _, p) => format!("&{}", self.place(p)),
            Rvalue::Len(p) => format!("len {}", self.place(p)),
            Rvalue::Discriminant(p) => format!("tag {}", self.place(p)),
            _ => "?".into(),
        }
    }

    fn terminator(&self, t: &TerminatorKind) -> String {
        match t {
            TerminatorKind::Goto { target } => format!("goto {target}"),
            TerminatorKind::SwitchInt { discr, targets } => {
                let cases: String =
                    targets.branches().map(|(n, to)| format!("{n}: {to}, ")).collect();
                format!("switch {} {cases}else {}", self.operand(discr), targets.otherwise())
            }
            TerminatorKind::Return => "return".into(),
            TerminatorKind::Unreachable => "unreachable".into(),
            TerminatorKind::Drop { place, target, .. } => {
                format!("drop {} then {target}", self.place(place))
            }
            TerminatorKind::Call { func, args, destination, target, .. } => {
                let callee = match func {
                    Operand::Copy(p) | Operand::Move(p) => format!("*{}", self.place(p)),
                    Operand::Constant(c) => match c.const_.ty().kind() {
                        TyKind::RigidTy(RigidTy::FnDef(def, _)) => last_name(&def.name()),
                        _ => "?".into(),
                    },
                    _ => "?".into(),
                };
                let to = target.map_or("!".into(), |t| t.to_string());
                let dest = self.place(destination);
                format!("{dest} = {callee}({}) then {to}", self.operands(args))
            }
            TerminatorKind::Assert { cond, expected, msg, target, .. } => {
                let not = if *expected { "" } else { "!" };
                format!("assert {not}{} for {} then {target}", self.operand(cond), guard(msg))
            }
            _ => "?".into(),
        }
    }
}

fn symbol(op: &BinOp) -> Option<&'static str> {
    Some(match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::BitXor => "^",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Eq => "==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Ne => "!=",
        BinOp::Ge => ">=",
        BinOp::Gt => ">",
        _ => return None,
    })
}

fn guard(msg: &AssertMessage) -> &'static str {
    match msg {
        AssertMessage::Overflow(op, ..) => symbol(op).unwrap_or("?"),
        AssertMessage::OverflowNeg(_) => "negation",
        AssertMessage::DivisionByZero(_) => "division by zero",
        AssertMessage::RemainderByZero(_) => "remainder by zero",
        AssertMessage::BoundsCheck { .. } => "index",
        AssertMessage::MisalignedPointerDereference { .. } => "misaligned",
        AssertMessage::NullPointerDereference => "null",
        AssertMessage::InvalidEnumConstruction(_) => "invalid enum",
        _ => "?",
    }
}

/// The outlines of the functions of a crate, by the names of the functions.
type Outlines = BTreeMap<String, Vec<Vec<String>>>;

fn from_the_compiler(args: &[String]) -> Result<Outlines, String> {
    let mut found = Outlines::new();
    let result = rustc_public::run!(args, || -> ControlFlow<()> {
        for item in rustc_public::all_local_items() {
            // The text has a constant's body too, and not as a function.
            if item.kind() == ItemKind::Fn {
                if let Some(body) = item.body() {
                    found.entry(last_name(&item.name())).or_default().push(outline_of(&body));
                }
            }
        }
        ControlFlow::Continue(())
    });
    result.map_err(|e| format!("the compiler stopped: {e:?}"))?;
    Ok(found)
}

/// Whether two lines say the same. A line or an operand that the reader refused is no
/// difference, and neither is a type that one of them has no word for.
fn same(read: &str, typed: &str) -> bool {
    if read == typed || read.ends_with(": ?") {
        return true;
    }
    let words = |s: &str| -> Vec<String> {
        s.split([' ', '(', ')', '[', ']', '&', '*']).map(String::from).collect()
    };
    let no_answer = |w: &str| w.trim_end_matches(',') == "?" || w.trim_end_matches(',') == "_";
    let (a, b) = (words(read), words(typed));
    // The type of a local that is a function, or a trait object, is written in many words.
    let local = |w: &[String]| w[0].starts_with('_') && w[0].ends_with(':');
    if local(&a) && a[0] == b[0] && (a.iter().any(|w| no_answer(w)) || b.iter().any(|w| no_answer(w))) {
        return true;
    }
    a.len() == b.len() && a.iter().zip(&b).all(|(x, y)| x == y || no_answer(x) || no_answer(y))
}

/// How two outlines of one function differ.
fn differences(read: &[String], typed: &[String]) -> Vec<String> {
    let mut out: Vec<String> = read
        .iter()
        .zip(typed)
        .filter(|(r, t)| !same(r, t))
        .map(|(r, t)| format!("read     {r}\n    compiler {t}"))
        .collect();
    if read.len() != typed.len() {
        out.push(format!("{} lines were read, and there are {}", read.len(), typed.len()));
    }
    out
}

/// Compares a file. The number of functions, of refused lines, and the differences.
fn check(file: &Path) -> Result<(usize, usize, Vec<String>), String> {
    let dump = verif::mir::verify::Dump::of_file(file, &Default::default())?;
    let mut read = Outlines::new();
    for (name, lines) in outline::outlines(&dump.mir) {
        read.entry(name).or_default().push(lines);
    }
    let out_dir = std::env::temp_dir().join(format!("mir-oracle-{}", std::process::id()));
    std::fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;
    let args: Vec<String> = [
        "rustc",
        &file.to_string_lossy(),
        "--crate-type=lib",
        "--edition",
        dump.edition.as_str(),
        "--out-dir",
        &out_dir.to_string_lossy(),
        "-Awarnings",
        // As the dump is made.
        "-Zmir-opt-level=0",
    ]
    .map(String::from)
    .to_vec();
    let typed = from_the_compiler(&args);
    let _ = std::fs::remove_dir_all(&out_dir);

    let (mut functions, mut refused, mut wrong) = (0, 0, Vec::new());
    for (name, bodies) in typed? {
        let mut candidates = read.remove(&name).unwrap_or_default();
        for typed in bodies {
            functions += 1;
            // Two methods can have one name, so each is compared with the most alike.
            let best = (0..candidates.len())
                .min_by_key(|&i| differences(&candidates[i], &typed).len());
            let Some(best) = best else {
                wrong.push(format!("{name} was not read"));
                continue;
            };
            let lines = candidates.swap_remove(best);
            refused += lines.iter().filter(|l| l.contains('?')).count();
            let found = differences(&lines, &typed);
            if !found.is_empty() {
                wrong.push(format!("{name}\n    {}", found.join("\n    ")));
            }
        }
    }
    Ok((functions, refused, wrong))
}

fn main() {
    let files: Vec<String> = std::env::args().skip(1).collect();
    let mut code = i32::from(files.is_empty()) * 2;
    for file in &files {
        match check(Path::new(file)) {
            Err(e) => {
                eprintln!("mir-oracle: {file}: {e}");
                code = 2;
            }
            Ok((functions, refused, wrong)) => {
                println!(
                    "{file}: {functions} functions, {} differ, {refused} lines refused",
                    wrong.len()
                );
                for w in &wrong {
                    println!("  {w}");
                }
                if !wrong.is_empty() || functions == 0 {
                    code = code.max(1);
                }
            }
        }
    }
    std::process::exit(code);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_what_is_refused_may_differ() {
        for (read, typed, equal) in [
            ("bb0: _1 = copy _2", "bb0: _1 = copy _2", true),
            ("bb0: _1 = copy _2", "bb0: _1 = copy _3", false),
            ("bb0: _1 = copy _2", "bb0: _1 = move _2", false),
            ("bb0: _1 = copy _2.0", "bb0: _1 = copy _2", false),
            ("bb0: _1 = 3u8", "bb0: _1 = 3i8", false),
            ("bb0: ?", "bb0: _1 = copy _2", true),
            ("bb0: _1 = ?", "bb0: _1 = f(copy _2)", false),
            ("bb0: _1 = f(?, copy _2) then 1", "bb0: _1 = f(const, copy _2) then 1", true),
            ("bb0: _1 = f(?, copy _2) then 1", "bb0: _1 = f(const, copy _3) then 1", false),
            ("_1: &_", "_1: &Shape", true),
            ("_1: u8", "_1: u16", false),
        ] {
            assert_eq!(same(read, typed), equal, "{read} and {typed}");
        }
    }

    #[test]
    fn a_missing_line_is_a_difference() {
        let lines = ["0 arguments", "bb0: return"].map(String::from);
        assert!(differences(&lines, &lines).is_empty());
        assert_eq!(differences(&lines[..1], &lines).len(), 1);
    }
}
