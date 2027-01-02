//! The IR a dump is read into: types, places, statements, terminators, functions.

use crate::mir::parse::constant::printed_bound;
use crate::mir::parse::path::{
    is_path_suffix, split_last, std_path, tail, type_head, without_arguments,
};
use crate::mir::parse::ty::{Len, Num, Real, Ty};
use std::collections::BTreeMap;

/// A local variable slot, `_0`, `_1`, …
pub type LocalIdx = u32;

/// One step of a place, as the dump prints it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proj {
    /// `_3.1` — a struct field, a tuple component or an enum payload field.
    Field(u32),
    /// `_2[_3]` — the element a local names. A constant subscript is lowered to a
    /// local too, so this is the only spelling an index expression has.
    Index(LocalIdx),
    /// `_2[1 of 3]`, `_2[-1 of 3]` — an element an array or slice *pattern* names,
    /// counted from the front, or from the back when `from_end`.
    ConstIndex { offset: u64, from_end: bool },
    /// `_2[1:]`, `_2[1:-1]`, `_2[1..3]` — the rest of a slice or array pattern.
    /// `to` counts from the back when `from_end`.
    Subslice { from: u64, to: u64, from_end: bool },
    /// `(_2 as Some)` — the payload of one variant.
    ///
    /// The variant is kept by *name*. Its number depends on which enum the place
    /// holds, and only the value stored there says that: two enums may both have a
    /// `Some`, at different positions.
    Downcast(String),
    /// `(*_1)` — the place a pointer names.
    Deref,
}

/// A place: a local plus a projection path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub local: LocalIdx,
    pub proj: Vec<Proj>,
}

impl Place {
    pub fn new(local: LocalIdx) -> Place {
        Place { local, proj: Vec::new() }
    }
}

/// A compile-time constant appearing in the MIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Const {
    /// A numeric literal, with the type suffix the dump printed (`0_u32`).
    /// The suffix is not decoration: it is the only place the literal's width
    /// appears, and getting it wrong changes the formula.
    UInt(u128, Option<Ty>),
    /// A floating point number, by its bits.
    Float(u128, Real),
    Bool(bool),
    Unit,
    /// A string literal, as the dump prints it (`"zero"`). The contents are
    /// already unescaped, so a message can be reported verbatim. It is a `String`
    /// rather than a `&'static str` because a `no_std` parser may see any dump.
    Str(String),
    /// A *byte*-string literal (`b"\x05zero \xc0\x00"`), as the dump prints it.
    ///
    /// Edition 2024 passes a `panic!` message's `format_args!` template as a byte
    /// string, so the raw bytes are kept and decoded later by
    /// [`decode_format_template`]. Bytes, not a `String`: the template is not text.
    Bytes(Vec<u8>),
    Other(String),
}

/// A value read by an operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Const(Const),
}

impl Operand {
    pub(crate) fn place(&self) -> Option<&Place> {
        match self {
            Operand::Copy(p) | Operand::Move(p) => Some(p),
            Operand::Const(_) => None,
        }
    }

    /// The local this is, when it is all of one.
    pub fn as_local(&self) -> Option<LocalIdx> {
        match self {
            Operand::Copy(p) | Operand::Move(p) if p.proj.is_empty() => Some(p.local),
            _ => None,
        }
    }
}

/// Binary operators, both the checked (overloading) and plain forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitXor,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    Eq,
    Lt,
    Le,
    Ne,
    Ge,
    Gt,
}

impl BinOp {
    pub(crate) fn is_comparison(self) -> bool {
        matches!(self, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
    }

    /// The operator as Rust writes it.
    pub(crate) fn symbol(self) -> &'static str {
        match self {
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
        }
    }

    pub(super) fn parse(s: &str) -> Option<BinOp> {
        Some(match s {
            "Add" => BinOp::Add,
            "Sub" => BinOp::Sub,
            "Mul" => BinOp::Mul,
            "Div" => BinOp::Div,
            "Rem" => BinOp::Rem,
            "BitXor" => BinOp::BitXor,
            "BitAnd" => BinOp::BitAnd,
            "BitOr" => BinOp::BitOr,
            "Shl" => BinOp::Shl,
            "Shr" => BinOp::Shr,
            "Eq" => BinOp::Eq,
            "Lt" => BinOp::Lt,
            "Le" => BinOp::Le,
            "Ne" => BinOp::Ne,
            "Ge" => BinOp::Ge,
            "Gt" => BinOp::Gt,
            _ => return None,
        })
    }
}

/// Unary operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
}

/// The right-hand side of an assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rvalue {
    Use(Operand),
    /// `Add(a, b)` etc. — the plain, wrapping-by-MIR-semantics form. Panics are
    /// separate `assert`s, so this does not need to model overflow itself.
    Binary(BinOp, Operand, Operand),
    Unary(UnOp, Operand),
    /// `AddWithOverflow(a, b)` — yields a `(uN, bool)` tuple.
    CheckedBinary(BinOp, Operand, Operand),
    /// `x as T (Kind)`.
    Cast(Operand, Ty, String),
    /// `[a, b, c]`
    Array(Vec<Operand>),
    /// `[a; 4]`
    Repeat(Operand, Len),
    /// `(a, b)`, `(a,)` or `()`
    Tuple(Vec<Operand>),
    /// A struct, enum variant or closure built from its fields, by printed path:
    /// `Config { lo: .., hi: .. }`, `Pair(.., ..)`, `Msg::Data(..)`, `Mode::Idle`,
    /// `{closure@f.rs:1:2: 1:5} { k: .. }`. The operands are in declaration order,
    /// which is the order `Field(N)` counts in.
    Adt(String, Vec<Operand>),
    /// `&place`
    Ref(Place),
    /// `Len(place)` or `PtrMetadata(pointer)`: the length of the array or slice at
    /// a place. `PtrMetadata` names the pointer, so its place ends in a `Deref`.
    Len(Place),
    /// `discriminant(place)`
    Discriminant(Place),
    /// Something this frontend does not model.
    Unknown(String),
}

/// A statement inside a basic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Assign(Place, Rvalue),
    /// `StorageLive` / `Nop` — no semantic effect here.
    Nop,
    /// `StorageDead`: the variable is gone, and nothing leads to it any more.
    Dead(LocalIdx),
    /// `assume(cond)`: a program for which it does not hold is undefined.
    Assume(Operand),
    Unknown(String),
}

/// Where a call goes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Callee {
    /// A named function, possibly path-qualified (`core::num::<impl u32>::…`).
    Name(String),
    /// An indirect call through a value, which the frontend does not resolve.
    Indirect(Place),
}

/// A block terminator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Goto(usize),
    SwitchInt {
        discr: Operand,
        cases: Vec<(u128, usize)>,
        otherwise: usize,
    },
    Return,
    /// A call whose result lands in `dest` and then goes to `target`.
    Call {
        callee: Callee,
        args: Vec<Operand>,
        dest: Place,
        /// The call has no normal successor: it returns `!` and always diverges.
        ///
        /// rustc prints such a call as `_3 = core::panicking::panic(...) -> unwind
        /// continue`, with no `[return: bbN]` arm and therefore no `target`. That is
        /// how `panic!`, `assert!`, `unwrap` and an out-of-bounds index lower: the
        /// call is the only way the path ends. It is a *reachable failure*, not a
        /// line the parser failed to understand, and reading it as one dropped the
        /// whole path -- so a function whose safety rested on an `assert!` came back
        /// `Incomplete` and the assert itself was never checked. The executor turns
        /// it into a panic obligation instead.
        diverges: bool,
        target: usize,
    },
    /// `assert(cond, "msg", args…)` — failure is a reachable panic.
    ///
    /// `negated` records a leading `!`, which rustc prints for the overflow,
    /// underflow and division-by-zero asserts (`assert(!(_3.1))`). Dropping it
    /// would invert every one of those checks, so it is carried rather than
    /// folded away.
    Assert {
        cond: Operand,
        negated: bool,
        msg: String,
        msg_args: Vec<Operand>,
        target: usize,
    },
    /// `drop(place)` — run `place`'s destructor, then continue at `target`.
    ///
    /// A type with no drop glue (an integer, `bool`, a plain struct or tuple of
    /// such) has nothing to run, so the executor treats it as a no-op. A user
    /// `impl Drop` has a body in the dump and the executor runs it; a container
    /// whose destructor this tool cannot represent (`Vec`, `String`, `Box`) is
    /// refused, because assuming such a `drop` changes nothing is a false proof
    /// whenever the destructor is observable.
    ///
    /// Every RAII local lowers to this, so before it was modelled any function
    /// with a `Drop` local — a `Vec`, a guard, a lock — reported `incomplete` on
    /// an unmodelled `drop`, even when the destructor had no scalar effect.
    Drop {
        place: Place,
        target: usize,
    },
    /// `unreachable`
    Unreachable,
    Unknown(String),
}

/// A place in the source, as the dump gives it for each statement.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct At {
    /// The position of the file's name in [`MirProgram::files`].
    pub file: u32,
    /// From 1, and 0 where the dump does not say.
    pub line: u32,
    /// In characters, from 1.
    pub col: u32,
    /// The scope it is in, which says what its names mean. See [`MirFn::scopes`].
    pub scope: u32,
}

/// `debug k => _2;`, or `debug k => const 3_u8;` for a variable that is always 3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub name: String,
    /// The local or the constant the name stands for, and `None` for anything else.
    pub value: Option<Operand>,
    /// Where the name is declared, and the scope it is declared in.
    pub at: At,
}

/// A basic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub id: usize,
    pub stmts: Vec<Stmt>,
    pub term: Term,
    /// Where each statement is in the source, and then the terminator.
    pub at: Vec<At>,
    /// True for a `bbN (cleanup)` block: one that only runs drops and ends in
    /// `resume`. It is not reachable by ordinary control flow; a call reaches it
    /// only through its `unwind`/cleanup edge.
    ///
    /// This is what tells the *cleanup* form of a diverging call apart from an
    /// ordinary call. A diverging call in a function with a live `Drop` local is
    /// printed with its cleanup block as the single successor (`_4 =
    /// core::panicking::panic(…) -> bb4`, with `bb4 (cleanup)`), not with the
    /// `-> unwind continue` arm the parser first recognised -- so without this
    /// marker an `assert!` in any function with a live RAII local was still a
    /// dropped path.
    pub cleanup: bool,
}

/// One function's MIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirFn {
    pub name: String,
    /// Local `_0` is the return place; the arguments follow in order.
    pub arg_locals: Vec<LocalIdx>,
    pub ret_ty: Ty,
    pub locals: BTreeMap<LocalIdx, Ty>,
    /// `debug a => _1;` — local to source name, for readable counterexamples.
    ///
    /// First binding wins, so a scoped alias never renames the parameter it
    /// aliases. Every binding, including the ones this map drops, is kept in
    /// [`Self::debug_bindings`].
    pub local_names: BTreeMap<LocalIdx, String>,
    /// Every `debug` binding in the dump, in the order printed, with `None` for a
    /// binding whose target is not a local at all.
    ///
    /// A scoped binding is how `let k = i;` reaches the dump: `k` is not a local
    /// at all, it is another name for `_2`. `local_names` cannot hold it without
    /// renaming `i`, but the contract language still has to resolve `k`, so the
    /// pair is kept here and [`Self::alias_locals`] decides whether it is usable.
    ///
    /// The target is an `Option` because a name can also be bound to something
    /// that is not a local. `let k = i; let k = 0;` prints *two* bindings for `k`
    /// — `debug k => _2;` and, nested deeper, `debug k => const 0_usize;` — and
    /// only the second is what the body's `a[k]` reads. Recording the constant
    /// binding is what lets `alias_locals` see the shadowing and refuse the name;
    /// dropping it (as keeping only local targets would) leaves the stale `_2`
    /// binding looking like the only one, and a contract's `k` would then be
    /// checked against `i` while the body used the constant.
    pub debug_bindings: Vec<Binding>,
    /// The scope around each scope but the outermost, which is 0.
    pub scopes: BTreeMap<u32, u32>,
    pub blocks: Vec<Block>,
    /// Every local the body *writes* — the destination of an assignment, or of a
    /// call.
    ///
    /// This is what makes a scoped `debug` name safe to resolve as an alias. A
    /// `debug k => _2;` means the compiler aliased `k` to local `_2` — which is
    /// usually an argument, because `let k = i;` of a `Copy` value lowers to no
    /// new local at all. Resolving `k` to the argument's variable is exactly
    /// right *provided* `_2` is never assigned: an assignment to a parameter
    /// (`i = 2`) is a write to `_2`, and the alias no longer holds after it.
    ///
    /// The conservative direction is the only safe one here. A local that is
    /// written anywhere makes the alias unusable, so `alias_locals` withholds it
    /// and the subscript stays a refusal. That loses a proof on a shape like
    /// `mut i` reassigned before the alias; it cannot produce a wrong one.
    pub written: std::collections::BTreeSet<LocalIdx>,
    /// Those that were declared without `mut`. A dump does not say it of an argument.
    pub fixed: std::collections::BTreeSet<LocalIdx>,
    /// The addresses that are only looked through, and only before anything can change where
    /// they lead: rustc takes one out of a `Box` for each statement that reaches into it.
    pub fleeting: std::collections::BTreeSet<LocalIdx>,
    /// The type the dump prints beside each field a statement goes through: `(_1.0: u8)`.
    /// The layouts come from the source, and this is what rustc says of the same fields.
    pub field_types: Vec<(Place, Ty)>,
}

/// The last part of a path, without its arguments.
fn last_name(path: &str) -> &str {
    type_head(split_last(path).1)
}

impl Rvalue {
    /// The operands it reads.
    pub(crate) fn operands(&self) -> Vec<&Operand> {
        match self {
            Rvalue::Use(a) | Rvalue::Unary(_, a) | Rvalue::Cast(a, ..) | Rvalue::Repeat(a, _) => {
                vec![a]
            }
            Rvalue::Binary(_, a, b) | Rvalue::CheckedBinary(_, a, b) => vec![a, b],
            Rvalue::Array(all) | Rvalue::Tuple(all) | Rvalue::Adt(_, all) => all.iter().collect(),
            Rvalue::Ref(_) | Rvalue::Len(_) | Rvalue::Discriminant(_) | Rvalue::Unknown(_) => {
                Vec::new()
            }
        }
    }
}

impl Stmt {
    /// Every place it names, the one it writes first.
    pub(crate) fn places(&self) -> Vec<&Place> {
        let (dest, value) = match self {
            Stmt::Assign(dest, value) => (dest, value),
            Stmt::Assume(cond) => return cond.place().into_iter().collect(),
            Stmt::Nop | Stmt::Dead(_) | Stmt::Unknown(_) => return Vec::new(),
        };
        let of = match value {
            Rvalue::Ref(p) | Rvalue::Len(p) | Rvalue::Discriminant(p) => vec![p],
            value => value.operands().into_iter().filter_map(Operand::place).collect(),
        };
        [dest].into_iter().chain(of).collect()
    }
}

impl Term {
    /// Every place it names, the one it writes first where it writes one.
    pub(crate) fn places(&self) -> Vec<&Place> {
        match self {
            Term::SwitchInt { discr, .. } => discr.place().into_iter().collect(),
            Term::Call { args, callee, dest, .. } => {
                let through = match callee {
                    Callee::Indirect(p) => Some(p),
                    Callee::Name(_) => None,
                };
                let args = args.iter().filter_map(Operand::place);
                [dest].into_iter().chain(through).chain(args).collect()
            }
            Term::Assert { cond, msg_args, .. } => {
                [cond].into_iter().chain(msg_args).filter_map(Operand::place).collect()
            }
            Term::Drop { place, .. } => vec![place],
            Term::Goto(_) | Term::Return | Term::Unreachable | Term::Unknown(_) => Vec::new(),
        }
    }
}

/// How far after it was taken an address is looked for.
const MAX_FLEETING: usize = 64;

impl MirFn {
    /// Whether all that this does is to give back a copy of what its only argument points at.
    pub(crate) fn only_copies_what_it_is_given(&self) -> bool {
        let ([block], [arg]) = (&self.blocks[..], &self.arg_locals[..]) else { return false };
        let mut does = block.stmts.iter().filter(|s| **s != Stmt::Nop);
        let (Some(Stmt::Assign(to, Rvalue::Use(Operand::Copy(from)))), None) =
            (does.next(), does.next())
        else {
            return false;
        };
        let is_ref = matches!(self.ty_of(*arg), Some(Ty::Ref { mutable: false, .. }));
        *to == Place::new(0)
            && from.local == *arg
            && from.proj == [Proj::Deref]
            && is_ref
            && block.term == Term::Return
    }

    /// Whether this is what a tuple struct or a variant is as a function: `Some`, for one.
    pub(crate) fn is_constructor(&self) -> bool {
        let [block] = &self.blocks[..] else { return false };
        let mut does = block.stmts.iter().filter(|s| **s != Stmt::Nop);
        let (Some(Stmt::Assign(to, Rvalue::Adt(name, with))), None) = (does.next(), does.next())
        else {
            return false;
        };
        let is_arg = |(o, arg): (&Operand, &LocalIdx)| match o {
            Operand::Move(p) | Operand::Copy(p) => p.local == *arg && p.proj.is_empty(),
            Operand::Const(_) => false,
        };
        let last = |path: &str| without_arguments(path).rsplit("::").next().map(String::from);
        to.local == 0
            && with.len() == self.arg_locals.len()
            && with.iter().zip(&self.arg_locals).all(is_arg)
            && last(name) == last(&self.name)
    }

    /// Every value that the body reads, but for those that only end up in a message.
    pub(crate) fn operands(&self) -> impl Iterator<Item = &Operand> {
        self.blocks.iter().flat_map(|b| {
            let of = b.stmts.iter().flat_map(|s| match s {
                Stmt::Assign(_, value) => value.operands(),
                Stmt::Assume(cond) => vec![cond],
                _ => Vec::new(),
            });
            let last = match &b.term {
                Term::Call { args, .. } => args.iter().collect(),
                Term::SwitchInt { discr, .. } => vec![discr],
                _ => Vec::new(),
            };
            of.chain(last)
        })
    }

    /// The functions that are called in the body by the name that this one has in its module, as
    /// they are written there.
    pub(crate) fn namesakes(&self, of: &str) -> impl Iterator<Item = &str> {
        self.blocks
            .iter()
            .filter_map(move |b| match &b.term {
                Term::Call { callee: Callee::Name(name), .. } => Some(name.as_str()),
                _ => None,
            })
            .filter(move |name| last_name(name) == last_name(of))
    }

    /// Whether something with the name that a function has in its module is a value in the body.
    pub(crate) fn mentions(&self, of: &str) -> bool {
        self.operands().any(|o| match o {
            Operand::Const(Const::Other(text)) => last_name(text) == last_name(of),
            _ => false,
        })
    }

    /// Whether the body has a raw pointer or asks a `Vec` for its capacity.
    pub(crate) fn minds_buffers(&self) -> bool {
        let raw = |ty: &Ty| matches!(ty, Ty::Ptr { .. }) || ty.label().contains("NonNull<");
        self.locals.values().any(raw)
            || self.blocks.iter().any(|b| match &b.term {
                Term::Call { callee: Callee::Name(name), .. } => name.ends_with("::capacity"),
                _ => false,
            })
    }

    /// Whether the body can make a reference that lives longer than the compiler knows of, or a
    /// copy of a value that has an owner: it looks through a raw pointer or passes one on, makes
    /// something of another type, or takes what is in a `ManuallyDrop` or a `MaybeUninit`.
    pub(crate) fn lets_loose(&self) -> bool {
        let is_raw = |ty: &Ty| matches!(ty, Ty::Ptr { .. }) || ty.label().contains("NonNull<");
        let is_one = |p: &Place| match p.proj.is_empty() {
            true => self.ty_of(p.local).is_some_and(is_raw) && !self.is_of_rustc(p.local),
            false => self.field_types.iter().any(|(at, ty)| at == p && is_raw(ty)),
        };
        let through = |p: &Place| {
            p.proj.contains(&Proj::Deref) && is_one(&Place { local: p.local, proj: Vec::new() })
        };
        let is_made = |s: &Stmt| match s {
            Stmt::Assign(_, Rvalue::Cast(_, ty, kind)) => {
                kind.contains("Transmute") && !is_raw(ty) && Num::of(ty).is_none()
            }
            _ => false,
        };
        self.blocks.iter().any(|b| {
            let mut places = b.stmts.iter().flat_map(Stmt::places).chain(b.term.places());
            let calls = match &b.term {
                Term::Call { callee, args, .. } => {
                    let copies =
                        |name: &str| name.contains("transmute") || Self::makes_a_copy(name);
                    let keeps = matches!(callee, Callee::Name(name) if only_keeps(name));
                    matches!(callee, Callee::Name(name) if copies(name))
                        || !keeps && args.iter().filter_map(Operand::place).any(is_one)
                }
                _ => false,
            };
            calls || places.any(through) || b.stmts.iter().any(is_made)
        })
    }

    /// Whether a function makes a copy of what may not be copied, or drops something in its place,
    /// without a raw pointer.
    fn makes_a_copy(name: &str) -> bool {
        let is_one = |all: &[&str]| all.contains(&last_name(name));
        is_one(&["assume_init_read", "assume_init_drop"])
            || name.contains("ManuallyDrop") && is_one(&["take", "drop"])
    }

    /// Whether a raw pointer is one that rustc makes in safe code: to what a box owns, or to a
    /// slice of which nothing but the length is asked.
    fn is_of_rustc(&self, l: LocalIdx) -> bool {
        let is_inside = |ty: &Ty| {
            let of =
                |name: &str| name.starts_with("ptr::Unique<") || name.starts_with("boxed::BoxRaw<");
            std_path(&ty.label()).is_some_and(of)
        };
        let of_a_box = |p: &Place| {
            let mut of_it = self.field_types.iter().filter(|(at, _)| {
                at.local == p.local && !at.proj.is_empty() && p.proj.starts_with(&at.proj)
            });
            of_it.any(|(_, ty)| is_inside(ty))
        };
        let (mut is_boxed, mut is_measured) = (true, true);
        for b in &self.blocks {
            for s in &b.stmts {
                let Stmt::Assign(dest, value) = s else { continue };
                let all = s.places();
                let is_read = all[1..].iter().any(|p| p.local == l);
                is_measured &= !is_read || matches!(value, Rvalue::Len(_));
                if dest.local == l {
                    is_measured &= dest.proj.is_empty();
                    // `vec![a, b]` writes through the pointer of a box that it just made.
                    is_boxed &= dest.proj.first() == Some(&Proj::Deref)
                        || matches!(all[1..], [of] if of_a_box(of));
                }
            }
            // What is in the box can be dropped or given on, and not the pointer.
            for p in b.term.places().iter().filter(|p| p.local == l) {
                is_boxed &= p.proj.first() == Some(&Proj::Deref);
                is_measured = false;
            }
        }
        l != 0 && !self.arg_locals.contains(&l) && (is_boxed || is_measured)
    }

    /// Whether the body makes a number of an address, or has to do with an atomic that has one in
    /// it.
    pub(crate) fn gives_addresses(&self) -> bool {
        let of_cast = |s: &Stmt| matches!(s, Stmt::Assign(_, Rvalue::Cast(_, _, kind)) if kind.contains("Expose"));
        let of_call = |name: &str| {
            let of_pointers = name.contains("AtomicPtr") || name.contains("*mut");
            name.contains("expose_provenance") || name.contains("Atomic") && of_pointers
        };
        self.blocks.iter().any(|b| {
            b.stmts.iter().any(of_cast)
                || match &b.term {
                    Term::Call { callee: Callee::Name(name), .. } => of_call(name),
                    _ => false,
                }
        })
    }

    /// An item with its signature read and no body yet.
    pub(super) fn new(name: String, ret_ty: Ty) -> MirFn {
        MirFn {
            name,
            arg_locals: Vec::new(),
            locals: BTreeMap::from([(0, ret_ty.clone())]),
            ret_ty,
            local_names: BTreeMap::new(),
            debug_bindings: Vec::new(),
            scopes: BTreeMap::new(),
            blocks: Vec::new(),
            written: std::collections::BTreeSet::new(),
            fixed: std::collections::BTreeSet::new(),
            fleeting: std::collections::BTreeSet::new(),
            field_types: Vec::new(),
        }
    }

    /// Find the [`Self::fleeting`] ones, once the blocks are read.
    pub(super) fn find_fleeting(&mut self) {
        let mut named: BTreeMap<LocalIdx, usize> = BTreeMap::new();
        for b in &self.blocks {
            let places = b.stmts.iter().flat_map(Stmt::places).chain(b.term.places());
            for p in places {
                *named.entry(p.local).or_default() += 1;
            }
        }
        let mut found = std::collections::BTreeSet::new();
        for b in &self.blocks {
            for (i, s) in b.stmts.iter().enumerate() {
                let Stmt::Assign(Place { local, proj }, _) = s else { continue };
                // One that is assigned twice is named once more than what is found.
                let uses = named[local] - 1;
                if proj.is_empty() && self.is_fleeting(*local, uses, b, i + 1) {
                    found.insert(*local);
                }
            }
        }
        self.fleeting = found;
    }

    /// Whether every use of an address comes right after a statement, and only looks through
    /// it. The last one can write, and those before write no more than a number or a pointer
    /// to a local.
    fn is_fleeting<'f>(&'f self, l: LocalIdx, uses: usize, mut b: &'f Block, mut i: usize) -> bool {
        let looked = matches!(self.ty_of(l), Some(Ty::Ptr { .. }))
            || self.ty_of(l).is_some_and(|t| t.label().contains("Box<"));
        let mut left = uses;
        for _ in 0..MAX_FLEETING {
            if left == 0 {
                return looked;
            }
            let Some(s) = b.stmts.get(i) else {
                let (Term::Goto(to) | Term::Assert { target: to, .. }) = &b.term else {
                    return false;
                };
                if b.term.places().iter().any(|p| p.local == l) {
                    return false;
                }
                let Some(next) = self.block(*to) else { return false };
                (b, i) = (next, 0);
                continue;
            };
            i += 1;
            if matches!(s, Stmt::Nop | Stmt::Dead(_)) {
                continue;
            }
            let checks = matches!(s, Stmt::Assign(_, Rvalue::Cast(_, Ty::Ptr { to, .. }, _)) if **to == Ty::Unit);
            for p in s.places().iter().filter(|p| p.local == l) {
                if p.proj.is_empty() && !checks {
                    return false;
                }
                left -= 1;
            }
            let Stmt::Assign(dest, _) = s else { return left == 0 && looked };
            let plain = |t: &Ty| {
                matches!(t, Ty::Bool | Ty::Ref { .. } | Ty::Ptr { .. }) || Num::of(t).is_some()
            };
            if !(dest.proj.is_empty() && self.ty_of(dest.local).is_some_and(plain)) {
                return left == 0 && looked;
            }
        }
        false
    }

    pub fn ty_of(&self, local: LocalIdx) -> Option<&Ty> {
        self.locals.get(&local)
    }

    /// Source name → the *argument* local it is a direct alias of.
    ///
    /// A contract may subscript with a name that is not an argument: `let k = i; a[k]`
    /// gives `k` a local with a copy of `_2`, and prints `debug k => _3;` inside a scope
    /// block. Resolving `k` to `_2` makes the contract name the index that the body reads.
    ///
    /// Five conditions keep that sound, and all are checked here rather than left
    /// to the caller:
    ///
    /// * the name is bound exactly once in the dump. A name bound twice has been
    ///   shadowed, and the later binding is the live one — `let k = i; let k = 0;`
    ///   prints `debug k => _2;` and then `debug k => const 0_usize;`. Resolving
    ///   the name to the earlier `_2` would check a contract about the *constant*
    ///   against the argument, which is a wrong proof rather than a missing one.
    ///   Only the earliest binding is ever a parameter alias, and it is only the
    ///   live one when nothing shadows it, so a repeated name is refused outright.
    /// * the local is an argument, or [has](Self::copied) what an argument has,
    /// * that argument is not in [`Self::written`], so nothing reassigns it between the alias
    ///   and its use,
    /// * the name is not already an argument's own name, so a shadowing `let k =
    ///   i;` cannot silently change what a parameter name means, and
    /// * the name does not alias two different arguments, which is a genuine
    ///   ambiguity and not something to guess at.
    ///
    /// A name that fails any test is simply absent from the map, and the
    /// subscript is refused as an unknown name — the same answer as before, with
    /// no wrong one available.
    pub fn alias_locals(&self) -> BTreeMap<String, LocalIdx> {
        let args: std::collections::BTreeSet<LocalIdx> = self.arg_locals.iter().copied().collect();
        let arg_names: std::collections::BTreeSet<String> =
            self.arg_locals.iter().map(|l| self.name_of(*l)).collect();
        // How many times each name is bound, and whether any of those bindings is
        // to a non-local. A name bound more than once is shadowed; a name bound
        // once to a non-local has no argument to resolve to at all.
        let mut bindings: BTreeMap<&str, usize> = BTreeMap::new();
        for b in &self.debug_bindings {
            *bindings.entry(b.name.as_str()).or_insert(0) += 1;
        }
        let mut out: BTreeMap<String, LocalIdx> = BTreeMap::new();
        for Binding { name, value, .. } in &self.debug_bindings {
            let Some(local) = value.as_ref().and_then(Operand::as_local) else { continue };
            // A shadowed name is refused: the earlier binding is not the live one,
            // and the later binding is not a local, so neither can be resolved.
            if bindings.get(name.as_str()).copied().unwrap_or(0) != 1 {
                continue;
            }
            let Some(local) = self.copied(local).filter(|l| args.contains(l)) else { continue };
            if self.written.contains(&local) {
                continue;
            }
            // An argument's own name is already in `arg_vars`; letting an alias
            // reuse it would change what that name means.
            if arg_names.contains(name) {
                continue;
            }
            match out.get(name) {
                // Two different arguments under one name: no single value to
                // resolve to, so the name is dropped rather than picked.
                Some(prev) if *prev != local => {
                    out.remove(name);
                    continue;
                }
                Some(_) => continue,
                None => {}
            }
            out.insert(name.clone(), local);
        }
        out
    }

    /// Where what a local has was copied from, when it is declared without `mut` and one
    /// statement gives it all that it ever has. The first one of such a chain is not written
    /// to through a reference either, as nothing takes the address of it.
    fn copied(&self, mut local: LocalIdx) -> Option<LocalIdx> {
        let stmts = || self.blocks.iter().flat_map(|b| &b.stmts);
        let calls = || {
            self.blocks.iter().filter_map(|b| match &b.term {
                Term::Call { dest, .. } => Some(dest.local),
                _ => None,
            })
        };
        let mut chain = vec![local];
        while self.fixed.contains(&local) && !self.arg_locals.contains(&local) {
            let mut given = stmts().filter_map(|s| match s {
                Stmt::Assign(to, v) if to.local == local => Some((to, v)),
                _ => None,
            });
            let (Some((to, Rvalue::Use(from))), None) = (given.next(), given.next()) else {
                return None;
            };
            local = from.as_local().filter(|l| to.proj.is_empty() && !chain.contains(l))?;
            chain.push(local);
        }
        let lent = stmts().any(|s| {
            let Stmt::Assign(_, Rvalue::Ref(p)) = s else { return false };
            p.local == local && chain.len() > 1 && !p.proj.contains(&Proj::Deref)
        });
        (!lent && !calls().any(|l| chain.contains(&l))).then_some(local)
    }

    /// A scope and those around it, innermost first.
    pub fn scopes_around(&self, scope: u32) -> Vec<u32> {
        let mut out = vec![scope];
        while let Some(&around) = self.scopes.get(&out[out.len() - 1]) {
            if out.contains(&around) {
                break;
            }
            out.push(around);
        }
        out
    }

    pub fn block(&self, id: usize) -> Option<&Block> {
        self.blocks.iter().find(|b| b.id == id)
    }

    /// `a`, or `_1` when the local has no debug name.
    pub fn name_of(&self, local: LocalIdx) -> String {
        self.local_names.get(&local).cloned().unwrap_or_else(|| format!("_{local}"))
    }
}

/// A `const` item, or a promoted constant, as the dump defines it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstItem {
    /// `const K: u8 = const 7_u8;` — rustc already evaluated it.
    Value(Const),
    /// `const K: u8 = { … }` — the body that computes it. The executor runs it, the
    /// way rustc's own const evaluation does; this reader does not fold it.
    Body(Box<MirFn>),
}

/// A `const` item or a promoted constant, under the name the dump gives it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstDef {
    pub name: String,
    pub item: ConstItem,
}

/// Every function and constant found in one MIR dump.
///
/// The names are the dump's. Which item of the crate each one is takes the source to
/// say, and is worked out where the two are joined.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MirProgram {
    pub fns: Vec<MirFn>,
    pub consts: Vec<ConstDef>,
    /// Each `static`, under the name the dump gives it.
    pub statics: Vec<ConstDef>,
    /// Which `static` an address is of, by the name that it has in a constant: `alloc1`.
    /// `None` when there are two.
    pub addresses: BTreeMap<String, Option<String>>,
    /// The files that the statements are from.
    pub files: Vec<String>,
    /// The first line of each function and constant that could not be read.
    pub unread: Vec<String>,
    /// Whether every path is printed whole, and not only the end of it that no other item has.
    pub whole: bool,
    /// Where the functions of other crates begin, when theirs are behind those of the first.
    pub others_from: Option<usize>,
}

impl MirProgram {
    /// A constant of the crate that is printed like a number is: `u8::MAX`, for 255 and for the
    /// `MAX` of a module `u8`.
    pub(crate) fn like_a_number(&self) -> Option<&str> {
        let names = self.consts.iter().map(|c| c.name.as_str());
        names.into_iter().find(|name| printed_bound(name).is_some())
    }

    /// The body of the `static` that a constant is the address of: `{alloc1: &T}`, or
    /// `<static(DefId(0:6 ~ name[e670]::PATH))>` where rustc has put it in another place.
    ///
    /// A `static mut` has none: anything may be in it.
    pub(crate) fn static_at(&self, constant: &str) -> Option<&MirFn> {
        let (item, ty) = match constant.strip_prefix("<static(DefId(0:") {
            Some(rest) => {
                let path = rest.strip_suffix("))>")?.split_once("]::")?.1;
                (self.static_with_path(path)?, None)
            }
            None => {
                let inner = constant.strip_prefix('{')?.strip_suffix('}')?;
                let (address, ty) = inner.split_once(": ")?;
                let name = self.addresses.get(address)?.as_deref()?;
                let mut hits = self.statics.iter().filter(|s| s.name == name);
                (hits.next().filter(|_| hits.next().is_none())?, Some(Ty::parse(ty)))
            }
        };
        let ConstItem::Body(f) = &item.item else { return None };
        let to = Ty::Ref { to: Box::new(f.ret_ty.clone()), mutable: false };
        ty.is_none_or(|ty| ty == to).then_some(&**f)
    }

    /// The `static` that is at a path in the crate.
    ///
    /// The item is printed under the end of its path, from the last name in it on that there
    /// is only one of. So another one can be printed under an end of this path only where that
    /// name is of a function as well as of a module.
    pub(crate) fn static_with_path(&self, path: &str) -> Option<&ConstDef> {
        // An `impl` is printed by where it is in the source, or it has been given its number.
        if path.contains("impl#") {
            let mut same = self.statics.iter().filter(|s| s.name == path);
            return same.next().filter(|_| same.next().is_none());
        }
        let is = |s: &&ConstDef| s.name == path || !self.whole && is_path_suffix(path, &s.name);
        let hits: Vec<_> = self.statics.iter().filter(is).collect();
        let longest = hits.iter().map(|s| s.name.len()).max()?;
        let mut found = hits.iter().filter(|s| s.name.len() == longest);
        let first = found.next().filter(|_| found.next().is_none())?;
        let (parents, _) = path.rsplit_once("::").unwrap_or_default();
        let of_a_fn = |name: &str| self.fns.iter().any(|f| tail(&f.name) == name);
        (hits.len() == 1 || !parents.split("::").any(of_a_fn)).then_some(*first)
    }

    /// The function printed as `name`, or the only one whose last segment is `name`.
    pub fn get(&self, name: &str) -> Option<&MirFn> {
        if let Some(f) = self.fns.iter().find(|f| f.name == name) {
            return Some(f);
        }
        let mut hits = self.fns.iter().filter(|f| f.name.rsplit("::").next() == Some(name));
        let first = hits.next()?;
        hits.next().is_none().then_some(first)
    }
}

/// Whether a function is one of the library that only compares a raw pointer that it is given, or
/// puts it into a table of them, and never looks through it. None of these is `unsafe`.
fn only_keeps(name: &str) -> bool {
    const TABLES: [&str; 8] = [
        "collections::HashMap",
        "collections::HashSet",
        "collections::BTreeMap",
        "collections::BTreeSet",
        "collections::hash_map::HashMap",
        "collections::hash_set::HashSet",
        "collections::btree_map::BTreeMap",
        "collections::btree_set::BTreeSet",
    ];
    const METHODS: [&str; 2] = ["entry", "insert"];
    let path = without_arguments(name);
    let Some(path) = std_path(&path) else { return false };
    matches!(path, "ptr::eq" | "ptr::addr_eq")
        || path
            .rsplit_once("::")
            .is_some_and(|(of, f)| TABLES.contains(&of) && METHODS.contains(&f))
}
