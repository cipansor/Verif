//! The IR a dump is read into: types, places, statements, terminators, functions.

use crate::mir::parse::text::split_top_level;
use std::collections::BTreeMap;

/// A local variable slot, `_0`, `_1`, …
pub type LocalIdx = u32;

/// A bit-vector (or boolean) type, as far as this frontend models it.
///
/// Anything not listed becomes [`Ty::Other`], and an operation on `Ty::Other`
/// makes the path unknown rather than being guessed at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    /// `char`, modelled as a 32-bit unsigned value.
    ///
    /// A `char` is a Unicode scalar value (`0..=0x10FFFF`, surrogates excluded),
    /// but the engine holds it at its 32-bit width and leaves the range
    /// unconstrained. That is an *over*-approximation of the input domain, which is
    /// the sound direction: a contract proved for every 32-bit value holds for
    /// every `char`, so the ASCII predicates (which compare the full width against
    /// byte ranges) are exact, and a magnitude contract may be refuted with a
    /// counterexample that is not a valid `char` -- a lost proof, never a false
    /// one.
    Char,
    /// A tuple, e.g. `(u32, bool)` from an overflowing add.
    Tuple(Vec<Ty>),
    /// A fixed-size array, e.g. `[u32; 3]`.
    Array(Box<Ty>, u64),
    /// A slice, e.g. `[u32]` — the referent of a `&[u32]`. Its *length* is not
    /// part of the type (that is the whole point of a slice), so it is a symbolic
    /// input rather than a constant. An array's length, by contrast, is in its type.
    Slice(Box<Ty>),
    Unit,
    /// `&T` or `&mut T`.
    Ref {
        to: Box<Ty>,
        mutable: bool,
    },
    /// `*const T` or `*mut T`.
    Ptr(Box<Ty>),
    /// `!`
    Never,
    /// Anything else, by its printed path: a struct, an enum, a closure, a type
    /// parameter. What it stands for is the executor's `Layouts` to say.
    Other(String),
}

/// The integer types and `char`: everything whose value is one machine word.
///
/// The type travels with every modelled word, because two words of one bit pattern
/// ask different questions depending on it: `-1 < 1` read signed and unsigned,
/// `as` widening by sign or by zero, and `usize == u64`, which does not compile at
/// all although both are 64 bits here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Int {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
    Char,
}

impl Int {
    /// The integer type `ty` is, or `None` when a word cannot hold it.
    pub fn of(ty: &Ty) -> Option<Int> {
        Some(match ty {
            Ty::U8 => Int::U8,
            Ty::U16 => Int::U16,
            Ty::U32 => Int::U32,
            Ty::U64 => Int::U64,
            Ty::Usize => Int::Usize,
            Ty::I8 => Int::I8,
            Ty::I16 => Int::I16,
            Ty::I32 => Int::I32,
            Ty::I64 => Int::I64,
            Ty::Isize => Int::Isize,
            Ty::Char => Int::Char,
            _ => return None,
        })
    }

    pub fn width(self) -> u8 {
        match self {
            Int::U8 | Int::I8 => 8,
            Int::U16 | Int::I16 => 16,
            Int::U32 | Int::I32 | Int::Char => 32,
            Int::U64 | Int::I64 => 64,
            Int::Usize | Int::Isize => USIZE_WIDTH,
        }
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Int::I8 | Int::I16 | Int::I32 | Int::I64 | Int::Isize)
    }

    pub fn name(self) -> &'static str {
        match self {
            Int::U8 => "u8",
            Int::U16 => "u16",
            Int::U32 => "u32",
            Int::U64 => "u64",
            Int::Usize => "usize",
            Int::I8 => "i8",
            Int::I16 => "i16",
            Int::I32 => "i32",
            Int::I64 => "i64",
            Int::Isize => "isize",
            Int::Char => "char",
        }
    }
}

/// The width `usize`/`isize` are modelled at, and so the width of a slice's
/// length and its indices. This tool's own host target is 64-bit; a slice length
/// is only ever compared against indices of the same width, so one constant keeps
/// the two in step.
pub const USIZE_WIDTH: u8 = 64;

impl Ty {
    /// Bit width, when the type is a bit-vector or boolean.
    pub fn width(&self) -> Option<u8> {
        Some(match self {
            Ty::Bool => 1,
            Ty::Char => 32,
            Ty::U8 => 8,
            Ty::U16 => 16,
            Ty::U32 => 32,
            Ty::U64 | Ty::Usize => USIZE_WIDTH,
            Ty::U128 => 128,
            Ty::I8 => 8,
            Ty::I16 => 16,
            Ty::I32 => 32,
            Ty::I64 | Ty::Isize => USIZE_WIDTH,
            Ty::I128 => 128,
            _ => return None,
        })
    }

    /// True when this type is, or contains, one the 64-bit engine cannot
    /// represent — today only `u128`/`i128`.
    ///
    /// Separate from `width()` on purpose. `width()` still reports 128, because
    /// the *constant reader* needs that number to compute `u128::MAX` and the
    /// two's-complement pattern of a negative literal; refusing the width there
    /// would turn a readable constant into `Other`. What must not happen is that a
    /// 128-bit *local* reaches a width-taking constructor, and this predicate is
    /// the one place that is decided. Descends into aggregates because a
    /// `[u128; 4]` argument is bound field by field, and it is the leaf that
    /// panics.
    pub fn has_unrepresentable_leaf(&self) -> bool {
        match self {
            Ty::U128 | Ty::I128 => true,
            Ty::Tuple(xs) => xs.iter().any(Ty::has_unrepresentable_leaf),
            Ty::Array(inner, _) | Ty::Slice(inner) => inner.has_unrepresentable_leaf(),
            Ty::Ref { to, .. } | Ty::Ptr(to) => to.has_unrepresentable_leaf(),
            _ => false,
        }
    }

    /// True for the signed integers, whose comparisons differ from the unsigned ones.
    pub fn is_signed(&self) -> bool {
        matches!(self, Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::I128 | Ty::Isize)
    }

    /// The type a reference points at, or the type itself when it is not one.
    pub fn referent(&self) -> &Ty {
        match self {
            Ty::Ref { to, .. } => to,
            other => other,
        }
    }

    /// True for `&T` and `&mut T`.
    pub fn is_ref(&self) -> bool {
        matches!(self, Ty::Ref { .. })
    }

    /// Parse a printed type. `usize`/`isize` are modelled at 64 bits, which is
    /// what this tool's own host target uses.
    pub fn parse(s: &str) -> Ty {
        let s = s.trim();
        // A leading *lifetime* is not part of a type's shape: `&'a [u8]` and `&[u8]`
        // are the same reference. Leaving it in front of the referent made the type
        // `Other("'a [u8]")` -- no width, not a slice, no length -- so a struct field
        // written with an explicit lifetime was unseeded and every read of it was
        // `Unknown`. `serde_json`'s `SliceRead { slice: &'a [u8], index: usize }` is
        // exactly this shape, and it is the crate's reader: `if self.index <
        // self.slice.len()` reported "unmodelled switch discriminant" in 86 functions.
        if let Some(rest) = strip_lifetime(s) {
            return Ty::parse(rest);
        }
        match s {
            "bool" => return Ty::Bool,
            "char" => return Ty::Char,
            "u8" => return Ty::U8,
            "u16" => return Ty::U16,
            "u32" => return Ty::U32,
            "u64" => return Ty::U64,
            "u128" => return Ty::U128,
            "usize" => return Ty::Usize,
            "i8" => return Ty::I8,
            "i16" => return Ty::I16,
            "i32" => return Ty::I32,
            "i64" => return Ty::I64,
            "i128" => return Ty::I128,
            "isize" => return Ty::Isize,
            "()" => return Ty::Unit,
            "!" => return Ty::Never,
            _ => {}
        }
        if let Some(inner) = s.strip_prefix('&') {
            let inner = strip_lifetime(inner.trim_start()).unwrap_or(inner).trim_start();
            let (to, mutable) = match inner.strip_prefix("mut ") {
                Some(rest) => (rest, true),
                None => (inner, false),
            };
            return Ty::Ref { to: Box::new(Ty::parse(to)), mutable };
        }
        if let Some(to) = s.strip_prefix("*const ").or_else(|| s.strip_prefix("*mut ")) {
            return Ty::Ptr(Box::new(Ty::parse(to)));
        }
        if s.starts_with('(') && s.ends_with(')') {
            let inner = &s[1..s.len() - 1];
            let parts = split_top_level(inner, ',');
            // `(T)` is a parenthesised type; `(T,)` is a one-element tuple.
            return match parts.as_slice() {
                [] => Ty::Unit,
                [one] if !inner.trim_end().ends_with(',') => Ty::parse(one),
                _ => Ty::Tuple(parts.iter().map(|t| Ty::parse(t)).collect()),
            };
        }
        if s.starts_with('[') && s.ends_with(']') {
            let inner = &s[1..s.len() - 1];
            let parts = split_top_level(inner, ';');
            if parts.len() == 2 {
                // A length that is not a literal (`[u8; N]`) is not a length this
                // reader knows, and `0` would be a wrong one.
                return match parts[1].trim().trim_end_matches("_usize").parse::<u64>() {
                    Ok(n) => Ty::Array(Box::new(Ty::parse(&parts[0])), n),
                    Err(_) => Ty::Other(s.to_string()),
                };
            }
            return Ty::Slice(Box::new(Ty::parse(inner)));
        }
        Ty::Other(s.to_string())
    }
}

/// The rest of `s` when it begins with a lifetime (`'a`, `'static`, `'_`).
///
/// A lifetime is a name and nothing else, so the rest is what follows it once the
/// name and the whitespace after it are gone. `'_` and `'static` are lifetimes too,
/// and `'a mut T` keeps its `mut`, which [`Ty::parse`] reads.
fn strip_lifetime(s: &str) -> Option<&str> {
    let rest = s.strip_prefix('\'')?;
    let end = rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(rest.len());
    // `'a[0]` is not a lifetime in a type position; require a separator so a
    // future shape is left alone rather than mis-split.
    let after = &rest[end..];
    if !after.is_empty() && !after.starts_with(char::is_whitespace) {
        return None;
    }
    Some(after.trim_start())
}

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
    Repeat(Operand, u64),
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
    /// `StorageLive` / `StorageDead` / `Nop` — no semantic effect here.
    Nop,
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

/// A basic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub id: usize,
    pub stmts: Vec<Stmt>,
    pub term: Term,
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
    pub debug_bindings: Vec<(String, Option<LocalIdx>)>,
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
    /// The `(line, column)` of the `impl` keyword when this function is a method,
    /// read from its definition name `<impl at FILE:L:C: L:C>::m`. `None` for a
    /// free function. The owner type is not in the dump; it is looked up from
    /// [`MirProgram::impl_owners`] by this location.
    pub impl_loc: Option<(usize, usize)>,
    /// The same `impl` location, translated to the *snapshot* line the source
    /// scanner keys its maps by (the crate's files concatenated, modules inlined).
    /// For a single-file crate the two are equal; for `mod a;` they differ.
    pub impl_snap: Option<(usize, usize)>,
}

impl MirFn {
    /// An item with its signature read and no body yet.
    pub(super) fn new(name: String, ret_ty: Ty) -> MirFn {
        MirFn {
            name,
            arg_locals: Vec::new(),
            locals: BTreeMap::from([(0, ret_ty.clone())]),
            ret_ty,
            local_names: BTreeMap::new(),
            debug_bindings: Vec::new(),
            blocks: Vec::new(),
            written: std::collections::BTreeSet::new(),
            impl_loc: None,
            impl_snap: None,
        }
    }

    pub fn ty_of(&self, local: LocalIdx) -> Option<&Ty> {
        self.locals.get(&local)
    }

    /// The first type in this function the bit-level engine cannot represent, if
    /// any.
    ///
    /// The engine is 64-bit; `u128`/`i128` are wider, and every constructor that
    /// takes a width (`smt::var`, `truncate`, …) asserts `1..=64`. A 128-bit type
    /// therefore cannot be modelled at all, and the honest answer is to refuse the
    /// whole function rather than model part of it. Refusing at this one place is
    /// what keeps the refusal *whole*: `arg_vars`, the argument seeding in `exec`
    /// and the loop havoc each consult a type's width, and a 128-bit local would
    /// otherwise be a panic in whichever of them ran first. A panic is not a
    /// refusal — it takes the run down and reports nothing — so the guard has to
    /// come before any of them.
    ///
    /// The check descends into aggregates, because a `[u128; 4]` or a `(u128, u8)`
    /// argument is bound field by field and each field's width is consulted
    /// separately — so the 128-bit leaf is what panics, not the aggregate.
    pub fn first_unrepresentable_type(&self) -> Option<&Ty> {
        if self.ret_ty.has_unrepresentable_leaf() {
            return Some(&self.ret_ty);
        }
        self.arg_locals
            .iter()
            .filter_map(|&l| self.ty_of(l))
            .chain(self.locals.values())
            .find(|t| t.has_unrepresentable_leaf())
    }

    /// Source name → the *argument* local it is a direct alias of.
    ///
    /// A contract may subscript with a name that is not an argument —
    /// `let k = i; a[k]` prints `debug k => _2;` inside a scope block, with no
    /// local of its own. The body's `a[k]` is `_1[_2]`, so the index really is
    /// the argument; only the *contract text* has `k`. Resolving `k` to `_2`
    /// therefore makes the contract name the same index the body reads, which is
    /// the whole point.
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
    /// * the aliased local is an argument (never a temporary),
    /// * it is not in [`Self::written`], so nothing reassigns it between the alias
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
        for (name, _) in &self.debug_bindings {
            *bindings.entry(name.as_str()).or_insert(0) += 1;
        }
        let mut out: BTreeMap<String, LocalIdx> = BTreeMap::new();
        for (name, local) in &self.debug_bindings {
            let Some(local) = local else { continue };
            // A shadowed name is refused: the earlier binding is not the live one,
            // and the later binding is not a local, so neither can be resolved.
            if bindings.get(name.as_str()).copied().unwrap_or(0) != 1 {
                continue;
            }
            if !args.contains(local) || self.written.contains(local) {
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
                Some(prev) if prev != local => {
                    out.remove(name);
                    continue;
                }
                Some(_) => continue,
                None => {}
            }
            out.insert(name.clone(), *local);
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

/// Every function and constant found in one MIR dump.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MirProgram {
    pub fns: Vec<MirFn>,
    /// `const` items and promoted constants, keyed by the path a use site prints
    /// (`LIMIT`, `m::LIMIT`, `f::promoted[0]`).
    pub consts: BTreeMap<String, ConstItem>,
    /// Constant names two different definitions print. Neither can be told from the
    /// other at a use site, so a use of one is refused.
    pub ambiguous_consts: std::collections::BTreeSet<String>,
}

impl MirProgram {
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
