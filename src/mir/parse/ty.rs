//! Types, as a dump prints them.

use crate::mir::parse::path::substitute_text;
use crate::mir::parse::text::split_top_level;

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

    /// The type itself.
    pub fn ty(self) -> Ty {
        match self {
            Int::U8 => Ty::U8,
            Int::U16 => Ty::U16,
            Int::U32 => Ty::U32,
            Int::U64 => Ty::U64,
            Int::Usize => Ty::Usize,
            Int::I8 => Ty::I8,
            Int::I16 => Ty::I16,
            Int::I32 => Ty::I32,
            Int::I64 => Ty::I64,
            Int::Isize => Ty::Isize,
            Int::Char => Ty::Char,
        }
    }

    /// The integer type of the same width whose numbers have a sign, or have none.
    pub(crate) fn with_sign(self, signed: bool) -> Int {
        match (self, signed) {
            (Int::U8 | Int::I8, true) => Int::I8,
            (Int::U8 | Int::I8, false) => Int::U8,
            (Int::U16 | Int::I16, true) => Int::I16,
            (Int::U16 | Int::I16, false) => Int::U16,
            (Int::U32 | Int::I32, true) => Int::I32,
            (Int::U32 | Int::I32, false) => Int::U32,
            (Int::U64 | Int::I64, true) => Int::I64,
            (Int::U64 | Int::I64, false) => Int::U64,
            (Int::Usize | Int::Isize, true) => Int::Isize,
            (Int::Usize | Int::Isize, false) => Int::Usize,
            (Int::Char, _) => Int::Char,
        }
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

    pub(crate) fn min(self) -> i128 {
        if self.is_signed() { -(1i128 << (self.width() - 1)) } else { 0 }
    }

    pub(crate) fn max(self) -> i128 {
        self.min() + (1i128 << self.width()) - 1
    }

    /// `v as` this type, from an integer of any other.
    pub(crate) fn wrap(self, v: i128) -> i128 {
        let low = v & ((1i128 << self.width()) - 1);
        if low > self.max() { low - (1i128 << self.width()) } else { low }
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

    /// The type as rustc prints it.
    pub(crate) fn label(&self) -> String {
        if let Some(int) = Int::of(self) {
            return int.name().to_string();
        }
        match self {
            Ty::Bool => "bool".into(),
            Ty::U128 => "u128".into(),
            Ty::I128 => "i128".into(),
            Ty::Unit => "()".into(),
            Ty::Never => "!".into(),
            Ty::Ref { to, mutable: true } => format!("&mut {}", to.label()),
            Ty::Ref { to, mutable: false } => format!("&{}", to.label()),
            Ty::Ptr(to) => format!("*mut {}", to.label()),
            Ty::Tuple(ts) => {
                let parts: Vec<String> = ts.iter().map(Ty::label).collect();
                match parts.as_slice() {
                    [one] => format!("({one},)"),
                    _ => format!("({})", parts.join(", ")),
                }
            }
            Ty::Array(inner, n) => format!("[{}; {n}]", inner.label()),
            Ty::Slice(inner) => format!("[{}]", inner.label()),
            Ty::Other(s) => s.clone(),
            _ => unreachable!("every integer type is an `Int`"),
        }
    }

    /// The type with each parameter it names replaced by what `known` says it is.
    pub(crate) fn substitute(&self, known: &dyn Fn(&str) -> Option<Ty>) -> Ty {
        match self {
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.substitute(known)).collect()),
            Ty::Array(t, n) => Ty::Array(Box::new(t.substitute(known)), *n),
            Ty::Slice(t) => Ty::Slice(Box::new(t.substitute(known))),
            Ty::Ref { to, mutable } => {
                Ty::Ref { to: Box::new(to.substitute(known)), mutable: *mutable }
            }
            Ty::Ptr(t) => Ty::Ptr(Box::new(t.substitute(known))),
            Ty::Other(name) => match known(name) {
                Some(ty) => ty,
                None => Ty::parse(&substitute_text(name, known)),
            },
            other => other.clone(),
        }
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
