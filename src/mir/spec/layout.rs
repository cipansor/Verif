//! Struct and enum layouts read from the source: field order and discriminants.

use crate::mir::parse::{Ty, skip_literal_or_comment, split_top_level};
use crate::mir::spec::attrs::{CfgSet, leading_cfg_preds, split_leading_attrs};
use crate::mir::spec::lexer::{strip_comments, strip_line_comment};
use crate::smt;
use crate::smt::{Pred, Var};
use std::collections::BTreeMap;

/// An enum's variants, in declaration order.
///
/// The *discriminant* is stored per variant, not taken from the vector position.
/// rustc numbers variants by declaration order *unless* the source gives an
/// explicit value (`B = 3`), and then a later variant's discriminant is neither
/// its position nor its predecessor's value. A reader numbering by position puts
/// a contract naming `E::C` on the wrong tag, and -- because the `match` arm
/// constants come from rustc, not from this reader -- the contract and the arm
/// then disagree about which variant a value is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EnumDef {
    /// `(name, payload types, discriminant)` per variant, in declaration order.
    /// A unit variant has an empty payload; a struct variant records no payload
    /// types, so a contract naming one of its fields is refused rather than bound
    /// to the wrong thing.
    pub variants: Vec<(String, Vec<Ty>, u64)>,
}

impl EnumDef {
    /// The discriminant for `name`, or `None` if the enum has no such variant.
    pub fn index_of(&self, name: &str) -> Option<u64> {
        self.variants.iter().find(|(n, _, _)| n == name).map(|(_, _, d)| *d)
    }

    /// The width that can hold every discriminant, and no more.
    ///
    /// A tag's domain is the set of discriminants, so the width is the largest
    /// one's. Taking the variant *count*'s width instead is only the same thing
    /// when the discriminants are `0..count`, which an explicit discriminant
    /// breaks: `A, B = 3, C` needs three bits for the tag `4`, not the two bits a
    /// count of three would give.
    pub fn tag_width(&self) -> u8 {
        let max = self.variants.iter().map(|(_, _, d)| *d).max().unwrap_or(0);
        (64 - max.leading_zeros()).max(1) as u8
    }

    /// The predicate that a value of this enum's tag is one of its variants.
    ///
    /// This is what the run may *assume* about a symbolic tag, and it has to be
    /// exact rather than a count. `tag < arity` is a fact about the type only when
    /// the discriminants are consecutive from zero; with `A, B = 3, C` the real
    /// tags are `0`, `3` and `4`, and `tag < 3` would exclude `4` -- excluding a
    /// value the type admits. An assumed bound that is *false* for a real input is
    /// the unsound direction: it can make a proof vacuous. The disjunction of
    /// equalities is exact for any numbering.
    pub fn tag_bound(&self, tag: Var) -> Pred {
        let mut acc: Option<Pred> = None;
        for (_, _, d) in &self.variants {
            let p = smt::eq_const(tag, *d);
            acc = Some(match acc {
                None => p,
                Some(prev) => smt::or(prev, p),
            });
        }
        acc.unwrap_or_else(|| smt::truth(false))
    }
}

/// A struct's fields, in declaration order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StructDef {
    /// `(name, type)` for each field. The index in this vector *is* the MIR field
    /// index, because a struct without `repr(transparent)`/reordering has its
    /// fields in declaration order and rustc prints `.0` for the first one.
    pub fields: Vec<(String, Ty)>,
    /// The struct's declared type parameters (`C<Op>` -> `["Op"]`).
    ///
    /// A field typed by a parameter (`op: Op`) names *whatever the caller
    /// instantiated*, not the module item that shares the spelling. Seeding it from
    /// a same-named enum would assume that enum's discriminants as the tag domain,
    /// which can exclude a real match arm -- a false proof. The parameter is
    /// recorded so the seed can be refused instead.
    /// `None` when the head could not be read unambiguously (a comment between the
    /// name and its generic list, or an unbalanced `<`), which makes the *safe*
    /// answer the default: a `None` refuses every enum tag seed for this struct
    /// rather than risk assuming a same-named enum's discriminants.
    pub params: Option<Vec<String>>,
    /// The module-qualified path this layout was filed under (`a::C`).
    ///
    /// A field's type is stored as the *source* spelled it (`op: Op`), and rustc
    /// prints the argument's type by its shortest unique path (`C`, not `a::C`), so
    /// neither spelling says which module's `Op` the field means. The declaration's
    /// own path does: `a::C` looks for `a::Op` first. Without it a crate-root `Op`
    /// answered for a module's field and the tag domain excluded real arms.
    pub key: String,
}

impl StructDef {
    /// The field index for `name`, or `None` if the struct has no such field.
    pub fn index_of(&self, name: &str) -> Option<u32> {
        self.fields.iter().position(|(n, _)| n == name).map(|i| i as u32)
    }
}

/// The parsed head of a `struct` declaration.
///
/// Two shapes are recognised, and they are distinct because they carry their
/// fields differently. A *named-field* struct (`pub struct C { lo: u8 }`) may
/// close on its head line or need a cursor to collect the body; that is the
/// `closed_inline` flag, which keeps an open cursor from swallowing every
/// following line as a field and silently dropping the functions after it.
/// A *tuple* struct (`pub struct P(pub u8, pub u8);`) carries its fields in the
/// head itself, numbered by position, and needs no cursor.
///
/// A unit struct is neither: it has no fields to project, so it is recorded as a
/// *zero-field* layout. That is what lets a `Drop` on a unit struct run (the
/// field-glue check finds no fields rather than refusing the type as an unknown
/// container), while a contract naming `.0` on it is still an "unknown field"
/// refusal, because the layout has no field 0.
#[derive(Debug)]
pub(super) enum StructHead {
    Named {
        name: String,
        closed_inline: bool,
        /// Char index of the body's `{` in the trimmed head line (`t`), so the caller
        /// reads the fields from the *real* body rather than from the first `{` it
        /// finds -- which a comment could supply.
        open: usize,
    },
    Tuple {
        name: String,
        fields: Vec<(String, String)>,
    },
    /// A unit struct: `struct Guard;` — a layout with no fields.
    Unit {
        name: String,
    },
}

/// The struct layout for a type name, qualified-first.
///
/// Shared by [`Specs::struct_of`] and the drop-glue check, so the two cannot
/// disagree about which layout a type name names. See `Specs::struct_of` for the
/// lookup order and why the bare fallback is safe.
pub(crate) fn struct_lookup<'a>(
    structs: &'a BTreeMap<String, StructDef>,
    name: &str,
) -> Option<&'a StructDef> {
    if let Some(def) = structs.get(name) {
        return Some(def);
    }
    let no_generics = name.split('<').next().unwrap_or(name);
    if let Some(def) = structs.get(no_generics) {
        return Some(def);
    }
    // A **qualified** name may not fall back to a bare layout. The bare key is
    // only ever back-inserted for a name that is unique crate-wide, so it is
    // sound *as an answer to a bare query* -- the dump prints a name bare exactly
    // when rustc could shorten it that far. A qualified query (`m::Outer`) means
    // rustc could **not** shorten it, so at least two types share that tail, and
    // the bare key is then some *other* type's layout. Falling back would read it
    // and prove a contract about the wrong fields.
    //
    // Measured, and it was a false proof: `pub struct Outer { lo, hi }` at the
    // crate root plus `pub mod m { pub struct Outer { hi, lo } }` -- a one-line
    // module, whose inline struct the line-oriented scanner never sees. The query
    // is `m::Outer` (qualified, because the bare name is ambiguous), the only
    // layout is the crate-root one, and both `requires: o.hi == 5; ensures: ret ==
    // 5` on a body returning `o.lo` and its mirror were **verified** -- the two
    // fields were the same variable. Rustc's own execution gives `ret = 7` for
    // `{ hi: 5, lo: 7 }`. A miss here is a refusal, which the caller reports.
    if no_generics.contains("::") {
        return None;
    }
    structs.get(no_generics)
}

pub(super) fn struct_type_params(line: &str) -> Option<Vec<String>> {
    let t = line.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim();
    let Some(rest) = t.strip_prefix("struct ") else { return Some(Vec::new()) };
    let name_end = rest
        .find(|c: char| c == '{' || c == '(' || c == '<' || c == ';' || c.is_whitespace())
        .unwrap_or(rest.len());
    // Only a `<` that *immediately* follows the struct's own name declares its
    // parameters. Searching the whole line for the first `<` found the one inside a
    // *field* type instead -- `struct C { op: Op, marker: PhantomData<Op> }` declared
    // a parameter `Op`, so the concrete `op: Op` field lost its tag and the match on
    // it went undecided.
    let mut after = rest[name_end..].trim_start();
    // A comment between the name and the list hides whether there *is* a list, and
    // guessing "no parameters" would let a parameter-typed field borrow a
    // same-named enum's tag domain -- the false proof this reader exists to avoid.
    // So the answer is "unknown", which refuses the seed.
    while after.starts_with("/*") || after.starts_with("//") {
        let end = after.find("*/")?;
        after = after[end + 2..].trim_start();
    }
    let Some(list) = after.strip_prefix('<') else { return Some(Vec::new()) };
    // The matching `>`, with depth, so a nested bound cannot end the list early.
    let mut depth = 0i32;
    let mut end = None;
    for (i, c) in list.char_indices() {
        match c {
            '<' => depth += 1,
            '>' if depth == 0 => {
                end = Some(i);
                break;
            }
            '>' => depth -= 1,
            _ => {}
        }
    }
    let end = end?;
    // Split at *top-level* commas, so `T: Into<A, B>` stays one parameter.
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in list[..end].chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            ',' if depth == 0 => {
                out.push(std::mem::take(&mut cur));
            }
            _ => cur.push(c),
        }
    }
    out.push(cur);
    Some(
        out.into_iter()
            .filter(|p| p.split_whitespace().next() != Some("const"))
            .filter_map(|p| {
                let head = p.split(':').next()?.trim();
                let name = head.split_whitespace().last()?;
                (!name.is_empty() && !name.starts_with('\'')).then(|| name.to_string())
            })
            .collect(),
    )
}

/// Where a `struct` head's body begins, and which form it is.
///
/// The body is searched for *after* the name's generic list and past any `where`
/// clause, because a paren in either belongs to a bound -- `struct W<T: Fn(u8,
/// u8)>(T, u8)` has a paren inside `<...>`, and `struct S<T> where T: Fn(u8) { .. }`
/// has one in the clause. Reading either as a tuple body gave the struct the wrong
/// field list, and a field *type* at an index decides that field's width and sign,
/// so a wrong list is a wrong value rather than a missing one.
/// Where a `struct` head's body begins, and which form it is.
///
/// A little lexer rather than a `find`: the body must be located *after* the name's
/// generic list and past any `where` clause, and none of the following is code --
/// a comment (which nests), a string literal (`b"//"` is data, not a comment), or
/// the `>` of a `->` (a token, not a bracket). Each of those, read as code, gave the
/// struct the wrong body: a comment's `;` made a unit struct, an arrow's `>` ended
/// the generic list early, and a comment's `{` started a bogus inline body. A wrong
/// field list hides a panicking field destructor, so the function that panics on
/// drop verifies.
fn struct_body_at(rest: &str, name_end: usize) -> Option<(char, usize)> {
    let b: Vec<char> = rest.chars().collect();
    let mut i = name_end;
    let mut depth = 0i32;
    let mut in_where = false;
    while i < b.len() {
        if b[i].is_whitespace() {
            i += 1;
            continue;
        }
        // A string literal is data, and its contents may spell a comment opener.
        if let Some(next) = skip_literal_or_comment(&b, i) {
            i = next;
            continue;
        }
        // `->` is one token: its `>` must not change the angle-bracket depth.
        if b[i] == '-' && b.get(i + 1) == Some(&'>') {
            i += 2;
            continue;
        }
        let c = b[i];
        // The tuple arm comes *before* the depth arm, or `(` raises the depth and
        // the body is never recognised.
        if c == '(' && depth == 0 && !in_where {
            return Some((c, i));
        }
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ']' | ')' => depth -= 1,
            '{' | ';' if depth <= 0 => return Some((c, i)),
            _ => {}
        }
        if depth == 0 && b[i..].starts_with(&['w', 'h', 'e', 'r', 'e']) {
            in_where = true;
        }
        i += 1;
    }
    None
}

/// The index of the `}` that closes the `{` at `open`, skipping comments and string
/// literals so a brace inside either cannot close the body early -- or, worse, open
/// one: a comment's `{` used to start a bogus inline body, whose fragment hid a real
/// field with a panicking destructor.
pub(super) fn body_extent(bytes: &[char], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    let mut i = open;
    while i < bytes.len() {
        if let Some(next) = skip_literal_or_comment(bytes, i) {
            i = next;
            continue;
        }
        match bytes[i] {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The index of the bracket that closes the one at `open`, depth-matched.
fn matching_close(bytes: &[char], open: usize, from: char, to: char) -> Option<usize> {
    let mut depth = 0i32;
    for (k, c) in bytes.iter().enumerate().skip(open) {
        if *c == from {
            depth += 1;
        } else if *c == to {
            depth -= 1;
            if depth == 0 {
                return Some(k);
            }
        }
    }
    None
}

pub(super) fn struct_head(line: &str) -> Option<StructHead> {
    let t = line.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim();
    let rest = t.strip_prefix("struct ")?;
    let name_end = rest
        .find(|c: char| c == '{' || c == '(' || c == '<' || c == ';' || c.is_whitespace())
        .unwrap_or(rest.len());
    let name = &rest[..name_end];
    if name.is_empty() {
        return None;
    }
    let bytes: Vec<char> = rest.chars().collect();
    // `name_end` is a *byte* offset from `str::find`, but the scanner indexes chars,
    // so a multibyte name (`Café`) pushed the start past the tuple opener and the
    // head was read as a unit struct -- a layout with no fields, which hides a
    // panicking field destructor from the drop check.
    let name_chars = rest[..name_end].chars().count();
    match struct_body_at(rest, name_chars)? {
        ('(', open) => {
            let close = matching_close(&bytes, open, '(', ')')?;
            let inner: String = bytes[open + 1..close].iter().collect();
            let fields = split_top_level(&inner, ',')
                .into_iter()
                .enumerate()
                .filter_map(|(i, f)| {
                    let f = f.trim();
                    if f.is_empty() {
                        return None;
                    }
                    let f = f.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim();
                    Some((i.to_string(), f.to_string()))
                })
                .collect();
            Some(StructHead::Tuple { name: name.to_string(), fields })
        }
        ('{', open) => {
            let closed_inline = body_extent(&bytes, open).is_some();
            // `open` is an index into `rest`; the caller indexes the trimmed line,
            // which carries the `struct ` prefix (one ASCII word, so seven chars).
            Some(StructHead::Named {
                name: name.to_string(),
                closed_inline,
                open: open + "struct ".chars().count(),
            })
        }
        // A `;`-terminated head with no body. The `;` is required: a head whose
        // brace is on a later line must not be read as unit, or its real fields
        // would be lost and a field with its own destructor would look glue-free.
        (';', _) => Some(StructHead::Unit { name: name.to_string() }),
        _ => None,
    }
}

/// Pull `(field, type)` out of one line of a struct body.
///
/// The line looks like `pub lo: u8,` or `lo: u8,`. A line that is not a
/// `name: type` pair (a nested item, a comment, an attribute) is skipped, so an
/// unexpected shape loses a field rather than inventing one — and a lost field
/// makes a contract naming it a refusal, which is the safe direction.
pub(super) fn struct_field(line: &str) -> Option<(String, String)> {
    let t = line.trim();
    if t.is_empty() || t.starts_with("//") || t.starts_with('#') {
        return None;
    }
    let t = t.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim();
    let (name, ty) = t.split_once(':')?;
    let name = name.trim();
    if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return None;
    }
    // Strip a trailing comma and any `#[...]` attribute tail.
    let ty = ty.split(',').next().unwrap_or(ty).trim();
    if ty.is_empty() {
        return None;
    }
    Some((name.to_string(), ty.to_string()))
}
/// The parsed head of an `enum` declaration.
///
/// The three cases are distinct on purpose. A *one-line* body carries its
/// variants already; a *multi-line* body needs a cursor to collect them; and a
/// body whose explicit discriminant cannot be read is *refused* -- and, because
/// its closing brace has already been seen, that refusal must not be mistaken for
/// "a cursor is needed". Returning the multi-line case for a refused one-line body
/// would leave the cursor open past the brace and swallow every following line,
/// including contracts, so those functions would silently leave the check set.
pub(super) enum EnumHead {
    /// A one-line body, fully parsed.
    Inline(Vec<(String, Vec<Ty>, u64)>),
    /// A multi-line body whose `{` opens the last thing on the line.
    MultiLine,
    /// A body this reader refuses (an unreadable discriminant). The layout is
    /// dropped, and the enum is *closed*: nothing after it belongs to it.
    Refused,
}

/// Pull the enum name out of a `pub enum Name {` head line.
///
/// Only a *braced* enum is recognised, and only when the body opens on the same
/// line. An enum whose variants are all written inline on the head line
/// (`pub enum E { A, B }`) is not read: the variants would have to be split out of
/// the head text, and getting that wrong would number the variants wrongly, which
/// is the one thing this layout must not do. A missing layout makes a contract
/// naming a variant a refusal, which is the safe direction.
/// The key an enum layout is filed under: its module-qualified source path, and
/// the bare name only when the crate declares exactly one enum of that name (see
/// the post-pass in [`extract`]). The bare key is what a *bare* field type resolves
/// through, and rustc prints a type bare exactly when it could shorten it that far
/// -- so a bare answer is sound only while the name is unique.
/// The enum a *field* names, resolved in the scope of the struct that declares it.
///
/// A field's type is stored as the source spelled it (`op: Op`), while the layout
/// is keyed by its module-qualified path. With a crate-root `Op { Only }` and a
/// module's `a::Op { A, B }`, a bare lookup answered `a::C.op` with the *root*
/// enum, so the tag domain admitted only tag 0 and `a`'s real arm became
/// unreachable -- a false proof. The struct's own path supplies the scope: `a::C`
/// looks for `a::Op` first, then the spelling as written.
pub(super) fn enum_in_scope<'a>(
    enums: &'a BTreeMap<String, EnumDef>,
    decl_key: &str,
    field_ty: &str,
) -> Option<&'a EnumDef> {
    if !field_ty.contains("::") {
        if let Some((scope, _)) = decl_key.rsplit_once("::") {
            if let Some(def) = enums.get(&format!("{scope}::{field_ty}")) {
                return Some(def);
            }
        }
    }
    enums.get(field_ty)
}

pub(super) fn enum_key_of(name: &str, lineno: usize, scope_path: &[Vec<String>]) -> String {
    let scope = scope_path.get(lineno).cloned().unwrap_or_default();
    if scope.is_empty() {
        name.to_string()
    } else {
        let mut p = scope;
        p.push(name.to_string());
        p.join("::")
    }
}

pub(super) fn enum_head(line: &str, cfgs: &CfgSet) -> Option<(String, EnumHead)> {
    let t = line.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim();
    let rest = t.strip_prefix("enum ")?;
    // A generic enum (`enum E<T>`) is read for its name, but a variant payload
    // naming `T` has no bit width and is skipped downstream.
    let name = rest.split(|c: char| c == '{' || c == '<' || c.is_whitespace()).next()?;
    if name.is_empty() {
        return None;
    }
    let open = rest.find('{')?;
    let after = &rest[open + 1..];
    // A one-line body (`pub enum E { A, B }`): the variants are split out of the
    // head text itself. Splitting on top-level commas is exactly what the
    // multi-line reader does per line, so the two agree on numbering by
    // construction.
    if let Some(close) = after.rfind('}') {
        // Comments are not part of the body: `{ A, /* first */ B }` is two
        // variants, and a comma *inside* a comment is not a separator.
        let inner = strip_comments(&after[..close]);
        let mut def = EnumDef::default();
        for v in split_top_level(&inner, ',') {
            // A `#[cfg]`-gated variant on a one-line body: dropped when its
            // predicate is decided false, so the numbering matches rustc's.
            let preds = leading_cfg_preds(&v);
            let verdicts: Vec<Option<bool>> = preds.iter().map(|p| cfgs.eval(p)).collect();
            if verdicts.contains(&Some(false)) {
                continue;
            }
            // An undecidable predicate on a *kept* variant means these tags may not be
            // rustc's, so the layout is refused -- the rule the multi-line reader
            // already applies. Keeping the variant would shift every later tag.
            if verdicts.contains(&None) {
                return Some((name.to_string(), EnumHead::Refused));
            }
            let v = split_leading_attrs(&v).0.trim();
            if v.is_empty() {
                continue;
            }
            match enum_variant(v) {
                VariantLine::Variant { name, payload, explicit } => {
                    push_variant(&mut def, name, payload, explicit);
                }
                VariantLine::NotAVariant => {}
                // An unreadable discriminant on a one-line body refuses the whole
                // enum, the same as the multi-line path. The body is already
                // closed, so this is a *refusal*, not an open cursor.
                VariantLine::UnreadableDiscriminant => {
                    return Some((name.to_string(), EnumHead::Refused));
                }
            }
        }
        return Some((name.to_string(), EnumHead::Inline(def.variants)));
    }
    // A multi-line body: the brace must end the line, so nothing but the brace
    // follows it.
    if !after.trim().is_empty() {
        return None;
    }
    Some((name.to_string(), EnumHead::MultiLine))
}

/// One line of an enum body, as far as the layout reader can tell.
pub(super) enum VariantLine {
    /// A variant, with the explicit discriminant when the source wrote a literal
    /// one (`B = 3`).
    Variant {
        /// The variant's name.
        name: String,
        /// Its payload types; empty for a unit or struct variant.
        payload: Vec<Ty>,
        /// The explicit discriminant, when the source gave a literal one.
        explicit: Option<u64>,
    },
    /// A line that is not a variant (a comment, an attribute, a nested item).
    NotAVariant,
    /// A variant whose explicit discriminant is not a literal this reader can
    /// evaluate. The *whole* layout is refused: dropping the variant would shift
    /// every later discriminant, and guessing one would put a contract on the
    /// wrong tag. A refused layout makes a contract naming any of its variants a
    /// refusal, which is the safe direction.
    UnreadableDiscriminant,
}

/// Pull one variant out of a line of an enum body.
///
/// The line looks like `Off,`, `Idle,`, `Data(u8),`, `Pair { x: u8, y: u8 },` or
/// `B = 3,`. A unit variant and a tuple variant are both modelled; a *struct*
/// variant records no payload types, so a contract naming one of its fields is
/// refused rather than bound to a wrong index. A line that is not a variant (a
/// nested item, an attribute, a comment) is skipped, which loses a variant rather
/// than inventing one -- and a lost variant shifts every discriminant after it, so
/// the skip is restricted to lines that clearly are not variants.
pub(super) fn enum_variant(line: &str) -> VariantLine {
    // A trailing line comment is not part of the variant. Stripping it *first*
    // matters because the comma that ends the variant sits before the comment:
    // `B = 3, // tag` would otherwise keep the comma (the line no longer ends in
    // one) and the discriminant reader would reject the whole line, dropping the
    // layout and skipping every contract that names one of its variants.
    let line = strip_line_comment(line);
    let t = line.trim().trim_end_matches(',').trim();
    if t.is_empty() || t.starts_with("//") || t.starts_with('#') || t.starts_with("}") {
        return VariantLine::NotAVariant;
    }
    let t = t.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim();
    // The variant name is the leading identifier.
    let name: String = t.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    if name.is_empty()
        || !name.chars().next().map(|c| c.is_alphabetic() || c == '_').unwrap_or(false)
    {
        return VariantLine::NotAVariant;
    }
    let after = t[name.len()..].trim_start();
    let (payload, rest) = if after.is_empty() {
        // A unit variant: nothing follows the name.
        (Vec::new(), "")
    } else if let Some(inner_rest) = after.strip_prefix('(') {
        // A tuple variant: `Name(u8, u16)`. The payload types are what a `match`
        // arm's downcast reads, so they are recorded even though the tag does not
        // need them.
        let Some(close) = inner_rest.find(')') else { return VariantLine::NotAVariant };
        let inner = inner_rest[..close].trim();
        let tys = if inner.is_empty() {
            Vec::new()
        } else {
            split_top_level(inner, ',').iter().map(|t| Ty::parse(t.trim())).collect()
        };
        (tys, inner_rest[close + 1..].trim_start())
    } else if after.starts_with('{') {
        // A struct variant: the fields are not modelled, but the *variant* is, so
        // it still takes its discriminant.
        let Some(close) = after.rfind('}') else { return VariantLine::NotAVariant };
        (Vec::new(), after[close + 1..].trim_start())
    } else if after.starts_with('=') {
        (Vec::new(), after)
    } else {
        return VariantLine::NotAVariant;
    };
    // An explicit discriminant: `B = 3`. Only a literal is accepted; an
    // expression (`= 1 << 4`) would have to be evaluated, and evaluating it wrongly
    // is exactly the failure this reader exists to avoid, so the layout is refused
    // instead.
    if rest.is_empty() {
        return VariantLine::Variant { name, payload, explicit: None };
    }
    let Some(expr) = rest.strip_prefix('=') else { return VariantLine::NotAVariant };
    match parse_discriminant_literal(expr) {
        Some(d) => VariantLine::Variant { name, payload, explicit: Some(d) },
        None => VariantLine::UnreadableDiscriminant,
    }
}

/// A discriminant literal: decimal, `0x`/`0b`/`0o`, with an optional type suffix.
///
/// Only a literal is accepted. Anything else -- an expression, a `const` path, a
/// negative value under a signed `repr` -- returns `None`, and the caller refuses
/// the whole layout rather than guessing a number.
fn parse_discriminant_literal(s: &str) -> Option<u64> {
    let s = s.trim().trim_end_matches(';').trim();
    if s.is_empty() {
        return None;
    }
    // A negative literal (`= -1` under a signed `repr`) is refused: its value
    // depends on the tag's width, which the reader does not know here.
    if s.starts_with('-') {
        return None;
    }
    let body = strip_int_suffix(s);
    let (radix, digits) =
        if let Some(r) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
            (16u32, r)
        } else if let Some(r) = body.strip_prefix("0b").or_else(|| body.strip_prefix("0B")) {
            (2, r)
        } else if let Some(r) = body.strip_prefix("0o").or_else(|| body.strip_prefix("0O")) {
            (8, r)
        } else {
            (10, body)
        };
    // The whole remainder must be digits (underscores allowed), so `1 << 4` is
    // refused rather than silently read as `1`. A partial read is exactly the
    // kind of wrong number this reader exists to avoid.
    let mut seen = false;
    for c in digits.chars() {
        if c == '_' {
            continue;
        }
        if !c.is_digit(radix) {
            return None;
        }
        seen = true;
    }
    if !seen {
        return None;
    }
    let digits: String = digits.chars().filter(|c| *c != '_').collect();
    u64::from_str_radix(&digits, radix).ok()
}

/// Drop a trailing integer type suffix (`3u8`, `0x10_i32`) if one is present.
fn strip_int_suffix(s: &str) -> &str {
    for suf in
        ["i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize"]
    {
        if let Some(head) = s.strip_suffix(suf) {
            return head.trim_end_matches('_');
        }
    }
    s
}

/// Push a variant, computing its discriminant.
///
/// Without an explicit value the discriminant is the previous one plus one,
/// starting at zero -- rustc's rule. The explicit value is stored as written, so
/// a variant after it continues from *that* value and not from its position.
pub(super) fn push_variant(
    def: &mut EnumDef,
    name: String,
    payload: Vec<Ty>,
    explicit: Option<u64>,
) {
    let d = match explicit {
        Some(d) => d,
        None => def.variants.last().map(|(_, _, d)| d + 1).unwrap_or(0),
    };
    def.variants.push((name, payload, d));
}

/// The layout of `Option<T>` or `Result<T, E>`, reconstructed from the type's
/// own generic arguments.
///
/// These are the two enums a real function reads without any source file
/// declaring them: `checked_add` returns `Option<u8>`, and `?` threads a
/// `Result`. `variant_index` already knows their fixed numbering
/// (`None`/`Ok` = 0, `Some`/`Err` = 1) for a *construction*; this gives an
/// *argument* of the same type a tag and payload seeds, so a `match` on it is
/// modelled instead of refused as an unmodelled switch discriminant.
///
/// `Option`'s payload type is the type argument (`Option<u8>` → `Some(u8)`);
/// `Result`'s is its two type arguments in order (`Result<T, E>` → `Ok(T)`,
/// `Err(E)`). The split is top-level, so a nested type (`Result<Option<u8>, u8>`)
/// stays one argument rather than being cut at its own comma.
///
/// A *declared* enum always wins — the caller consults `enums` first — so a user
/// `enum E { Some, None }` is not read as `Option`. An unrecognised spelling
/// yields `None`, which leaves the argument unbound and the function refused, the
/// conservative direction.
pub fn std_enum_def(name: &str) -> Option<EnumDef> {
    let name = name.trim();
    let inner = |head: &str| -> Option<String> {
        let rest = name.strip_prefix(head)?.trim_start();
        if !rest.starts_with('<') {
            return None;
        }
        // The opening `<` is still in `rest`, so the scan starts at depth 0 and
        // the matching `>` is the index where the depth returns to 0.
        let close = {
            let mut d = 0i32;
            let mut end = None;
            for (i, c) in rest.char_indices() {
                match c {
                    '<' => d += 1,
                    '>' => {
                        d -= 1;
                        if d == 0 {
                            end = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            end?
        };
        let args = &rest[1..close];
        // Reject anything after the closing `>` that is not whitespace, so a
        // spelling like `Option<u8>X` is not silently read as `Option<u8>`.
        if !rest[close + 1..].trim().is_empty() {
            return None;
        }
        Some(args.to_string())
    };
    let variant = |vname: &str, payload: Vec<Ty>, d: u64| (vname.to_string(), payload, d);
    if let Some(args) = inner("Option") {
        let t = Ty::parse(args.trim());
        return Some(EnumDef {
            variants: vec![variant("None", vec![], 0), variant("Some", vec![t], 1)],
        });
    }
    if let Some(args) = inner("Result") {
        let parts = split_top_level(&args, ',');
        if parts.len() != 2 {
            return None;
        }
        let ok = Ty::parse(parts[0].trim());
        let err = Ty::parse(parts[1].trim());
        return Some(EnumDef {
            variants: vec![variant("Ok", vec![ok], 0), variant("Err", vec![err], 1)],
        });
    }
    None
}

/// The `(success discriminant, failure discriminant)` of an enum-returning
/// function's type, for `ret.is_ok()` and friends.
///
/// `Option` and `Result` are the two standard enums with a fixed numbering
/// (`Some`/`Err` are the success variant at 1, `Ok`/`None` at 0). A *declared* enum
/// resolves through its own layout, which is the map the caller passes in; a
/// standard enum has no declared layout, so it is recognised by name. A return type
/// that is neither is `None`, and the parser refuses the methods rather than testing
/// a tag that does not exist.
pub fn enum_ret_discriminants(
    ret_ty: &Ty,
    enums: &BTreeMap<String, EnumDef>,
) -> Option<(u64, u64)> {
    let def = ret_enum_def(ret_ty, enums)?;
    let find = |n: &str| def.variants.iter().find(|(vn, _, _)| vn == n).map(|(_, _, d)| *d);
    let ok = find("Ok").or_else(|| find("Some"))?;
    let err = find("Err").or_else(|| find("None"))?;
    Some((ok, err))
}

/// The [`EnumDef`] an enum-returning function's type names, whether the enum is
/// declared in the source or is one of the two standard ones.
///
/// This is the layout `enum_ret_discriminants` reads its tag pair from and that
/// [`bind_ret_payloads`](crate::mir::spec::bind_ret_payloads) reads its payload types from, so `ret.is_ok()` and
/// `ret.Ok` agree about the numbering and the payload width by construction: there
/// is one lookup.
pub fn ret_enum_def(ret_ty: &Ty, enums: &BTreeMap<String, EnumDef>) -> Option<EnumDef> {
    let Ty::Other(name) = ret_ty else { return None };
    let bare = strip_generics(name);
    let segs: Vec<&str> = bare.split("::").filter(|s| !s.is_empty()).collect();
    let short = segs.last().copied().unwrap_or(&bare);
    if let Some(def) = enums.get(short).or_else(|| enums.get(&bare)) {
        return Some(def.clone());
    }
    // A standard enum is recognised from the *full* type, because its payloads are
    // its generic arguments: `Option<u8>` gives `Some: u8`, and the stripped `short`
    // has no arguments left to read. The declared-layout lookup above keeps a user
    // `enum Option { .. }` winning over the built-in numbering. A turbofished
    // spelling (`Option::<u8>`) is the same type, so the `::` before `<` is dropped.
    std_enum_def(&name.trim().replace("::<", "<"))
}

/// The generics-stripped head of a type name, so `Option::<u8>` and `Option<u8>`
/// both read as `Option`.
fn strip_generics(s: &str) -> String {
    crate::mir::parse::strip_generics(s)
}
