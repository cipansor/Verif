//! Attributes and `#[cfg]` predicates.

use crate::mir::parse::split_top_level;
use crate::mir::spec::lexer::{
    is_char_literal_start_bytes, raw_string_start, skip_char, skip_raw_string, skip_string,
    strip_comments,
};

/// Whether the `use` item starting at `lines[i]` carries a `#[cfg]` attribute.
///
/// The attribute sits on the line (or contiguous attribute lines) directly above
/// the item, or on the item's own line. A conditional import may be `#[cfg]`-disabled,
/// and rustc then binds nothing for it; treating it as live can rewrite an alias a
/// *live* import already bound, and a wrongly qualified impl is a lost proof. Only
/// the presence of a condition is read, never its value -- the source cannot
/// evaluate an arbitrary `cfg`, and a conservative "this may be off" is what
/// [`module_imports`] needs. See [`module_imports`].
pub(super) fn is_cfg_use(lines: &[&str], i: usize) -> bool {
    // An attribute on the item's own line (`#[cfg(any())] use a::B;`).
    if split_leading_attrs(lines[i]).1 {
        return true;
    }
    // The attribute block directly above the item. Reading one line at a time misses
    // the head of a `#[cfg]` that spans lines -- the line next to the item is then
    // its closing `)]`, not its `#[cfg…` -- so a disabled import would look live and
    // displace a live alias. Read the whole block instead. See [`read_attr_run`].
    attrs_above_have_cfg(lines, i)
}

/// Whether the contiguous attribute block directly above `end` holds a `#[cfg…]`.
///
/// The block is the longest suffix of the contiguous non-blank lines above `end`
/// that parses as whole attributes; trying candidate starts from the top down finds
/// it, because the first start whose read covers exactly `[start, end)` is the real
/// block. A line that is not an attribute (a doc comment, or the tail of an earlier
/// item) makes every start at or above it fail, so an attribute belonging to another
/// item is never read as this item's. See [`read_attr_run`].
fn attrs_above_have_cfg(lines: &[&str], end: usize) -> bool {
    let mut top = end;
    while top > 0 && !lines[top - 1].trim().is_empty() {
        top -= 1;
    }
    (top..end).any(|start| read_attr_run(lines, start, end) == Some(true))
}

/// The offset just past the `]` that closes an attribute whose `[` is at `open`.
///
/// The attribute body's `(…)`/`[…]` nest, so brackets are matched by depth. Text
/// that is *not* a delimiter is skipped whole: ordinary and raw string literals,
/// char literals, and `//` / `/* … */` comments. Each of these can hold a quote or
/// a bracket that, counted, would either end the attribute early or run it past
/// its real end -- and a run past the end reads a *disabled* `#[cfg]` as live, the
/// lost proof this reader exists to prevent. Comments are skipped because Rust
/// discards them before parsing: a `"` in a comment is not a string, and a `]` in
/// one is not the close. `None` when no `]` closes the attribute.
fn attr_close_offset(text: &str, open: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 1i32;
    let mut i = open + 1;
    while i < bytes.len() {
        match bytes[i] {
            // A line comment runs to the end of the line; a block comment nests and
            // may span lines.
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let mut d = 1u32;
                i += 2;
                while i < bytes.len() && d > 0 {
                    if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                        d += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                        d -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
            }
            b'"' => i = skip_string(bytes, i),
            b'\'' if is_char_literal_start_bytes(bytes, i) => i = skip_char(bytes, i),
            b'r' | b'b' | b'c' => match raw_string_start(bytes, i) {
                Some((hashes, after)) => i = skip_raw_string(bytes, after, hashes),
                None => i += 1,
            },
            b'[' | b'(' => {
                depth += 1;
                i += 1;
            }
            b']' | b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i + 1);
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    None
}

/// Read the lines `[start, end)` as a run of whole `#[…]` attributes, returning
/// whether any is a `#[cfg…]`; `None` when they are not all attributes.
///
/// Each attribute is read from its `#[` through the balanced `]` that closes it, so
/// one spanning lines (`#[cfg(all(\n    unix,\n))]`) is read whole rather than by its
/// first line alone. A delimiter inside quoted text is not a delimiter: `#[doc = "("]`
/// holds an unmatched `(` in a string, and counting it would make the attribute run
/// past its real end, exhaust the lines, and read a *disabled* `#[cfg]` as if it were
/// live -- the lost proof this reader exists to prevent. String, raw-string, char
/// literal and comment contents are therefore skipped whole. See [`is_cfg_use`] and
/// [`attr_close_offset`].
fn read_attr_run(lines: &[&str], start: usize, end: usize) -> Option<bool> {
    let mut cfg = false;
    let mut k = start;
    while k < end {
        let trimmed = lines[k].trim_start();
        let head = trimmed.strip_prefix("#[")?;
        // The `[` of `#[` sits this far into the line.
        let lead = lines[k].len() - trimmed.len();
        let flat = lines[k..end].join("\n");
        let close = attr_close_offset(&flat, lead + 1)?;
        // How many lines the attribute spans, so the next one starts after it.
        let spanned = flat[..close].matches('\n').count();
        if head.starts_with("cfg") {
            cfg = true;
        }
        k += spanned + 1;
    }
    Some(cfg)
}

/// Split any leading `#[…]` attributes off `line`, returning the rest and whether a
/// `#[cfg…]` attribute was among them.
///
/// An attribute on the item's own line (`#[cfg(any())] use a::B;`) would otherwise
/// hide the `use` from [`is_use_start`], and the item would be missed entirely -- a
/// lost import. The body's `(…)`/`[…]` nest, so brackets are matched by depth and the
/// attribute ends at the first `]` that closes its own `[`. Text that is not a
/// delimiter -- string, raw-string and char literal contents, and comments -- is
/// skipped by [`attr_close_offset`], so a `(` or a quote inside one does not hide
/// the `use` behind the attribute. See [`is_cfg_use`].
/// How many brackets `line` opens that it does not close.
///
/// A variant declaration can wrap (`B(`, `u8,`, `),`), so the reader needs to know
/// when one is still open. Quotes are skipped, so a `(` inside a string literal is
/// not a bracket.
pub(super) fn bracket_depth(line: &str) -> i32 {
    // A delimiter inside a comment is not a delimiter: `Open, // '('` is a
    // complete unit variant, and counting that parenthesis made the reader treat it
    // as a wrapped declaration and drop the whole layout.
    let line = strip_comments(line);
    let mut depth = 0;
    let mut chars = line.chars();
    let mut in_str = false;
    while let Some(c) = chars.next() {
        if in_str {
            if c == '\\' {
                chars.next();
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
    }
    depth
}

pub(super) fn split_leading_attrs(line: &str) -> (&str, bool) {
    let mut rest = line.trim_start();
    let mut cfg = false;
    while let Some(after) = rest.strip_prefix("#[") {
        if after.starts_with("cfg") {
            cfg = true;
        }
        // `after` begins just past the `#[`, so the attribute's `[` is at index 1
        // of it; `attr_close_offset` returns the offset just past the closing `]`.
        match attr_close_offset(rest, 1) {
            // `after` is `rest[2..]`, so an offset `e` into `rest` is `e - 2` into
            // `after`.
            Some(e) => rest = after[e - 2..].trim_start(),
            // An unbalanced attribute is not one this reads; leave the line alone.
            None => break,
        }
    }
    (rest, cfg)
}

/// Strip a leading visibility (`pub`, `pub(crate)`, `pub(super)`, `pub(in …)`) from
/// an item's first line, so the `use` keyword behind it can be read.
///
/// A restricted visibility is not a `pub ` prefix, so the old `strip_prefix("pub ")`
/// missed `pub(crate) use …` entirely and the import was lost. `pub` must be
/// followed by whitespace or `(`, so a name that merely starts with it
/// (`public_thing`) is left alone.
pub(super) fn strip_visibility(line: &str) -> &str {
    let s = split_leading_attrs(line).0;
    let Some(rest) = s.strip_prefix("pub") else {
        return s;
    };
    match rest.chars().next() {
        // `pub` alone, or `pub ` followed by the item.
        None => rest,
        Some(c) if c.is_whitespace() => rest.trim_start(),
        // `pub(crate)`, `pub(super)`, `pub(in path)`.
        Some('(') => match rest.find(')') {
            Some(close) => rest[close + 1..].trim_start(),
            None => rest,
        },
        // A name that merely starts with `pub` (`public_thing`) is not a visibility.
        Some(_) => s,
    }
}

/// The `--cfg` flags a crate is compiled with, for reading `#[cfg]`-gated items.
///
/// Only `feature = "…"` predicates are *decided*: the feature set comes from the
/// manifest and nowhere else, so a feature flag that is absent really is off. Every
/// other predicate (`unix`, `target_os = "linux"`, `debug_assertions`, a build
/// script's own cfg) can be set by the compiler itself and not appear in this list,
/// so those are reported as *unknown* and the item is kept as written -- the
/// conservative direction, because dropping an item that does exist is the
/// discriminant-shifting failure this whole mechanism exists to prevent.
#[derive(Clone, Debug, Default)]
pub struct CfgSet {
    flags: Vec<String>,
    /// Whether anything is known at all. An *empty* flag list is ambiguous -- a crate
    /// with no features is genuinely featureless, while `extract` with no argument list
    /// (the corpora, the unit tests) knows nothing -- so the two are told apart here
    /// rather than inferred. Nothing known means every gated item is kept as written.
    known: bool,
}

impl CfgSet {
    /// Read the `--cfg` values out of a `rustc` argument list (`--cfg v`,
    /// `--cfg=v`).
    pub fn from_rustc_args(args: &[String]) -> Self {
        let mut flags = Vec::new();
        let mut it = args.iter();
        while let Some(a) = it.next() {
            let v = if a == "--cfg" {
                match it.next() {
                    Some(v) => v.as_str(),
                    None => break,
                }
            } else if let Some(v) = a.strip_prefix("--cfg=") {
                v
            } else {
                continue;
            };
            flags.push(normalise_cfg(v));
        }
        let known = !flags.is_empty();
        CfgSet { flags, known }
    }

    /// Whether nothing is known about the crate's `cfg`s.
    pub fn is_empty(&self) -> bool {
        !self.known
    }

    fn has(&self, flag: &str) -> bool {
        self.flags.iter().any(|f| f == flag)
    }

    /// `Some(true)`/`Some(false)` when the predicate is decidable, `None` when it
    /// names something this reader cannot evaluate.
    ///
    /// Three-valued: `any(true, …)` is true and `all(false, …)` is false even when
    /// another disjunct is unknown, which is what makes `not(any(...))` usable.
    pub(super) fn eval(&self, pred: &str) -> Option<bool> {
        let p = pred.trim();
        if let Some(inner) = strip_call(p, "not") {
            return self.eval(inner).map(|b| !b);
        }
        if let Some(inner) = strip_call(p, "any") {
            let mut unknown = false;
            for part in split_top_level(inner, ',') {
                match self.eval(&part) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => unknown = true,
                }
            }
            return if unknown { None } else { Some(false) };
        }
        if let Some(inner) = strip_call(p, "all") {
            let mut unknown = false;
            for part in split_top_level(inner, ',') {
                match self.eval(&part) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => unknown = true,
                }
            }
            return if unknown { None } else { Some(true) };
        }
        // A keyed predicate: only `feature` is decided by the manifest-derived set.
        let key = normalise_cfg(p);
        let (name, _) = key.split_once('=')?;
        if name.trim() != "feature" || !self.known {
            return None;
        }
        Some(self.has(&key))
    }
}

/// `inner` when `p` is a call to `name` with balanced parentheses, else `None`.
fn strip_call<'a>(p: &'a str, name: &str) -> Option<&'a str> {
    let rest = p.strip_prefix(name)?;
    let rest = rest.trim_start();
    let rest = rest.strip_prefix('(')?;
    let end = rest.rfind(')')?;
    if !rest[end + 1..].trim().is_empty() {
        return None;
    }
    Some(&rest[..end])
}

/// A `cfg` predicate with its whitespace removed, so `feature = "std"` and
/// `feature="std"` are one spelling. Quoted values keep their quotes, which is how
/// the `--cfg feature="std"` flag is spelled.
fn normalise_cfg(v: &str) -> String {
    // A comment inside the attribute is not part of the predicate:
    // `feature = "extra" /* note */` names `feature="extra"`, and leaving the
    // comment in made the lookup miss and answer `false` -- so the variant was
    // dropped although rustc keeps it, shifting every later tag. The value's own
    // text survives, including a marker inside it (`feature = "a//b"`), which is
    // why the stripper has to know where the literals are.
    strip_comments(v).chars().filter(|c| !c.is_whitespace()).collect()
}

/// The `#[cfg(…)]` predicates at the start of `line`, in order.
pub(super) fn leading_cfg_preds(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = line.trim_start();
    while rest.starts_with("#[") {
        // `attr_close_offset` returns the offset just past the closing `]`, so the
        // attribute's own text is `rest[2..e-1]` -- `#[` before it, `]` at `e-1`.
        let Some(e) = attr_close_offset(rest, 1) else { break };
        let attr = &rest[2..e - 1];
        if let Some(inner) = attr.trim().strip_prefix("cfg") {
            let inner = inner.trim();
            if let Some(p) = inner.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
                out.push(p.to_string());
            }
        }
        rest = &rest[e..];
        rest = rest.trim_start();
    }
    out
}
