//! Following `mod` declarations, so a crate is scanned as the files it is made of.

use crate::mir::spec::extract::extract_with_cfgs;
use crate::mir::spec::lexer::{Lex, Lit, brace_delta_code, code_of_line};
use crate::mir::spec::specs::Specs;
use std::path::{Path, PathBuf};

/// Extract contracts from Rust source text.
///
/// The scanner is line-oriented and deliberately shallow: it collects
/// `requires:` / `ensures:` lines from doc comments and attaches them to the
/// next `fn` item. It fails closed — a contract it cannot parse becomes a
/// [`SpecError`](crate::mir::spec::SpecError) at evaluation time, which causes the function to be *skipped*
/// rather than verified against a contract that was silently dropped.
///
/// Only `///` (outer) doc comments are read. `//!` (inner) comments are ignored
/// so that module documentation describing the syntax is not read as a contract
/// for the next function in the file.
/// Like [`extract`](crate::mir::spec::extract), but for a *multi-file* crate: it inlines every external
/// `mod name;` declaration with the contents of `name.rs` / `name/mod.rs`
/// (recursively) before scanning. A contract written in a module file is then read
/// and keyed by the same `mod`-qualified path rustc prints for its function, so
/// `cargo verif --file src/lib.rs` verifies a crate's modules, not just the root.
///
/// A module file that cannot be read (or a cycle) is left as the bare `mod name;`
/// line, so the functions in it are reported `missing` -- never silently passed. The
/// `line` a contract carries is the line within the module file, so a multi-file
/// line number is best-effort; the *verdict* and its keying are exact.
pub fn extract_crate(root: &Path, root_src: &str) -> Specs {
    extract_crate_with_cfgs(root, root_src, &[])
}

/// [`extract_crate`], told which `cfg`s the crate is compiled with.
///
/// The `cfg` set is what makes a `#[cfg]`-gated enum variant readable as present or
/// absent. Without it the reader counts every variant the *source* writes, while
/// `rustc` compiles only the enabled ones, and both directions of that mismatch are
/// wrong verdicts:
///
/// * an extra variant widens the tag domain, so the `otherwise` arm of an exhaustive
///   `match` -- which rustc lowers to `unreachable` -- looks reachable and a panic is
///   reported that cannot happen (`serde_json`'s `ParserNumber`, whose
///   `#[cfg(feature = "arbitrary_precision")]` variant is off);
/// * a *missing* variant shifts every later implicit discriminant, so a contract
///   naming a later variant lands on the wrong tag -- a false proof.
pub fn extract_crate_with_cfgs(root: &Path, root_src: &str, cfgs: &[String]) -> Specs {
    let dir = root.parent().unwrap_or_else(|| Path::new("."));
    let mut seen: Vec<PathBuf> = Vec::new();
    let (inlined, line_map) = inline_external_modules(root_src, root, dir, dir, &mut seen);
    let mut specs = extract_with_cfgs(&inlined, cfgs);
    specs.snapshot = inlined;
    specs.line_map = line_map;
    specs
}

pub(super) fn inline_external_modules(
    src: &str,
    file: &Path,
    src_dir: &Path,
    child_dir: &Path,
    seen: &mut Vec<PathBuf>,
) -> (String, Vec<(PathBuf, usize)>) {
    let lines: Vec<&str> = src.lines().collect();
    let mut lex = Lex { block: 0, lit: Lit::None };
    let mut starts: Vec<(i32, Lit)> = Vec::with_capacity(lines.len());
    let mut codes: Vec<String> = Vec::with_capacity(lines.len());
    for line in &lines {
        starts.push((lex.block, lex.lit));
        codes.push(code_of_line(line, &mut lex));
    }
    let mut out = String::new();
    let mut map: Vec<(PathBuf, usize)> = Vec::new();
    let mut i = 0;
    let mut depth = 0i32;
    while i < lines.len() {
        let line = lines[i];
        let code = &codes[i];
        let (b0, l0) = starts[i];
        let at_file_scope = depth == 0 && b0 == 0 && matches!(l0, Lit::None);
        if at_file_scope {
            if code.trim_start().starts_with("#[path") {
                // The attribute may wrap (`#[path =` then `"alt.rs"]` on a later line),
                // and the `mod name;` may follow on another line. Join forward to read
                // the path literal, then bind it to the module declaration -- parsing it
                // rather than panicking or falling back to a same-named conventional file.
                let mut j = i;
                let mut joined = line.to_string();
                // `masked` is the same span with string literals blanked, so a `]` inside
                // the filename is not mistaken for the attribute's closing bracket.
                let mut masked = code.to_string();
                while path_attr(&joined).is_none() && j + 1 < lines.len() && j - i < 4 {
                    j += 1;
                    joined.push('\n');
                    joined.push_str(lines[j]);
                    masked.push('\n');
                    masked.push_str(&codes[j]);
                }
                let Some(attr_path) = path_attr(&joined) else {
                    // Truly unreadable (rustc would reject it): emit the line as-is.
                    out.push_str(line);
                    out.push('\n');
                    map.push((file.to_path_buf(), i + 1));
                    i += 1;
                    continue;
                };
                // The `mod name;` after the attribute's closing `]`: on a joined line, or
                // on a later file-scope line.
                let (mod_decl, consumed) = if let Some(x) = path_attr_mod(&joined, &masked) {
                    (Some(x), j - i + 1)
                } else {
                    // Only an external `mod name;` (after at most blank trivia) takes the
                    // file. An inline module (`#[path="dir"] mod x {}`) changes where its
                    // children resolve -- not a file to substitute -- and any other item
                    // is left to the normal loop, which tracks brace depth so a nested
                    // declaration is not resolved at crate scope.
                    let mut k = j;
                    while k + 1 < lines.len() && k - i < 6 && codes[k + 1].trim().is_empty() {
                        k += 1;
                    }
                    let found = if k + 1 < lines.len()
                        && starts[k + 1].0 == 0
                        && matches!(starts[k + 1].1, Lit::None)
                    {
                        external_mod(&codes[k + 1])
                    } else {
                        None
                    };
                    match found {
                        Some(x) => (Some(x), k + 1 - i + 1),
                        None => (None, j - i + 1),
                    }
                };
                if let Some((vis, name)) = mod_decl {
                    let mfile = src_dir.join(&attr_path);
                    let m_child = mfile.parent().unwrap_or(src_dir).to_path_buf();
                    match read_and_inline(&mfile, &m_child, seen) {
                        Some((body, bmap)) => push_wrapped(
                            &mut out,
                            &mut map,
                            &format!("{vis}mod {name}"),
                            file,
                            &body,
                            &bmap,
                        ),
                        None => {
                            out.push_str(&format!("{vis}mod {name};\n"));
                            map.push((file.to_path_buf(), 0));
                        }
                    }
                    i += consumed;
                    continue;
                }
                // No module declaration after the attribute: emit the consumed lines as-is
                // so conventional lookup never runs on a bare `mod`.
                for (off, l) in lines[i..(i + consumed).min(lines.len())].iter().enumerate() {
                    out.push_str(l);
                    out.push('\n');
                    map.push((file.to_path_buf(), i + off + 1));
                }
                i += consumed;
                continue;
            }
            if let Some((vis, name)) = external_mod(code) {
                let trailing = line.find(';').map(|p| &line[p + 1..]).unwrap_or("");
                let candidates =
                    [child_dir.join(format!("{name}.rs")), child_dir.join(&name).join("mod.rs")];
                if let Some(mfile) = candidates.iter().find(|p| p.is_file()) {
                    let m_child = child_dir.join(&name);
                    if let Some((body, bmap)) = read_and_inline(mfile, &m_child, seen) {
                        push_wrapped(
                            &mut out,
                            &mut map,
                            &format!("{vis}mod {name}"),
                            file,
                            &body,
                            &bmap,
                        );
                        if !trailing.trim().is_empty() {
                            out.push_str(trailing);
                            out.push('\n');
                            map.push((file.to_path_buf(), 0));
                        }
                        i += 1;
                        continue;
                    }
                }
            }
        }
        out.push_str(line);
        out.push('\n');
        map.push((file.to_path_buf(), i + 1));
        depth += brace_delta_code(code);
        i += 1;
    }
    (out, map)
}

/// Emit an inlined module as `{header} {` + its body + `}`, recording one line-map entry
/// per emitted line. The two wrapper lines are synthetic (line 0, the parent file); the
/// body lines keep their own `(file, line)` from `bmap`, which is what makes a method's
/// original `impl` line recoverable.
fn push_wrapped(
    out: &mut String,
    map: &mut Vec<(PathBuf, usize)>,
    header: &str,
    parent_file: &Path,
    body: &str,
    bmap: &[(PathBuf, usize)],
) {
    out.push_str(header);
    out.push_str(" {\n");
    map.push((parent_file.to_path_buf(), 0));
    out.push_str(body);
    map.extend(bmap.iter().cloned());
    out.push_str("}\n");
    map.push((parent_file.to_path_buf(), 0));
}

/// The path in a `#[path = "…"]` attribute on this line, if any.
fn path_attr(line: &str) -> Option<String> {
    // Rust allows any whitespace around `=`: `#[path="x"]` and `#[path = "x"]` are the
    // same attribute. Parsing the name, `=`, and path in sequence (not an exact prefix)
    // keeps the compact form from panicking.
    let t = line.trim_start();
    let rest = t.strip_prefix("#[path")?;
    let rest = rest.trim_start().strip_prefix('=')?.trim_start();
    // A raw string (`r"x"`, `r#"x"#`, …) is a valid path too; parse it so the explicit
    // file is not dropped and the conventional `name.rs` read instead.
    if let Some(after_r) = rest.strip_prefix('r') {
        let hashes = after_r.chars().take_while(|c| *c == '#').count();
        let body = after_r[hashes..].strip_prefix('"')?;
        let end: String = std::iter::once('"').chain(std::iter::repeat_n('#', hashes)).collect();
        let idx = body.find(&end)?;
        return Some(body[..idx].to_string());
    }
    let rest = rest.strip_prefix('"')?;
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

/// The `mod name;` on the *same* line as a `#[path]` attribute, if any. The attribute's
/// closing `]` sits between the path's quote and the `mod`, so it is stripped first.
fn path_attr_mod(line: &str, code: &str) -> Option<(String, String)> {
    path_attr(line)?;
    // The attribute's closing `]` is *outside* the path literal; find it in the masked
    // code (the string is spaces), so a `]` inside the filename is not the delimiter.
    // `code_of_line` keeps one space per char, so the offset is valid in `line` too.
    let close = code.find(']')?;
    // Slice the *masked* text, not the original: `code_of_line` keeps one space per
    // char, so a byte offset valid in `code` can land inside a multibyte character of
    // the original and panic. The declaration is ASCII, so masking it changes nothing.
    external_mod(code[close + 1..].trim_start())
}

/// Read `file` and inline it as a module body whose plain children resolve in `m_child`,
/// honouring `seen` as an *active recursion stack* (popped on return), so two `#[path]`
/// modules that share one file are both scanned rather than the second read as a cycle.
fn read_and_inline(
    file: &Path,
    m_child: &Path,
    seen: &mut Vec<PathBuf>,
) -> Option<(String, Vec<(PathBuf, usize)>)> {
    let canonical = file.canonicalize().unwrap_or_else(|_| file.to_path_buf());
    if seen.contains(&canonical) {
        return None;
    }
    let sub = std::fs::read_to_string(file).ok()?;
    seen.push(canonical);
    let src_dir = file.parent().unwrap_or_else(|| Path::new("."));
    let body = inline_external_modules(&sub, file, src_dir, m_child, seen);
    let _ = seen.pop();
    Some(body)
}

/// Match a bare external-module declaration `[pub[(..)] ] mod name;`, returning the
/// visibility prefix (with a trailing space, or empty) and the module name. Returns
/// `None` for an inline `mod name { … }` and for anything that is not that shape.
fn external_mod(line: &str) -> Option<(String, String)> {
    let t = line.trim();
    let (vis, rest) = if let Some(r) = t.strip_prefix("pub(crate) ") {
        ("pub(crate) ", r)
    } else if let Some(r) = t.strip_prefix("pub(super) ") {
        ("pub(super) ", r)
    } else if let Some(r) = t.strip_prefix("pub(self) ") {
        ("pub(self) ", r)
    } else if let Some(r) = t.strip_prefix("pub ") {
        ("pub ", r)
    } else {
        ("", t)
    };
    let rest = rest.strip_prefix("mod ")?;
    let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    if name.is_empty() {
        return None;
    }
    if rest[name.len()..].trim_start().starts_with(';') {
        Some((vis.to_string(), name))
    } else {
        None
    }
}
