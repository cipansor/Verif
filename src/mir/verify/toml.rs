//! The little TOML the frontend needs: scalars, arrays and table headers of a `Cargo.toml`.

use std::path::Path;

/// `[` minus `]`, counting only brackets outside string literals.
pub(super) fn bracket_delta(line: &str) -> i32 {
    let mut d = 0i32;
    let mut in_str = false;
    let mut prev = '\0';
    for c in line.chars() {
        match c {
            '"' if prev != '\\' => in_str = !in_str,
            '[' if !in_str => d += 1,
            ']' if !in_str => d -= 1,
            _ => {}
        }
        prev = c;
    }
    d
}

/// The double-quoted strings of a TOML array, in order.
pub(super) fn quoted_items(v: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = v;
    while let Some(start) = rest.find('"') {
        let after = &rest[start + 1..];
        let Some(end) = after.find('"') else { break };
        out.push(after[..end].to_string());
        rest = &after[end + 1..];
    }
    out
}

/// Whether a `members`/`exclude` entry names `crate_dir`.
///
/// Cargo joins a *relative* entry to the workspace root and lets an *absolute* one
/// replace it, then compares paths. That is `Path` equality on the joined path, and
/// nothing more: `components()` drops `.` and a trailing slash, so `./tools/oracle`
/// and `tools/oracle/` both name `tools/oracle`, while `..` is a component like any
/// other -- Cargo does **not** collapse it, so `tools/b/../oracle` names a different
/// directory (measured: with `members = ["tools/*"]` Cargo keeps the crate as a member
/// for that spelling and excludes it for the other two).
///
/// Both earlier versions were wrong in opposite directions: comparing the raw strings
/// made a trailing slash defeat an exclusion, and comparing component lists with the
/// root dropped made an *absolute* `/tools/oracle` equal the relative `tools/oracle`
/// -- each of which chose the wrong profile for a crate Cargo builds the other way.
pub(super) fn entry_names(root_dir: &Path, entry: &str, crate_dir: &Path) -> bool {
    let entry = entry.trim();
    if entry.is_empty() {
        return false;
    }
    let p = Path::new(entry);
    let joined = if p.is_absolute() { p.to_path_buf() } else { root_dir.join(p) };
    joined == crate_dir
}

/// A table header with its quoted segments unquoted, so `profile.dev.package."*"`
/// and `profile.dev.package."worker:1.2.3"` compare as `profile.dev.package.*` and
/// `profile.dev.package.worker:1.2.3`.
///
/// The split is on dots *outside* quotes: a version selector contains dots
/// (`worker:1.2.3`), so a plain `split('.')` would tear it into three segments and the
/// override would never match.
pub(super) fn normalise_table_path(inner: &str) -> String {
    let mut segs = Vec::new();
    let mut cur = String::new();
    let mut quoted = false;
    for c in inner.trim().chars() {
        match c {
            '"' => quoted = !quoted,
            '.' if !quoted => segs.push(std::mem::take(&mut cur)),
            _ => cur.push(c),
        }
    }
    segs.push(cur);
    segs.iter().map(|seg| unquote_toml_key(seg.trim()).to_string()).collect::<Vec<_>>().join(".")
}

/// Every `"…"` on the line, in order. A line holds one entry in the usual formatting
/// and several in `exclude = ["a", "b"]`, which reading only the first missed.
#[cfg(feature = "std")]
pub(super) fn quoted_strings(line: &str, out: &mut Vec<String>) {
    let mut rest = line;
    while let Some(start) = rest.find('"') {
        let after = &rest[start + 1..];
        let Some(len) = after.find('"') else { return };
        out.push(after[..len].to_string());
        rest = &after[len + 1..];
    }
}

/// The value of a scalar key in a table of a TOML-ish manifest.
///
/// This is a focused reader, not a TOML parser: it handles the spellings a
/// `Cargo.toml` uses for an edition (`edition = "2024"`, `edition.workspace =
/// true`, `edition = { workspace = true }`) and returns `Some("workspace")` for
/// the two inherited forms. Anything else it might read is something it could read
/// *wrongly*, so it reads nothing else.
pub(super) fn manifest_value(text: &str, table: &str, key: &str) -> Option<String> {
    let mut current = String::new();
    for raw in text.lines() {
        let line = strip_toml_comment(raw).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(inner) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            // A header segment may be quoted (`[profile.dev.package."*"]`), and the
            // wildcard override is spelled that way in every real manifest -- reading
            // the quotes as part of the name made the table unmatchable.
            current = normalise_table_path(inner);
            continue;
        }
        if current != table {
            continue;
        }
        let Some((lhs, rhs)) = line.split_once('=') else { continue };
        // TOML permits a *quoted* key (`"edition" = "2024"`), which Cargo accepts
        // and treats exactly as the bare spelling. Comparing the raw left-hand side
        // missed it, so a quoted edition key read as *no* edition and the 2015
        // default was applied -- verification then compiled a different edition
        // from Cargo. A dotted key (`edition.workspace`) is not quoted as a whole,
        // so only the bare key is unquoted here.
        let lhs = unquote_toml_key(lhs.trim());
        let rhs = rhs.trim();
        if lhs == format!("{key}.workspace") {
            return Some(if rhs == "true" { "workspace".into() } else { rhs.into() });
        }
        if lhs == key {
            // `edition = { workspace = true }`
            if rhs.starts_with('{') {
                return Some(if rhs.contains("workspace") && rhs.contains("true") {
                    "workspace".into()
                } else {
                    rhs.into()
                });
            }
            return Some(rhs.trim_matches('"').to_string());
        }
    }
    None
}

/// Strip surrounding double quotes from a TOML key, if present.
///
/// A TOML key may be quoted (`"edition" = "2024"`); Cargo reads it identically to
/// the bare spelling. The reader compares keys as strings, so it has to normalise
/// the spelling or a quoted key silently reads as absent.
pub(super) fn unquote_toml_key(k: &str) -> &str {
    k.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or(k)
}

/// Drop a trailing `#` comment, respecting string literals so a `#` inside one is
/// not mistaken for a comment.
pub(super) fn strip_toml_comment(line: &str) -> &str {
    let mut in_str = false;
    let mut prev = '\0';
    for (i, c) in line.char_indices() {
        match c {
            '"' if prev != '\\' => in_str = !in_str,
            '#' if !in_str => return &line[..i],
            _ => {}
        }
        prev = c;
    }
    line
}
