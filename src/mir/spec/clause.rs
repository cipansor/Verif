//! Reading clauses, from a `spec!` block or from documentation.

use crate::mir::spec::contract::FnContract;
use crate::mir::spec::token::Tokens;

const KEYWORDS: [&str; 9] = [
    "requires",
    "ensures",
    "invariant",
    "decreases",
    "variant",
    "unwind",
    "steps",
    "breaks",
    "panics_if",
];

/// Add the clause `keyword: body` to a contract.
fn add(c: &mut FnContract, keyword: &str, body: &str, line: usize) {
    let body = body.trim().to_string();
    if body.is_empty() {
        c.refuse(line, format!("{keyword}: — says nothing"));
        return;
    }
    c.note(line);
    match keyword {
        "requires" => c.requires.push(body),
        "ensures" => c.ensures.push(body),
        // So that no part of the bound is one of a comparison.
        "steps" if body.contains(['<', '>', '=', '|', '&']) => {
            c.ensures.push(format!("steps() <= ({body})"));
        }
        "steps" => c.ensures.push(format!("steps() <= {body}")),
        "invariant" => c.invariants.push(body),
        "decreases" => c.decreases.push(body),
        "panics_if" => c.panics_if.push(body),
        "breaks" => c.breaks.extend(body.split(',').map(|name| name.trim().to_string())),
        "variant" if c.variant.is_none() => c.variant = Some(body),
        "variant" => {
            c.refuse(line, format!("variant: {body} — a second `variant:`; a loop has one measure"))
        }
        // A bound that is not a number must not become the default one.
        "unwind" => match body.parse::<u32>() {
            Ok(n) if n > 0 && c.unwind.is_none() => c.unwind = Some(n),
            Ok(n) if n > 0 => c.refuse(line, format!("unwind: {body} — a second `unwind:`")),
            _ => c.refuse(line, format!("unwind: {body} — `unwind:` needs a positive integer")),
        },
        _ => c.refuse(line, not_a_clause(keyword, &body)),
    }
}

fn not_a_clause(word: &str, body: &str) -> String {
    let hint = match nearest(word) {
        Some(k) => format!("did you mean `{k}:`?"),
        None => format!("a clause is one of `{}:`", KEYWORDS.join(":`, `")),
    };
    format!("{word}: {body} — {hint}")
}

/// Read the block between the brackets at `open`: `keyword: expression,` over and over.
///
/// The macro's own matcher has every piece in that form or the crate does not compile, so
/// a piece without a keyword is the rest of the one before it, cut at a comma inside
/// `::<A, B>`.
pub(super) fn read_block(c: &mut FnContract, t: &Tokens<'_>, open: usize) {
    let mut clauses: Vec<(usize, usize)> = Vec::new();
    for (from, to) in t.split(open + 1, t.close(open), ",", false) {
        match (is_clause_head(t, from), clauses.last_mut()) {
            (false, Some(last)) => last.1 = to,
            _ => clauses.push((from, to)),
        }
    }
    for (from, to) in clauses {
        let line = t.at(from).line;
        match is_clause_head(t, from) {
            true => add(c, t.text(from), &t.source(from + 2, to), line),
            false => c.refuse(line, format!("{} — not a clause", t.source(from, to))),
        }
    }
}

fn is_clause_head(t: &Tokens<'_>, i: usize) -> bool {
    t.ident(i).is_some() && t.text(i + 1) == ":"
}

/// Whether the group at `open` starts like a contract, whatever macro it belongs to.
pub(super) fn looks_like_block(t: &Tokens<'_>, open: usize) -> bool {
    is_clause_head(t, open + 1) && KEYWORDS.contains(&t.text(open + 1))
}

/// Read the clauses in a run of documentation lines, given with their line numbers.
///
/// Documentation is prose, so only a line that begins with a keyword is a clause. One
/// that nearly does is refused: `ensuers: ret == 1` is a claim that would never be
/// checked. A clause goes on over the lines after it for as long as it is unfinished, or
/// they are indented under it, or they begin with an operator.
pub(super) fn read_docs(c: &mut FnContract, lines: &[(usize, String)]) {
    let mut clause: Option<(usize, &str, String, usize)> = None;
    let flush = |c: &mut FnContract, clause: &mut Option<(usize, &str, String, usize)>| {
        if let Some((line, keyword, body, _)) = clause.take() {
            add(c, keyword, &body, line);
        }
    };
    for (line, text) in lines {
        let indent = text.len() - text.trim_start().len();
        let words = unmarked(text.trim());
        if words.is_empty() {
            flush(c, &mut clause);
            continue;
        }
        let (word, rest) = match words.split_once(':') {
            Some((w, r)) if !r.starts_with(':') => (w.trim_end(), Some(r)),
            _ => (words, None),
        };
        if let (Some(k), Some(body)) = (KEYWORDS.iter().find(|k| **k == word), rest) {
            flush(c, &mut clause);
            clause = Some((*line, k, body.trim().to_string(), indent));
            continue;
        }
        if let Some((_, _, body, from)) = &mut clause {
            if unfinished(body) || indent > *from || begins_with_operator(words) {
                body.push(' ');
                body.push_str(words);
                continue;
            }
            flush(c, &mut clause);
        }
        let name = |w: &str| w.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
        match rest {
            Some(body) if name(word) && nearest(word).is_some() => {
                c.refuse(*line, not_a_clause(word, body.trim()));
            }
            _ => {
                if let Some(k) = missing_colon(words) {
                    c.refuse(*line, format!("{words} — a clause is written `{k}: …`"));
                }
            }
        }
    }
    flush(c, &mut clause);
}

/// A documentation line without a list marker or the backquotes around all of it.
fn unmarked(line: &str) -> &str {
    let item = ["- ", "* ", "+ "].iter().find_map(|m| line.strip_prefix(m)).unwrap_or(line);
    let item = item.trim();
    // `* x` that is no clause may be a product going on from the line before.
    if item != line && !KEYWORDS.iter().any(|k| item.trim_start_matches('`').starts_with(k)) {
        return line;
    }
    match item.strip_prefix('`').and_then(|s| s.strip_suffix('`')) {
        Some(code) if !code.contains('`') => code.trim(),
        _ => item,
    }
}

/// Whether an expression cannot end where this text does.
fn unfinished(body: &str) -> bool {
    let depth = |open: char, close: char| {
        body.matches(open).count() as i64 - body.matches(close).count() as i64
    };
    body.is_empty()
        || depth('(', ')') + depth('[', ']') > 0
        || body.ends_with(['+', '-', '*', '/', '%', '&', '|', '^', '=', '<', '>', '!', ','])
}

fn begins_with_operator(line: &str) -> bool {
    let two = ["&&", "||", "==", "!=", "<=", ">=", "<<", ">>"];
    let one = ["+ ", "- ", "* ", "/ ", "% ", "& ", "| ", "^ ", "< ", "> ", ")"];
    two.iter().chain(&one).any(|op| line.starts_with(op))
}

/// The keyword a line like `ensures ret == a` leaves the colon out of.
fn missing_colon(line: &str) -> Option<&'static str> {
    let (word, rest) = line.split_once(char::is_whitespace)?;
    let keyword = KEYWORDS.iter().find(|k| **k == word)?;
    let compares = ["==", "!=", "<", ">"].iter().any(|op| rest.contains(op));
    (compares && crate::mir::contract::parse(rest).is_ok()).then_some(keyword)
}

/// The keyword a word is a typo of: at most two single-character edits away.
fn nearest(word: &str) -> Option<&'static str> {
    // `reads:` and `tracks:` are other words.
    let most = |k: &str| if k == "breaks" { 1 } else { 2 };
    let near = KEYWORDS.into_iter().map(|k| (edits(word, k), k)).filter(|(d, k)| *d <= most(k));
    near.min().map(|(_, k)| k)
}

/// The Levenshtein distance between two words.
fn edits(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.chars().enumerate() {
        let mut corner = std::mem::replace(&mut row[0], i + 1);
        for (j, y) in b.iter().enumerate() {
            let cost = (corner + usize::from(x != *y)).min(row[j] + 1).min(row[j + 1] + 1);
            corner = std::mem::replace(&mut row[j + 1], cost);
        }
    }
    row[b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn docs(lines: &[&str]) -> FnContract {
        let lines: Vec<_> = lines.iter().enumerate().map(|(i, l)| (i + 1, l.to_string())).collect();
        let mut c = FnContract::default();
        read_docs(&mut c, &lines);
        c
    }

    fn block(text: &str) -> FnContract {
        let t = Tokens::read(text).unwrap();
        let mut c = FnContract::default();
        read_block(&mut c, &t, 0);
        c
    }

    #[test]
    fn every_keyword_is_read_from_both_spellings() {
        let d = docs(&[
            " Adds.",
            " requires: a < 5",
            " ensures : ret == a",
            " - invariant: i <= n",
            " `variant: n - i`",
            " decreases: n",
            " unwind: 7",
            " panics_if: a == 9",
        ]);
        let mut b = block(
            "{ requires: a < 5, ensures: ret == a, invariant: i <= n, variant: n - i, \
             decreases: n, unwind: 7, panics_if: a == 9 }",
        );
        assert!(d.unknown.is_empty(), "{:?}", d.unknown);
        assert_eq!((d.line, b.line), (2, 1));
        b.line = d.line;
        assert_eq!(d, b);
    }

    #[test]
    fn a_clause_goes_on_while_it_is_unfinished() {
        let c = docs(&[
            " ensures: ret == a",
            "     + b",
            " requires: (a < 5 ||",
            " b < 5)",
            " requires: a > 0",
            " && b > 0",
            " And this is prose: the end.",
        ]);
        assert_eq!(c.ensures, ["ret == a + b"]);
        assert_eq!(c.requires, ["(a < 5 || b < 5)", "a > 0 && b > 0"]);
        assert!(c.unknown.is_empty(), "{:?}", c.unknown);
    }

    #[test]
    fn a_near_miss_is_refused_and_prose_is_not() {
        for line in ["ensuers: ret == 1", "Requires: a > 0", "ensure: ret == 1", "panic_if: a"] {
            assert_eq!(docs(&[line]).unknown.len(), 1, "{line}");
        }
        for line in ["requires a > 0", "ensures ret == a && b"] {
            assert_eq!(docs(&[line]).unknown.len(), 1, "{line}");
        }
        for line in ["direction: up", "requires nightly", "See `std::ops`.", "type: x < y", "a::b"]
        {
            assert!(docs(&[line]).is_empty(), "{line}");
        }
    }

    #[test]
    fn a_block_may_hold_nothing_but_clauses() {
        assert_eq!(block("{ postcondition: ret == 1 }").unknown.len(), 1);
        assert_eq!(block("{ ensures: }").unknown.len(), 1);
        assert_eq!(block("{ unwind: many, }").unknown.len(), 1);
        assert_eq!(block("{ variant: a, variant: b }").unknown.len(), 1);
        assert_eq!(block("{ ret == 1 }").unknown.len(), 1);
    }

    #[test]
    fn a_comma_inside_an_expression_does_not_end_it() {
        let c = block("{ requires: f::<A, B>(a, b) == 1, ensures: ret == '}' /* , */ }");
        assert_eq!(c.requires, ["f::<A, B>(a, b) == 1"]);
        assert_eq!(c.ensures, ["ret == '}'"]);
    }
}
