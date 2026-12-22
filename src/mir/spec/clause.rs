//! One clause: its keyword, its body, and the near misses that must be refused.

use crate::mir::spec::contract::FnContract;
use crate::mir::spec::extract::body_after;

/// Apply one clause's text to `pending`, whichever spelling produced it.
///
/// `lineno` is 1-based and used only for a diagnostic, so a refusal names the
/// line a reader can find. Both the `///` path and the in-code block go through
/// here; a second copy of this match is a second chance for the two spellings to
/// disagree about what `variant:` or an unknown clause does.
///
/// The keyword and its colon are split apart, so `requires : true` -- what a comment
/// before the colon becomes -- reads as a precondition. Rust's matcher is
/// `$clause:ident : $body:expr`, which allows that spacing.
pub(super) fn take_clause(pending: &mut FnContract, text: &str, lineno: usize, from_block: bool) {
    let t = text.trim();
    if t.is_empty() {
        return;
    }
    // Split the keyword from its body at the first colon, allowing whitespace
    // between them: Rust's matcher is `$clause:ident : $body:expr`, which accepts a
    // comment (now a space) or plain spacing before the colon. Matching the literal
    // `requires:` refused `requires : true` -- valid syntax -- so a comment before
    // the colon silently dropped the clause and skipped the function.
    let (keyword, rest) = match t.split_once(':') {
        Some((k, r)) => (k.trim(), Some(r)),
        None => (t, None),
    };
    if let Some(r) = body_after(keyword, rest, "requires") {
        pending.requires.push(r.trim().to_string());
    } else if let Some(r) = body_after(keyword, rest, "ensures") {
        pending.ensures.push(r.trim().to_string());
    } else if let Some(r) = body_after(keyword, rest, "invariant") {
        pending.invariants.push(r.trim().to_string());
    } else if let Some(r) = body_after(keyword, rest, "decreases") {
        pending.decreases.push(r.trim().to_string());
    } else if let Some(r) = body_after(keyword, rest, "variant") {
        // A loop termination measure. Two would disagree, so a second is
        // recorded as an unknown clause and the function is refused -- the same
        // discipline as several `invariant:`.
        if pending.variant.is_some() {
            pending
                .unknown
                .push((lineno, format!("{t} — a second `variant:`; the first is the measure")));
        } else {
            pending.variant = Some(r.trim().to_string());
        }
    } else if let Some(r) = body_after(keyword, rest, "unwind") {
        // A loop-unwinding bound. It has to be a positive integer: a non-numeric
        // or zero value is refused rather than defaulted, so a typo cannot
        // silently fall back to `DEFAULT_UNWIND`.
        match r.trim().parse::<u32>() {
            Ok(n) if n > 0 => pending.unwind = Some(n),
            _ => {
                pending.unknown.push((lineno, format!("{t} — `unwind:` needs a positive integer")))
            }
        }
    } else if let Some(note) = clause_shaped_word(t) {
        // A line that reads like a clause but is not one this frontend takes. A
        // typo (`ensuers:`) would otherwise be dropped and the function verified
        // with no postcondition at all; a `variant:` would be ignored although
        // the reader expects it honoured. Recorded and refused, never dropped.
        pending.unknown.push((lineno, format!("{t} — {note}")));
    } else if from_block && looks_like_clause(t) {
        // Inside a `spec! { … }` block every piece is *guaranteed* by the matcher
        // (`$($clause:ident : $body:expr,)*`) to be `ident : expr`, so an unknown
        // keyword here is not prose -- it is a clause the author wrote and this
        // frontend does not take. `postcondition: ret == 1` is nine edits from
        // every keyword, so the typo heuristic above does not fire, and the clause
        // was dropped silently: a function returning 0 was reported `Verified`
        // against a postcondition nobody read. A doc comment may be prose; a block
        // may not, so the block is strict.
        pending.unknown.push((
            lineno,
            format!("{t} — not a clause this frontend takes (`requires:`, `ensures:`, `invariant:`, `decreases:`, `variant:`, `unwind:`); a `spec!` block may not contain prose"),
        ));
    }
}

/// True when `t` is shaped `ident: …` -- an identifier, a colon, then a body.
///
/// This is the shape `spec!`'s matcher requires, so it distinguishes a clause the
/// author wrote from a fragment of a malformed block. It is deliberately narrower
/// than [`clause_shaped_word`]: that one guesses at typos, and this one does not
/// guess at all, because inside a block the shape is a promise rustc has kept.
fn looks_like_clause(t: &str) -> bool {
    let Some((word, body)) = t.split_once(':') else {
        return false;
    };
    let word = word.trim();
    !word.is_empty()
        && word.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !body.trim().is_empty()
}

/// A note explaining why a clause-shaped doc-comment line was not taken, when
/// the line reads like a clause but is not one of the five the frontend accepts
/// (`requires:`, `ensures:`, `invariant:`, `decreases:`, `variant:`).
///
/// The shape that reaches here is a *typo*: `ensuers:` and `requiers:` are one
/// transposition from a real keyword. That is the dangerous case, because the
/// clause would otherwise be dropped and the function verified without it -- a
/// postcondition that is never checked reads as a green report. The note names
/// the keyword the line looks like.
///
/// Ordinary prose (`direction:`, `type:`) is more than two edits from every
/// keyword and is left as documentation, so a sentence that merely contains a
/// colon does not fire this.
fn clause_shaped_word(t: &str) -> Option<String> {
    const KEYWORDS: [&str; 6] =
        ["requires", "ensures", "invariant", "decreases", "variant", "unwind"];
    let word = t.split(':').next()?.trim();
    // A clause keyword is a bare identifier; anything else is prose or a value.
    if word.is_empty() || !word.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    KEYWORDS
        .into_iter()
        .filter(|k| edit_distance_at_most_two(word, k))
        .min_by_key(|k| edit_distance(word, k))
        .map(|k| format!("did you mean `{k}:`?"))
}

/// True when `a` and `b` are within two single-character edits of each other.
///
/// A bounded Levenshtein: the band is two, so a word that differs by a typo
/// (`ensuers` vs `ensures`) is caught and a different word (`direction`) is not.
/// The bound is what keeps this from firing on prose.
fn edit_distance_at_most_two(a: &str, b: &str) -> bool {
    edit_distance(a, b) <= 2
}

/// The Levenshtein distance between two short words, saturating at 3.
fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    if a.len().abs_diff(b.len()) > 2 {
        return 3;
    }
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0usize; b.len() + 1];
    for (i, ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let sub = prev[j] + usize::from(ca != cb);
            cur[j + 1] = sub.min(prev[j + 1] + 1).min(cur[j] + 1);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}
