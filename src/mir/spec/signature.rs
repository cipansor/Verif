//! Function signatures read from source, for contracts whose body is elsewhere.

use crate::mir::parse::{Ty, split_top_level};
use crate::mir::spec::contract::ParamSlot;
use crate::mir::spec::lexer::{Lex, Lit, code_of_line, count_braces, mask_leading_comments};

/// The parameter list and return type of an `fn` item, from its source signature.
///
/// This exists for the *callee outside the dump*: its body is not in the MIR, so
/// the `debug` bindings the executor usually reads a parameter's name from do not
/// exist, and the contract's `requires` has to be attached to an argument
/// positionally. A signature that cannot be read leaves both lists empty and the
/// call is refused, which is the safe direction: binding `requires: n <= 10` to
/// whatever argument happens to be first would prove a precondition nobody stated.
///
/// The parser is deliberately shallow. It takes the text between the parameter
/// list's parentheses and the text after `->`, splits the parameters on top-level
/// commas (so `&[u8; 4]`, `(u8, u8)` and `fn(u8) -> u8` stay whole), and reads the
/// text before each parameter's `:` as its name, dropping a leading `mut `. So
/// `mut x: u32` and `x: u32` are both `x`. Anything else before the colon -- `_`,
/// `self`, a destructuring pattern -- stops the whole list, because a positional
/// bind that is short by one would shift every later argument onto the wrong
/// parameter.
///
/// The return type is the text between `->` and the body's `{` (or a `;` for a
/// declaration), trimmed. A function with no `->` returns `()`.
/// Whether the `fn` item starting on line `start` has a body.
///
/// A trait *declaration* (`fn f(&self) -> u8;`) has none. That is what makes it a
/// promise to be inherited rather than a function to be checked: rustc emits no MIR
/// for it, so a caller that treats it as an ordinary item reports it `missing`
/// forever.
///
/// The scan stops at the first `{` or `;` reached outside line comments and outside
/// *any* bracketing, so a `;` that belongs to a bracketed type is not mistaken for
/// the declaration's own terminator. That is not hypothetical: `fn f(&self) -> [u8; 4]
/// { … }` has a `;` before its body brace, and reading it as the terminator would
/// file a *default* -- a real function with MIR -- as a bodyless declaration, so its
/// contract would be inherited by implementations instead of checked on its own
/// body. The same shape appears in `impl Trait<{ … }>` and in a parenthesised
/// argument list.
///
/// Quote characters are deliberately *not* treated as literals. A lifetime
/// (`fn f<'a>(&'a self) -> &'a u8`) looks like an opening `'` with no close, and a
/// scanner that skipped to the next `'` would swallow the closing `)` and then
/// refuse a real body as a declaration. A char or string literal in a *signature* is
/// not a shape that occurs, so the bracket depth alone is the honest rule.
///
/// Angle brackets stop counting once the first `>` returns to zero, so a later `<`
/// is the comparison operator rather than a bracket. Only the header is read, and it
/// may wrap over several lines.
pub(super) fn fn_has_body(lines: &[&str], start: usize) -> bool {
    let mut angle = 0i32;
    let mut round = 0i32;
    let mut square = 0i32;
    let mut seen_angle = false;
    for raw in &lines[start..] {
        let head = mask_leading_comments(raw);
        let mut line: &str = &head;
        if let Some(i) = line.find("//") {
            line = &line[..i];
        }
        for c in line.chars() {
            match c {
                '<' if !seen_angle => {
                    angle += 1;
                    seen_angle = true;
                }
                '<' if angle > 0 => angle += 1,
                '>' if angle > 0 => angle -= 1,
                '(' => round += 1,
                ')' => round -= 1,
                '[' => square += 1,
                ']' => square -= 1,
                '{' if angle == 0 && round <= 0 && square <= 0 => return true,
                ';' if angle == 0 && round <= 0 && square <= 0 => return false,
                _ => {}
            }
        }
    }
    false
}

#[cfg(test)]
pub(super) fn fn_signature(line: &str) -> (Vec<(String, Ty)>, Option<Ty>) {
    let (params, ret, _) = fn_signature_full(line);
    (params, ret)
}

/// A source signature: `(params, return, slots)`.
///
/// The three travel together and are all derived from one line, so a named alias
/// keeps the reader's signature honest about that rather than repeating a
/// three-element tuple at each use. See [`fn_signature_full`].
pub(super) type SourceSignature = (Vec<(String, Ty)>, Option<Ty>, Option<Vec<ParamSlot>>);

/// The parameter list of a **free** function in `source`, by its report name.
///
/// Used by `cargo verif --emit-test` (U3) to build a call to a refuted function
/// from a counterexample: the *values* come from the counterexample, the *order*
/// from this. `None` for a method (a report key containing `::` -- the receiver
/// makes the positional call ambiguous), for a name not found, or for a list the
/// reader cannot read whole. A caller must refuse on `None` rather than guess an
/// order: a call with the wrong argument order is a test that does not reproduce
/// the counterexample.
pub fn function_params(source: &str, name: &str) -> Option<Vec<(String, Ty)>> {
    if name.contains("::") {
        return None;
    }
    let needle = format!("fn {name}(");
    let mut depth: i32 = 0;
    let mut lex = Lex { block: 0, lit: Lit::None };
    for line in source.lines() {
        // Comments (line and block, the latter across lines) are removed first, so a
        // `// fn bad(b, a)` or a `/* … { … */` above the real declaration neither
        // matches nor unbalances the brace count.
        let code = code_of_line(line, &mut lex);
        if let Some(pos) = code.find(&needle) {
            // A *top-level* declaration only: a `fn` inside `impl`/`trait` is a method
            // and inside `mod` is a module item, neither callable as a bare name.
            // Depth is taken *at the `fn`*, not at the line start, so a one-line
            // `impl S { fn m(..) {} }` is seen as nested.
            let at_top = depth + count_braces(&code[..pos]) == 0;
            let word_before =
                code[..pos].chars().last().is_some_and(|c| c.is_alphanumeric() || c == '_');
            if at_top && !word_before {
                // `fn_signature_full` returns `None` slots for a list it could not
                // read whole; an empty-but-readable list is `Some(vec![])`.
                let (params, _ret, slots) = fn_signature_full(&code[pos..]);
                return slots.map(|_| params);
            }
        }
        depth = (depth + count_braces(&code)).max(0);
    }
    None
}

/// The signature reader, keeping the *positions*.
///
/// [`fn_signature`] is the call route's view: it drops a receiver, because a
/// call's argument list has none. This one keeps every slot, receiver included,
/// because the body route has to align a trait declaration's parameters with an
/// implementation's by position -- and the receiver holds one. See
/// [`FnContract::slots`].
///
/// The third component is `None` when the signature could not be read *whole*,
/// which is the only case in which a caller may not align by position.
pub(super) fn fn_signature_full(line: &str) -> SourceSignature {
    let Some(open) = line.find('(') else {
        return (Vec::new(), None, None);
    };
    // The parameter list runs to its *matching* close paren, not the first one: a
    // parameter whose type is itself parenthesised (`a: (u8, u8)`) puts a `)`
    // inside the list, and stopping there would read `a: (u8, u8` as the whole
    // signature -- a list short by one parameter, which the positional bind would
    // then attach the wrong argument to. A signature that wraps onto a later line
    // is not read here, and the empty list it produces refuses the call rather
    // than binding wrongly.
    let mut depth = 0usize;
    let mut close = None;
    for (i, ch) in line[open..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(open + i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(close) = close else {
        return (Vec::new(), None, None);
    };
    let mut params = Vec::new();
    let mut slots = Vec::new();
    let list = line[open + 1..close].trim();
    if !list.is_empty() {
        for part in split_top_level(list, ',') {
            let part = part.trim();
            if part.is_empty() {
                continue;
            }
            // A receiver is a slot but names no value: `self`, `&self`,
            // `&mut self`, `mut self`. It has no `name: Type` form, so the
            // `name: Type` reader below would reject the whole signature and lose
            // every other position with it.
            if is_receiver(part) {
                slots.push(ParamSlot::Receiver);
                continue;
            }
            // `name: Type`, with an optional `mut`/`ref` before the name and a
            // pattern (`_`) in place of one.
            let Some(colon) = part.find(':') else {
                return (Vec::new(), None, None);
            };
            let before = part[..colon].trim();
            let name = before.strip_prefix("mut ").unwrap_or(before).trim().to_string();
            // A pattern (`_`, `(a, b)`) has no single name to bind.
            if name.is_empty()
                || name == "_"
                || !name.chars().all(|c| c.is_alphanumeric() || c == '_')
            {
                return (Vec::new(), None, None);
            }
            params.push((name.clone(), Ty::parse(part[colon + 1..].trim())));
            slots.push(ParamSlot::Named(name));
        }
    }
    // The return type: after `->`, up to the body's `{` or the declaration's `;`.
    //
    // The terminator has to be on *this* line. A return type that wraps to the
    // next one leaves nothing between `->` and the end of the line, and reading
    // that as `Ty::Other("")` would make a signed return unsigned: a caller
    // testing `ext() < 0` would take the unsigned branch and could verify a false
    // postcondition. Refusing the whole signature is the safe answer, and it is
    // the same discipline the parameter list already follows.
    let after = &line[close..];
    let ret = match after.find("->") {
        None if after.contains(['{', ';']) => Some(Ty::Unit),
        // The header goes on, and what it returns may be on the next line.
        None => return (Vec::new(), None, None),
        Some(i) => {
            let rest = &after[i + 2..];
            match rest.find(['{', ';']) {
                Some(end) => Some(Ty::parse(rest[..end].trim())),
                // Nothing terminates the return type on this line. An empty
                // remainder is the wrapped case; a *non*-empty remainder with no
                // terminator is a header that continues on the next line.
                None => return (Vec::new(), None, None),
            }
        }
    };
    (params, ret, Some(slots))
}

/// True when a parameter is a receiver rather than a `name: Type`.
///
/// Covers `self`, `&self`, `&mut self`, `mut self`, and the `self: Box<Self>`
/// spelling, whose `:` is inside the receiver rather than after a name.
fn is_receiver(part: &str) -> bool {
    let t = part.trim();
    let t = t.strip_prefix("mut ").unwrap_or(t).trim();
    if t == "self" {
        return true;
    }
    if let Some(rest) = t.strip_prefix("&mut ") {
        return rest.trim() == "self";
    }
    if let Some(rest) = t.strip_prefix('&') {
        return rest.trim() == "self";
    }
    // `self: Box<Self>`, `self: &Self`, …
    t.split(':').next().map(|n| n.trim()) == Some("self")
}

pub(super) fn fn_name(line: &str) -> Option<String> {
    let t = line.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim();
    let rest = t.strip_prefix("const ").unwrap_or(t).trim();
    let rest = rest.strip_prefix("async ").unwrap_or(rest).trim();
    let rest = rest.strip_prefix("unsafe ").unwrap_or(rest).trim();
    let rest = rest.strip_prefix("extern \"C\" ").unwrap_or(rest).trim();
    let rest = rest.strip_prefix("fn ")?;
    let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    if name.is_empty() { None } else { Some(name) }
}
