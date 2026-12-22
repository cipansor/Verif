//! Parser levels that yield a predicate, and the payload guards they need.

use crate::mir::spec::contract::SpecError;
use crate::mir::spec::parser::Parser;
use crate::mir::spec::token::Tok;
use crate::smt;
use crate::smt::Pred;

impl<'a> Parser<'a> {
    pub(super) fn parse_or(&mut self) -> Result<Pred, SpecError> {
        let mut left = self.parse_and()?;
        while self.eat_op("||") {
            let right = self.parse_and()?;
            left = smt::or(left, right);
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Pred, SpecError> {
        let start = self.pos;
        let left = self.parse_cmp()?;
        let mut left = self.guard_ret_payloads(start, self.pos, left);
        while self.eat_op("&&") {
            let start = self.pos;
            let right = self.parse_cmp()?;
            let right = self.guard_ret_payloads(start, self.pos, right);
            left = smt::and(left, right);
        }
        Ok(left)
    }

    /// Guard a clause on the discriminant of any `ret.<Variant>` payload it names.
    ///
    /// A payload exists only on the paths whose tag is that variant, so a clause
    /// naming one is checked as `tag == disc => clause`: on the other variant's
    /// paths it is vacuously true, which is the only meaningful reading. Without
    /// the guard the payload would be compared on *every* path, against a value it
    /// does not have -- a wrong value, not a weaker proof. The guard is applied per
    /// top-level `&&` conjunct (`parse_and`), so `ret.Ok <= n && ret.Err <= m`
    /// checks each payload only on its own variant's paths.
    ///
    /// The names are the *mangled* ones `rewrite_fields` emits (`ret__v_Ok`), and
    /// the scan is over the tokens the conjunct consumed, so the guard is found
    /// wherever in the clause the payload appears -- under a comparison, a cast, or
    /// a nested `+`.
    fn guard_ret_payloads(&self, from: usize, to: usize, p: Pred) -> Pred {
        if self.ret_payload_guards.is_empty() {
            return p;
        }
        // Inside the operand of a `!` the clause is *not* guarded here: the guard
        // belongs outside the negation (`tag == 0 => payload != 9`, not
        // `tag == 0 => payload == 9` negated). `parse_cmp`'s `!` arm applies it to
        // the whole negated predicate once the operand is parsed.
        if self.in_negation {
            return p;
        }
        let mut guard: Option<Pred> = None;
        for (i, t) in self.toks[from..to.min(self.toks.len())].iter().enumerate() {
            // A payload name inside a parenthesized group is already guarded by the
            // group's own inner conjuncts; re-guarding it here would combine two
            // different discriminants into an unsatisfiable guard (see
            // `guarded_groups`).
            let idx = from + i;
            if self.guarded_groups.iter().any(|(s, e)| idx >= *s && idx < *e) {
                continue;
            }
            if let Tok::Ident(name) = t {
                if let Some((tag, disc)) = self.ret_payload_guards.get(name) {
                    let g = smt::eq_const(*tag, *disc);
                    guard = Some(match guard {
                        None => g,
                        Some(prev) => smt::and(prev, g),
                    });
                }
            }
        }
        match guard {
            None => p,
            Some(g) => smt::implies(g, p),
        }
    }

    /// The discriminant guard for the payload names in `[from, to)`, as a bare
    /// predicate, and the number of *distinct* discriminants those names carry.
    ///
    /// The `!` arm of [`Self::parse_cmp`] uses this to re-guard a *negated* payload
    /// clause: the clause's payload names are scoped to their variant, and the scope
    /// wraps the whole clause, so the guard is `tag == disc => !clause` rather than
    /// `!(tag == disc => clause)`. The two differ on the other variant's paths --
    /// the second is false there, a false refutation, and the first is true, the
    /// vacuous reading a payload clause is supposed to have. Multiple names of *one*
    /// discriminant are conjoined (the reading `parse_and` gives the positive
    /// spelling); names of *different* discriminants cannot share one scope, so the
    /// caller refuses that shape rather than conjoining two contradictory guards.
    ///
    /// Unlike [`Self::guard_ret_payloads`] this scans *every* token in the range,
    /// `guarded_groups` included: it runs on the operand of a `!`, whose inner
    /// predicate groups are exactly the clauses the negation scopes, so their
    /// payloads must be re-guarded from outside the negation.
    pub(super) fn ret_payload_guard_for(&self, from: usize, to: usize) -> (Option<Pred>, usize) {
        if self.ret_payload_guards.is_empty() {
            return (None, 0);
        }
        let mut guard: Option<Pred> = None;
        let mut discs: Vec<u64> = Vec::new();
        for t in &self.toks[from..to.min(self.toks.len())] {
            if let Tok::Ident(name) = t {
                if let Some((tag, disc)) = self.ret_payload_guards.get(name) {
                    if !discs.contains(disc) {
                        discs.push(*disc);
                    }
                    let g = smt::eq_const(*tag, *disc);
                    guard = Some(match guard {
                        None => g,
                        Some(prev) => smt::and(prev, g),
                    });
                }
            }
        }
        (guard, discs.len())
    }
}
