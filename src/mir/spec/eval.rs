//! From a clause's text to a predicate.

use crate::mir::parse::Const;
use crate::mir::spec::contract::SpecError;
use crate::mir::spec::field_env::FieldEnv;
use crate::mir::spec::parser::Parser;
use crate::mir::spec::rewrite::rewrite_fields;
use crate::smt::{Pred, Var};
use std::collections::{BTreeMap, BTreeSet};

/// Turn a `requires` contract into a predicate over the named arguments.
pub fn eval_requires(
    text: &str,
    args: &BTreeMap<String, Var>,
    signed: &BTreeSet<String>,
    fields: &FieldEnv,
) -> Result<Pred, SpecError> {
    let orig = text;
    let text = rewrite_fields(text, fields)?;
    let mut names = args.clone();
    names.extend(fields.vars.iter().map(|(k, v)| (k.clone(), *v)));
    let mut sgn = signed.clone();
    sgn.extend(fields.signed.iter().cloned());
    let mut p = Parser::new(&text, &names, None, &sgn, false);
    p.variant_consts = fields.variant_consts.clone();
    p.enum_args = fields.enum_args.clone();
    p.consts = fields.consts.clone();
    let pred = p.parse_or().map_err(|e| e.about(orig))?;
    p.expect_end().map_err(|e| e.about(orig))?;
    Ok(pred)
}

/// The refusal when a bare `ret` names an aggregate return, which has no single
/// word. The contract has to name a component instead.
pub const RET_IS_AGGREGATE: &str = "the return type is an aggregate, so `ret` has no single value; name a component such as `ret.0`";

/// The refusal when a bare `ret` names a scalar return whose value the run does
/// not know on this path -- an unmodelled read, or a deref with no backing.
///
/// It is a *different* problem from an aggregate return, and saying "the return
/// type is an aggregate" here would be false: the return type is a plain `u8`,
/// and the reader would go looking for a tuple that does not exist.
pub const RET_IS_UNKNOWN: &str = "the return value is not known on this path";

/// Turn an `ensures` contract into a predicate over the arguments and `ret`.
#[allow(clippy::too_many_arguments)]
pub fn eval_ensures(
    text: &str,
    args: &BTreeMap<String, Var>,
    ret: Option<Var>,
    ret_absent: &'static str,
    signed: &BTreeSet<String>,
    ret_signed: bool,
    fields: &FieldEnv,
    old_args: &BTreeMap<String, Var>,
) -> Result<Pred, SpecError> {
    let orig = text;
    let text = rewrite_fields(text, fields)?;
    let mut names = args.clone();
    names.extend(fields.vars.iter().map(|(k, v)| (k.clone(), *v)));
    let mut sgn = signed.clone();
    sgn.extend(fields.signed.iter().cloned());
    let mut p = Parser::new(&text, &names, ret, &sgn, ret_signed);
    p.ret_absent = ret_absent;
    p.variant_consts = fields.variant_consts.clone();
    p.enum_args = fields.enum_args.clone();
    p.consts = fields.consts.clone();
    p.old_args = old_args.clone();
    p.ret_enum_tags = fields.ret_enum_tags;
    p.ret_payload_guards = fields.ret_payload_guards.clone();
    let pred = p.parse_or().map_err(|e| e.about(orig))?;
    p.expect_end().map_err(|e| e.about(orig))?;
    Ok(pred)
}

/// Turn a loop `invariant:` into a predicate over the function's locals.
///
/// `names` maps a source-level name to the variable standing for that local at
/// the loop head. It is the same expression language as `requires` / `ensures`,
/// but the identifiers resolve against locals (`s`, `i`) rather than only
/// parameters, because a loop invariant is usually about the accumulator.
///
/// A name that resolves to nothing is an error rather than a fresh variable:
/// a typo in an invariant must not become an unconstrained unknown that makes
/// the induction hypothesis vacuous.
pub fn eval_invariant(
    text: &str,
    names: &BTreeMap<String, Var>,
    signed: &BTreeSet<String>,
    consts: &BTreeMap<String, Const>,
) -> Result<Pred, SpecError> {
    let mut p = Parser::new(text, names, None, signed, false);
    p.consts = consts.clone();
    let pred = p.parse_or()?;
    p.expect_end()?;
    Ok(pred)
}

/// Read a `decreases:` measure as a *value* rather than a predicate.
///
/// A measure is an expression, not a proposition: `decreases: n` or `decreases:
/// len - i` names the quantity the induction counts down. So this parses at the
/// expression level and returns the term with its signedness, rather than a
/// `Pred`.
///
/// The signedness matters because the decrease test is `m < m_entry`, and the
/// relation that means is the measure's own: a signed measure compares with
/// `slt` and an unsigned one with `ult`. A measure that does not resolve is an
/// error, for the same reason an invariant that does not resolve is: a typo must
/// not become an unconstrained value that makes the decrease test vacuous and the
/// induction unsound.
pub fn eval_measure(
    text: &str,
    names: &BTreeMap<String, Var>,
    signed: &BTreeSet<String>,
    consts: &BTreeMap<String, Const>,
) -> Result<(Var, bool), SpecError> {
    let mut p = Parser::new(text, names, None, signed, false);
    p.consts = consts.clone();
    let (v, sgn) = p.parse_expr()?;
    p.expect_end()?;
    Ok((v, sgn.eval()))
}
