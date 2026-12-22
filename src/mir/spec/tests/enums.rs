//! Standard enums in arguments and return types.

use crate::mir::parse::Ty;
use crate::mir::spec::eval::{RET_IS_UNKNOWN, eval_ensures, eval_requires};
use crate::mir::spec::field_env::FieldEnv;
use crate::mir::spec::layout::{enum_ret_discriminants, std_enum_def};
use crate::mir::spec::tests::support::def;
use crate::smt;
use std::collections::{BTreeMap, BTreeSet};

/// The two standard enums a real function reads are reconstructed from the
/// type's own generic arguments, with the payloads at their declared widths.
#[test]
fn a_standard_enum_argument_gets_a_layout() {
    let o = std_enum_def("Option<u8>").expect("Option<u8> has a layout");
    assert_eq!(o.index_of("None"), Some(0));
    assert_eq!(o.index_of("Some"), Some(1));
    assert_eq!(o.tag_width(), 1);
    assert_eq!(o.variants[1].1, vec![Ty::U8], "`Some` carries the type argument");

    let r = std_enum_def("Result<u8, u16>").expect("Result<u8, u16> has a layout");
    assert_eq!(r.index_of("Ok"), Some(0));
    assert_eq!(r.index_of("Err"), Some(1));
    assert_eq!(r.variants[0].1, vec![Ty::U8], "`Ok` carries the first argument");
    assert_eq!(r.variants[1].1, vec![Ty::U16], "`Err` carries the second");
}

/// The argument split is top-level, so a nested type stays one argument.
#[test]
fn a_nested_standard_enum_payload_is_one_type() {
    let r = std_enum_def("Result<Option<u8>, u8>").expect("nested Result has a layout");
    assert_eq!(r.variants[0].1, vec![Ty::Other("Option<u8>".into())]);
    assert_eq!(r.variants[1].1, vec![Ty::U8]);
}

/// A spelling that is not `Option`/`Result`, or is malformed, is refused
/// rather than guessed -- an unrecognised type must leave the argument
/// unbound so the function is refused, not modelled at the wrong width.
#[test]
fn a_non_standard_or_malformed_name_is_refused() {
    assert!(std_enum_def("Mode").is_none());
    assert!(std_enum_def("Option").is_none(), "no type argument is not Option<T>");
    assert!(std_enum_def("Option<u8>X").is_none(), "trailing text is not Option<u8>");
    assert!(std_enum_def("Result<u8>").is_none(), "Result needs two arguments");
}

/// The two standard enums' return discriminants: `Ok` is 0 and `Err` is 1 for
/// `Result`, `Some` is 1 and `None` is 0 for `Option`. A declared enum resolves
/// through its own layout; a non-enum return is `None`, so the methods are
/// refused rather than tested against a tag that does not exist.
#[test]
fn an_enum_return_type_gives_its_discriminants() {
    let none = BTreeMap::new();
    assert_eq!(
        enum_ret_discriminants(&Ty::Other("Result<u8, u8>".into()), &none),
        Some((0, 1)),
        "Result: Ok is 0, Err is 1"
    );
    assert_eq!(
        enum_ret_discriminants(&Ty::Other("Option<u8>".into()), &none),
        Some((1, 0)),
        "Option: Some is 1, None is 0"
    );
    assert_eq!(
        enum_ret_discriminants(&Ty::Other("Option::<u8>".into()), &none),
        Some((1, 0)),
        "a turbofished spelling is the same type"
    );
    assert_eq!(enum_ret_discriminants(&Ty::U8, &none), None, "a scalar has no tag");
    assert_eq!(
        enum_ret_discriminants(&Ty::Other("Mode".into()), &none),
        None,
        "a non-standard name is not a tag"
    );
    // A *declared* enum resolves through its layout, keyed by the short name.
    let mut enums = BTreeMap::new();
    enums.insert("E".to_string(), def("pub enum E { Ok(u8), Err }"));
    assert_eq!(
        enum_ret_discriminants(&Ty::Other("E".into()), &enums),
        Some((0, 1)),
        "a declared enum uses its own discriminants"
    );
}

/// `ret.is_ok()` / `ret.is_some()` / `ret.is_err()` / `ret.is_none()` read the
/// return place's *tag*, and a non-enum return refuses them.
///
/// The values are evaluated on the engine at both discriminants, so a method
/// that tested the wrong tag (or read the tag as a constant) shows up as a
/// wrong boolean, not a compile error.
#[test]
fn an_enum_return_reads_the_discriminant_methods() {
    let tag = smt::var_named(1, 64);
    let mut fields = FieldEnv::default();
    // Result: Ok is 0, Err is 1.
    fields.bind_ret_enum(tag, 0, 1);
    let args = BTreeMap::new();
    let signed = BTreeSet::new();
    let old = BTreeMap::new();
    let at = |k: u64| move |i: u32| if i == 1 { Some(k) } else { None };
    let read = |text: &str| {
        eval_ensures(text, &args, Some(tag), RET_IS_UNKNOWN, &signed, false, &fields, &old)
            .unwrap_or_else(|e| panic!("`{text}` must parse: {e}"))
    };
    for (text, on_ok, on_err) in [
        ("ret.is_ok()", true, false),
        ("ret.is_err()", false, true),
        ("ret.is_ok() || ret.is_err()", true, true),
        ("ret.is_ok() && ret.is_err()", false, false),
    ] {
        let p = read(text);
        assert_eq!(smt::evaluate_pred(p, at(0)), Some(on_ok), "`{text}` at the Ok tag (0)");
        assert_eq!(smt::evaluate_pred(p, at(1)), Some(on_err), "`{text}` at the Err tag (1)");
    }
    // A non-enum return: the method names a tag that does not exist, so the
    // contract is refused rather than read against a fabricated value.
    let plain = FieldEnv::default();
    let err =
        eval_ensures("ret.is_ok()", &args, Some(tag), RET_IS_UNKNOWN, &signed, false, &plain, &old);
    assert!(err.is_err(), "`ret.is_ok()` on a non-enum return must be refused");
}

/// A bare payload read on an enum return (`ret.Ok`, `ret.Some`) is *guarded on
/// the discriminant*: the clause is `tag == disc => clause`, so it is vacuous on
/// the other variant.
///
/// The guard is the whole content: a payload exists only on the variant's paths.
/// Evaluated at the payload's own tag the clause is checked, and at the *other*
/// tag it is vacuously true -- which a model that bound the payload with no
/// guard would get wrong (it would check the clause on every path).
#[test]
fn an_enum_return_reads_a_payload_guarded_on_the_discriminant() {
    let tag = smt::var_named(1, 1);
    let ok = smt::var_named(2, 8);
    let mut fields = FieldEnv::default();
    fields.bind_ret_enum(tag, 0, 1);
    fields.bind_ret_payload("Ok", ok, tag, 0, false);
    let args = BTreeMap::new();
    let signed = BTreeSet::new();
    let old = BTreeMap::new();
    // `Ok` is the success discriminant (0), so the guard is `tag == 0`.
    let at = |t: u64, o: u64| {
        move |i: u32| match i {
            1 => Some(t),
            2 => Some(o),
            _ => None,
        }
    };
    let read = |text: &str| {
        eval_ensures(text, &args, Some(tag), RET_IS_UNKNOWN, &signed, false, &fields, &old)
            .unwrap_or_else(|e| panic!("`{text}` must parse: {e}"))
    };
    let p = read("ret.Ok <= 9");
    // On the `Ok` path the clause is checked: the payload's own bound decides.
    assert_eq!(smt::evaluate_pred(p, at(0, 9)), Some(true), "Ok tag, payload 9");
    assert_eq!(smt::evaluate_pred(p, at(0, 10)), Some(false), "Ok tag, payload 10");
    // On the `Err` path there is no `Ok` payload, so the clause is *vacuously*
    // true whatever the (unconstrained) payload variable holds -- which is the
    // whole reason for the guard.
    assert_eq!(smt::evaluate_pred(p, at(1, 10)), Some(true), "Err tag is vacuous");
    // An unguarded reading would refute the clause on the Err path, so this is
    // the evidence the guard is load-bearing rather than decorative.
    assert_ne!(smt::evaluate_pred(p, at(1, 10)), Some(false), "must not check on Err");
}

/// The same discriminant methods on an enum-typed *argument*: `r.is_ok()` reads
/// the argument's tag, which the binder records under `r__tag`, and the
/// discriminants come from the variant constants it recorded.
#[test]
fn an_enum_argument_reads_the_discriminant_methods() {
    let tag = smt::var_named(7, 1);
    let mut args = BTreeMap::new();
    args.insert("r__tag".to_string(), tag);
    let mut fields = FieldEnv::default();
    fields.variant_consts.insert("r::Ok".to_string(), (0, 1));
    fields.variant_consts.insert("r::Err".to_string(), (1, 1));
    let signed = BTreeSet::new();
    let at = |k: u64| move |i: u32| if i == 7 { Some(k) } else { None };
    let read = |text: &str| {
        eval_requires(text, &args, &signed, &fields)
            .unwrap_or_else(|e| panic!("`{text}` must parse: {e}"))
    };
    assert_eq!(smt::evaluate_pred(read("r.is_ok()"), at(0)), Some(true), "Ok tag");
    assert_eq!(smt::evaluate_pred(read("r.is_ok()"), at(1)), Some(false), "Err tag");
    assert_eq!(smt::evaluate_pred(read("r.is_err()"), at(1)), Some(true), "Err tag");
    assert_eq!(
        smt::evaluate_pred(read("r.is_ok() || r.is_err()"), at(1)),
        Some(true),
        "the disjunction is a tautology"
    );
    assert_eq!(
        smt::evaluate_pred(read("r.is_ok() && r.is_err()"), at(0)),
        Some(false),
        "the conjunction is refutable"
    );
}
