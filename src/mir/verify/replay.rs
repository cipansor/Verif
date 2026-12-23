//! Turning a counterexample into a `#[test]`.

use crate::mir::parse::Ty;
use crate::mir::spec::Specs;
use crate::mir::spec::krate::{Owner, Param};
use crate::mir::verify::report::{FileReport, FnOutcome};

/// Emit a `#[test]` that calls a function on the input that makes it panic.
///
/// The test fails for as long as the function panics there, and passes once it is fixed.
/// The values are the counterexample's, in the order of the parameters in the source.
/// `profile` is the Cargo profile the crate was checked under: a panic can be there in one
/// and not in another.
///
/// Only a panic becomes a test. A postcondition that fails would have to be written again
/// in Rust.
pub fn emit_test_source(
    specs: &Specs,
    report: &FileReport,
    name: &str,
    profile: &str,
) -> Result<String, String> {
    let outcome = report.outcomes.iter().find(|(n, _)| n == name).map(|(_, o)| o);
    let Some(FnOutcome::Failed { kind, detail, .. }) = outcome else {
        return Err(match outcome {
            Some(o) => format!("`{name}` has no counterexample to reproduce: {o}"),
            None => format!("`{name}` was not checked"),
        });
    };
    if !kind.starts_with("panic") {
        return Err(format!(
            "`{name}` failed on `{kind}`, not a panic; a non-panic failure has no call \
             to reproduce, so it is not emitted as a test"
        ));
    }
    let params = parameters(specs, name)?;
    // `a = 1, b = 2` -> (a, 1), (b, 2). The value is emitted verbatim: an integer
    // literal infers the parameter's type, and one that does not fit fails to
    // compile rather than silently changing the input.
    let values: Vec<(&str, &str)> = detail
        .split(", ")
        .filter_map(|p| p.split_once(" = "))
        .map(|(n, v)| (n.trim(), v.trim()))
        .collect();
    let mut args = Vec::new();
    for (pname, ty) in &params {
        // One that is not there does not matter, and 0 is what it was checked with.
        let any = match ty {
            Ty::Bool => "false",
            Ty::Char => "'\\0'",
            _ => "0",
        };
        let v = values.iter().find(|(n, _)| n == pname).map_or(any, |(_, v)| v);
        args.push(render_arg(pname, ty, v)?);
    }
    let sanitized: String =
        name.chars().map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' }).collect();
    // `cargo test` builds with the `test` profile, whose settings can be other ones.
    Ok(format!(
        "#[test]\nfn {sanitized}_reproduces_the_counterexample() {{\n    \
         // `verif` refuted `{name}` under the `{profile}` profile: {kind} at `{detail}`.\n    \
         // While the bug exists this call panics, so the test fails; fix the\n    \
         // function and it passes.\n    \
         // Replay it with `cargo test --profile {profile}`: the profile decides whether\n    \
         // the panic exists.\n    \
         let _ = {name}({});\n}}\n",
        args.join(", ")
    ))
}

/// The names and types of a free function's parameters.
fn parameters(specs: &Specs, name: &str) -> Result<Vec<(String, Ty)>, String> {
    let fns = &specs.krate.fns;
    let mut hits = fns.iter().filter(|f| f.owner == Owner::Free && f.path == name);
    let (Some(f), None) = (hits.next(), hits.next()) else {
        return Err(format!(
            "`{name}` is not one free function of this crate, so how to call it is not known"
        ));
    };
    let named = |p: &Param| Some((p.name.clone()?, p.ty.clone()));
    let params = f.params.as_ref().and_then(|ps| ps.iter().map(named).collect());
    params.ok_or_else(|| format!("the parameters of `{name}` do not all have names to assign"))
}

/// Write one value of a counterexample as an argument for a parameter of type `ty`.
///
/// The report prints a value the way the source would, so all this decides is whether it
/// is one: a parameter that is not a number, a `bool` or a `char` is shown part by part.
/// The literal has no suffix and takes the parameter's type.
pub(super) fn render_arg(pname: &str, ty: &Ty, raw: &str) -> Result<String, String> {
    let raw = raw.trim();
    let ok = match ty {
        Ty::Bool => matches!(raw, "true" | "false"),
        Ty::Char => raw.starts_with('\''),
        ty => ty.width().is_some_and(|w| w <= 64) && raw.parse::<i128>().is_ok(),
    };
    match ok {
        true => Ok(raw.to_string()),
        false => Err(format!("`{pname}` is not of a type the emitter can write a value for")),
    }
}
