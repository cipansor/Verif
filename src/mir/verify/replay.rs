//! Turning a counterexample into a `#[test]`.

use crate::mir::parse::Ty;
use crate::mir::spec::krate::{Owner, Param};
use crate::mir::spec::{Build, Specs};
use crate::mir::verify::options::Profile;
use crate::mir::verify::report::{FileReport, FnOutcome};

/// Emit a `#[test]` that calls a function on the input that makes it panic.
///
/// The test fails for as long as the function panics there, and passes once it is fixed.
/// The values are the counterexample's, in the order of the parameters in the source.
///
/// Only a panic becomes a test. A postcondition that fails would have to be written again
/// in Rust.
pub fn emit_test_source(
    file: &std::path::Path,
    report: &FileReport,
    name: &str,
    profile: Profile,
) -> Result<String, String> {
    let outcome = report.outcomes.iter().find(|(n, _)| n == name).map(|(_, o)| o);
    let Some(FnOutcome::Failed { kind, detail }) = outcome else {
        return Err(format!(
            "`{name}` did not fail with a counterexample, so there is nothing to \
             reproduce (only a `Failed` outcome becomes a test)"
        ));
    };
    if !kind.starts_with("panic") {
        return Err(format!(
            "`{name}` failed on `{kind}`, not a panic; a non-panic failure has no call \
             to reproduce, so it is not emitted as a test"
        ));
    }
    let src = std::fs::read_to_string(file)
        .map_err(|e| format!("could not read {}: {e}", file.display()))?;
    let params = parameters(&Specs::read(Some(file), &src, &Build::default()), name)?;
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
        let Some((_, v)) = values.iter().find(|(n, _)| n == pname) else {
            return Err(format!(
                "the counterexample does not assign `{pname}`, so the call cannot be built"
            ));
        };
        args.push(render_arg(pname, ty, v)?);
    }
    let sanitized: String =
        name.chars().map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' }).collect();
    // The panic may exist only under the profile it was found in -- a release build
    // without overflow checks wraps where a debug build panics -- so the test says
    // which profile to replay it under. A `cargo test` in the default profile would
    // then pass while the bug is present, which is the one outcome a reproduction
    // must not have.
    let (label, cmd) = match profile {
        // `cargo test` runs the *test* profile, which a crate may configure apart from
        // `dev` (`[profile.test] overflow-checks = false` would make the reproduction
        // pass with the bug present), so the command names the profile explicitly.
        Profile::Debug => ("dev", "cargo test --profile dev"),
        Profile::Release => ("release", "cargo test --release"),
    };
    Ok(format!(
        "#[test]\nfn {sanitized}_reproduces_the_counterexample() {{\n    \
         // `verif` refuted `{name}` under the `{label}` profile: {kind} at `{detail}`.\n    \
         // While the bug exists this call panics, so the test fails; fix the\n    \
         // function and it passes.\n    \
         // Replay it with `{cmd}`: the profile decides whether the panic exists.\n    \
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
pub(super) fn render_arg(
    pname: &str,
    ty: &crate::mir::parse::Ty,
    raw: &str,
) -> Result<String, String> {
    let raw = raw.trim();
    let ok = match ty {
        crate::mir::parse::Ty::Bool => matches!(raw, "true" | "false"),
        crate::mir::parse::Ty::Char => raw.starts_with('\''),
        ty => ty.width().is_some_and(|w| w <= 64) && raw.parse::<i128>().is_ok(),
    };
    match ok {
        true => Ok(raw.to_string()),
        false => Err(format!("`{pname}` is not of a type the emitter can write a value for")),
    }
}
