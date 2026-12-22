//! Turning a counterexample into a `#[test]`.

use crate::mir::spec;
use crate::mir::verify::options::Profile;
use crate::mir::verify::report::{FileReport, FnOutcome};

/// Emit a `#[test]` that reproduces a **panic** counterexample (U3).
///
/// A counterexample is the verifier's evidence; a test makes it executable. The
/// *values* come from the counterexample, the argument *order* from the source's
/// parameter list ([`spec::function_params`]), so the emitted call is the one the
/// verifier refuted. While the bug exists the call panics and the test fails;
/// fixing the function makes it pass -- the "failing-then-fixed" shape U3's exit
/// criterion asks for.
///
/// Only a *panic* with a concrete witness is emitted. A postcondition failure has
/// no panic to reproduce, and emitting a test for it would need the postcondition
/// re-stated in Rust, which the frontend does not model; the refusal is the honest
/// answer rather than a guessed test.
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
    let params = spec::function_params(&src, name).ok_or_else(|| {
        format!(
            "could not read `{name}`'s parameter list (a method, or a signature the \
             scanner cannot read whole); refusing to guess the call order"
        )
    })?;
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
