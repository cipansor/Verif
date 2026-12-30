//! What the reader makes of a crate's source.
//!
//! Each case is a source text and what it declares, written the short way the helpers
//! here print it, so a table row can be read beside the code it is about.

mod bounds;
mod contracts;
mod files;
mod layouts;
mod names;

use crate::mir::spec::cfg::CfgSet;
use crate::mir::spec::krate::{EnumDef, Fields, StructDef};
use crate::mir::spec::{Build, FnContract, Specs};

/// Read a text as a build with these options on and every other one off.
fn read(src: &str, cfgs: &[&str]) -> Specs {
    let args: Vec<String> =
        cfgs.iter().flat_map(|c| ["--cfg".to_string(), c.to_string()]).collect();
    let cfg = CfgSet::from_args(&args);
    Specs::read(None, src, &Build { cfg, edition_2015: false })
}

/// `requires; ensures` of a contract, with every refusal after a `!`.
fn clauses(c: &FnContract) -> String {
    let mut out = format!("{}; {}", c.requires.join(" && "), c.ensures.join(" && "));
    for (_, why) in &c.unknown {
        out += &format!(" !{why}");
    }
    out
}

/// Every contract in the crate as `path: requires; ensures`.
fn contracts(specs: &Specs) -> Vec<String> {
    specs.contracts().map(|(path, c)| format!("{path}: {}", clauses(c))).collect()
}

fn fields(f: &Fields) -> String {
    let one = |(n, t): &(String, crate::mir::parse::Ty)| match f.tuple {
        true => t.label(),
        false => format!("{n}: {}", t.label()),
    };
    f.list.iter().map(one).collect::<Vec<_>>().join(", ")
}

/// The fields of a struct, or `?` when they are not known.
fn structure(s: &StructDef) -> String {
    s.fields.as_ref().map_or("?".into(), fields)
}

/// The variants of an enum as `Name = discriminant (fields)`, or `?`.
fn enumeration(e: &EnumDef) -> String {
    let Some(all) = e.complete() else { return "?".into() };
    let one = |(v, d): &(&crate::mir::spec::krate::VariantDef, i128)| match v.fields.list.len() {
        0 => format!("{} = {d}", v.name),
        _ => format!("{} = {d} ({})", v.name, fields(&v.fields)),
    };
    all.iter().map(one).collect::<Vec<_>>().join(", ")
}

/// The only type a text declares.
fn layout(src: &str, cfgs: &[&str]) -> String {
    let krate = read(src, cfgs).krate;
    match (krate.structs.as_slice(), krate.enums.as_slice()) {
        ([s], []) => structure(s),
        ([], [e]) => enumeration(e),
        (s, e) => format!("{} structs and {} enums", s.len(), e.len()),
    }
}
