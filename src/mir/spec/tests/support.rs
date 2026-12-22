//! Shared builders.

use crate::mir::spec::extract::extract;
use crate::mir::spec::layout::EnumDef;

pub(crate) fn def(src: &str) -> EnumDef {
    let specs = extract(src);
    specs.enums.get("E").cloned().unwrap_or_default()
}
