//! `std::fmt::Formatter`, and what `#[derive(Debug)]` calls.
//!
//! What is written goes to whoever made the formatter, and so does the question whether that
//! worked. All that matters here is the `fmt` that is run for each value.

use crate::mir::exec::layout::type_name;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::machine::Stuck;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::value::{Index, Printed, Value, constant};
use crate::mir::parse::Ty;
use crate::mir::parse::path::{std_path, tail, type_head};

/// Which trait a function that makes a `fmt::rt::Argument` prints with.
pub(super) const PRINTS: [(&str, &str); 9] = [
    ("new_display", "Display"),
    ("new_debug", "Debug"),
    ("new_pointer", "Pointer"),
    ("new_lower_hex", "LowerHex"),
    ("new_upper_hex", "UpperHex"),
    ("new_octal", "Octal"),
    ("new_binary", "Binary"),
    ("new_lower_exp", "LowerExp"),
    ("new_upper_exp", "UpperExp"),
];

impl Machine<'_, '_> {
    /// A method of a `Formatter`, or of what its `debug_struct` and the like give.
    pub(super) fn formatter(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let head = type_head(type_name(c.path.self_ty.as_ref()?)?);
        let name = std_path(head).unwrap_or(head);
        let name = name.strip_prefix("fmt::").unwrap_or(name);
        if name.contains("::") || self.cx.layouts.declares(head) {
            return None;
        }
        let of_a_part =
            matches!(name, "DebugStruct" | "DebugTuple" | "DebugList" | "DebugSet" | "DebugMap");
        let runs = match c.method() {
            _ if name != "Formatter" && !of_a_part => return None,
            "write_str" | "write_char" | "pad" | "pad_integral" if !of_a_part => Vec::new(),
            "write_fmt" if !of_a_part => match self.follow(&st, &c.arg(1)) {
                Value::Message(m) if m.runs.is_some() => m.runs.clone()?,
                _ => return Some(Err(c.refuse("of values that are not known"))),
            },
            "debug_struct" | "debug_tuple" | "debug_list" | "debug_set" | "debug_map" => {
                let v = self.cx.given(&c.call.ret, "");
                return Some(Ok(vec![(st, v)]));
            }
            // How it was asked to print. That is the same each time, which is not known here.
            "alternate"
            | "width"
            | "precision"
            | "fill"
            | "sign_plus"
            | "sign_minus"
            | "sign_aware_zero_pad"
                if !of_a_part =>
            {
                self.cx.begins_to_guess();
                let v = self.cx.given(&c.call.ret, &format!("{GUESSED}{}()", c.method()));
                return Some(Ok(vec![(st, v)]));
            }
            m if !of_a_part && m.starts_with("debug_") && m.ends_with("_finish") => {
                match self.shown(&st, c) {
                    Ok(runs) => runs,
                    Err(why) => return Some(Err(why)),
                }
            }
            "field" | "entry" | "key" | "value" if of_a_part => {
                let runs = match self.shown(&st, c) {
                    Ok(runs) => runs,
                    Err(why) => return Some(Err(why)),
                };
                let ret = self.result_of_fmt();
                let done = self.print_all(st, &runs, &ret, c.call.depth);
                return Some(done.map(|all| all.into_iter().map(|st| (st, c.arg(0))).collect()));
            }
            "finish" | "finish_non_exhaustive" if of_a_part => Vec::new(),
            _ => return None,
        };
        let label = format!("{}(..)", c.method());
        let done = self.print_all(st, &runs, &c.call.ret, c.call.depth);
        Some(done.map(|all| {
            let ret = |mut st: State| {
                let v = self.cx.given(&c.call.ret, &label);
                st.absorb(self.cx);
                (st, v)
            };
            all.into_iter().map(ret).collect()
        }))
    }

    fn result_of_fmt(&self) -> Ty {
        Ty::Other("std::result::Result<(), std::fmt::Error>".into())
    }

    /// What is given as a `&dyn Debug`, or in a `&[&dyn Debug]`.
    fn shown(&self, st: &State, c: &StdCall<'_>) -> Result<Vec<Printed>, Stuck> {
        let is_shown = |ty: &Ty| {
            let Ty::Ref { to, .. } = ty else { return false };
            matches!(&**to, Ty::Other(name) if tail(name) == "Debug" && name.starts_with("dyn "))
        };
        let mut out = Vec::new();
        for (v, ty) in c.call.args.iter().zip(&c.call.tys) {
            let all = match ty {
                ty if is_shown(ty) => vec![self.cx.force(v)],
                Ty::Ref { to, .. } if matches!(&**to, Ty::Slice(t) if is_shown(t)) => {
                    let Value::Seq(s) = self.follow(st, v) else {
                        return Err(c.refuse("of values that are not known"));
                    };
                    let n = constant(s.len).ok_or_else(|| c.refuse("of an unknown number"))?;
                    (0..n).map(|k| self.cx.force(&self.cx.element(&s, Index::At(k)))).collect()
                }
                _ => continue,
            };
            for v in all {
                let of = match &v {
                    Value::Ref(at) => self.cx.what_is_behind(at),
                    _ => None,
                };
                let ty = of.ok_or_else(|| c.refuse("of a value whose type is not known"))?;
                // There is a name, a bracket or a comma in front of each.
                out.push(Printed { with: "Debug".into(), ty, at: v, after_text: true });
            }
        }
        Ok(out)
    }
}
