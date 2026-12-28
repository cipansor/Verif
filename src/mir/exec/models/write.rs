//! `std::fmt::Formatter`, and what `#[derive(Debug)]` calls.
//!
//! What is written goes to whoever made the formatter, and so does the question whether that
//! worked. All that matters here is the `fmt` that is run for each value.

use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::Resolved;
use crate::mir::exec::layout::{ty_label, type_name};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::machine::Stuck;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::value::{Index, Piece, Printed, Value, constant};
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
    pub(super) fn formatter(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let head = type_head(type_name(c.path.self_ty.as_ref()?)?);
        let name = std_path(head).unwrap_or(head);
        let name = name.strip_prefix("fmt::").unwrap_or(name);
        if name == "Arguments" && c.method() == "as_str" && !self.cx.layouts.declares(head) {
            // Whether there is one is for the compiler to choose.
            self.cx.begins_to_guess();
            let v = self.cx.given(&c.call.ret, &format!("{GUESSED}as_str()"));
            return Some(Ok(vec![(st, v)]));
        }
        if name.contains("::") || self.cx.layouts.declares(head) {
            return None;
        }
        let of_a_part =
            matches!(name, "DebugStruct" | "DebugTuple" | "DebugList" | "DebugSet" | "DebugMap");
        if name != "Formatter" && !of_a_part {
            return None;
        }
        if let Some(to) = self.sink_of(&st, &c.arg(0)) {
            if let Some(done) = self.formatter_of_a_text(st.clone(), c, to) {
                return Some(done);
            }
        }
        let runs = match c.method() {
            "write_str" | "write_char" | "pad" | "pad_integral" if !of_a_part => Vec::new(),
            "write_fmt" if !of_a_part => match self.printed(&mut st, c) {
                Ok(runs) => runs,
                Err(why) => return Some(Err(why)),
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

    /// Something is printed that the caller made with `format_args!`.
    pub(super) fn prints_brought(&mut self, st: &mut State, label: &str) {
        self.others_run(st, &[], false);
        let label = label.replace(GUESSED, "");
        self.report.brought.insert(format!("the printing of `{label}`"));
    }

    /// What `write_fmt` runs to print its argument.
    fn printed(&mut self, st: &mut State, c: &StdCall<'_>) -> Result<Vec<Printed>, Stuck> {
        match self.follow(st, &c.arg(1)) {
            Value::Message(m) if m.runs.is_some() => Ok(m.runs.clone().unwrap_or_default()),
            Value::Brought(label) => {
                self.prints_brought(st, &label);
                Ok(Vec::new())
            }
            _ => Err(c.refuse("of values that are not known")),
        }
    }

    /// `write_fmt` for a writer of the crate. It calls `write_str` and `write_char` as often as
    /// it likes, and goes on after an error if what it prints does.
    pub(super) fn written_to(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let (of, tr) = (c.path.self_ty.as_ref()?, c.path.trait_path.as_ref()?);
        let name = |method: &str| format!("<{} as {tr}>::{method}", ty_label(of));
        let is_here =
            |name: &str| matches!(self.env.resolve(&self.cx.layouts, name), Resolved::Body(..));
        if !is_here(&name("write_str")) {
            return None;
        }
        let text = Ty::Ref { to: Box::new(Ty::Other("str".into())), mutable: false };
        let mut methods = Vec::new();
        for (method, ty) in [("write_str", text), ("write_char", Ty::Char)] {
            let name = name(method);
            // The one of the library calls the other.
            if is_here(&name) {
                let args = vec![c.arg(0), Value::Unknown];
                let tys = vec![c.call.tys.first()?.clone(), ty];
                methods.push(Call { name, args, tys, ..c.call.clone() });
            }
        }
        Some(self.write_often(st, c, &methods))
    }

    fn write_often(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        methods: &[Call],
    ) -> Result<Returns, Stuck> {
        if let Value::Message(m) = self.follow(&st, &c.arg(1)) {
            // A literal and nothing else is written at once.
            if let Some([Piece::Text(literal)]) = m.pieces.as_deref() {
                if matches!(literal, Value::Seq(s) if constant(s.len) != Some(0)) {
                    let args = vec![c.arg(0), self.literal(literal.clone())];
                    return self.dispatch(st, &Call { args, ..methods[0].clone() });
                }
            }
        }
        let runs = self.printed(&mut st, c)?;
        let by = format!("`{}`", c.name());
        let mut out = Vec::new();
        for mut st in self.print_all(st, &runs, &c.call.ret, c.call.depth)? {
            self.call_often(&mut st, (&c.call.args[0], &c.call.tys[0]), methods, &by)?;
            let v = self.cx.given(&c.call.ret, &format!("{GUESSED}{}", c.method()));
            st.absorb(self.cx);
            out.push((st, v));
        }
        Ok(out)
    }

    fn result_of_fmt(&self) -> Ty {
        Ty::Other("std::result::Result<(), std::fmt::Error>".into())
    }

    /// What is given as a `&dyn Debug`, or in a `&[&dyn Debug]`.
    pub(super) fn shown(&self, st: &State, c: &StdCall<'_>) -> Result<Vec<Printed>, Stuck> {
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
