//! How many steps it takes to print something.
//!
//! What the library prints by itself counts for the text that it goes over, and nothing for a
//! number, which is no longer than its type lets it be. What the crate prints in a `fmt` of its own
//! is run, and counted there. What a `Formatter` that was given writes to came with it, so each
//! call of a method is one step besides.

use crate::mir::exec::call::Call;
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::cost::{MAX_DEPTH, Work};
use crate::mir::exec::destructor::Runs;
use crate::mir::exec::layout::{RecordDef, Shape, ty_label, type_name};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::StdCall;
use crate::mir::exec::state::State;
use crate::mir::exec::steps::{number, plus, times};
use crate::mir::exec::value::{Message, Piece, Printed, Value, constant};
use crate::mir::parse::path::{std_path, tail, type_head};
use crate::mir::parse::{Int, Len, Ty};
use crate::smt::{self, Var};

/// What counts as one step of a `Formatter`. How wide it pads and where it writes to came with it.
const METHOD: &str = "a method of `Formatter`";

/// How something is made of each part of a value.
#[derive(Clone, Copy, Debug)]
struct By<'a> {
    tr: &'a str,
    method: &'a str,
    /// Whether it goes to a `Hasher` that was brought along, so that each `write` is a step.
    each_write: bool,
}

impl<'a> By<'a> {
    fn fmt(tr: &'a str) -> By<'a> {
        By { tr, method: "fmt", each_write: false }
    }
}

/// How a value of the library is printed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Way {
    /// The one that is asked to do it is a `Formatter`.
    Whole,
    /// What `debug_struct` and the like make of one.
    Part,
}

impl Machine<'_, '_> {
    /// Whether a method is one of a `Formatter`, or of what its `debug_struct` and the like give.
    pub(super) fn way_of_printing(&self, c: &StdCall<'_>) -> Option<Way> {
        let head = type_head(type_name(c.path.self_ty.as_ref()?)?);
        let name = std_path(head).unwrap_or(head);
        if self.cx.layouts.declares(head) {
            return None;
        }
        match name.strip_prefix("fmt::").unwrap_or(name) {
            "Formatter" => Some(Way::Whole),
            "DebugStruct" | "DebugTuple" | "DebugList" | "DebugSet" | "DebugMap" => Some(Way::Part),
            _ => None,
        }
    }

    /// What a method of a `Formatter` takes, besides what is run to print a value.
    pub(super) fn formatter_work(&self, st: &State, c: &StdCall<'_>, way: Way) -> Option<Work> {
        let Value::Ref(_) = self.cx.force(&c.arg(0)) else { return None };
        let to_a_text = self.sink_of(st, &c.arg(0)).is_some();
        let more = match (way, c.method()) {
            (Way::Whole, "write_str" | "pad") => self.len_of(st, &c.arg(1))?,
            (Way::Whole, "write_fmt") => match self.follow(st, &c.arg(1)) {
                Value::Message(m) => self.message_takes(st, &m, to_a_text)?,
                Value::Brought(_) => number(0),
                _ => return None,
            },
            (Way::Whole, "pad_integral") => {
                plus(self.len_of(st, &c.arg(2))?, self.len_of(st, &c.arg(3))?)
            }
            (Way::Whole, "write_char") => number(0),
            (Way::Whole, "debug_struct" | "debug_tuple" | "debug_list")
            | (Way::Whole, "debug_set" | "debug_map")
            | (Way::Part, "finish" | "finish_non_exhaustive") => number(0),
            // How it was asked to print.
            (Way::Whole, "alternate" | "width" | "precision" | "fill")
            | (Way::Whole, "sign_plus" | "sign_minus" | "sign_aware_zero_pad") => {
                return Some(Work::Nothing);
            }
            (Way::Part, "field" | "entry" | "key" | "value") => {
                self.shown_takes(st, c, to_a_text)?
            }
            (Way::Whole, m) if m.starts_with("debug_") && m.ends_with("_finish") => {
                self.shown_takes(st, c, to_a_text)?
            }
            _ => return None,
        };
        Some(Work::And(plus(self.asked_once(st, &c.arg(0)), more)))
    }

    /// The step that it is to ask a `Formatter` for something. To write to a text of our own is
    /// none.
    fn asked_once(&self, st: &State, to: &Value) -> Var {
        number(if self.sink_of(st, to).is_some() { 0 } else { self.one_step(METHOD) })
    }

    /// What the library takes for the values that it is given as a `&dyn Debug`. To a text each of
    /// them is printed by itself, and counted there.
    fn shown_takes(&self, st: &State, c: &StdCall<'_>, to_a_text: bool) -> Option<Var> {
        match to_a_text {
            true => Some(number(0)),
            false => self.library_prints(st, &self.shown(st, c).ok()?),
        }
    }

    /// What the library takes for its part of a message. What else there is in it is run, and
    /// counted there.
    fn message_takes(&self, st: &State, m: &Message, to_a_text: bool) -> Option<Var> {
        let Some(pieces) = m.pieces.as_ref().filter(|_| to_a_text) else {
            return self.library_prints(st, m.by_library.as_ref()?);
        };
        // Each of the others is printed by itself.
        let texts = pieces.iter().filter_map(|piece| match piece {
            Piece::Text(v) => Some(v.clone()),
            Piece::Run(_) => None,
        });
        self.written_takes(st, &texts.collect::<Vec<_>>(), 0)
    }

    /// What the library takes to print those of some values that it prints alone.
    fn library_prints(&self, st: &State, all: &[Printed]) -> Option<Var> {
        let mut sum = number(0);
        for p in all {
            if self.parts_run(&p.ty, (&p.with, "fmt"), 0) == Runs::Nothing {
                sum = plus(sum, self.all_parts_take(st, (&p.ty, &p.at), By::fmt(&p.with), 0)?);
            }
        }
        Some(sum)
    }

    /// What it takes to print or hash each part of a value, or the value that a reference leads to.
    fn all_parts_take(
        &self,
        st: &State,
        (ty, v): (&Ty, &Value),
        by: By<'_>,
        depth: u32,
    ) -> Option<Var> {
        let writes = |n: u64| number(if by.each_write { n } else { 0 });
        if self.is_plain(ty, 0) {
            return Some(if by.each_write { number(self.writes_of(ty)?) } else { number(0) });
        }
        if self.is_brought(ty) {
            let name = format!("`<{} as {}>::{}`", ty_label(ty), by.tr, by.method);
            return Some(number(self.one_step(&name)));
        }
        if depth > MAX_DEPTH {
            return None;
        }
        let part = |ty: &Ty, v: &Value| self.all_parts_take(st, (ty, v), by, depth + 1);
        let fields = |def: &RecordDef, held: &[Value]| {
            let mut all = def.fields.iter().zip(held);
            let all = all.try_fold(number(0), |n, (f, v)| Some(plus(n, part(&f.ty, v)?)));
            all.filter(|_| def.fields.len() == held.len())
        };
        match self.cx.layouts.shape(ty) {
            Shape::Pointer { to, raw: false, .. } | Shape::Box(to) => part(&to, v),
            // There is one more behind it.
            Shape::Str | Shape::String => Some(plus(self.len_of(st, v)?, writes(2))),
            Shape::Slice(elem) | Shape::Vec(elem) | Shape::Array(elem, _) => {
                let is_plain = self.is_plain(&elem, 0);
                let each = match is_plain {
                    // All at once.
                    true if self.is_number(&elem) => 0,
                    // It is as much for each.
                    true => constant(part(&elem, v)?)?,
                    false if self.is_brought(&elem) => constant(part(&elem, v)?)?,
                    false => return None,
                };
                Some(plus(times(self.len_of(st, v)?, 1 + each), writes(2)))
            }
            Shape::Record(def) => match self.follow(st, v) {
                Value::Record(_, held) => fields(&def, &held),
                _ => None,
            },
            Shape::Enum(def) => {
                let Value::Enum(e) = self.follow(st, v) else { return None };
                let mut n = number(0);
                for (i, variant) in (0..).zip(&def.variants) {
                    if !variant.payload.fields.is_empty() && e.admits(i) {
                        n = smt::ite(e.is(i)?, fields(&variant.payload, e.payload.get(&i)?)?, n);
                    }
                }
                Some(plus(n, writes(1)))
            }
            _ => None,
        }
    }

    fn is_number(&self, ty: &Ty) -> bool {
        matches!(self.cx.layouts.shape(ty), Shape::Int(int) if int != Int::Char)
    }

    /// How often a `Hasher` is called at most for a value of which only the type matters.
    fn writes_of(&self, ty: &Ty) -> Option<u64> {
        let all = |def: &RecordDef| {
            let mut each = def.fields.iter().map(|f| self.writes_of(&f.ty));
            each.try_fold(0u64, |n, of| n.checked_add(of?))
        };
        match self.cx.layouts.shape(ty) {
            Shape::Int(_) | Shape::Float(_) | Shape::Bool => Some(1),
            // Its length or its table is one more.
            Shape::Pointer { raw: true, .. } => Some(2),
            Shape::Pointer { to, .. } => self.writes_of(&to),
            Shape::Array(t, _) if self.is_number(&t) => Some(2),
            Shape::Array(t, Len::Is(n)) => n.checked_mul(self.writes_of(&t)?)?.checked_add(1),
            Shape::Record(def) => all(&def),
            Shape::Enum(def) => {
                let mut each = def.variants.iter().map(|v| all(&v.payload));
                each.try_fold(0u64, |n, of| Some(n.max(of?)))?.checked_add(1)
            }
            _ => None,
        }
    }

    /// What a method of the library takes that prints or hashes a value, where what the crate has
    /// for its parts need not be run.
    pub(super) fn prints_or_hashes(&self, st: &State, c: &Call, path: &CalleeName) -> Option<Var> {
        let tr = tail(type_head(path.trait_path.as_deref()?));
        let ty = path.self_ty.as_ref()?;
        let method = path.method.as_str();
        let each_write = match (method, path.generics.first()) {
            ("fmt", _) => false,
            ("hash", Some(to)) if self.is_brought(to.referent()) => true,
            // One of the library, or a reference to one.
            ("hash", Some(to)) if self.parts_run(to, ("Hasher", "write"), 0) == Runs::Nothing => {
                false
            }
            _ => return None,
        };
        let by = By { tr, method, each_write };
        let all = self.all_parts_take(st, (ty, c.args.first()?), by, 0)?;
        if self.is_brought(ty.referent()) {
            // It is all that there is to do.
            return Some(all);
        }
        if each_write {
            let to = path.generics.first()?.referent();
            self.one_step(&format!("`<{} as Hasher>::write`", ty_label(to)));
            return Some(all);
        }
        match method {
            "fmt" => Some(plus(all, self.asked_once(st, c.args.get(1)?))),
            _ => Some(all),
        }
    }

    /// What it takes to make a text of a message.
    pub(super) fn text_takes(&self, st: &State, v: &Value) -> Option<Work> {
        let Value::Message(m) = self.follow(st, v) else { return None };
        let pieces = m.pieces.as_ref().filter(|_| m.is_plain());
        let Some(pieces) = pieces else {
            // The rest of its text, which is with the pieces where those are known, has a `{}` for
            // each argument.
            let own = match (&m.pieces, &m.by_library, &m.runs) {
                (Some(_), ..) => 0,
                (None, all, runs) => {
                    let arguments = all.as_ref()?.len() + runs.as_ref()?.len();
                    m.text.len().saturating_sub(2 * arguments)
                }
            };
            return Some(Work::And(plus(number(own as u64), self.message_takes(st, &m, true)?)));
        };
        // The library prints all of it, also what `#[derive]` made a `fmt` for.
        let value = |piece: &Piece| match piece {
            Piece::Text(v) => v.clone(),
            Piece::Run(p) => p.at.clone(),
        };
        let all: Vec<Value> = pieces.iter().map(value).collect();
        self.written_takes(st, &all, 0).map(Work::Is)
    }

    /// What `write_fmt` takes for a writer that came with a type, where nothing is run for it but
    /// the library.
    pub(super) fn is_written_by_the_library(&self, st: &State, c: &Call) -> Option<Var> {
        let Value::Message(m) = self.follow(st, c.args.get(1)?) else { return None };
        m.is_plain().then_some(())?;
        let all = self.message_takes(st, &m, false)?;
        Some(plus(all, number(self.one_step(&format!("`{}`", c.name)))))
    }
}
