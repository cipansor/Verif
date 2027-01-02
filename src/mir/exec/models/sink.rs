//! What is printed into a `String`, where a write always works.
//!
//! So the text is known as long as each `fmt` on the way says what it writes, and an error can
//! only be one that such a `fmt` makes up. `format!` and `to_string` panic for one.

use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::layout::ty_label;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::StdCall;
use crate::mir::exec::models::convey::behind;
use crate::mir::exec::models::fmt::written_out;
use crate::mir::exec::models::write::PRINTS;
use crate::mir::exec::state::State;
use crate::mir::exec::text::encoded;
use crate::mir::exec::value::{
    Index, Loc, Message, Piece, Printed, Seq, Sink, Target, Text, Value, constant,
};
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred};
use std::rc::Rc;

/// The ends of a `fmt`: the state in each, and whether it was an error.
pub(crate) type Ends = Vec<(State, bool)>;

/// How many references deep the formatter of a `debug_struct` is.
const MAX_DEPTH: u32 = 4;

impl Machine<'_, '_> {
    /// A formatter for a text that is empty so far, which is asked for nothing but the value.
    pub(super) fn new_sink(&self) -> Target {
        let sink = Sink { wrote: Some(written_out("")), plain: true, failed: Some(false) };
        Target::At(Loc::slot(self.cx.outside(Value::Sink(Rc::new(sink)))))
    }

    /// One for a text of which nothing is known.
    pub(crate) fn any_sink(&self) -> Target {
        let sink = Sink { wrote: None, plain: false, failed: Some(false) };
        Target::At(Loc::slot(self.cx.outside(Value::Sink(Rc::new(sink)))))
    }

    /// The text that a `Formatter` writes to, through the reference to it, or to what
    /// `debug_struct` made of it.
    pub(crate) fn sink_of(&self, st: &State, v: &Value) -> Option<(Target, Rc<Sink>)> {
        let mut v = self.cx.force(v);
        for _ in 0..MAX_DEPTH {
            let Value::Ref(at) = v else { return None };
            match self.cx.force(&st.mem.read_target(self.cx, &at)) {
                Value::Sink(sink) => return Some((at, sink)),
                next => v = next,
            }
        }
        None
    }

    fn put_sink(&self, st: &mut State, at: &Target, sink: Sink) -> Result<(), Stuck> {
        let put = st.mem.put(self.cx, at, Value::Sink(Rc::new(sink)));
        put.map_err(|_| "what is printed goes to where it cannot be followed".into())
    }

    /// Write something behind what there is, or something that is not known.
    pub(crate) fn writes(
        &self,
        st: &mut State,
        at: &Target,
        more: Option<Seq>,
    ) -> Result<(), Stuck> {
        let Value::Sink(sink) = self.cx.force(&st.mem.read_target(self.cx, at)) else {
            return Err("what is printed goes to where it cannot be followed".into());
        };
        let wrote = sink.wrote.clone().zip(more).map(|(all, more)| {
            match (constant(all.len), constant(more.len)) {
                (Some(0), _) => more,
                (_, Some(0)) => all,
                _ => behind(all, more, self.cx),
            }
        });
        self.put_sink(st, at, Sink { wrote, ..(*sink).clone() })
    }

    /// Print a message to a formatter of a text.
    pub(super) fn message_to(
        &mut self,
        mut st: State,
        m: &Message,
        at: &Target,
        c: &Call,
    ) -> Result<Ends, Stuck> {
        let asked = |m: &Self, st: &State| match m.cx.force(&st.mem.read_target(m.cx, at)) {
            Value::Sink(sink) => Ok(sink),
            _ => Err(Stuck::from("what is printed goes to where it cannot be followed")),
        };
        let was_plain = asked(self, &st)?.plain;
        let all = match (&m.pieces, &m.runs) {
            (Some(all), _) => all.clone(),
            (None, Some(runs)) => {
                self.writes(&mut st, at, None)?;
                runs.iter().cloned().map(Piece::Run).collect()
            }
            (None, None) => return Err(format!("`{}` of values that are not known", c.name)),
        };
        // Each value is asked for as the text says, whatever this one is.
        let plain = m.pieces.is_some();
        let sink = Sink { plain, ..(*asked(self, &st)?).clone() };
        self.put_sink(&mut st, at, sink)?;
        let (mut going, mut done) = (vec![st], Vec::new());
        for piece in &all {
            for mut st in std::mem::take(&mut going) {
                match piece {
                    Piece::Text(v) => {
                        self.writes(&mut st, at, self.as_text(v))?;
                        going.push(st);
                    }
                    Piece::Run(p) => {
                        for (st, failed) in self.value_to(st, p, at, c)? {
                            if failed { done.push((st, true)) } else { going.push(st) }
                        }
                    }
                }
            }
        }
        done.extend(going.into_iter().map(|st| (st, false)));
        for (st, _) in &mut done {
            let sink = Sink { plain: was_plain, ..(*asked(self, st)?).clone() };
            self.put_sink(st, at, sink)?;
        }
        Ok(done)
    }

    /// Remember when code that came with a type says that it could not print.
    pub(crate) fn notes_what_is_not_printed(
        &mut self,
        path: &CalleeName,
        done: &Result<Returns, Stuck>,
    ) {
        let is_print = || PRINTS.iter().any(|(_, tr)| path.is_std_trait(self.env, tr));
        let (Some(ty), Ok(done), "fmt") = (&path.self_ty, done, path.method.as_str()) else {
            return;
        };
        if !is_print() {
            return;
        }
        for (_, v) in done {
            if let Value::Enum(e) = self.cx.force(v) {
                let failed = e.is(1).unwrap_or(smt::truth(false));
                self.not_printed.push((failed, ty_label(ty.referent())));
            }
        }
    }

    /// `format!` and the like panic where a `fmt` gives an error. One that came with a type is
    /// taken to give none, and the proof says so.
    pub(super) fn not_printed(&mut self, mut st: State, what: &str) {
        let by_another = |all: &[(Pred, String)]| {
            all.iter().fold(smt::truth(false), |any, (failed, _)| smt::or(any, *failed))
        };
        let by_another = by_another(&self.not_printed);
        for (failed, ty) in self.not_printed.clone() {
            if !self.never(smt::and(st.path, failed)) {
                self.report.brought.insert(format!("the printing of a `{ty}`"));
            }
        }
        self.panic_if(&mut st, smt::not(by_another), what);
    }

    /// Whether what prints a value has a body in the crate.
    pub(crate) fn prints_by_a_body(&self, ty: &Ty, with: &str) -> bool {
        let name = format!("<{} as std::fmt::{with}>::fmt", ty_label(ty));
        matches!(self.env.resolve(&self.cx.layouts, &name), Resolved::Body(..))
    }

    /// Print a value to a formatter of a text.
    pub(super) fn value_to(
        &mut self,
        st: State,
        p: &Printed,
        at: &Target,
        c: &Call,
    ) -> Result<Ends, Stuck> {
        let to = Ty::Other("std::fmt::Formatter<'_>".into());
        let call = Call {
            name: format!("<{} as std::fmt::{}>::fmt", ty_label(&p.ty), p.with),
            args: vec![p.at.clone(), Value::Ref(at.clone())],
            ret: Ty::Other("std::result::Result<(), std::fmt::Error>".into()),
            depth: c.depth,
            tys: vec![
                Ty::Ref { to: Box::new(p.ty.clone()), mutable: false },
                Ty::Ref { to: Box::new(to), mutable: true },
            ],
        };
        let mut out = Vec::new();
        for (st, wrote) in self.dispatch(st, &call)? {
            let Value::Enum(e) = self.cx.force(&wrote) else {
                return Err(format!("`{}` gives a value that is not known", call.name));
            };
            let failed = e.is(1).ok_or("whether something was printed is not known")?;
            for (when, failed) in [(failed, true), (smt::not(failed), false)] {
                let mut st = st.clone();
                st.assume(when);
                if !self.never(st.path) {
                    out.push((st, failed));
                }
            }
        }
        Ok(out)
    }

    /// A method of a `Formatter` that writes to a text, or of what it gave.
    pub(super) fn formatter_of_a_text(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        (at, sink): (Target, Rc<Sink>),
    ) -> Option<Result<Returns, Stuck>> {
        let given = |m: &Self, st: &State| match m.follow(st, &c.arg(1)) {
            Value::Seq(s) if s.is_text() => Some(s),
            _ => None,
        };
        let more = match c.method() {
            "write_str" => given(self, &st),
            "pad" if sink.plain => given(self, &st),
            "write_char" => match self.cx.force(&c.arg(1)) {
                Value::Word(v, Int::Char) => Some(encoded(v)),
                _ => None,
            },
            "pad" | "pad_integral" => None,
            "write_fmt" => {
                let m = match self.follow(&st, &c.arg(1)) {
                    Value::Message(m) => m,
                    Value::Brought(label) => {
                        self.prints_brought(&mut st, &label);
                        let done = self.writes(&mut st, &at, None);
                        return Some(done.and_then(|()| self.ended(c, vec![(st, false)])));
                    }
                    _ => return Some(Err(c.refuse("of values that are not known"))),
                };
                let ends = self.message_to(st, &m, &at, c.call);
                return Some(ends.and_then(|ends| self.ended(c, ends)));
            }
            "alternate" | "sign_plus" | "sign_minus" | "sign_aware_zero_pad" if sink.plain => {
                return Some(Ok(vec![(st, Value::Bool(smt::truth(false)))]));
            }
            "width" | "precision" if sink.plain => {
                let v = self.construct("None", Vec::new(), Some(&c.call.ret))?;
                return Some(Ok(vec![(st, v)]));
            }
            "fill" if sink.plain => {
                return Some(Ok(vec![(st, Value::int((' ' as u32).into(), Int::Char))]));
            }
            "debug_struct" | "debug_tuple" | "debug_list" | "debug_set" | "debug_map" => {
                let sink = Sink { wrote: None, failed: Some(false), ..(*sink).clone() };
                // What it gives writes there as well.
                let put = self.put_sink(&mut st, &at, sink);
                return Some(put.map(|()| vec![(st, Value::Ref(at))]));
            }
            m if m.starts_with("debug_") && m.ends_with("_finish") => {
                let ends = self.shown(&st, c).and_then(|all| {
                    match self.derived(&st, c, &all).filter(|_| sink.plain) {
                        Some(m) => self.message_to(st, &m, &at, c.call),
                        None => self.all_to(st, &all, &at, c.call),
                    }
                });
                return Some(ends.and_then(|ends| self.ended(c, ends)));
            }
            "field" | "entry" | "key" | "value" => {
                let ends = self.shown(&st, c).and_then(|all| self.all_to(st, &all, &at, c.call));
                let note = |(mut st, failed): (State, bool)| {
                    if failed {
                        let sink = Sink { failed: Some(true), wrote: None, ..(*sink).clone() };
                        self.put_sink(&mut st, &at, sink)?;
                    }
                    Ok((st, c.arg(0)))
                };
                return Some(ends.and_then(|ends| ends.into_iter().map(note).collect()));
            }
            "finish" | "finish_non_exhaustive" => {
                let failed = sink.failed?;
                return Some(self.ended(c, vec![(st, failed)]));
            }
            _ => return None,
        };
        let done = self.writes(&mut st, &at, more);
        Some(done.and_then(|()| self.ended(c, vec![(st, false)])))
    }

    /// What a `#[derive(Debug)]` prints: `Name { a: 1, b: 2 }` or `Name(1, 2)`.
    fn derived(&self, st: &State, c: &StdCall<'_>, shown: &[Printed]) -> Option<Message> {
        let mut names = Vec::new();
        for (v, ty) in c.call.args.iter().zip(&c.call.tys).skip(1) {
            let Ty::Ref { to, .. } = ty else { return None };
            match (&**to, self.follow(st, v)) {
                (Ty::Other(name), Value::Seq(s)) if name == "str" => names.push(s),
                (Ty::Slice(_), Value::Seq(s)) if !shown.iter().any(|p| p.at == *v) => {
                    let texts = (0..constant(s.len)?).map(|k| {
                        match self.follow(st, &self.cx.element(&s, Index::At(k))) {
                            Value::Seq(s) if s.is_text() => Some(s),
                            _ => None,
                        }
                    });
                    // Of the values each is one that is shown.
                    names.extend(texts.collect::<Option<Vec<_>>>().unwrap_or_default());
                }
                _ => {}
            }
        }
        let mut is_struct = c.method().starts_with("debug_struct");
        if let (true, [all]) = (is_struct, &names[..]) {
            // Newer compilers have the names in one text, as in `Name a b`. One without fields'
            // names is that of a tuple struct.
            let Text::Is(all) = all.text.clone() else { return None };
            names = all.split(' ').map(written_out).collect();
            is_struct = names.len() > 1;
        }
        let mut names = names.into_iter();
        let mut pieces = vec![Piece::Text(Value::Seq(names.next()?))];
        let say = |s: &str| Piece::Text(Value::Seq(written_out(s)));
        for (k, p) in shown.iter().enumerate() {
            pieces.push(say(match (is_struct, k) {
                (true, 0) => " { ",
                (false, 0) => "(",
                _ => ", ",
            }));
            if is_struct {
                pieces.extend([Piece::Text(Value::Seq(names.next()?)), say(": ")]);
            }
            pieces.push(Piece::Run(p.clone()));
        }
        pieces.push(say(if is_struct { " }" } else { ")" }));
        let whole = !shown.is_empty() && names.next().is_none();
        whole.then(|| Message {
            text: String::new(),
            runs: None,
            by_library: None,
            pieces: Some(pieces),
        })
    }

    /// Print some values with something around each that is not described here.
    fn all_to(
        &mut self,
        mut st: State,
        all: &[Printed],
        at: &Target,
        c: &Call,
    ) -> Result<Ends, Stuck> {
        self.writes(&mut st, at, None)?;
        let m = Message {
            text: String::new(),
            runs: Some(all.to_vec()),
            by_library: None,
            pieces: None,
        };
        self.message_to(st, &m, at, c)
    }

    /// The `fmt::Result` of each end.
    pub(super) fn ended(&mut self, c: &StdCall<'_>, ends: Ends) -> Result<Returns, Stuck> {
        let error = self.cx.given(&Ty::Other("std::fmt::Error".into()), "");
        let mut out = Vec::new();
        for (st, failed) in ends {
            let (variant, held) =
                if failed { ("Err", error.clone()) } else { ("Ok", Value::unit()) };
            let v = self.construct(variant, vec![held], Some(&c.call.ret));
            out.push((st, v.ok_or_else(|| c.refuse("gives a type that is not known"))?));
        }
        Ok(out)
    }

    /// A value of the library is printed to a text, by its `Display` or its `Debug`.
    pub(crate) fn library_to(
        &mut self,
        mut st: State,
        c: &Call,
        with: &str,
        (at, sink): (Target, Rc<Sink>),
    ) -> Result<Returns, Stuck> {
        let v = self.follow(&st, &c.args[0]);
        let has_quotes = matches!(v, Value::Seq(_) | Value::Word(_, Int::Char));
        let is_itself = sink.plain && (with == "Display" || with == "Debug" && !has_quotes);
        let more = self.as_text(&v).filter(|_| is_itself);
        self.writes(&mut st, &at, more)?;
        let v = self.construct("Ok", vec![Value::unit()], Some(&c.ret));
        Ok(vec![(st, v.ok_or_else(|| format!("`{}` gives a type that is not known", c.name))?)])
    }

    /// The text that a formatter wrote, if it is known.
    pub(super) fn wrote(&self, st: &State, at: &Target) -> Result<Option<Seq>, Stuck> {
        match self.cx.force(&st.mem.read_target(self.cx, at)) {
            Value::Sink(sink) => Ok(sink.wrote.clone()),
            _ => Err("what is printed goes to where it cannot be followed".into()),
        }
    }
}
