//! Functions of the library that are known to come back, and of which what they give is not
//! followed.
//!
//! None of these panics, waits for somebody or runs code that is not of the library. So each can
//! give any value that its type allows, and what has to be shown is shown for all of them. What
//! hangs on the one that it gave stays open, and nothing found to be wrong because of it.

use crate::mir::exec::brought::{Lasts, Visit};
use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::layout::{Layouts, Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::value::{Maker, Value};
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Ty, USIZE_WIDTH};
use crate::smt;
use std::collections::BTreeSet;

/// What keeps a value for others, so that nobody here knows what is in it: a lock, or what is
/// written once.
///
/// To take a lock is not among what is known here, and neither is to write into a `OnceLock` behind
/// a `&`. Who has the lock already, or is writing there, waits for ever or panics, and whoever
/// calls the function can be in the middle of that.
pub(super) fn is_keeper(layouts: &Layouts<'_>, ty: &Ty) -> bool {
    let Ty::Other(name) = ty else { return false };
    let path = std_path(type_head(name));
    matches!(path, Some("sync::Mutex" | "sync::RwLock" | "sync::OnceLock"))
        && !layouts.declares(type_head(name))
}

impl<'a> Machine<'_, 'a> {
    /// Answer a call of one of these. `None` for any other.
    pub(super) fn unfollowed_function(
        &mut self,
        st: &State,
        c: &Call,
    ) -> Option<Result<Returns, Stuck>> {
        if self.owed.is_some() || self.exact {
            return None;
        }
        let path = CalleeName::parse(&c.name);
        let method = path.method.as_str();
        let ask = |this: &mut Self| this.ask_library(st.clone(), c, (&c.args, &c.tys));
        match (std_path(&path.qualifier), method) {
            (Some("thread"), "available_parallelism") => return Some(ask(self)),
            (Some("fs"), "read" | "read_to_string") => {
                return self.is_plain_path(c.tys.first()?).then(|| ask(self));
            }
            _ => {}
        }
        let of = path.self_ty.as_ref()?;
        if self.is_file(of) {
            let is_of = |name: &str| path.is_std_trait(self.env, name);
            let is_known = match method {
                "write" | "write_all" | "flush" => is_of("Write"),
                "seek" | "rewind" | "stream_position" => is_of("Seek"),
                "read" | "read_exact" => is_of("Read"),
                "create" | "create_new" | "open" => {
                    path.trait_path.is_none() && self.is_plain_path(c.tys.first()?)
                }
                "sync_all" | "sync_data" | "set_len" => path.trait_path.is_none(),
                _ => false,
            };
            return is_known.then(|| ask(self));
        }
        let is_hasher = self.is_hasher_of_library(of);
        if path.trait_path.is_some() {
            let is_of = |name: &str| path.is_std_trait(self.env, name);
            return match method {
                "default" if is_hasher && is_of("Default") => Some(ask(self)),
                "finish" if is_hasher && is_of("Hasher") => Some(ask(self)),
                "default" if is_keeper(&self.cx.layouts, of) && is_of("Default") => {
                    self.made_by_default(st, c, of)
                }
                _ => None,
            };
        }
        if is_hasher && method == "new" {
            return Some(ask(self));
        }
        if is_keeper(&self.cx.layouts, of) {
            let is_once = ty_label(of).contains("OnceLock");
            return match method {
                "get_mut" if !is_once => Some(ask(self).map(|done| self.lends_in_both(done))),
                "new" | "get_mut" | "into_inner" => Some(ask(self)),
                "get" | "take" if is_once => Some(ask(self)),
                _ => None,
            };
        }
        // What a lock lends also where somebody panicked who had it.
        let is_poison = std_path(type_head(&ty_label(of))) == Some("sync::PoisonError")
            && !self.cx.layouts.declares(type_head(&ty_label(of)));
        if is_poison && method == "into_inner" {
            // Only of one that is from `get_mut` it is known where it leads.
            let lent = self.cx.force(c.args.first()?);
            return matches!(lent, Value::Ref(_)).then(|| Ok(vec![(st.clone(), lent)]));
        }
        // A pointer to what is in one can be there longer than that. Where it leads is not known.
        if method == "as_ptr" && self.cx.layouts.counted(of).is_some_and(|of| !of.weak) {
            return Some(ask(self));
        }
        match (of, method) {
            (Ty::Slice(elem), "as_chunks" | "as_chunks_mut") => {
                let size = path.generics.first()?;
                let size: u64 = ty_label(size).parse().ok().filter(|n| *n > 0)?;
                self.chunks_of(st, c, elem, size)
            }
            _ => None,
        }
    }

    /// Whether a type is a file, of which nothing is known but that the system has it.
    fn is_file(&self, ty: &Ty) -> bool {
        let Ty::Other(name) = ty else { return false };
        std_path(type_head(name)) == Some("fs::File") && !self.cx.layouts.declares(type_head(name))
    }

    /// Whether a type is one that the library makes a path of by looking at it.
    fn is_plain_path(&self, ty: &Ty) -> bool {
        match self.cx.layouts.shape(ty.referent()) {
            Shape::Str | Shape::String => true,
            Shape::Opaque(name) => {
                let path = std_path(type_head(&name));
                matches!(path, Some("path::Path" | "path::PathBuf"))
                    && !self.cx.layouts.declares(type_head(&name))
            }
            _ => false,
        }
    }

    /// `Default` of one that keeps a value: an empty one, or with what the value is by default.
    fn made_by_default(&mut self, st: &State, c: &Call, of: &Ty) -> Option<Result<Returns, Stuck>> {
        if ty_label(of).contains("OnceLock") {
            return Some(self.ask_library(st.clone(), c, (&[], &[])));
        }
        let held = type_args(&ty_label(of)).into_iter().next()?;
        let name = format!("<{} as std::default::Default>::default", ty_label(&held));
        let made = Call { name, args: vec![], tys: vec![], ret: held.clone(), depth: c.depth };
        let run = |this: &mut Self| -> Result<Returns, Stuck> {
            let mut done = Vec::new();
            for (st, v) in this.dispatch(st.clone(), &made)? {
                done.extend(this.ask_library(st, c, (&[v], std::slice::from_ref(&held)))?);
            }
            Ok(done)
        };
        Some(run(self))
    }

    /// `as_chunks::<N>()` of numbers: how many arrays there are, and how many elements are left.
    fn chunks_of(
        &mut self,
        st: &State,
        c: &Call,
        elem: &Ty,
        size: u64,
    ) -> Option<Result<Returns, Stuck>> {
        let is_number = |s: &Shape| matches!(s, Shape::Int(_) | Shape::Float(_) | Shape::Bool);
        if !self.cx.layouts.holds_only(elem, &mut BTreeSet::new(), &is_number) {
            return None;
        }
        let Value::Ref(at) = self.cx.force(c.args.first()?) else { return None };
        let len = self.length(st, &at)?;
        let (whole, size) = (smt::udiv(len, usize_word(size)), usize_word(size));
        let rest = smt::sub(len, smt::mul(whole, size));
        let mut done = match self.ask_library(st.clone(), c, (&c.args, &c.tys)) {
            Ok(done) => done,
            Err(why) => return Some(Err(why)),
        };
        for (st, v) in &mut done {
            let Value::Record(_, parts) = self.cx.force(v) else { return None };
            for (part, n) in parts.iter().zip([whole, rest]) {
                let Value::Ref(at) = self.cx.force(part) else { return None };
                let len = self.length(st, &at)?;
                st.assume(smt::eq(len, n));
            }
            st.absorb(self.cx);
        }
        Some(Ok(done))
    }

    /// Any answer that the type of a function of the library allows, which runs no other code.
    pub(super) fn ask_library(
        &mut self,
        st: State,
        c: &Call,
        (args, tys): (&[Value], &[Ty]),
    ) -> Result<Returns, Stuck> {
        let short = Self::short_name(&c.name);
        let (name, label) = (format!("`{}`", c.name), format!("{GUESSED}{short}(..)"));
        self.unfollowed.insert(format!("`{short}`"));
        let lasts = Lasts::Steps(None);
        let visit =
            Visit { name: &name, label, args, tys, ret: &c.ret, lasts, is_of_library: true };
        let mut done = self.visit(st, &visit)?;
        for (_, v) in &mut done {
            if self.lends_its_own(&c.ret) {
                // What it leads to is in there, and nothing else that is in sight.
                let by = Maker { alone: true, kept: true, ..self.cx.anybody() };
                *v = self.cx.any_at(&c.ret, &format!("{GUESSED}{short}(..)"), None, by);
            }
        }
        if c.ret == Ty::Usize && short.ends_with("len") {
            for (st, v) in &mut done {
                if let Value::Word(n, _) = self.cx.force(v) {
                    // Each has at least a byte of its own.
                    st.assume(smt::ule(n, smt::word(i64::MAX as u128, USIZE_WIDTH)));
                }
            }
        }
        Ok(done)
    }

    /// What `get_mut` of a lock gives leads to the same place whether somebody panicked who had the
    /// lock or not. A `PoisonError` with a reference in it is that reference here.
    fn lends_in_both(&self, mut done: Returns) -> Returns {
        for (_, v) in &mut done {
            let Value::Enum(mut e) = self.cx.force(v) else { continue };
            let lent = e.payload.get(&0).and_then(|parts| parts.first());
            let lent = lent.map(|lent| self.cx.force(lent));
            if let Some(lent) = lent.filter(|lent| matches!(lent, Value::Ref(_))) {
                e.payload.insert(1, vec![lent]);
                *v = Value::Enum(e);
            }
        }
        done
    }

    /// Whether what a function gives is a `&mut` to a value that is not followed, or some of them,
    /// which lead to no other place and have no invariant. Nobody here sees what is written there.
    fn lends_its_own(&self, ret: &Ty) -> bool {
        let layouts = &self.cx.layouts;
        let is_its_own = |ty: &Ty| {
            let Ty::Ref { to, mutable: true } = ty else { return false };
            let leads_on = match self.held_in_table(to) {
                // Nothing is said of what is in one, so neither which cells those are.
                Some(held) => held.iter().any(|ty| layouts.can_write_through(ty)),
                None => layouts.can_write_through(to) || layouts.reaches_a_cell(to),
            };
            !layouts.has_invariant(to) && !leads_on && !layouts.leads_to_code(to)
        };
        match layouts.shape(ret) {
            _ if is_its_own(ret) => true,
            // Of a lock there is the same in the error, which says that somebody panicked.
            Shape::Enum(def) if def.is_std() => match type_args(&ty_label(ret)).as_slice() {
                [one] => is_its_own(one),
                [one, Ty::Other(err)] => {
                    let is_poisoned = std_path(type_head(err)) == Some("sync::PoisonError");
                    is_its_own(one) && is_poisoned && type_args(err).iter().all(is_its_own)
                }
                _ => false,
            },
            Shape::Record(def) if def.name.is_empty() => {
                !def.fields.is_empty() && def.fields.iter().all(|f| is_its_own(&f.ty))
            }
            _ => false,
        }
    }
}
