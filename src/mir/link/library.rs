//! The methods that come with the trait `Iterator`, as bodies.
//!
//! What a consumer gives is worked out from the items where that can be said of any number of them
//! at once, and otherwise it is what it is written as: a loop. These are run as a function of the
//! crate that is called, so whatever is found out about a loop is found out about them too, and
//! they go over what the crate itself says how to go over.
//!
//! `library.mir` has them as rustc prints them, but for what is only there to unwind. It is written
//! by `tools/library/bodies.py`, which has a line for each of its blocks: change that. `I` is the
//! iterator and `Item` what it gives, `F` is what the consumer is given, and `B` is what that
//! gives.

use crate::mir::parse::{MirFn, parse_program};
use std::sync::OnceLock;

/// What is put in front of a name, so that no function of a crate has it.
const OF: &str = "Iterator of std::";

/// All of them.
pub(super) fn bodies() -> &'static [MirFn] {
    static ALL: OnceLock<Vec<MirFn>> = OnceLock::new();
    ALL.get_or_init(|| {
        let mut all = parse_program(include_str!("library.mir")).fns;
        all.iter_mut().for_each(|f| f.name.insert_str(0, OF));
        all
    })
}

/// Which of them has this name.
pub(super) fn named(name: &str) -> Option<usize> {
    bodies().iter().position(|f| f.name.strip_prefix(OF) == Some(name))
}

/// Whether a body is one of them, with whatever parameters.
pub(crate) fn has(f: &MirFn) -> bool {
    f.name.starts_with(OF)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::parse::{Rvalue, Stmt, Term};

    /// Nothing in them is left out by the parser, which would make a body do less.
    #[test]
    fn every_line_of_the_library_is_read() {
        let text = include_str!("library.mir");
        assert_eq!(bodies().len(), text.lines().filter(|l| l.starts_with("fn ")).count());
        for f in bodies() {
            for b in &f.blocks {
                let is_read =
                    |s: &Stmt| !matches!(s, Stmt::Unknown(_) | Stmt::Assign(_, Rvalue::Unknown(_)));
                assert!(b.stmts.iter().all(is_read), "{}: {b:?}", f.name);
                assert!(!matches!(b.term, Term::Unknown(_)), "{}: {b:?}", f.name);
            }
        }
        let lines = text.lines().filter(|l| l.starts_with("        ")).count();
        let read =
            bodies().iter().flat_map(|f| &f.blocks).map(|b| b.stmts.len() + 1).sum::<usize>();
        assert_eq!(read, lines);
    }
}
