//! The engine: one arena, and what works on it.

use crate::sat::Solver;
use crate::smt::arena::Terms;
use crate::smt::bdd::Diagram;
use crate::smt::blast::Bits;
use crate::smt::cone::Cone;
use crate::smt::limits::{CAP, MAX_VARS};
use crate::smt::term::{FIRST, Id, Term};
use crate::table::{Table, constructor};

pub(crate) struct Engine {
    pub(crate) terms: Terms,
    pub(crate) cone: Cone,
    pub(super) bits: Bits,
    pub(super) diagram: Diagram,
    pub(super) solver: Solver,
    /// The number each term has in an evaluation, and whether it has one.
    pub(crate) number: Table<u128, CAP>,
    pub(crate) known: Table<u8, CAP>,
    /// What each term becomes in a substitution.
    pub(super) image: Table<u32, CAP>,
    /// The input that a query is finding, by variable.
    pub(super) model: Table<u128, MAX_VARS>,
    /// The one the last query found: each variable the formula has, in order, with its number.
    #[cfg(feature = "std")]
    pub(super) found: Vec<(u32, u128)>,
    /// What was found out about questions that only need a yes or no.
    #[cfg(feature = "std")]
    pub(super) asked: crate::smt::recall::Asked,
    /// Why the last query was not answered.
    pub(super) why: Option<Why>,
}

/// Why a query was not answered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Why {
    // From 1, so that no answer is 0 like the rest of an engine that was not used yet.
    /// It is about a term that has no meaning: operands of different widths, a number that
    /// does not fit its width, two replacements for one variable.
    IllFormed = 1,
    /// It is about a term from before the last [`reset`], or from another thread.
    Stale,
    /// There are more terms or variables than the arena holds.
    ArenaFull,
    /// The search took more memory or steps than it may.
    GaveUp,
    /// The time ran out.
    OutOfTime,
}

impl core::fmt::Display for Why {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Why::IllFormed => "the formula is ill-formed",
            Why::Stale => "the formula is from another arena",
            Why::ArenaFull => "the arena is full",
            Why::GaveUp => "the search was given up",
            Why::OutOfTime => "the time ran out",
        })
    }
}

impl Engine {
    constructor! {
        fn new() -> Engine {
            Engine {
                terms: Terms::new(),
                cone: Cone::new(),
                bits: Bits::new(),
                diagram: Diagram::new(),
                solver: Solver::new(),
                number: Table::new(0),
                known: Table::new(0),
                image: Table::new(0),
                model: Table::new(0),
                #[cfg(feature = "std")]
                found: Vec::new(),
                #[cfg(feature = "std")]
                asked: crate::smt::recall::Asked::new(),
                why: None,
            }
        }
    }

    fn reset(&mut self) {
        self.terms.reset(next_era(self.terms.era));
        self.diagram.reset();
        #[cfg(feature = "std")]
        {
            self.asked = crate::smt::recall::Asked::new();
        }
    }
}

/// A number no arena has had. When there are none left it is one no handle can carry, and
/// every term made from then on is stale.
#[cfg(feature = "std")]
fn next_era(_: u64) -> u64 {
    static LAST: std::sync::Mutex<u64> = std::sync::Mutex::new(0);
    let mut last = LAST.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    *last = last.saturating_add(1).min(Term::LAST_ERA + 1);
    *last
}

#[cfg(not(feature = "std"))]
fn next_era(last: u64) -> u64 {
    last.saturating_add(1).min(Term::LAST_ERA + 1)
}

#[cfg(feature = "std")]
std::thread_local! {
    static ENGINE: core::cell::RefCell<Engine> = core::cell::RefCell::new(Engine::new());
}

/// The bytes the solver takes, all of them zero in the program's image.
#[cfg(not(feature = "std"))]
pub const MEMORY: usize = size_of::<Engine>();

#[cfg(not(feature = "std"))]
static ENGINE: crate::table::Exclusive<Engine> = crate::table::Exclusive::new(Engine::new());

pub(crate) fn with_engine<R>(f: impl FnOnce(&mut Engine) -> R) -> R {
    let ready = |e: &mut Engine| {
        if e.terms.era == 0 {
            e.reset();
        }
        f(e)
    };
    #[cfg(feature = "std")]
    return ENGINE.with(|e| ready(&mut e.borrow_mut()));
    #[cfg(not(feature = "std"))]
    return ENGINE.with(ready);
}

/// Run `f` with an empty arena.
///
/// Every term made before is stale from then on, those of an enclosing `with_fresh`
/// included: a query about one gives [`Verdict::Unknown`](crate::smt::Verdict::Unknown).
/// Use one for each proof, and do not nest them.
pub fn with_fresh<R>(f: impl FnOnce() -> R) -> R {
    reset();
    f()
}

/// Empty the arena.
pub fn reset() {
    with_engine(Engine::reset);
}

/// The number of the arena. It changes with every reset, and no other thread has the same.
pub fn generation() -> u64 {
    with_engine(|e| e.terms.era)
}

/// Whether a formula is of this arena, and has a meaning.
pub(crate) fn is_current(p: crate::smt::Pred) -> bool {
    with_engine(|e| e.terms.open(p.0) >= FIRST)
}

/// How many terms the arena holds.
pub fn term_count() -> usize {
    with_engine(|e| e.terms.len - FIRST as usize)
}

/// How many nodes the decision diagram has.
pub fn node_count() -> usize {
    with_engine(|e| e.diagram.len())
}

/// Whether an operation without a meaning was asked for since the last reset.
///
/// Only a query that is about its result is affected.
pub fn is_ill_formed() -> bool {
    with_engine(|e| e.terms.ill_formed)
}

/// Why the last query gave [`Verdict::Unknown`](crate::smt::Verdict::Unknown), if it did.
pub fn why_unknown() -> Option<Why> {
    with_engine(|e| e.why)
}

/// Make a term out of some handles.
pub(super) fn make<const N: usize>(
    from: [Term; N],
    f: impl FnOnce(&mut Terms, [Id; N]) -> Id,
) -> Term {
    with_engine(|e| {
        let ids = from.map(|t| e.terms.open(t));
        let id = f(&mut e.terms, ids);
        e.terms.close(id)
    })
}
