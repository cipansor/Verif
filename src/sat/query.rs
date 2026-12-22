//! One query: encode, solve, and snapshot the model, on arenas in static storage.

use crate::sat::cnf::Cnf;
use crate::sat::limits::{MAX_INPUT_BITS, MODEL_WORDS};
use crate::sat::lit::{Lit, Sat};
use crate::sat::solver::Solver;

/// A snapshot of the SAT model over the *input* bits.
///
/// Taken while the solver is alive so the caller can build a counterexample afterwards,
/// without holding a borrow on either arena. A bit is `present` only if the query mentioned
/// it, which is what lets the caller tell "constrained to 0" from "unconstrained".
#[derive(Clone, Copy)]
pub struct Model {
    present: [u64; MODEL_WORDS],
    value: [u64; MODEL_WORDS],
}

impl Model {
    const fn empty() -> Model {
        Model { present: [0; MODEL_WORDS], value: [0; MODEL_WORDS] }
    }

    fn set(&mut self, input: u32, v: bool) {
        let w = (input as usize) >> 6;
        let b = input & 63;
        if w < MODEL_WORDS {
            self.present[w] |= 1u64 << b;
            if v {
                self.value[w] |= 1u64 << b;
            }
        }
    }

    /// The value of input bit `input`, or `None` if the query never mentioned it.
    pub fn bit(&self, input: u32) -> Option<bool> {
        let w = (input as usize) >> 6;
        let b = input & 63;
        if w < MODEL_WORDS && self.present[w] & (1u64 << b) != 0 {
            Some(self.value[w] & (1u64 << b) != 0)
        } else {
            None
        }
    }
}

// The arenas live in `static`s, not in a thread-local.
//
// A `thread_local!` initialiser is a *temporary* `Cnf`/`Solver` on the stack that is then
// copied into the thread-local slot, so a 2 MB test thread had to hold a whole ~3 MB arena
// before any query ran, and it overflowed. `static`s have no such temporary: the storage is
// in the binary's BSS and is only ever borrowed.
//
// Sharing one arena across threads needs a lock, so on `std` the borrow is a `Mutex` guard
// rather than a `RefCell` borrow. The bare-metal build is single-threaded by contract,
// exactly as `smt::with_ctx` documents, so it uses the raw statics and no lock.
//
// The consequence is stated plainly rather than left to be discovered: the `std` build
// **serializes** every SAT query, including the encoding, because both `Mutex` guards are
// held for the whole of [`query`]. The BDD engine does not, since `smt::with_ctx` is a
// `thread_local!` on `std`; so two threads running hard proofs that fall back to SAT run
// one after the other rather than in parallel. This is a throughput cost, not a
// correctness one -- the solver is deterministic and the lock is never taken in the other
// order -- and it is the price of a compile-time-sized arena in BSS with no allocator. A
// per-thread arena would need either an allocator or a fixed pool, and neither is worth
// the complexity for the queries this engine is meant to answer.
#[cfg(feature = "std")]
static CNF: std::sync::Mutex<Cnf> = std::sync::Mutex::new(Cnf::new());
#[cfg(feature = "std")]
pub(super) static SOLVER: std::sync::Mutex<Solver> = std::sync::Mutex::new(Solver::new());

#[cfg(not(feature = "std"))]
static mut CNF: Cnf = Cnf::new();
#[cfg(not(feature = "std"))]
static mut SOLVER: Solver = Solver::new();

/// Build a CNF with `f` (which returns the literal to assert), solve it, and return the
/// verdict plus a snapshot of the input model.
///
/// One call is one query: the CNF and the solver are reset first, so a fresh encode never
/// sees the previous query's clauses. Keeping encode and solve inside one closure also makes
/// it unrepresentable to hold a `Cnf` across a reset -- the stale-handle trap
/// [`crate::smt`] documents.
///
/// The two arenas are separate `Mutex`es, taken in the order CNF then SOLVER. Nothing takes
/// them in the other order, so this cannot deadlock.
#[cfg(feature = "std")]
pub fn query(f: impl FnOnce(&mut Cnf) -> Lit) -> (Sat, Model) {
    // A poisoned lock means a previous query panicked while holding it. The arena is
    // rebuilt from scratch by `clear()`/`reset()` before use, so the poison carries no
    // information worth propagating; recovering keeps one panic from disabling the engine.
    let mut cnf = match CNF.lock() {
        Ok(g) => g,
        Err(p) => p.into_inner(),
    };
    cnf.clear();
    let goal = f(&mut cnf);
    cnf.add_clause(&[goal]);
    let mut sol = match SOLVER.lock() {
        Ok(g) => g,
        Err(p) => p.into_inner(),
    };
    sol.reset();
    sol.load(&cnf);
    let r = sol.solve();
    let mut m = Model::empty();
    if r == Sat::Sat {
        for input in 0..MAX_INPUT_BITS as u32 {
            if let Some(v) = cnf.input_var_of(input) {
                if let Some(b) = sol.model_value(v) {
                    m.set(input, b);
                }
            }
        }
    }
    (r, m)
}

/// See the `std` version. The `no_std` build has one arena, so the same re-entrancy
/// obligation as `smt::with_ctx` applies.
#[cfg(not(feature = "std"))]
pub fn query(f: impl FnOnce(&mut Cnf) -> Lit) -> (Sat, Model) {
    // SAFETY: as in `smt::with_ctx`: the arenas are `!Send`/`!Sync` and a bare-metal build
    // is single-threaded; a re-entrant call from an interrupt is the caller's obligation,
    // which the crate documents.
    unsafe {
        let cnf = &mut *core::ptr::addr_of_mut!(CNF);
        let sol = &mut *core::ptr::addr_of_mut!(SOLVER);
        cnf.clear();
        let goal = f(cnf);
        cnf.add_clause(&[goal]);
        sol.reset();
        sol.load(cnf);
        let r = sol.solve();
        let mut m = Model::empty();
        if r == Sat::Sat {
            for input in 0..MAX_INPUT_BITS as u32 {
                if let Some(v) = cnf.input_var_of(input) {
                    if let Some(b) = sol.model_value(v) {
                        m.set(input, b);
                    }
                }
            }
        }
        (r, m)
    }
}
