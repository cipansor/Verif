//! Programs that read and write a memory, against what they do to an array.
//!
//! The memory has four cells of two bits, so a cell can hold an address, and with an
//! address and a value as inputs there are 4096 starts. Each program is run from all of
//! them: it is proved exactly when no run breaks its postcondition.

use verif::mem::{MAX_CELLS, Mem, declare};
use verif::prelude::*;
use verif::smt::{self, implies, truth};
use verif::wp::{self, Stmt};

type Array = [u64; 4];

/// The inputs that are not cells.
#[derive(Clone, Copy)]
struct Inputs<T> {
    a: T,
    v: T,
}

/// Something to read: a cell, an input, or a number.
#[derive(Clone, Copy, Debug)]
enum Place {
    Cell(usize),
    A,
    V,
    At(u64),
}

/// `m[at] := from`, or `m[at] := m[from]`.
#[derive(Clone, Copy, Debug)]
struct Store {
    at: Place,
    from: Place,
    load: bool,
}

#[derive(Clone, Copy, Debug)]
enum Post {
    /// `m[x] == y`
    Is(Place, Place),
    /// Every cell below `x + 1` is `y`.
    Below(Place, Place),
    /// Some cell is `x`.
    Some(Place),
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    fn place(&mut self) -> Place {
        match self.below(4) {
            0 => Place::Cell(self.below(4) as usize),
            1 => Place::A,
            2 => Place::V,
            _ => Place::At(self.below(4)),
        }
    }

    fn store(&mut self) -> Store {
        Store { at: self.place(), from: self.place(), load: self.below(3) == 0 }
    }

    fn post(&mut self) -> Post {
        match self.below(4) {
            0 => Post::Below(self.place(), self.place()),
            1 => Post::Some(self.place()),
            _ => Post::Is(self.place(), self.place()),
        }
    }
}

impl Place {
    fn number(self, m: &Array, i: Inputs<u64>) -> u64 {
        match self {
            Place::Cell(k) => m[k],
            Place::A => i.a,
            Place::V => i.v,
            Place::At(k) => k,
        }
    }

    fn term(self, m: &Mem<'_>, i: Inputs<Var>) -> Var {
        match self {
            Place::Cell(k) => m.read_const(k),
            Place::A => i.a,
            Place::V => i.v,
            Place::At(k) => word(k.into(), 2),
        }
    }
}

fn run(program: &[Store], m: &mut Array, i: Inputs<u64>) {
    for s in program {
        let from = s.from.number(m, i);
        let value = if s.load { m[from as usize] } else { from };
        m[s.at.number(m, i) as usize] = value;
    }
}

fn holds(post: Post, m: &Array, i: Inputs<u64>) -> bool {
    match post {
        Post::Is(x, y) => m[x.number(m, i) as usize] == y.number(m, i),
        Post::Below(x, y) => m[..=x.number(m, i) as usize].iter().all(|c| *c == y.number(m, i)),
        Post::Some(x) => m.contains(&x.number(m, i)),
    }
}

/// The first start, if any, from which the program ends where the postcondition is false.
fn broken_by(program: &[Store], post: Post) -> Option<(Array, u64, u64)> {
    (0..1 << 12).find_map(|n: u64| {
        let start = [n & 3, n >> 2 & 3, n >> 4 & 3, n >> 6 & 3];
        let i = Inputs { a: n >> 8 & 3, v: n >> 10 };
        let mut m = start;
        run(program, &mut m, i);
        (!holds(post, &m, i)).then_some((start, i.a, i.v))
    })
}

/// Where a store puts its value: everywhere the address says, or in every cell.
type Bind = fn(&Mem<'_>, Var, Var, &mut [(Var, Var)]) -> usize;

fn proves(program: &[Store], post: Post, bind: Bind) -> bool {
    smt::with_fresh(|| {
        let mut cells = [Var::SENTINEL; 4];
        declare(2, 2, &mut cells);
        let m = Mem::new(&cells, 2);
        let i = Inputs { a: var(2), v: var(2) };
        let mut binds = [[(i.a, i.a); 4]; 4];
        for (s, binds) in program.iter().zip(&mut binds) {
            let from = s.from.term(&m, i);
            let value = if s.load { m.read(from) } else { from };
            bind(&m, s.at.term(&m, i), value, binds);
        }
        let [w, x, y, z] = [0, 1, 2, 3].map(|k| match k < program.len() {
            true => Stmt::AssignMany { binds: &binds[k] },
            false => Stmt::Skip,
        });
        let (first, last) =
            (Stmt::Seq { first: &w, second: &x }, Stmt::Seq { first: &y, second: &z });
        let post = match post {
            Post::Is(x, y) => m.read(x.term(&m, i)).eq(y.term(&m, i)),
            Post::Below(x, y) => {
                let bound = smt::truncate(x.term(&m, i), 3) + 1u32;
                m.forall_below(bound, |c| c.eq(y.term(&m, i)))
            }
            Post::Some(x) => m.exists_cell(|c| c.eq(x.term(&m, i))),
        };
        wp::verify(&Stmt::Seq { first: &first, second: &last }, truth(true), post).is_verified()
    })
}

fn random(seed: u64) -> (Vec<Store>, Post) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let program = (0..1 + rng.below(4)).map(|_| rng.store()).collect();
    (program, rng.post())
}

#[test]
fn a_program_is_proved_exactly_when_no_run_breaks_it() {
    let mut proved = 0;
    for seed in 1..=3000 {
        let (program, post) = random(seed);
        let broken = broken_by(&program, post);
        let found = proves(&program, post, |m, at, v, out| m.store_binds(at, v, out));
        assert_eq!(found, broken.is_none(), "{seed}: {program:?} {post:?}, broken by {broken:?}");
        proved += u32::from(found);
    }
    assert!(proved > 150, "only {proved} of them are true");
}

/// With a store that ignores its address the comparison above fails.
#[test]
fn a_store_to_every_cell_is_noticed() {
    let wrong = (1..=300).filter(|seed| {
        let (program, post) = random(*seed);
        let everywhere: Bind =
            |m, _, v, out| m.cells().iter().zip(out).map(|(c, slot)| *slot = (*c, v)).count();
        proves(&program, post, everywhere) && broken_by(&program, post).is_some()
    });
    assert!(wrong.count() > 0);
}

/// `for k in 0..4 { m[k] = 0 }`, with an invariant that says as much as it is given to.
fn fill(invariant: impl Fn(&Mem<'_>, Var) -> Pred) -> Established {
    smt::with_fresh(|| {
        let mut cells = [Var::SENTINEL; 4];
        declare(2, 8, &mut cells);
        let m = Mem::new(&cells, 8);
        let (k, zero) = (var(3), word(0, 8));
        let mut binds = [(k, k); MAX_CELLS];
        let n = m.store_binds(m.addr_of(k), zero, &mut binds);
        let body = Stmt::Seq {
            first: &Stmt::AssignMany { binds: &binds[..n] },
            second: &Stmt::Assign { var: k, expr: k + 1u32 },
        };
        let repeat = Stmt::While {
            cond: k.lt_val(4),
            invariant: invariant(&m, k),
            variant: Some(word(4, 3) - k),
            body: &body,
        };
        let start = Stmt::Assign { var: k, expr: word(0, 3) };
        let program = Stmt::Seq { first: &start, second: &repeat };
        wp::verify(&program, truth(true), m.forall_cells(|c| c.eq_val(0))).establishes()
    })
}

#[test]
fn a_loop_that_fills_a_memory_needs_to_know_what_it_filled() {
    assert_eq!(fill(|m, k| m.forall_below(k, |c| c.eq_val(0))), Established::Total);
    assert_eq!(fill(|m, k| m.read(m.addr_of(k)).eq_val(0)), Established::Nothing);
    assert_eq!(fill(|_, k| k.le_val(4)), Established::Nothing);
}

#[test]
fn a_store_changes_one_cell_and_no_other() {
    for (addr_width, elem_width) in [(1, 1), (2, 8), (3, 16), (4, 64)] {
        smt::with_fresh(|| {
            let mut cells = [Var::SENTINEL; 16];
            let n = declare(addr_width, elem_width, &mut cells);
            let m = Mem::new(&cells[..n], elem_width);
            assert_eq!((m.len(), m.addr_width(), m.elem_width()), (n, addr_width, elem_width));
            let (a, b, v) = (var(addr_width), var(addr_width), var(elem_width));
            assert!(smt::prove(m.frame_lemma(a, v, b)).is_proved());
            let kept = |given| implies(given, m.store_wp(a, v, m.read(b).eq(v)));
            assert!(smt::prove(kept(a.eq(b))).is_proved());
            assert!(!smt::prove(kept(a.ne(b))).is_proved());
        });
    }
}

#[test]
fn two_memories_are_equal_when_their_cells_are() {
    smt::with_fresh(|| {
        let (mut x, mut y) = ([Var::SENTINEL; 4], [Var::SENTINEL; 4]);
        declare(2, 8, &mut x);
        declare(2, 8, &mut y);
        let (x, y) = (Mem::new(&x, 8), Mem::new(&y, 8));
        let a = var(2);
        let same = x.read(a).eq(y.read(a));
        assert!(smt::prove_implies(x.equals(&y), same).is_proved());
        assert!(!smt::prove_implies(same, x.equals(&y)).is_proved());
    });
}

/// A bound that could never be the length would make every claim about the whole memory
/// one about nothing.
#[test]
fn a_bound_the_same_width_as_the_address_is_rejected() {
    let below = |width| {
        std::panic::catch_unwind(|| {
            smt::with_fresh(|| {
                let mut cells = [Var::SENTINEL; 4];
                declare(2, 8, &mut cells);
                let m = Mem::new(&cells, 8);
                let n = var(width);
                let zero = m.forall_below(n, |c| c.eq_val(0));
                let some = m.exists_below(n, |c| c.eq_val(0));
                assert!(smt::prove_implies(zero & n.eq_val(4), some).is_proved());
                smt::prove_implies(n.eq_val(4), zero).is_proved()
            })
        })
    };
    assert!(below(1).is_err() && below(2).is_err());
    assert!(!below(3).unwrap() && !below(8).unwrap());
}

#[test]
fn a_memory_that_no_address_fits_is_rejected() {
    type Case = fn() -> Var;
    let cases: [Case; 6] = [
        || Mem::new(&[var(8)], 8).read_const(0),
        || Mem::new(&[var(8), var(8), var(8)], 8).read_const(0),
        || Mem::new(&[var(8), var(16)], 8).read_const(0),
        || Mem::new(&[var(8), var(8)], 8).read_const(2),
        || Mem::new(&[var(8), var(8)], 8).read(var(2)),
        || {
            let mut out = [Var::SENTINEL; 3];
            declare(2, 8, &mut out);
            out[0]
        },
    ];
    for (i, case) in cases.into_iter().enumerate() {
        assert!(std::panic::catch_unwind(|| smt::with_fresh(case)).is_err(), "case {i}");
    }
}
