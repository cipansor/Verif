//! A memory of a few cells, read and written at addresses that need not be known.
//!
//! A [`Mem`] is one variable per cell. Reading at an address is a choice among them, and
//! writing gives every cell a new value at once:
//!
//! ```text
//! read(m, a)         is   if a == 0 { m[0] } else if a == 1 { m[1] } else ..
//! store(m, a, v)     is   m[k] := if a == k { v } else { m[k] }, for every k
//! ```
//!
//! An address has exactly as many bits as it takes to name a cell, so none is outside the
//! memory. Code that can go outside its array has that shown elsewhere: by keeping the
//! index in a wider variable and proving it below the length ([`Mem::addr_of`]).
//!
//! The formula has every cell in it, so this is for a few dozen of them. Two memories
//! never overlap: there is nothing here about aliasing.

use crate::quant;
use crate::smt::{self, Pred, Var};

/// The most cells a memory may have.
pub const MAX_CELLS: usize = 1 << MAX_ADDR_WIDTH;

/// The most bits an address may have.
pub const MAX_ADDR_WIDTH: u8 = 6;

/// A memory of `2^addr_width` cells of the same width.
#[derive(Debug, Clone, Copy)]
pub struct Mem<'a> {
    cells: &'a [Var],
}

/// Fill the start of `out` with the cells of a memory, all new variables, and say how
/// many there are.
///
/// # Panics
///
/// If `out` is too short, or a width is out of range.
pub fn declare(addr_width: u8, elem_width: u8, out: &mut [Var]) -> usize {
    assert!((1..=MAX_ADDR_WIDTH).contains(&addr_width), "an address of {addr_width} bits");
    assert!((1..=128).contains(&elem_width), "a cell of {elem_width} bits");
    let n = 1 << addr_width;
    assert!(out.len() >= n, "there is no room for {n} cells");
    out[..n].fill_with(|| smt::var(elem_width));
    n
}

impl<'a> Mem<'a> {
    /// The memory with these cells.
    ///
    /// # Panics
    ///
    /// If their number is not a power of two from 2 to [`MAX_CELLS`], or one of them is
    /// not `elem_width` bits wide.
    pub fn new(cells: &'a [Var], elem_width: u8) -> Mem<'a> {
        let n = cells.len();
        assert!(n.is_power_of_two() && (2..=MAX_CELLS).contains(&n), "a memory of {n} cells");
        assert!(cells.iter().all(|c| smt::bits(*c) == elem_width), "a cell has another width");
        Mem { cells }
    }

    /// How many bits an address has.
    pub fn addr_width(&self) -> u8 {
        self.cells.len().trailing_zeros() as u8
    }

    /// How many bits a cell has.
    pub fn elem_width(&self) -> u8 {
        smt::bits(self.cells[0])
    }

    /// How many cells there are.
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.cells.len()
    }

    /// The cells, in the order of their addresses.
    pub fn cells(&self) -> &'a [Var] {
        self.cells
    }

    /// The cell at a known address.
    ///
    /// # Panics
    ///
    /// If there is no such cell.
    pub fn read_const(&self, addr: usize) -> Var {
        self.cells[addr]
    }

    /// The cell at `addr`.
    ///
    /// # Panics
    ///
    /// If `addr` does not have [`addr_width`](Mem::addr_width) bits.
    pub fn read(&self, addr: Var) -> Var {
        self.check_addr(addr);
        let (last, rest) = self.cells.split_last().expect("there are at least two");
        rest.iter()
            .enumerate()
            .rev()
            .fold(*last, |other, (k, cell)| smt::ite(smt::eq_const(addr, k as u128), *cell, other))
    }

    /// Write to `out` what each cell becomes when `val` is stored at `addr`, and say how
    /// many cells that is. To be used all at once, with [`substitute`](crate::smt::substitute)
    /// or [`Stmt::AssignMany`](crate::wp::Stmt::AssignMany).
    ///
    /// # Panics
    ///
    /// If `out` is too short or a width is wrong.
    pub fn store_binds(&self, addr: Var, val: Var, out: &mut [(Var, Var)]) -> usize {
        self.check_addr(addr);
        assert_eq!(smt::bits(val), self.elem_width(), "the value has another width than a cell");
        let n = self.cells.len();
        assert!(out.len() >= n, "there is no room for {n} cells");
        for (k, (cell, slot)) in self.cells.iter().zip(out).enumerate() {
            *slot = (*cell, smt::ite(smt::eq_const(addr, k as u128), val, *cell));
        }
        n
    }

    /// What has to be true for `p` to be true once `val` is stored at `addr`.
    pub fn store_wp(&self, addr: Var, val: Var, p: Pred) -> Pred {
        let mut binds = [(addr, val); MAX_CELLS];
        let n = self.store_binds(addr, val, &mut binds);
        smt::substitute(p, &binds[..n])
    }

    /// After `val` is stored at `addr`, `at` holds `val` if it is the same address and
    /// what it held before if it is not. True for every memory; `tests/mem.rs` proves it.
    pub fn frame_lemma(&self, addr: Var, val: Var, at: Var) -> Pred {
        let mut binds = [(addr, val); MAX_CELLS];
        let n = self.store_binds(addr, val, &mut binds);
        let after = smt::substitute_word(self.read(at), &binds[..n]);
        smt::eq(after, smt::ite(smt::eq(addr, at), val, self.read(at)))
    }

    /// The low bits of an index that is wider than an address.
    ///
    /// The index of a loop over the memory has to be wider, or it could never be equal to
    /// the length. An index past the end wraps around, so the loop's invariant has to say
    /// that it is not.
    ///
    /// # Panics
    ///
    /// If the index is narrower than an address.
    pub fn addr_of(&self, index: Var) -> Var {
        assert!(smt::bits(index) >= self.addr_width(), "the index cannot name every cell");
        smt::truncate(index, self.addr_width())
    }

    /// `f` holds for every cell below `bound`.
    ///
    /// # Panics
    ///
    /// If `bound` is no wider than an address. It could not be equal to the length then,
    /// and what was claimed about the whole memory would be about nothing.
    pub fn forall_below(&self, bound: Var, f: impl Fn(Var) -> Pred) -> Pred {
        self.check_bound(bound);
        quant::forall_guarded(0, self.len(), bound, |k, below| {
            smt::implies(below, f(self.cells[k]))
        })
    }

    /// `f` holds for some cell below `bound`.
    ///
    /// # Panics
    ///
    /// As [`forall_below`](Mem::forall_below) does.
    pub fn exists_below(&self, bound: Var, f: impl Fn(Var) -> Pred) -> Pred {
        self.check_bound(bound);
        quant::exists_guarded(0, self.len(), bound, |k, below| smt::and(below, f(self.cells[k])))
    }

    /// `f` holds for every cell.
    pub fn forall_cells(&self, f: impl Fn(Var) -> Pred) -> Pred {
        quant::forall_range(0, self.len(), |k| f(self.cells[k]))
    }

    /// `f` holds for some cell.
    pub fn exists_cell(&self, f: impl Fn(Var) -> Pred) -> Pred {
        quant::exists_range(0, self.len(), |k| f(self.cells[k]))
    }

    /// Both memories hold the same.
    ///
    /// # Panics
    ///
    /// If they differ in size.
    pub fn equals(&self, other: &Mem<'_>) -> Pred {
        assert_eq!(self.len(), other.len(), "the memories differ in size");
        quant::forall_range(0, self.len(), |k| smt::eq(self.cells[k], other.cells[k]))
    }

    fn check_bound(&self, bound: Var) {
        let (w, need) = (smt::bits(bound), self.addr_width() + 1);
        assert!(w >= need, "a bound of {w} bits cannot represent `len`: it takes {need}");
    }

    fn check_addr(&self, addr: Var) {
        let (w, need) = (smt::bits(addr), self.addr_width());
        assert_eq!(w, need, "an address of {w} bits for a memory that takes {need}");
    }
}
