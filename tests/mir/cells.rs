//! `Cell` and `RefCell`: what is in one, who else may have written there, and who has borrowed it.
//!
//! That a cell is written behind a `&` is what makes these hard to get right: a proof is false as
//! soon as one of the ways is forgotten that lead to the same cell. So most of what is here is
//! such a way, in a function that must not be proved. The random programs of `borrowers.rs` look
//! for more of them.

use crate::support::{Files, SPEC, none_is_proved, probe_opts, rustc, sorted, told_apart};
use verif::mir::verify::MirOptions;

/// What the function made itself is what it left there, whichever way it wrote.
#[test]
fn what_is_in_a_cell_is_what_was_written_last() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == 3
pub fn local() -> u32 {
    let c = Cell::new(1u32);
    let f = || c.set(c.get() + 1);
    f();
    f();
    c.get()
}
/// ensures: ret == 2
pub fn local_cannot_prove_this() -> u32 {
    let c = Cell::new(1u32);
    let f = || c.set(c.get() + 1);
    f();
    f();
    c.get()
}
/// ensures: ret == 0
pub fn others(c: &Cell<u32>) -> u32 {
    let x = c.replace(4);
    let y = c.take();
    c.get()
}
/// ensures: ret == 7
pub fn swapped() -> u32 {
    let c = Cell::new(1);
    let d = Cell::new(7);
    c.swap(&d);
    c.get()
}
/// ensures: ret == 3
pub fn constant() -> u32 {
    let a = K;
    let b = K;
    a.set(9);
    b.get()
}
/// ensures: ret == 9
pub fn constant_cannot_prove_this() -> u32 {
    let a = K;
    let b = K;
    a.set(9);
    b.get()
}
const K: Cell<u32> = Cell::new(3);
/// ensures: ret == 0
pub fn repeated() -> u32 {
    let a = [const { Cell::new(0u32) }; 4];
    a[1].set(9);
    a[2].get()
}
/// ensures: ret == 9
pub fn repeated_cannot_prove_this() -> u32 {
    let a = [const { Cell::new(0u32) }; 4];
    a[1].set(9);
    a[2].get()
}
/// ensures: ret == 1
pub fn cloned() -> u32 {
    let a = Cell::new(1u32);
    let b = a.clone();
    a.set(9);
    b.get()
}
#[derive(Clone)]
pub struct D {
    c: Cell<u32>,
}
/// ensures: ret == 1
pub fn derived() -> u32 {
    let a = D { c: Cell::new(1u32) };
    let b = a.clone();
    a.c.set(9);
    b.c.get()
}
/// ensures: ret == 9
pub fn derived_cannot_prove_this() -> u32 {
    let a = D { c: Cell::new(1u32) };
    let b = a.clone();
    a.c.set(9);
    b.c.get()
}
/// ensures: ret == 2
pub fn nested() -> u32 {
    let a = Cell::new(1);
    let r = Cell::new(&a);
    r.get().set(2);
    a.get()
}
/// ensures: ret == 1
pub fn nested_cannot_prove_this() -> u32 {
    let a = Cell::new(1);
    let r = Cell::new(&a);
    r.get().set(2);
    a.get()
}
/// ensures: ret == 7
pub fn swapped_mem() -> u32 {
    let mut a = Cell::new(1);
    let mut b = Cell::new(7);
    std::mem::swap(&mut a, &mut b);
    b.set(9);
    a.get()
}
/// ensures: ret == 9
pub fn swapped_mem_cannot_prove_this() -> u32 {
    let mut a = Cell::new(1);
    let mut b = Cell::new(7);
    std::mem::swap(&mut a, &mut b);
    b.set(9);
    a.get()
}
/// ensures: ret == 3
pub fn in_option() -> u32 {
    let o = Some(Cell::new(1));
    if let Some(c) = &o {
        c.set(3);
    }
    match o {
        Some(c) => c.get(),
        None => 0,
    }
}
/// ensures: ret == 1
pub fn in_option_cannot_prove_this() -> u32 {
    let o = Some(Cell::new(1));
    if let Some(c) = &o {
        c.set(3);
    }
    match o {
        Some(c) => c.get(),
        None => 0,
    }
}
/// ensures: ret == 2
pub fn get_mut() -> u32 {
    let mut c = Cell::new(1);
    *c.get_mut() += 1;
    c.get()
}
/// ensures: ret == 1
pub fn get_mut_cannot_prove_this() -> u32 {
    let mut c = Cell::new(1);
    *c.get_mut() += 1;
    c.get()
}
/// ensures: ret == 2
pub fn set_behind_mut(c: &mut Cell<u32>, f: impl Fn()) -> u32 {
    *c = Cell::new(2);
    f();
    c.get()
}
pub struct G<'a>(&'a Cell<u32>);
impl Drop for G<'_> {
    fn drop(&mut self) {
        self.0.set(9);
    }
}
/// ensures: ret == 9
pub fn dropped() -> u32 {
    let c = Cell::new(1);
    {
        let g = G(&c);
    }
    c.get()
}
/// ensures: ret == 1
pub fn dropped_cannot_prove_this() -> u32 {
    let c = Cell::new(1);
    {
        let g = G(&c);
    }
    c.get()
}
/// ensures: ret == 4
pub fn size() -> usize {
    std::mem::size_of::<Cell<u32>>()
}
"#,
    );
}

/// Which element of an array a cell is depends on the index.
#[test]
fn a_cell_in_a_row_goes_by_its_index() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == 0
pub fn vecs(n: usize) -> u32 {
    let v = vec![Cell::new(0u32), Cell::new(0)];
    v[0].set(5);
    v[1].get()
}
/// ensures: ret == 5
pub fn vecs_cannot_prove_this(n: usize) -> u32 {
    let v = vec![Cell::new(0u32), Cell::new(0)];
    v[0].set(5);
    v[1].get()
}
/// requires: i < 2 && j < 2 && i != j
/// ensures: ret == 0
pub fn by_index(i: usize, j: usize) -> u32 {
    let v = [Cell::new(0u32), Cell::new(0)];
    v[i].set(5);
    v[j].get()
}
/// requires: i < 2 && j < 2
/// ensures: ret == 0
pub fn by_index_cannot_prove_this(i: usize, j: usize) -> u32 {
    let v = [Cell::new(0u32), Cell::new(0)];
    v[i].set(5);
    v[j].get()
}
"#,
    );
}

/// `f(&c, &c)` is a call like any other. So what is written in one can be in the other, but
/// for one that the function made, and one of another type.
#[test]
fn two_cells_that_are_given_can_be_one() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == 7
pub fn one_given(c: &Cell<u32>) -> u32 {
    c.set(7);
    c.get()
}
/// ensures: ret == 1
pub fn two_given_cannot_prove_this(a: &Cell<u32>, b: &Cell<u32>) -> u32 {
    a.set(1);
    b.set(2);
    a.get()
}
/// ensures: ret == 1
pub fn own_and_given(b: &Cell<u32>) -> u32 {
    let a = Cell::new(1);
    b.set(2);
    a.get()
}
/// ensures: ret == 1 || ret == 2
pub fn two_either(a: &Cell<u32>, b: &Cell<u32>) -> u32 {
    a.set(1);
    b.set(2);
    a.get()
}
pub struct P {
    x: Cell<u8>,
    y: Cell<u8>,
}
impl P {
    /// ensures: ret == 1
    pub fn apart(&self) -> u8 {
        self.x.set(1);
        self.y.set(2);
        self.x.get()
    }
    /// ensures: ret == 2
    pub fn apart_cannot_prove_this(&self) -> u8 {
        self.x.set(1);
        self.y.set(2);
        self.x.get()
    }
}
/// ensures: ret
pub fn same_place_cannot_prove_this(a: &Cell<u32>, b: &Cell<u32>) -> bool {
    !std::ptr::eq(a, b)
}
/// ensures: ret == 1
pub fn same_place(a: &Cell<u32>, b: &Cell<u32>) -> u32 {
    a.set(1);
    if std::ptr::eq(a, b) {
        return 1;
    }
    b.set(2);
    a.get()
}
/// ensures: ret == 1
pub fn generic_cannot_prove_this<T: Copy>(a: &Cell<u32>, b: &Cell<T>, t: T) -> u32 {
    a.set(1);
    b.set(t);
    a.get()
}
/// ensures: ret == 1
pub fn other_types(a: &Cell<u32>, b: &Cell<Option<u32>>) -> u32 {
    a.set(1);
    b.set(None);
    a.get()
}
/// ensures: ret == 1
pub fn opt_cannot_prove_this<T: Copy>(a: &Cell<Option<u32>>, b: &Cell<Option<T>>) -> u32 {
    a.set(Some(1));
    b.set(None);
    match a.get() {
        Some(x) => x,
        None => 0,
    }
}
/// ensures: ret == 0
pub fn two_refcells_cannot_prove_this(a: &RefCell<u32>, b: &RefCell<u32>) -> u32 {
    a.replace(0);
    b.replace(1);
    let x = a.borrow();
    *x
}
pub fn two_borrows_cannot_prove_this(a: &RefCell<u32>, b: &RefCell<u32>) {
    let x = a.try_borrow_mut();
    if x.is_ok() {
        if b.try_borrow().is_ok() {
            return;
        }
        panic!()
    }
}
/// ensures: ret
pub fn eq_own() -> bool {
    let a = Cell::new(3);
    let b = Cell::new(3);
    a == b && !std::ptr::eq(&a, &b) && std::ptr::eq(&a, &a)
}
/// ensures: ret
pub fn eq_own_cannot_prove_this() -> bool {
    let a = Cell::new(3);
    let b = Cell::new(3);
    std::ptr::eq(&a, &b)
}
/// ensures: ret == 0
pub fn eq_numbers_cannot_prove_this(a: &u32, b: &u32) -> u32 {
    if std::ptr::eq(a, b) {
        1
    } else {
        0
    }
}
"#,
    );
}

/// That two cells further down are one takes more than the two: `a.x` is `b.x` only where `a` is
/// `b`, or where somebody took it out of there. What is wrong only then is left open, and what is
/// wrong of cells that are apart is wrong.
#[test]
fn two_cells_further_down_can_be_one_as_well() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
pub struct S {
    x: Cell<u8>,
    y: Cell<u8>,
}
/// ensures: ret == 2
pub fn two_cannot_prove_this(a: &S, b: &S) -> u8 {
    a.x.set(1);
    b.x.set(2);
    a.x.get()
}
/// ensures: ret == 1
pub fn two_is_not_known(a: &S, b: &S) -> u8 {
    a.x.set(1);
    b.x.set(2);
    a.x.get()
}
/// ensures: ret == 1 || ret == 2
pub fn two(a: &S, b: &S) -> u8 {
    a.x.set(1);
    b.x.set(2);
    a.x.get()
}
/// ensures: false
pub fn no_cannot_prove_this(a: &S, b: &S) -> bool {
    std::ptr::eq(&a.x, &b.x)
}
/// requires: std::ptr::eq(&a.x, &b.x)
/// ensures: ret
pub fn yes(a: &S, b: &S) -> bool {
    std::ptr::eq(&a.x, &b.x)
}
/// requires: std::ptr::eq(&a.x, &b.x)
/// ensures: ret == 1
pub fn yes_is_not_known(a: &S, b: &S) -> u8 {
    a.x.set(1);
    b.x.set(2);
    a.x.get()
}
/// ensures: ret
pub fn never_is_not_known(a: &S, b: &S) -> bool {
    !std::ptr::eq(&a.x, &b.x)
}
/// ensures: ret != 3
pub fn from_f_is_not_known<'a>(a: &'a Cell<u8>, f: impl Fn() -> &'a Cell<u8>) -> u8 {
    let c = f();
    a.set(1);
    c.set(3);
    a.get()
}
/// ensures: ret == 3
pub fn from_f_2_is_not_known<'a>(a: &'a Cell<u8>, f: impl Fn() -> &'a Cell<u8>) -> u8 {
    let c = f();
    a.set(1);
    c.set(3);
    a.get()
}
/// requires: s.x.get() == 2 && a.get() == 7
/// ensures: ret == 2
pub fn apart_by_what_they_have(a: &Cell<u8>, s: &S) -> u8 {
    a.set(3);
    s.x.get()
}
"#,
    );
}

/// A `requires` can say that they are apart, or that they are one.
#[test]
fn a_contract_can_say_whether_two_cells_are_one() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// requires: !std::ptr::eq(a, b)
/// ensures: ret == 1
pub fn apart(a: &Cell<u32>, b: &Cell<u32>) -> u32 {
    a.set(1);
    b.set(2);
    a.get()
}
/// requires: core::ptr::eq(a, b)
/// ensures: ret == 2
pub fn one(a: &Cell<u32>, b: &Cell<u32>) -> u32 {
    a.set(1);
    b.set(2);
    a.get()
}
/// requires: core::ptr::eq(a, b)
/// ensures: ret == 1
pub fn one_cannot_prove_this(a: &Cell<u32>, b: &Cell<u32>) -> u32 {
    a.set(1);
    b.set(2);
    a.get()
}
/// requires: a.try_borrow_mut().is_ok() && b.try_borrow_mut().is_ok()
/// ensures: std::ptr::eq(a, b) || *a.borrow() == old(*b.borrow()) && *b.borrow() == old(*a.borrow())
pub fn exchange(a: &RefCell<u32>, b: &RefCell<u32>) {
    if std::ptr::eq(a, b) {
        return;
    }
    a.swap(b)
}
/// requires: a.try_borrow_mut().is_ok() && b.try_borrow_mut().is_ok()
pub fn exchange_cannot_prove_this(a: &RefCell<u32>, b: &RefCell<u32>) {
    a.swap(b)
}
/// requires: !std::ptr::eq(a, b) && a.get() == 7 && b.get() == 1
/// ensures: ret == 7
pub fn apart_with_numbers(a: &Cell<u8>, b: &Cell<u8>) -> u8 {
    b.set(3);
    a.get()
}
/// requires: std::ptr::eq(a, b) && a.get() == 7 && b.get() == 7
/// ensures: ret == 3
pub fn one_with_numbers(a: &Cell<u8>, b: &Cell<u8>) -> u8 {
    b.set(3);
    a.get()
}
"#,
    );
}

/// `Cell::as_array_of_cells` and `Cell::as_slice_of_cells` give out a part of a cell as one.
#[test]
fn a_cell_can_be_a_part_of_another_one() {
    none_is_proved(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == 1
pub fn array_part_cannot_prove_this(a: &Cell<[u32; 2]>, b: &Cell<u32>) -> u32 {
    a.set([1, 1]);
    b.set(2);
    a.get()[0]
}
/// ensures: ret == 1
pub fn nested_arrays_cannot_prove_this(a: &Cell<[[u32; 2]; 2]>, b: &Cell<u32>) -> u32 {
    a.set([[1; 2]; 2]);
    b.set(2);
    a.get()[1][0]
}
/// ensures: ret == 1
pub fn nested_arrays_2_cannot_prove_this(a: &Cell<[[u32; 2]; 2]>, b: &Cell<u32>) -> u32 {
    b.set(1);
    a.set([[2; 2]; 2]);
    b.get()
}
"#,
    );
}

/// Code that nobody here has can write in all that it can get at, and in nothing else.
#[test]
fn other_code_writes_in_the_cells_that_it_was_shown() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == 5
pub fn shown_cannot_prove_this(f: impl Fn(&Cell<u32>)) -> u32 {
    let c = Cell::new(5);
    f(&c);
    c.get()
}
/// ensures: ret == 5
pub fn not_shown(f: impl Fn(u32)) -> u32 {
    let c = Cell::new(5);
    f(c.get());
    c.get()
}
/// ensures: ret == 5
pub fn given_shown_cannot_prove_this(c: &Cell<u32>, f: impl Fn()) -> u32 {
    c.set(5);
    f();
    c.get()
}
/// ensures: !b || ret == 1
pub fn branches(b: bool, c: &Cell<u32>, f: impl Fn()) -> u32 {
    if b {
        c.set(1)
    } else {
        f()
    };
    c.get()
}
/// ensures: ret == 1
pub fn branches_cannot_prove_this(b: bool, c: &Cell<u32>, f: impl Fn()) -> u32 {
    if b {
        c.set(1)
    } else {
        f()
    };
    c.get()
}
/// ensures: ret == 1
pub fn through_mut_cannot_prove_this(v: &mut Cell<u32>, g: impl Fn(&Cell<u32>)) -> u32 {
    v.set(1);
    g(v);
    v.get()
}
/// ensures: ret == 1
pub fn lap_cannot_prove_this(n: u32, r: &RefCell<Cell<u32>>, g: impl Fn()) -> u32 {
    r.replace(Cell::new(1));
    for _ in 0..n {
        g();
    }
    let b = r.borrow();
    b.get()
}
/// ensures: ret == 1
pub fn guard_and_lap_cannot_prove_this(
    n: u32,
    r: &RefCell<Cell<u32>>,
    g: impl Fn(),
) -> u32 {
    r.replace(Cell::new(1));
    let b = r.borrow();
    for _ in 0..n {
        g();
    }
    b.get()
}
pub trait Keep<'a> {
    fn put(&self, c: &'a Cell<u32>);
    fn cell(&self) -> &'a Cell<u32>;
}
/// ensures: ret == 2
pub fn put_not<'a, T: Keep<'a>>(t: &T, c: &'a mut Cell<u32>) -> u32 {
    let c: &'a Cell<u32> = c;
    let d = t.cell();
    c.set(2);
    d.set(1);
    c.get()
}
/// ensures: ret == 5
pub fn lap_with_others(n: u32, f: impl Fn()) -> u32 {
    let c = Cell::new(5);
    for _ in 0..n {
        f();
    }
    c.get()
}
/// ensures: ret == 5
pub fn lap_with_others_cannot_prove_this(n: u32, c: &Cell<u32>, f: impl Fn()) -> u32 {
    c.set(5);
    for _ in 0..n {
        f();
    }
    c.get()
}
/// ensures: ret == 5
pub fn lap_set_after(n: u32, c: &Cell<u32>, f: impl Fn()) -> u32 {
    c.set(5);
    for _ in 0..n {
        f();
        c.set(5);
    }
    c.get()
}
/// ensures: c.get() < 5
pub fn after_others_cannot_prove_this(c: &Cell<u32>, f: impl Fn()) {
    c.set(1);
    f();
}
/// ensures: ret == 1
pub fn before_others(c: &Cell<u32>, f: impl Fn()) -> u32 {
    c.set(1);
    let x = c.get();
    f();
    x
}
/// ensures: ret
pub fn one_after(a: &Cell<u32>, b: &Cell<u32>, f: impl Fn()) -> bool {
    f();
    !std::ptr::eq(a, b) || a.get() == b.get()
}
/// ensures: ret
pub fn one_after_cannot_prove_this(a: &Cell<u32>, b: &Cell<u32>, f: impl Fn()) -> bool {
    f();
    a.get() == b.get()
}
/// ensures: ret
pub fn one_before(a: &Cell<u32>, b: &Cell<u32>) -> bool {
    !std::ptr::eq(a, b) || a.get() == b.get()
}
"#,
    );
}

/// A cell that is left in another one is given to whoever has that.
#[test]
fn a_cell_that_was_left_somewhere_was_given_away() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == 1
pub fn leaked_cannot_prove_this<'a>(
    out: &Cell<Option<&'a Cell<u32>>>,
    mine: &'a Cell<u32>,
    g: impl Fn(),
) -> u32 {
    mine.set(1);
    out.set(Some(mine));
    g();
    mine.get()
}
/// ensures: ret == 1
pub fn moved_in_cannot_prove_this(r: &RefCell<Cell<u32>>, g: impl Fn()) -> u32 {
    *r.borrow_mut() = Cell::new(1);
    let b = r.borrow();
    let x: &Cell<u32> = &b;
    g();
    x.get()
}
/// ensures: ret == 1
pub fn pushed_in_cannot_prove_this(r: &RefCell<Vec<Cell<u32>>>, g: impl Fn()) -> u32 {
    r.borrow_mut().push(Cell::new(1));
    let b = r.borrow();
    let x: &Cell<u32> = &b[b.len() - 1];
    g();
    x.get()
}
/// ensures: ret == 1
pub fn replaced_in_cannot_prove_this(r: &RefCell<Cell<u32>>, g: impl Fn()) -> u32 {
    r.replace(Cell::new(1));
    let b = r.borrow();
    let x: &Cell<u32> = &b;
    g();
    x.get()
}
/// ensures: ret == 1
pub fn swapped_in_cannot_prove_this(r: &RefCell<Cell<u32>>, g: impl Fn()) -> u32 {
    let o = RefCell::new(Cell::new(1));
    r.swap(&o);
    let b = r.borrow();
    let x: &Cell<u32> = &b;
    g();
    x.get()
}
/// ensures: ret == 1
pub fn leaked_box_cannot_prove_this<'a>(
    out: &Cell<Option<&'a Cell<u32>>>,
    g: impl Fn(),
) -> u32 {
    let c: &'a Cell<u32> = Box::leak(Box::new(Cell::new(1)));
    out.set(Some(c));
    g();
    c.get()
}
/// ensures: ret == 1
pub fn own_holds_own_cannot_prove_this<'a>(
    g: impl Fn(&Cell<Option<&'a Cell<u32>>>),
    h: impl Fn(),
    c: &'a Cell<u32>,
) -> u32 {
    let o = Cell::new(None);
    g(&o);
    o.set(Some(c));
    c.set(1);
    h();
    c.get()
}
"#,
    );
}

/// Who can look in a cell can write where a pointer leads that is in it.
#[test]
fn a_pointer_in_a_cell_is_one_that_other_code_can_have() {
    sorted(
        r#"
use std::cell::{Cell, RefCell};
/// ensures: ret == 5
pub fn in_a_cell_is_not_known(c: &Cell<*mut u32>, f: impl Fn()) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    c.set(p);
    f();
    unsafe { *p }
}
/// ensures: ret == 5
pub fn in_a_ref_cell_is_not_known(c: &RefCell<Vec<*mut u32>>, f: impl Fn()) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    if let Ok(mut v) = c.try_borrow_mut() { v.push(p); }
    f();
    unsafe { *p }
}
/// ensures: ret == 5
pub fn in_a_struct_is_not_known(c: &Cell<Option<(u8, *mut u32)>>, f: impl Fn()) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    c.set(Some((1, p)));
    f();
    unsafe { *p }
}
/// ensures: ret == 5
pub fn in_a_box_is_not_known(c: &Cell<Option<Box<*mut u32>>>, f: impl Fn()) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    c.set(Some(Box::new(p)));
    f();
    unsafe { *p }
}
/// ensures: ret == 5
pub fn own_cell(f: impl Fn()) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    let c = Cell::new(p);
    f();
    unsafe { *c.get() }
}
/// ensures: ret == 5
pub fn taken_back(c: &Cell<*mut u32>, f: impl Fn()) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    c.set(p);
    c.set(std::ptr::null_mut());
    f();
    unsafe { *p }
}
/// ensures: ret == 5
pub fn to_a_type_is_not_known<T: Fn()>(c: &Cell<*mut u32>, t: T) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    c.set(p);
    drop(t);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn in_a_loop_is_not_known(c: &Cell<*mut u32>, f: impl Fn(), n: u32) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    let mut i = 0;
    while i < n { f(); c.set(p); i += 1; }
    unsafe { *p }
}
/// ensures: ret == 5
pub fn in_a_loop_2_is_not_known(c: &Cell<*mut u32>, f: impl Fn(), n: u32) -> u32 {
    let mut x = 5u32;
    let p = &raw mut x;
    let mut r = 5;
    let mut i = 0;
    while i < n { f(); r = unsafe { *p }; c.set(p); i += 1; }
    r
}
/// ensures: ret == 5
pub fn option_in_a_loop_is_not_known<'a>(c: &Cell<Option<&'a mut u32>>, f: impl Fn(), x: &'a mut u32, n: u32) -> u32 {
    *x = 5;
    let p: *mut u32 = x;
    let mut i = 0;
    while i < n { f(); c.set(None); if i < 3 { c.set(Some(unsafe { &mut *p })); } i += 1; }
    c.set(None);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn kept_is_not_known<'a>(c: &Cell<Option<&'a mut u32>>, f: impl Fn(), x: &'a mut u32) -> u32 {
    *x = 5;
    c.set(Some(x));
    f();
    match c.take() { Some(x) => *x, None => 5 }
}
/// ensures: ret == 5
pub fn kept_vec_is_not_known<'a>(c: &RefCell<Vec<&'a mut u32>>, f: impl Fn(), x: &'a mut u32) -> u32 {
    *x = 5;
    let Ok(mut v) = c.try_borrow_mut() else { return 5 };
    v.push(x);
    drop(v);
    f();
    let Ok(mut v) = c.try_borrow_mut() else { return 5 };
    match v.pop() { Some(x) => *x, None => 5 }
}
/// ensures: ret == 5
pub fn only_shared<'a>(c: &Cell<Option<&'a u32>>, f: impl Fn(), x: &'a mut u32) -> u32 {
    *x = 5;
    let x = &*x;
    c.set(Some(x));
    f();
    *x
}
/// ensures: ret == 5
pub fn of_somebody<'a>(c: &Cell<*mut u32>, f: impl Fn()) -> u32 {
    let mut x = 5;
    let p = c.get();
    f();
    if p == c.get() { x = 5 }
    x
}
"#,
    );
}

/// The same, where it is not known what was left, or where.
#[test]
fn a_cell_that_comes_back_can_be_any_that_was_given_away() {
    none_is_proved(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
use std::rc::Rc;
/// ensures: ret == 1
pub fn rcs_cannot_prove_this(a: Rc<Cell<u32>>, b: Rc<Cell<u32>>) -> u32 {
    a.set(1);
    b.set(2);
    a.get()
}
/// ensures: ret == 1
pub fn closure_out_cannot_prove_this(f: impl Fn(&dyn Fn())) -> u32 {
    let c = Cell::new(1);
    f(&|| c.set(9));
    c.get()
}
pub trait Has {
    fn cell(&self) -> &Cell<u32>;
}
/// ensures: ret == 1
pub fn from_trait_cannot_prove_this<T: Has>(t: &T, c: &Cell<u32>) -> u32 {
    c.set(1);
    t.cell().set(2);
    c.get()
}
/// ensures: ret == 1
pub fn from_trait_twice_cannot_prove_this<T: Has>(t: &T) -> u32 {
    t.cell().set(1);
    t.cell().set(2);
    t.cell().get()
}
pub struct Sy(Cell<u32>);
unsafe impl Sync for Sy {}
static ST: Sy = Sy(Cell::new(3));
/// ensures: ret == 3
pub fn of_static_cannot_prove_this() -> u32 {
    ST.0.get()
}
/// ensures: ret == 1
pub fn static_and_given_cannot_prove_this(c: &Cell<u32>) -> u32 {
    ST.0.set(1);
    c.set(2);
    ST.0.get()
}
/// ensures: ret == 1
pub fn from_mut_cannot_prove_this() -> u32 {
    let mut x = 1;
    {
        let c = Cell::from_mut(&mut x);
        c.set(2);
    }
    x
}
/// ensures: ret == 1
pub fn as_ptr_cannot_prove_this() -> u32 {
    let c = Cell::new(1);
    unsafe {
        *c.as_ptr() = 2;
    }
    c.get()
}
/// ensures: ret == 1
pub unsafe fn raw_cannot_prove_this(p: *mut *const Cell<u32>, g: impl Fn()) -> u32 {
    let c = Cell::new(1);
    unsafe {
        *p = &c;
    }
    g();
    c.get()
}
/// ensures: ret == 1
pub fn made_and_shown_cannot_prove_this<'a>(
    g: impl Fn(&'a Cell<u32>),
    h: impl Fn(),
    c: &'a mut Cell<u32>,
) -> u32 {
    let c: &'a Cell<u32> = c;
    g(c);
    c.set(1);
    h();
    c.get()
}
pub trait Keep<'a> {
    fn put(&self, c: &'a Cell<u32>);
    fn cell(&self) -> &'a Cell<u32>;
}
/// ensures: ret == 1
pub fn put_and_back_cannot_prove_this<'a, T: Keep<'a>>(t: &T, c: &'a mut Cell<u32>) -> u32 {
    let c: &'a Cell<u32> = c;
    t.put(c);
    let d = t.cell();
    d.set(1);
    c.set(2);
    d.get()
}
/// ensures: ret == 2
pub fn put_and_back_2_cannot_prove_this<'a, T: Keep<'a>>(
    t: &T,
    c: &'a mut Cell<u32>,
) -> u32 {
    let c: &'a Cell<u32> = c;
    t.put(c);
    let d = t.cell();
    c.set(2);
    d.set(1);
    c.get()
}
pub struct Pc {
    x: Cell<u32>,
}
/// ensures: ret == 1
pub fn deep_cannot_prove_this<'a>(
    p: &'a mut Box<Pc>,
    g: impl Fn(&'a Box<Pc>),
    h: impl Fn(),
) -> u32 {
    let p: &'a Box<Pc> = p;
    g(p);
    p.x.set(1);
    h();
    p.x.get()
}
/// ensures: ret == 1
pub fn deeper_cannot_prove_this<'a>(
    p: &'a mut Box<Box<Box<Box<Box<Box<Box<Pc>>>>>>>,
    g: impl Fn(&'a Pc),
    h: impl Fn(),
) -> u32 {
    let p: &'a Pc = &*******p;
    g(p);
    p.x.set(1);
    h();
    p.x.get()
}
/// requires: r.try_borrow().is_ok()
/// ensures: ret
pub fn given_away_cannot_prove_this(
    r: &RefCell<u32>,
    f: impl Fn(Ref<u32>),
    h: impl Fn(),
) -> bool {
    let g = r.borrow();
    let x = *g;
    f(g);
    h();
    r.try_borrow().is_err() || *r.borrow() == x
}
"#,
    );
}

/// A `RefCell` counts who has borrowed what is in it, and panics.
#[test]
fn a_refcell_is_borrowed_as_mutable_once() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == 3
pub fn rc() -> usize {
    let r = RefCell::new(vec![1u8]);
    {
        let mut g = r.borrow_mut();
        g.push(2);
        g[0] = 5;
    }
    let n = r.borrow().len();
    n + 1
}
pub fn twice_cannot_prove_this() {
    let r = RefCell::new(1);
    let _a = r.borrow_mut();
    let _b = r.borrow();
}
pub fn shared_twice() {
    let r = RefCell::new(1);
    let _a = r.borrow();
    let _b = r.borrow();
}
pub fn after_drop() {
    let r = RefCell::new(1);
    let a = r.borrow_mut();
    drop(a);
    let _b = r.borrow_mut();
}
/// ensures: ret
pub fn try_it() -> bool {
    let r = RefCell::new(3);
    let g = r.borrow();
    let ok = r.try_borrow().is_ok() && r.try_borrow_mut().is_err();
    drop(g);
    ok && r.try_borrow_mut().is_ok()
}
pub fn forgotten_cannot_prove_this() {
    let r = RefCell::new(1);
    let g = r.borrow_mut();
    std::mem::forget(g);
    r.borrow();
}
/// ensures: ret == 4
pub fn mapped() -> u32 {
    let r = RefCell::new((1u32, 2u32));
    {
        let mut m = RefMut::map(r.borrow_mut(), |t| &mut t.1);
        *m += 2;
    }
    let x = r.borrow().1;
    x
}
pub fn mapped_held_cannot_prove_this() {
    let r = RefCell::new((1u32, 2u32));
    let m = Ref::map(r.borrow(), |t| &t.1);
    r.borrow_mut().0 = 3;
}
pub fn cloned_guard() {
    let r = RefCell::new(1u32);
    let a = r.borrow();
    let b = Ref::clone(&a);
    drop(a);
    drop(b);
    *r.borrow_mut() = 3;
}
pub fn cloned_guard_cannot_prove_this() {
    let r = RefCell::new(1u32);
    let a = r.borrow();
    let b = Ref::clone(&a);
    drop(a);
    *r.borrow_mut() = 3;
}
/// requires: r.try_borrow().is_ok()
/// ensures: ret
pub fn held(r: &RefCell<u32>, f: impl Fn()) -> bool {
    let g = r.borrow();
    let x = *g;
    f();
    *g == x
}
/// requires: r.try_borrow().is_ok()
pub fn held_again(r: &RefCell<u32>, f: impl Fn()) {
    let g = r.borrow();
    f();
    let h = r.borrow();
}
/// requires: r.try_borrow_mut().is_ok()
/// ensures: ret == 5
pub fn held_mut(r: &RefCell<u32>, f: impl Fn()) -> u32 {
    let mut g = r.borrow_mut();
    *g = 5;
    f();
    *g
}
/// requires: r.try_borrow_mut().is_ok()
/// ensures: !ret
pub fn held_mut_try(r: &RefCell<u32>, f: impl Fn(&RefCell<u32>)) -> bool {
    let mut g = r.borrow_mut();
    f(r);
    r.try_borrow().is_ok()
}
/// requires: r.try_borrow().is_ok()
/// ensures: ret
pub fn let_go_cannot_prove_this(r: &RefCell<u32>, f: impl Fn()) -> bool {
    let g = r.borrow();
    let x = *g;
    drop(g);
    f();
    r.try_borrow().is_err() || *r.borrow() == x
}
/// requires: a.try_borrow().is_ok()
/// ensures: ret
pub fn other_holds(a: &RefCell<u32>, b: &RefCell<u32>, f: impl Fn()) -> bool {
    let g = a.borrow();
    let x = *g;
    f();
    if !std::ptr::eq(a, b) {
        return true;
    }
    b.try_borrow_mut().is_err()
}
/// ensures: ret
pub fn own_shown(f: impl Fn(&RefCell<u32>)) -> bool {
    let r = RefCell::new(3);
    let g = r.borrow();
    f(&r);
    *g == 3
}
/// requires: r.try_borrow().is_ok()
/// ensures: ret
pub fn lap(r: &RefCell<u32>, n: u32, f: impl Fn()) -> bool {
    let g = r.borrow();
    let x = *g;
    for _ in 0..n {
        f();
    }
    *g == x
}
/// ensures: ret
pub fn lap_own_cannot_prove_this(r: &RefCell<u32>, n: u32, f: impl Fn()) -> bool {
    let mut x = 0;
    let mut same = true;
    for i in 0..n {
        if r.try_borrow().is_err() {
            return true;
        }
        let g = r.borrow();
        if i > 0 {
            same = x == *g;
        }
        x = *g;
        drop(g);
        f();
    }
    same
}
/// ensures: ret
pub fn cond(r: &RefCell<u32>, f: impl Fn()) -> bool {
    match r.try_borrow() {
        Ok(g) => {
            let x = *g;
            f();
            *g == x
        }
        Err(_) => true,
    }
}
/// requires: r.try_borrow().is_ok()
/// ensures: ret
pub fn again_cannot_prove_this(r: &RefCell<u32>, f: impl Fn()) -> bool {
    let x = *r.borrow();
    f();
    match r.try_borrow() {
        Ok(g) => *g == x,
        Err(_) => true,
    }
}
/// requires: r.try_borrow().is_ok()
/// ensures: ret
pub fn borrowed_by_then_cannot_prove_this(r: &RefCell<u32>, f: impl Fn()) -> bool {
    let x = *r.borrow();
    f();
    let g = r.borrow();
    *g == x
}
"#,
    );
}

/// A contract reads what is in a cell when the function is called, or when it returns.
#[test]
fn a_contract_can_be_about_what_is_in_a_cell() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// requires: c.get() < 100
/// ensures: c.get() == old(c.get()) + 1 && ret == old(c.get())
pub fn bump(c: &Cell<u32>) -> u32 {
    let x = c.get();
    c.set(x + 1);
    x
}
/// requires: c.get() < 100
/// ensures: c.get() == old(c.get())
pub fn bump_cannot_prove_this(c: &Cell<u32>) -> u32 {
    let x = c.get();
    c.set(x + 1);
    x
}
/// requires: c.get() < 90
/// ensures: ret == old(c.get()) + 1
pub fn bump_twice(c: &Cell<u32>) -> u32 {
    bump(c);
    bump(c)
}
/// requires: c.get() < 90
/// ensures: ret == old(c.get())
pub fn bump_twice_cannot_prove_this(c: &Cell<u32>) -> u32 {
    bump(c);
    bump(c)
}
/// requires: a.get() < 90
/// ensures: b.get() == old(b.get())
pub fn bump_other_cannot_prove_this(a: &Cell<u32>, b: &Cell<u32>) {
    bump(a);
}
pub struct Ids {
    next: Cell<u32>,
    log: RefCell<Vec<u32>>,
    max: u32,
}
impl Ids {
    /// ensures: ret.next.get() == 0 && ret.log.borrow().len() == 0
    pub fn new(max: u32) -> Ids {
        Ids { next: Cell::new(0), log: RefCell::new(Vec::new()), max }
    }
    /// requires: self.next.get() < self.max && self.log.try_borrow_mut().is_ok()
    /// ensures: ret == old(self.next.get()) && self.next.get() == ret + 1
    /// ensures: self.log.borrow().len() == old(self.log.borrow().len()) + 1
    pub fn fresh(&self) -> u32 {
        let id = self.next.get();
        self.next.set(id + 1);
        self.log.borrow_mut().push(id);
        id
    }
    /// requires: self.next.get() < self.max && self.log.try_borrow_mut().is_ok()
    /// ensures: self.log.borrow().len() == old(self.log.borrow().len())
    pub fn fresh_cannot_prove_this(&self) -> u32 {
        let id = self.next.get();
        self.next.set(id + 1);
        self.log.borrow_mut().push(id);
        id
    }
    /// requires: self.log.try_borrow().is_ok()
    /// ensures: ret == self.log.borrow().len()
    pub fn count(&self) -> usize {
        self.log.borrow().len()
    }
    pub fn count_cannot_prove_this(&self) -> usize {
        self.log.borrow().len()
    }
    /// requires: self.log.try_borrow().is_ok()
    /// ensures: ret.is_none() == self.log.borrow().is_empty()
    pub fn last(&self) -> Option<u32> {
        self.log.borrow().last().copied()
    }
    /// ensures: ret == self.log.try_borrow_mut().is_ok()
    pub fn is_free(&self) -> bool {
        self.log.try_borrow_mut().is_ok()
    }
    /// ensures: ret == self.log.try_borrow().is_ok()
    pub fn is_free_cannot_prove_this(&self) -> bool {
        self.log.try_borrow_mut().is_ok()
    }
}
pub struct Cache {
    v: Cell<Option<u32>>,
    x: u32,
}
impl Cache {
    /// requires: self.x < 1000 && self.v.get().is_none_or(|v| v == self.x * 2)
    /// ensures: ret == self.x * 2 && self.v.get() == Some(ret)
    pub fn get(&self) -> u32 {
        if let Some(v) = self.v.get() {
            return v;
        }
        let v = self.x * 2;
        self.v.set(Some(v));
        v
    }
    /// requires: self.x < 1000
    /// ensures: ret == self.x * 2
    pub fn get_cannot_prove_this(&self) -> u32 {
        if let Some(v) = self.v.get() {
            return v;
        }
        let v = self.x * 2;
        self.v.set(Some(v));
        v
    }
}
/// ensures: ret == 1
pub fn rec_cannot_prove_this(c: &Cell<u32>, n: u32) -> u32 {
    if n == 0 {
        return 1;
    }
    c.set(c.get().wrapping_add(1));
    rec_cannot_prove_this(c, n - 1);
    c.get()
}
/// ensures: *r.borrow() == *r.borrow()
pub fn may_panic_cannot_prove_this(r: &RefCell<u32>) {}
/// requires: r.try_borrow().is_ok()
/// ensures: *r.borrow() == *r.borrow()
pub fn is_itself(r: &RefCell<u32>) {}
/// requires: r.try_borrow().is_ok()
/// ensures: r.borrow().len() < usize::MAX
pub fn is_short(r: &RefCell<Vec<u8>>) {}
/// ensures: ret == r.try_borrow().is_ok()
pub fn can_share(r: &RefCell<u32>) -> bool {
    r.try_borrow().is_ok()
}
/// ensures: ret == r.try_borrow_mut().is_ok()
pub fn can_borrow(r: &RefCell<u32>) -> bool {
    r.try_borrow_mut().is_ok()
}
/// ensures: ret == old(r.try_borrow_mut().is_ok())
pub fn could_borrow(r: &RefCell<u32>) -> bool {
    match r.try_borrow_mut() {
        Ok(_) => true,
        Err(_) => false,
    }
}
/// ensures: ret == r.try_borrow_mut().is_ok()
pub fn can_borrow_after(r: &RefCell<u32>) -> bool {
    let x = r.try_borrow_mut();
    let y = x.is_ok();
    drop(x);
    y
}
#[derive(Default)]
pub struct Counter {
    n: Cell<u32>,
    seen: RefCell<Vec<u32>>,
}
impl Counter {
    /// ensures: ret.n.get() == 0 && ret.seen.borrow().is_empty()
    pub fn new() -> Counter {
        Counter::default()
    }
    /// requires: self.n.get() < 100
    /// ensures: self.n.get() == old(self.n.get()) + 1 && ret == self.n.get()
    pub fn next(&self) -> u32 {
        self.n.set(self.n.get() + 1);
        self.n.get()
    }
}
/// ensures: ret == 3
pub fn uses() -> u32 {
    let c = Counter::new();
    c.next();
    c.next();
    c.next()
}
/// ensures: ret == 2
pub fn uses_cannot_prove_this() -> u32 {
    let c = Counter::new();
    c.next();
    c.next();
    c.next()
}
"#,
    );
}

/// What a caller gets to know of a function that calls itself, or has a contract, leaves open what
/// it did to the cells that it was given.
#[test]
fn a_call_that_is_not_followed_can_have_written_in_a_cell() {
    sorted(
        r#"
use std::cell::{Cell, RefCell};
pub fn rec(c: &Cell<u32>, n: u32) {
    if n == 0 {
        return;
    }
    c.set(c.get().wrapping_add(1));
    rec(c, n - 1);
    rec(c, n / 2)
}
/// ensures: ret == 5
pub fn caller_cannot_prove_this(c: &Cell<u32>, n: u32) -> u32 {
    c.set(5);
    rec(c, n);
    c.get()
}
/// ensures: ret == 5
pub fn caller_own_cannot_prove_this(n: u32) -> u32 {
    let c = Cell::new(5);
    rec(&c, n);
    c.get()
}
/// ensures: ret == 5
pub fn caller_apart(n: u32) -> u32 {
    let c = Cell::new(5);
    let d = Cell::new(5);
    rec(&d, n);
    c.get()
}
/// ensures: ret == 5
pub fn caller_other_cannot_prove_this(c: &Cell<u32>, d: &Cell<u32>, n: u32) -> u32 {
    c.set(5);
    rec(d, n);
    c.get()
}
pub fn recr(r: &RefCell<Vec<u8>>, n: u32) {
    if n == 0 {
        return;
    }
    if let Ok(mut v) = r.try_borrow_mut() {
        v.push(1);
    }
    recr(r, n - 1);
    recr(r, n / 2)
}
/// ensures: ret == 0
pub fn caller_of_pushes_cannot_prove_this(n: u32) -> usize {
    let r = RefCell::new(Vec::new());
    recr(&r, n);
    let x = r.borrow().len();
    x
}
/// ensures: ret == 0
pub fn caller_held(n: u32) -> usize {
    let r = RefCell::new(Vec::new());
    let g = r.borrow();
    recr(&r, n);
    g.len()
}
pub fn locks(r: &RefCell<Vec<u8>>, n: u32) {
    if n == 0 {
        std::mem::forget(r.try_borrow_mut());
        return;
    }
    locks(r, n - 1);
    locks(r, n / 2)
}
pub fn locked_cannot_prove_this(n: u32) -> usize {
    let r = RefCell::new(Vec::new());
    locks(&r, n);
    let x = r.borrow().len();
    x
}
/// requires: n < 10
/// ensures: c.get() == old(c.get())
/// decreases: n
pub fn same(c: &Cell<u32>, n: u32) {
    if n == 0 {
        return;
    }
    c.set(c.get() ^ 1);
    same(c, n - 1);
    c.set(c.get() ^ 1);
}
/// requires: n < 10
/// ensures: ret == 5
pub fn uses_same(c: &Cell<u32>, n: u32) -> u32 {
    c.set(5);
    same(c, n);
    c.get()
}
/// requires: n < 10
/// ensures: ret == 6
pub fn uses_same_cannot_prove_this(c: &Cell<u32>, n: u32) -> u32 {
    c.set(5);
    same(c, n);
    c.get()
}
/// decreases: n
/// ensures: d.get() == 7 || n == 0
pub fn sets(d: &Cell<u32>, n: u32) {
    if n == 0 {
        return;
    }
    d.set(7);
    sets(d, n - 1);
    d.set(7);
}
/// requires: n > 0
/// ensures: ret == 7
pub fn uses_sets(c: &Cell<u32>, n: u32) -> u32 {
    let d = Cell::new(1);
    sets(&d, n);
    d.get()
}
/// requires: n > 0
/// ensures: ret == 1
pub fn uses_sets_cannot_prove_this(c: &Cell<u32>, n: u32) -> u32 {
    let d = c;
    d.set(1);
    sets(c, n);
    d.get()
}
pub trait Tr {
    /// ensures: ret > 3
    fn m(&self) -> u32;
}
/// ensures: ret == 5
pub fn by_trait_is_not_known(t: &dyn Tr, c: &Cell<u32>) -> u32 {
    c.set(5);
    t.m();
    c.get()
}
/// ensures: ret > 3
pub fn by_trait(t: &dyn Tr, c: &Cell<u32>) -> u32 {
    c.set(5);
    c.set(t.m());
    c.get()
}
/// ensures: ret == 5
pub fn by_trait_own(t: &dyn Tr) -> u32 {
    let c = Cell::new(5);
    t.m();
    c.get()
}
"#,
    );
}

/// Loops, with an invariant that nobody wrote and with one.
#[test]
fn what_a_loop_does_to_a_cell() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// ensures: ret == n
pub fn counted(n: u32) -> u32 {
    let c = Cell::new(0u32);
    for _ in 0..n {
        c.set(c.get() + 1);
    }
    c.get()
}
/// ensures: ret <= 3
pub fn small_loop() -> u32 {
    let c = Cell::new(0u32);
    for _ in 0..3 {
        c.set(c.get() + 1);
    }
    c.get()
}
/// ensures: ret < 3
pub fn small_loop_cannot_prove_this() -> u32 {
    let c = Cell::new(0u32);
    for _ in 0..3 {
        c.set(c.get() + 1);
    }
    c.get()
}
/// ensures: ret == 5
pub fn each_lap(n: u32) -> u32 {
    let mut last = 5;
    for i in 0..n {
        let c = Cell::new(i);
        c.set(5);
        last = c.get();
    }
    last
}
/// ensures: ret == 0
pub fn turning_cannot_prove_this(n: u32) -> u32 {
    let a = Cell::new(0);
    let b = Cell::new(0);
    let mut cur = &a;
    for i in 0..n {
        cur.set(1);
        cur = &b;
    }
    b.get()
}
/// requires: n < 1000
/// ensures: ret == n
pub fn for_each(n: u32) -> u32 {
    let c = Cell::new(0u32);
    (0..n).for_each(|_| c.set(c.get() + 1));
    c.get()
}
/// requires: n < 1000
/// ensures: ret < n
pub fn for_each_cannot_prove_this(n: u32) -> u32 {
    let c = Cell::new(0u32);
    (0..n).for_each(|_| c.set(c.get() + 1));
    c.get()
}
/// ensures: ret == 0
pub fn alias_in_loop_cannot_prove_this(n: u32, a: &Cell<u32>, b: &Cell<u32>) -> u32 {
    a.set(0);
    for _ in 0..n {
        b.set(1);
    }
    a.get()
}
/// ensures: c.get() >= n
pub fn up_to(c: &Cell<u32>, n: u32) {
    while c.get() < n {
        c.set(c.get() + 1);
    }
}
/// ensures: c.get() == n
pub fn up_to_cannot_prove_this(c: &Cell<u32>, n: u32) {
    while c.get() < n {
        c.set(c.get() + 1);
    }
}
/// requires: c.get() == 0 && xs.len() < 1000
/// ensures: c.get() as usize == xs.len()
pub fn count_each(c: &Cell<u32>, xs: &[u8]) {
    for _ in xs {
        c.set(c.get() + 1);
    }
}
/// requires: xs.len() < 1000
/// ensures: ret as usize == xs.len()
pub fn count_own(xs: &[u8]) -> u32 {
    let c = Cell::new(0u32);
    xs.iter().for_each(|_| c.set(c.get() + 1));
    c.get()
}
/// ensures: ret == xs.len()
pub fn collected(xs: &[u8]) -> usize {
    let r = RefCell::new(Vec::new());
    for x in xs {
        r.borrow_mut().push(*x);
    }
    let n = r.borrow().len();
    n
}
/// ensures: ret == xs.len() + 1
pub fn collected_cannot_prove_this(xs: &[u8]) -> usize {
    let r = RefCell::new(Vec::new());
    for x in xs {
        r.borrow_mut().push(*x);
    }
    let n = r.borrow().len();
    n
}
/// ensures: ret == n
pub fn while_own(n: u32) -> u32 {
    let c = Cell::new(0);
    while c.get() < n {
        c.set(c.get() + 1);
    }
    c.get()
}
/// ensures: ret == xs.len()
pub fn two_own(xs: &[u8]) -> usize {
    let a = Cell::new(0usize);
    let b = Cell::new(0usize);
    for x in xs {
        if *x > 5 {
            a.set(a.get() + 1)
        } else {
            b.set(b.get() + 1)
        }
    }
    a.get() + b.get()
}
/// ensures: ret == xs.len() + 1
pub fn two_own_cannot_prove_this(xs: &[u8]) -> usize {
    let a = Cell::new(0usize);
    let b = Cell::new(0usize);
    for x in xs {
        if *x > 5 {
            a.set(a.get() + 1)
        } else {
            b.set(b.get() + 1)
        }
    }
    a.get() + b.get()
}
/// requires: r.try_borrow_mut().is_ok()
/// ensures: r.borrow().len() == old(r.borrow().len()) + xs.len()
pub fn extend(r: &RefCell<Vec<u8>>, xs: &[u8]) {
    for x in xs {
        r.borrow_mut().push(*x);
    }
}
/// requires: r.try_borrow_mut().is_ok()
/// ensures: r.borrow().len() == old(r.borrow().len())
pub fn extend_cannot_prove_this(r: &RefCell<Vec<u8>>, xs: &[u8]) {
    for x in xs {
        r.borrow_mut().push(*x);
    }
}
/// requires: r.try_borrow().is_ok()
/// ensures: ret as usize <= r.borrow().len()
pub fn held_in_loop(r: &RefCell<Vec<u8>>) -> usize {
    let g = r.borrow();
    let mut n = 0;
    for x in g.iter() {
        if *x > 3 {
            n += 1;
        }
    }
    n
}
/// ensures: ret == a.get()
pub fn in_order(a: &Cell<u64>, n: u64) -> u64 {
    let mut i = 0;
    while i < n {
        a.set(a.get().wrapping_add(i));
        i += 1;
    }
    a.get()
}
pub struct Rng {
    s: Cell<u64>,
}
impl Rng {
    /// ensures: ret == self.s.get()
    pub fn next(&self) -> u64 {
        let mut x = self.s.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.s.set(x);
        x
    }
    /// requires: n > 0
    /// ensures: ret < n
    pub fn below(&self, n: u64) -> u64 {
        self.next() % n
    }
    /// requires: n > 0
    /// ensures: ret < n - 1
    pub fn below_cannot_prove_this(&self, n: u64) -> u64 {
        self.next() % n
    }
}
pub struct Interner {
    names: RefCell<Vec<String>>,
    hits: Cell<usize>,
}
impl Interner {
    /// requires: self.names.try_borrow_mut().is_ok()
    /// ensures: (ret as usize) < self.names.borrow().len()
    pub fn add(&self, s: &str) -> usize {
        let mut names = self.names.borrow_mut();
        names.push(s.to_string());
        names.len() - 1
    }
    /// requires: self.names.try_borrow_mut().is_ok()
    pub fn find(&self, s: &str) -> Option<usize> {
        let names = self.names.borrow();
        let i = names.iter().position(|n| n == s);
        if i.is_some() {
            self.hits.set(self.hits.get().wrapping_add(1));
        }
        i
    }
}
/// ensures: ret <= 10
/// invariant: c.get() <= 10
pub fn below_ten(n: u32, c: &Cell<u32>) -> u32 {
    c.set(0);
    let mut i = 0;
    while i < n {
        if c.get() < 10 {
            c.set(c.get() + 1);
        }
        i += 1;
    }
    c.get()
}
/// ensures: ret <= 9
/// invariant: c.get() <= 10
pub fn below_nine_cannot_prove_this(n: u32, c: &Cell<u32>) -> u32 {
    c.set(0);
    let mut i = 0;
    while i < n {
        if c.get() < 10 {
            c.set(c.get() + 1);
        }
        i += 1;
    }
    c.get()
}
/// ensures: ret <= 10
/// invariant: c.get() <= 10
pub fn set_again(n: u32, c: &Cell<u32>, f: impl Fn()) -> u32 {
    c.set(0);
    let mut i = 0;
    while i < n {
        f();
        c.set(3);
        i += 1;
    }
    c.get()
}
/// requires: r.try_borrow_mut().is_ok()
/// ensures: r.borrow().len() >= xs.len()
/// invariant: i <= xs.len() && r.try_borrow_mut().is_ok() && r.borrow().len() >= i
pub fn push_each(xs: &[u8], r: &RefCell<Vec<u8>>) {
    let mut i = 0;
    while i < xs.len() {
        r.borrow_mut().push(xs[i]);
        i += 1;
    }
}
/// ensures: ret == n
/// invariant: i <= n && c.get() == i
pub fn as_far(n: u32) -> u32 {
    let c = Cell::new(0);
    let mut i = 0;
    while i < n {
        c.set(c.get() + 1);
        i += 1;
    }
    c.get()
}
/// ensures: ret == n
/// invariant: i <= n && c.get() >= i
pub fn twice_as_far_cannot_prove_this(n: u32) -> u32 {
    let c = Cell::new(0);
    let mut i = 0;
    while i < n {
        c.set(c.get() + 2);
        i += 1;
    }
    c.get()
}
"#,
    );
}

/// `==`, `<` and `clone` of a cell are those of what is in it. A `RefCell` is borrowed for that.
#[test]
fn cells_are_compared_and_cloned_by_what_is_in_them() {
    told_apart(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
impl Clone for Own {
    fn clone(&self) -> Own {
        Own(self.0 ^ 1)
    }
}
impl PartialEq for Bad<'_> {
    fn eq(&self, o: &Bad) -> bool {
        if let Ok(mut g) = self.me.try_borrow_mut() {
            *g = 1;
        }
        true
    }
}
impl Clone for Turn<'_> {
    fn clone(&self) -> Self {
        if let Some(r) = self.me.get() {
            r.borrow_mut();
        }
        Turn { me: Cell::new(None) }
    }
}
#[derive(Debug, Clone, PartialEq, PartialOrd)]
pub struct D {
    pub c: Cell<u8>,
    pub r: RefCell<Vec<u8>>,
}
/// requires: a.r.try_borrow().is_ok() && b.r.try_borrow().is_ok()
/// ensures: ret == (a.c.get() == b.c.get() && *a.r.borrow() == *b.r.borrow())
pub fn equal(a: &D, b: &D) -> bool {
    a == b
}
/// requires: a.r.try_borrow().is_ok() && b.r.try_borrow().is_ok()
/// ensures: ret == (a.c.get() == b.c.get())
pub fn equal_cannot_prove_this(a: &D, b: &D) -> bool {
    a == b
}
/// ensures: true
pub fn equal_2_cannot_prove_this(a: &D, b: &D) -> bool {
    a == b
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct P {
    x: u8,
    y: u8,
}
/// ensures: ret == (a.get().x == b.get().x && a.get().y == b.get().y)
pub fn eq_p(a: &Cell<P>, b: &Cell<P>) -> bool {
    a == b
}
/// ensures: ret == (a.get() < b.get())
pub fn lt_n(a: &Cell<u8>, b: &Cell<u8>) -> bool {
    a < b
}
/// ensures: ret == (a.get() <= b.get())
pub fn lt_n_cannot_prove_this(a: &Cell<u8>, b: &Cell<u8>) -> bool {
    a < b
}
/// requires: a.try_borrow().is_ok() && b.try_borrow().is_ok()
/// ensures: ret
pub fn after(a: &RefCell<P>, b: &RefCell<P>) -> bool {
    let was = a.try_borrow_mut().is_ok();
    let x = a.cmp(b);
    a.try_borrow_mut().is_ok() == was
}
pub struct Own(u8);
/// requires: a.try_borrow().is_ok()
/// ensures: ret.borrow().0 == a.borrow().0 ^ 1 && ret.try_borrow_mut().is_ok()
pub fn own(a: &RefCell<Own>) -> RefCell<Own> {
    a.clone()
}
/// requires: a.try_borrow().is_ok()
/// ensures: ret.borrow().0 == a.borrow().0
pub fn own_cannot_prove_this(a: &RefCell<Own>) -> RefCell<Own> {
    a.clone()
}
pub struct Bad<'a> {
    me: &'a RefCell<u8>,
    k: bool,
}
/// requires: a.try_borrow().is_ok() && b.try_borrow().is_ok()
/// ensures: true
pub fn bad<'a>(a: &RefCell<Bad<'a>>, b: &RefCell<Bad<'a>>) -> bool {
    a == b
}
pub struct Turn<'a> {
    me: Cell<Option<&'a RefCell<Turn<'a>>>>,
}
/// ensures: true
pub fn turn_cannot_prove_this() {
    let r = RefCell::new(Turn { me: Cell::new(None) });
    r.borrow().me.set(Some(&r));
    let _ = r.clone();
}
/// ensures: true
pub fn turn_2() {
    let r = RefCell::new(Turn { me: Cell::new(None) });
    let _ = r.clone();
    r.borrow_mut();
}
/// requires: a.try_borrow().is_ok() && b.try_borrow().is_ok()
/// ensures: ret
pub fn equal_4_cannot_prove_this(a: &RefCell<Vec<u8>>, b: &RefCell<Vec<u8>>) -> bool {
    *a.borrow() == *b.borrow()
}
/// ensures: ret
pub fn not_equal_cannot_prove_this() -> bool {
    Cell::new(1) == Cell::new(2)
}
/// requires: d.r.try_borrow().is_ok()
/// ensures: ret
pub fn cloned(d: &D) -> bool {
    let e = d.clone();
    e.c.get() == d.c.get() && e.r.borrow().len() == d.r.borrow().len()
}
"#,
    );
}

/// Neither takes a time that depends on anything, but for what is dropped or cloned.
#[test]
fn a_function_with_cells_takes_its_time() {
    sorted(
        r#"
use std::cell::{Cell, Ref, RefCell, RefMut};
/// steps: 1
pub fn bump(c: &Cell<u32>) {
    c.set(c.get().wrapping_add(1));
}
/// steps: xs.len() + 1
pub fn count(xs: &[u8]) -> usize {
    let c = Cell::new(0usize);
    for _ in xs {
        c.set(c.get() + 1);
    }
    c.get()
}
/// steps: 5
pub fn count_cannot_prove_this(xs: &[u8]) -> usize {
    let c = Cell::new(0usize);
    for _ in xs {
        c.set(c.get() + 1);
    }
    c.get()
}
/// requires: r.try_borrow_mut().is_ok()
/// steps: xs.len() + 1
pub fn push_all(r: &RefCell<Vec<u8>>, xs: &[u8]) {
    for x in xs {
        r.borrow_mut().push(*x);
    }
}
/// requires: r.try_borrow().is_ok()
/// steps: 2 * r.borrow().len() + 1
pub fn count_big(r: &RefCell<Vec<u8>>) -> usize {
    let g = r.borrow();
    let mut n = 0;
    for x in g.iter() {
        if *x > 3 {
            n += 1;
        }
    }
    n
}
/// requires: r.try_borrow().is_ok()
/// steps: 100
pub fn cloned_cannot_prove_this(r: &RefCell<Vec<u8>>) -> Vec<u8> {
    r.borrow().clone()
}
/// steps: 5
pub fn taken(r: &Cell<Vec<u8>>) -> Vec<u8> {
    r.take()
}
/// steps: 5
pub fn dropped(r: &Cell<Vec<u8>>) {
    r.set(Vec::new())
}
/// steps: 5
pub fn dropped_is_not_known(r: &Cell<Vec<Vec<u8>>>) {
    r.set(Vec::new())
}
/// steps: 5
pub fn own(x: Vec<u8>) {
    let r = RefCell::new(x);
    let g = r.borrow();
}
#[derive(Clone, PartialEq)]
pub struct D {
    c: Cell<u8>,
    d: u8,
}
/// steps: 5
pub fn der(a: &D, b: &D) -> bool {
    a.clone() == *b
}
"#,
    );
}

/// `Cell::update` came with 1.88, and gave back what it put there before that.
#[test]
fn an_update_of_a_cell_is_a_get_and_a_set() {
    sorted(
        r#"#![feature(cell_update)]
use std::cell::Cell;
/// ensures: ret == 2
pub fn updated() -> u32 {
    let c = Cell::new(1);
    c.update(|x| x + 1);
    c.get()
}
/// ensures: ret == 1
pub fn updated_cannot_prove_this() -> u32 {
    let c = Cell::new(1);
    c.update(|x| x + 1);
    c.get()
}
/// steps: 5
pub fn up(c: &Cell<u8>) {
    c.update(|x| x ^ 1);
}
"#,
    );
}

/// What a contract cannot say of a cell, it says so.
#[test]
fn a_clause_that_would_change_a_cell_is_refused() {
    let Some(_) = rustc() else { return };
    let source = r#"
use std::cell::Cell;
/// ensures: ret == c.take()
pub fn takes(c: &Cell<u32>) -> u32 { 0 }
pub struct NoCopy(pub u32);
/// ensures: c.get().0 == 1
pub fn moves(c: &Cell<NoCopy>) {}
/// invariant: self.a.get() < 10
pub struct Inv { a: Cell<u32> }
impl Inv {
    pub fn invariant(&self, x: u32) { self.a.set(x) }
}
/// requires: std::ptr::eq(a, b)
pub fn numbers(a: &u32, b: &u32) {}
"#;
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let opts = MirOptions { all_functions: true, ..probe_opts() };
    let report = files.verify("f.rs", &opts);
    for (name, why) in [
        ("takes", "`take`"),
        ("moves", "`get`"),
        ("numbers", "is about two cells, and `a` is none"),
        ("invariant", "changes behind a `&`"),
    ] {
        let o = &report.outcomes.iter().find(|(n, _)| n.ends_with(name)).unwrap().1;
        assert!(!o.is_verified() && o.to_string().contains(why), "{name}: {o}");
    }
}

/// A loop that puts a reference to one cell where there was one to another leaves one to any of
/// them, to those as well that no other code was ever given.
#[test]
fn a_reference_that_a_loop_replaced_leads_to_any_cell() {
    sorted(
        r#"
use std::cell::Cell;
/// ensures: ret == 0
pub fn moved_ref_cannot_prove_this(n: u32) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut r = &b; let mut i = 0;
    while i < n { r.set(1); r = if i % 2 == 0 { &a } else { &b }; i += 1; }
    a.get()
}
/// ensures: ret == 0
pub fn moved_ref_2_cannot_prove_this(n: u32) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut r = &b; let mut i = 0;
    while i < n { r = if i % 2 == 0 { &a } else { &b }; i += 1; }
    r.set(1);
    a.get()
}
/// ensures: ret == 0
pub fn moved_ref_3_cannot_prove_this(n: u32) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut v = vec![&b]; let mut i = 0;
    while i < n { v.push(&a); i += 1; }
    let k = v.len() - 1;
    v[k].set(1);
    a.get()
}
/// ensures: ret == 0
pub fn moved_ref_4_cannot_prove_this(n: u32, f: impl Fn(&Cell<u32>)) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut r = &b; let mut i = 0;
    while i < n { r = if i % 2 == 0 { &a } else { &b }; i += 1; }
    f(r);
    a.get()
}
/// ensures: ret == 0
pub fn moved_ref_5_cannot_prove_this(n: u32) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut r = (&b, 3); let mut i = 0;
    while i < n { r = if i % 2 == 0 { (&a, i) } else { (&b, i) }; i += 1; }
    r.0.set(1);
    a.get()
}
struct S<'a> { c: &'a Cell<u32>, d: Option<&'a Cell<u32>> }
/// ensures: ret == 0
pub fn moved_ref_6_cannot_prove_this(n: u32) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut r = S { c: &b, d: None }; let mut i = 0;
    while i < n { r = if i % 2 == 0 { S { c: &b, d: Some(&a) } } else { S { c: &b, d: None } }; i += 1; }
    if let Some(d) = r.d { d.set(1); }
    a.get()
}
/// ensures: ret <= 1
pub fn moved_ref_7(n: u32) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut r = &b; let mut i = 0;
    while i < n { r = if i % 2 == 0 { &a } else { &b }; i += 1; }
    r.set(1);
    a.get()
}
/// ensures: ret == 1
pub fn moved_ref_8(n: u32) -> u32 {
    let a = Cell::new(0); let b = Cell::new(0);
    let mut r = &b; let mut i = 0;
    while i < n { r = if i % 2 == 0 { &a } else { &b }; i += 1; }
    a.set(5);
    r.set(1);
    r.get()
}
/// decreases: n
fn pick_is_not_known<'a>(a: &'a Cell<u32>, b: &'a Cell<u32>, n: u32) -> &'a Cell<u32> { if n == 0 { a } else { pick_is_not_known(b, a, n - 1) } }
/// ensures: ret == 0
pub fn picked_cannot_prove_this(n: u32) -> u32 { let (a, b) = (Cell::new(0), Cell::new(0)); pick_is_not_known(&a, &b, n).set(1); a.get() }
"#,
    );
}

/// The compiler sees to it that a reference to what is in a cell is not used when the cell is
/// gone, or when something else is in it. Of a raw pointer it does not.
#[test]
fn a_raw_pointer_into_a_cell_can_outlive_what_is_there() {
    none_is_proved(
        r#"
use std::cell::{Cell, Ref, RefCell};
struct W<'a> { r: &'a u32 }
/// ensures: ret == 5
pub fn dead_cannot_prove_this() -> u32 {
    let p: *mut u32;
    { let mut c = Cell::new(5u32); p = c.get_mut() as *mut u32; }
    unsafe { *p }
}
/// ensures: ret == 5
pub fn dropped_cannot_prove_this() -> u32 {
    let mut c = Cell::new(5u32); let p = c.get_mut() as *mut u32; drop(c);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn moved_cannot_prove_this() -> u32 {
    let mut c = Cell::new(5u32); let p = c.get_mut() as *mut u32; let d = Box::new(c); let _ = d.get();
    unsafe { *p }
}
/// ensures: ret == 5
pub fn boxed_cannot_prove_this() -> u32 {
    let mut c = Box::new(Cell::new(5u32)); let p = c.get_mut() as *mut u32; drop(c);
    unsafe { *p }
}
/// ensures: ret == 5
pub fn in_ref_cell_cannot_prove_this() -> u32 {
    let p: *const u32;
    { let c = RefCell::new(5u32); p = &*c.borrow() as *const u32; }
    unsafe { *p }
}
/// ensures: ret == 5
pub fn reassigned_cannot_prove_this() -> u32 {
    let mut c = Cell::new(5u32); let p = c.get_mut() as *mut u32; c = Cell::new(6u32);
    let r = unsafe { *p }; c.get(); r
}
/// ensures: ret == 5
pub fn swapped_cannot_prove_this() -> u32 {
    let mut c = Cell::new(5u32); let mut d = Cell::new(7u32); let p = c.get_mut() as *mut u32; std::mem::swap(&mut c, &mut d);
    let r = unsafe { *p }; c.get(); r
}
/// ensures: ret == 5
pub fn longer_cannot_prove_this() -> u32 {
    let r: &'static u32;
    { let mut c = Cell::new(5u32); r = unsafe { std::mem::transmute::<&mut u32, &'static u32>(c.get_mut()) }; }
    *r
}
/// ensures: true
pub fn in_a_vec_cannot_prove_this(r: &RefCell<Vec<RefCell<u8>>>) -> u8 {
    if r.try_borrow_mut().is_err() || r.borrow().is_empty() || r.borrow()[0].try_borrow().is_err() { return 0; }
    let p: *const u8; { let g = r.borrow(); p = &*g[0].borrow(); } r.borrow_mut().clear();
    unsafe { *p }
}
/// ensures: true
pub fn behind_a_box_cannot_prove_this(mut r: Box<Cell<u8>>) -> u8 {
    let p: *const u8 = r.get_mut(); drop(r);
    unsafe { *p }
}
/// ensures: ret == 0
pub fn emptied_cannot_prove_this(a: &RefCell<Option<Box<u8>>>, b: &RefCell<Option<Box<u8>>>) -> u8 {
    let p: *const u8;
    { let Ok(g) = a.try_borrow() else { return 0 }; let Some(x) = &*g else { return 0 }; p = &**x; }
    if let Ok(mut g) = b.try_borrow_mut() { *g = None; }
    unsafe { *p; } 0
}
/// ensures: ret == 0
pub fn none_cannot_prove_this(a: &RefCell<Option<u8>>, b: &RefCell<Option<u8>>) -> u8 {
    let p: *const u8;
    { let Ok(g) = a.try_borrow() else { return 0 }; let Some(x) = &*g else { return 0 }; p = x; }
    if let Ok(mut g) = b.try_borrow_mut() { *g = None; }
    unsafe { *p; } 0
}
/// ensures: true
pub fn others_free_a_box_cannot_prove_this(r: &RefCell<Box<u8>>, f: &dyn Fn(&RefCell<Box<u8>>)) -> u8 {
    let Ok(g) = r.try_borrow() else { return 0 };
    let p: *const u8 = &**g; drop(g);
    f(r);
    unsafe { *p }
}
/// ensures: true
pub fn others_free_silently_cannot_prove_this(r: &RefCell<Box<u8>>, f: &dyn Fn()) -> u8 {
    let Ok(g) = r.try_borrow() else { return 0 };
    let p: *const u8 = &**g; drop(g);
    f();
    unsafe { *p }
}
/// ensures: true
pub fn others_empty_silently_cannot_prove_this(r: &RefCell<Option<u8>>, f: &dyn Fn()) -> u8 {
    let Ok(g) = r.try_borrow() else { return 0 };
    let Some(x) = &*g else { return 0 };
    let p: *const u8 = x; drop(g);
    f();
    unsafe { *p }
}
/// ensures: ret == 0
pub fn through_a_raw_box_cannot_prove_this(a: &Cell<Option<Box<u8>>>, b: &Cell<Option<Box<u8>>>) -> u8 {
    let p = Box::into_raw(Box::new(3u8));
    a.set(Some(unsafe { Box::from_raw(p) }));
    b.set(None);
    unsafe { *p; } 0
}
/// ensures: ret == 5
pub fn wrapped_cannot_prove_this() -> u32 {
    let w: W<'static>;
    { let mut c = Cell::new(5u32); w = unsafe { std::mem::transmute::<W<'_>, W<'static>>(W { r: c.get_mut() }) }; }
    *w.r
}
/// ensures: ret == 5
pub fn guard_cannot_prove_this() -> u32 {
    let g: Ref<'static, u32>;
    { let c = RefCell::new(5u32); g = unsafe { std::mem::transmute::<Ref<'_, u32>, Ref<'static, u32>>(c.borrow()) }; }
    *g
}
/// ensures: ret == 5
pub fn array_cannot_prove_this() -> u32 {
    let g: [&'static u32; 1];
    { let mut c = Cell::new(5u32); g = unsafe { std::mem::transmute::<[&u32; 1], [&'static u32; 1]>([c.get_mut()]) }; }
    *g[0]
}
/// ensures: ret == 5
pub fn slice_cannot_prove_this() -> u8 {
    let g: &'static [u8];
    { let c = RefCell::new([5u8; 3]); g = unsafe { std::slice::from_raw_parts(c.borrow().as_ptr(), 3) }; }
    g[0]
}
/// ensures: ret.0 == ret.1
pub fn late_write_cannot_prove_this(a: &RefCell<u8>, b: &RefCell<u8>) -> (u8, u8) {
    let Ok(g) = b.try_borrow() else { return (0, 0) }; let old = *g; drop(g);
    let Ok(mut g) = a.try_borrow_mut() else { return (0, 0) };
    let p: *mut u8 = &mut *g; drop(g);
    unsafe { *p = 3; }
    let Ok(g) = b.try_borrow() else { return (0, 0) };
    (old, *g)
}
/// ensures: ret == 0
pub fn slices_cannot_prove_this(a: &RefCell<[u8; 4]>) -> usize {
    let Ok(g) = a.try_borrow() else { return 0 };
    let p = g.as_ptr(); let _ = unsafe { *p.add(4) }; 0
}
"#,
    );
    sorted(
        r#"
use std::cell::{Cell, RefCell};
/// ensures: true
pub fn behind(r: &RefCell<u8>) -> u8 {
    let Ok(g) = r.try_borrow() else { return 0 };
    let p: *const u8 = &*g;
    unsafe { *p }
}
/// ensures: true
pub fn before_the_others(r: &RefCell<Box<u8>>, f: &dyn Fn()) -> u8 {
    f();
    let Ok(g) = r.try_borrow() else { return 0 };
    let p: *const u8 = &**g;
    unsafe { *p }
}
/// ensures: ret == 0
pub fn slices(a: &RefCell<[u8; 4]>) -> usize {
    let Ok(g) = a.try_borrow() else { return 0 };
    let p = g.as_ptr(); let _ = unsafe { *p.add(3) }; 0
}
/// ensures: ret == 0
pub fn longer_behind(r: &RefCell<u32>) -> u32 {
    let Ok(g) = r.try_borrow() else { return 0 };
    let x = unsafe { std::mem::transmute::<&u32, &'static u32>(&*g) };
    *x - *g
}
/// ensures: ret == 1
pub fn vec_alive() -> u8 {
    let mut c = Cell::new(vec![1u8, 2]); let p = c.get_mut().as_mut_ptr();
    let r = unsafe { *p }; drop(c); r
}
/// ensures: ret == 1
pub fn vec_cannot_prove_this() -> u8 {
    let mut c = Cell::new(vec![1u8, 2]); let p = c.get_mut().as_mut_ptr(); drop(c);
    unsafe { *p }
}
/// ensures: ret == 1
pub fn vec_replaced_cannot_prove_this() -> u8 {
    let mut c = Cell::new(vec![1u8, 2]); let p = c.get_mut().as_mut_ptr(); c.set(vec![3]);
    unsafe { *p }
}
/// ensures: ret == 1
pub fn boxed_in_cannot_prove_this() -> u8 {
    let mut c = Cell::new(Box::new(1u8)); let p: *mut u8 = &mut **c.get_mut(); c.set(Box::new(3));
    unsafe { *p }
}
/// ensures: ret == 6
pub fn reassigned_is_not_known() -> u32 {
    let mut c = Cell::new(5u32); let p = c.get_mut() as *mut u32; c = Cell::new(6u32);
    let r = unsafe { *p }; c.get(); r
}
/// ensures: ret == 7
pub fn swapped_is_not_known() -> u32 {
    let mut c = Cell::new(5u32); let mut d = Cell::new(7u32); let p = c.get_mut() as *mut u32; std::mem::swap(&mut c, &mut d);
    let r = unsafe { *p }; c.get(); r
}
"#,
    );
}

/// All that is safe of an `UnsafeCell`: what is in it is there for whoever has it, and by a `&` for
/// whoever has a raw pointer.
#[test]
fn an_unsafe_cell_is_read_by_who_has_it() {
    sorted(
        r#"
use std::cell::{Cell, RefCell, UnsafeCell};
pub struct Slot { v: UnsafeCell<u32> }
/// ensures: ret.v.into_inner() == x
pub fn made(x: u32) -> Slot { Slot { v: UnsafeCell::new(x) } }
/// ensures: ret.v.into_inner() == 7
pub fn made_cannot_prove_this(x: u32) -> Slot { Slot { v: UnsafeCell::new(x) } }
/// ensures: ret == x as u32 + 1
pub fn written(x: u8) -> u32 {
    let mut s = Slot { v: UnsafeCell::new(x.into()) }; *s.v.get_mut() += 1; s.v.into_inner()
}
/// ensures: ret == x as u32
pub fn written_cannot_prove_this(x: u8) -> u32 {
    let mut s = Slot { v: UnsafeCell::new(x.into()) }; *s.v.get_mut() += 1; s.v.into_inner()
}
/// ensures: ret == x
pub fn shown_cannot_prove_this(x: u32, f: fn(&Slot)) -> u32 {
    let s = Slot { v: UnsafeCell::new(x) }; f(&s); s.v.into_inner()
}
/// ensures: ret == 5
pub fn by_a_pointer_is_not_known(x: u32) -> u32 {
    let s = Slot { v: UnsafeCell::new(x) }; unsafe { *s.v.get() = 5; } s.v.into_inner()
}
pub struct Loud(u32);
impl Drop for Loud {
    /// requires: self.0 != 9
    fn drop(&mut self) { assert!(self.0 != 9); }
}
/// requires: x != 9
/// ensures: true
pub fn is_dropped(x: u32) { let _c = UnsafeCell::new(Loud(x)); }
/// ensures: true
pub fn is_dropped_cannot_prove_this(x: u32) { let _c = UnsafeCell::new(Loud(x)); }
/// requires: x != 9
/// ensures: ret == x
pub fn comes_out(x: u32) -> u32 {
    let c = Cell::new(RefCell::new(UnsafeCell::new(Loud(x))));
    let l = c.into_inner().into_inner().into_inner(); l.0
}
/// ensures: ret == x
pub fn comes_out_cannot_prove_this(x: u32) -> u32 {
    let c = Cell::new(RefCell::new(UnsafeCell::new(Loud(x))));
    let l = c.into_inner().into_inner().into_inner(); l.0
}
/// ensures: ret == x
pub fn stays_where_it_is(x: u32) -> u32 {
    let b = Box::new(x); let p = &*b as *const u32;
    let b = Cell::new(b).into_inner(); let r = unsafe { *p }; drop(b); r
}
/// ensures: ret == x
pub fn stays_where_it_is_cannot_prove_this(x: u32) -> u32 {
    let b = Box::new(x); let p = &*b as *const u32;
    let b = Cell::new(b).into_inner(); drop(b); unsafe { *p }
}
"#,
    );
}

/// Each element of `[C; N]` is a cell of its own. Of a few it is known which is which, and more of
/// them are only so many.
#[test]
fn an_array_of_many_cells_is_so_many() {
    sorted(
        r#"
use std::cell::{Cell, UnsafeCell};
use std::mem::MaybeUninit;
pub struct Queue<T, const N: usize> { head: usize, buffer: [UnsafeCell<MaybeUninit<T>>; N] }
/// ensures: ret.head == 0
pub fn made<T, const N: usize>() -> Queue<T, N> {
    Queue { head: 0, buffer: [const { UnsafeCell::new(MaybeUninit::uninit()) }; N] }
}
/// ensures: ret.head == 1
pub fn made_cannot_prove_this<T, const N: usize>() -> Queue<T, N> {
    Queue { head: 0, buffer: [const { UnsafeCell::new(MaybeUninit::uninit()) }; N] }
}
/// ensures: ret == N
pub fn as_many<const N: usize>() -> usize { [const { Cell::new(3u8) }; N].len() }
/// ensures: ret == 3
pub fn of_few() -> u8 { let a = [const { Cell::new(3u8) }; 4]; a[1].set(4); a[0].get() }
/// ensures: ret == 4
pub fn of_few_cannot_prove_this() -> u8 {
    let a = [const { Cell::new(3u8) }; 4]; a[1].set(4); a[0].get()
}
/// ensures: ret == 4
pub fn of_many_is_not_known() -> u8 {
    let a = [const { Cell::new(3u8) }; 1000]; a[1].set(4); a[0].get()
}
pub struct Loud(u8);
impl Drop for Loud {
    /// requires: self.0 != 3
    fn drop(&mut self) { assert!(self.0 != 3); }
}
/// ensures: true
pub fn many_dropped_is_not_known() { let _a = [const { Cell::new(Loud(3)) }; 1000]; }
"#,
    );
}
