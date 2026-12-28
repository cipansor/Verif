//! `Rc`, `Arc` and `Weak`: how many there are, what they lead to, and when that is dropped.
//!
//! How many there are of a given one is not known, and neither is who else has one. So a false
//! proof is near wherever one goes away that was given, and most of what is not proved here is
//! that. The random programs of `sharers.rs` look for more of it.

use crate::support::{none_is_proved, sorted};

/// How many there are is counted, whichever way one was made or went away.
#[test]
fn as_many_as_there_are() {
    sorted(
        r#"
use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;
/// ensures: ret == 2
pub fn cloned() -> usize {
    let a = Rc::new(5u8);
    let _b = Rc::clone(&a);
    Rc::strong_count(&a)
}
/// ensures: ret == 1
pub fn cloned_cannot_prove_this() -> usize {
    let a = Rc::new(5u8);
    let _b = Rc::clone(&a);
    Rc::strong_count(&a)
}
/// ensures: ret == 1
pub fn dropped() -> usize {
    let a = Rc::new(5u8);
    let b = a.clone();
    drop(b);
    Rc::strong_count(&a)
}
/// ensures: ret == 2
pub fn shared_by_threads() -> usize {
    let a = Arc::new(5u8);
    let _b = a.clone();
    Arc::strong_count(&a)
}
/// ensures: ret == 1
pub fn shared_by_threads_cannot_prove_this() -> usize {
    let a = Arc::new(5u8);
    let _b = a.clone();
    Arc::strong_count(&a)
}
/// ensures: Rc::strong_count(&ret) == 2
pub fn forgotten(x: u8) -> Rc<u8> {
    let a = Rc::new(x);
    std::mem::forget(a.clone());
    a
}
/// ensures: Rc::strong_count(&ret) == 1
pub fn forgotten_cannot_prove_this(x: u8) -> Rc<u8> {
    let a = Rc::new(x);
    std::mem::forget(a.clone());
    a
}
/// ensures: Rc::ptr_eq(&ret, a) && Rc::strong_count(&ret) == old(Rc::strong_count(a)) + 1
pub fn of_a_given_one(a: &Rc<u8>) -> Rc<u8> {
    a.clone()
}
/// ensures: Rc::ptr_eq(&ret, a)
pub fn of_a_given_one_cannot_prove_this(a: &Rc<u8>) -> Rc<u8> {
    Rc::new(**a)
}
/// ensures: ret == 1
pub fn of_a_given_one_there_can_be_many_cannot_prove_this(a: &Rc<u8>) -> usize {
    Rc::strong_count(a)
}
/// ensures: ret == 2
pub fn one_of_two(b: bool) -> usize {
    let (x, y) = (Rc::new(1u8), Rc::new(2u8));
    let _z = if b { x.clone() } else { y.clone() };
    if b {
        Rc::strong_count(&x)
    } else {
        Rc::strong_count(&y)
    }
}
/// ensures: ret == 2
pub fn one_of_two_cannot_prove_this(b: bool) -> usize {
    let (x, y) = (Rc::new(1u8), Rc::new(2u8));
    let _z = if b { x.clone() } else { y.clone() };
    Rc::strong_count(&x)
}
/// ensures: ret == 1
pub fn in_a_loop() -> usize {
    let a = Rc::new(3u8);
    let mut i = 0;
    while i < 1000 {
        let _b = a.clone();
        i += 1;
    }
    Rc::strong_count(&a)
}
/// ensures: ret == 3001
pub fn forgotten_in_a_loop() -> usize {
    let a = Rc::new(1u8);
    let mut i = 0;
    while i < 3000 {
        std::mem::forget(a.clone());
        i += 1;
    }
    Rc::strong_count(&a)
}
/// ensures: ret == 1
pub fn forgotten_in_a_short_loop_cannot_prove_this() -> usize {
    let a = Rc::new(1u8);
    let mut i = 0;
    while i < 3 {
        std::mem::forget(a.clone());
        i += 1;
    }
    Rc::strong_count(&a)
}
/// ensures: ret == 1
pub fn put_in_a_cell() -> usize {
    let a = Rc::new(1u8);
    let c = Cell::new(Some(a.clone()));
    c.set(None);
    Rc::strong_count(&a)
}
/// ensures: ret == 2
pub fn put_in_a_cell_cannot_prove_this() -> usize {
    let a = Rc::new(1u8);
    let c = Cell::new(Some(a.clone()));
    c.set(None);
    Rc::strong_count(&a)
}
/// ensures: ret == 2
pub fn replaced() -> usize {
    let a = Rc::new(1u8);
    let mut b = a.clone();
    let old = std::mem::replace(&mut b, Rc::new(2));
    let n = Rc::strong_count(&a);
    drop(old);
    n
}
"#,
    );
}

/// They lead to one value, and to one cell where there is one in it.
#[test]
fn one_value_through_all_of_them() {
    sorted(
        r#"
use std::cell::{Cell, RefCell};
use std::rc::Rc;
/// ensures: ret == x
pub fn read(x: u32) -> u32 {
    let a = Rc::new(x);
    let b = a.clone();
    drop(a);
    *b
}
/// ensures: ret == 7
pub fn a_cell() -> u32 {
    let a = Rc::new(Cell::new(1u32));
    let b = Rc::clone(&a);
    b.set(7);
    a.get()
}
/// ensures: ret == 1
pub fn a_cell_cannot_prove_this() -> u32 {
    let a = Rc::new(Cell::new(1u32));
    let b = Rc::clone(&a);
    b.set(7);
    a.get()
}
/// ensures: ret == 3
pub fn a_vec() -> usize {
    let a = Rc::new(RefCell::new(vec![1u8, 2]));
    let b = a.clone();
    b.borrow_mut().push(3);
    let n = a.borrow().len();
    n
}
/// ensures: ret == 1000
pub fn in_a_loop() -> u32 {
    let a = Rc::new(Cell::new(0u32));
    let b = a.clone();
    let mut i = 0;
    while i < 1000 {
        b.set(b.get() + 1);
        i += 1;
    }
    a.get()
}
/// ensures: ret == 7
pub fn in_a_loop_cannot_prove_this() -> u32 {
    let a = Rc::new(Cell::new(0u32));
    let b = a.clone();
    let mut i = 0;
    while i < 8 {
        b.set(b.get() + 1);
        i += 1;
    }
    a.get()
}
/// ensures: ret == 10
pub fn one_of_two(b: bool) -> u32 {
    let (x, y) = (Rc::new(Cell::new(1u32)), Rc::new(Cell::new(2u32)));
    let z = if b { x.clone() } else { y.clone() };
    z.set(10);
    if b {
        x.get()
    } else {
        y.get()
    }
}
/// ensures: ret == 10
pub fn one_of_two_cannot_prove_this(b: bool) -> u32 {
    let (x, y) = (Rc::new(Cell::new(1u32)), Rc::new(Cell::new(2u32)));
    let z = if b { x.clone() } else { y.clone() };
    z.set(10);
    x.get()
}
/// ensures: ret
pub fn the_same() -> bool {
    let (a, c) = (Rc::new(1u8), Rc::new(1u8));
    let b = a.clone();
    Rc::ptr_eq(&a, &b) && !Rc::ptr_eq(&a, &c) && a == c
}
/// ensures: ret == *a
pub fn given(a: Rc<u32>) -> u32 {
    *a
}
/// ensures: ret == *a + 1
/// requires: *a < 9
pub fn given_cannot_prove_this(a: Rc<u32>) -> u32 {
    *a
}
/// ensures: ret == *a
pub fn given_clone(a: &Rc<u32>) -> Rc<u32> {
    a.clone()
}
"#,
    );
}

/// What is in one is dropped once, with the last of them.
#[test]
fn what_is_in_one_goes_with_the_last() {
    sorted(
        r#"
use std::cell::Cell;
use std::rc::Rc;
pub struct D<'a>(&'a Cell<u32>);
impl Drop for D<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get().wrapping_add(1));
    }
}
/// ensures: ret == 1
pub fn once() -> u32 {
    let c = Cell::new(0);
    let a = Rc::new(D(&c));
    let b = a.clone();
    drop(a);
    drop(b);
    c.get()
}
/// ensures: ret == 2
pub fn once_cannot_prove_this() -> u32 {
    let c = Cell::new(0);
    let a = Rc::new(D(&c));
    let b = a.clone();
    drop(a);
    drop(b);
    c.get()
}
/// ensures: ret == 0
pub fn not_yet() -> u32 {
    let c = Cell::new(0);
    let a = Rc::new(D(&c));
    let b = a.clone();
    drop(a);
    let n = c.get();
    drop(b);
    n
}
/// ensures: ret == 1
pub fn weak_ones_do_not_keep_it() -> u32 {
    let c = Cell::new(0);
    let a = Rc::new(D(&c));
    let w = Rc::downgrade(&a);
    drop(a);
    let n = c.get();
    drop(w);
    n
}
/// ensures: ret == 0
pub fn weak_ones_do_not_keep_it_cannot_prove_this() -> u32 {
    let c = Cell::new(0);
    let a = Rc::new(D(&c));
    let w = Rc::downgrade(&a);
    drop(a);
    let n = c.get();
    drop(w);
    n
}
/// ensures: ret == 1
pub fn with_what_it_is_in() -> usize {
    let a = Rc::new(1u8);
    let v = Rc::new((a.clone(), 2u8));
    let w = v.clone();
    drop(v);
    drop(w);
    Rc::strong_count(&a)
}
/// ensures: ret == 2
pub fn with_what_it_is_in_cannot_prove_this() -> usize {
    let a = Rc::new(1u8);
    let v = Rc::new((a.clone(), 2u8));
    let w = v.clone();
    drop(v);
    drop(w);
    Rc::strong_count(&a)
}
/// ensures: ret == 2
pub fn all_of_a_vec() -> u32 {
    let c = Cell::new(0);
    let a = Rc::new(D(&c));
    let mut v = vec![a.clone(), Rc::new(D(&c)), Rc::new(D(&c))];
    v.clear();
    let n = c.get();
    drop(a);
    n
}
/// ensures: ret == 3
pub fn all_of_a_vec_cannot_prove_this() -> u32 {
    let c = Cell::new(0);
    let a = Rc::new(D(&c));
    let mut v = vec![a.clone(), Rc::new(D(&c)), Rc::new(D(&c))];
    v.clear();
    let n = c.get();
    drop(a);
    n
}
/// ensures: ret == (2, 3)
pub fn the_last_of_a_vec() -> (u32, u32) {
    let c = Cell::new(0);
    let mut v = vec![D(&c), D(&c), D(&c)];
    v.truncate(1);
    let n = c.get();
    drop(v);
    (n, c.get())
}
/// ensures: ret == old(c.get())
pub fn one_that_is_given_is_not_known(a: Rc<D<'_>>, c: &Cell<u32>) -> u32 {
    drop(a);
    c.get()
}
"#,
    );
}

/// A `Weak` leads there for as long as there is an `Rc`.
#[test]
fn a_weak_one_does_not_keep_it() {
    sorted(
        r#"
use std::cell::RefCell;
use std::rc::{Rc, Weak};
/// ensures: ret
pub fn leads_there_as_long_as_it_is_there() -> bool {
    let a = Rc::new(1u32);
    let w: Weak<u32> = Rc::downgrade(&a);
    let x = w.upgrade().is_some();
    drop(a);
    x && w.upgrade().is_none()
}
/// ensures: ret
pub fn leads_there_cannot_prove_this() -> bool {
    let a = Rc::new(1u32);
    let w: Weak<u32> = Rc::downgrade(&a);
    drop(a);
    w.upgrade().is_some()
}
/// ensures: ret == (1, 1)
pub fn is_counted_for_itself() -> (usize, usize) {
    let a = Rc::new(1u32);
    let _w = Rc::downgrade(&a);
    (Rc::strong_count(&a), Rc::weak_count(&a))
}
/// ensures: ret == (2, 0)
pub fn becomes_one() -> (usize, usize) {
    let a = Rc::new(1u32);
    let b = Rc::downgrade(&a).upgrade();
    let n = (Rc::strong_count(&a), Rc::weak_count(&a));
    drop(b);
    n
}
/// ensures: ret == 4
pub fn leads_nowhere_at_first() -> u8 {
    let w: Weak<u8> = Weak::new();
    if w.upgrade().is_none() {
        4
    } else {
        5
    }
}
/// ensures: ret == (0, true)
pub fn after_all_of_a_vec(x: u8) -> (usize, bool) {
    let mut v = vec![Rc::new(x); 2];
    let w = Rc::downgrade(&v[0]);
    v.clear();
    (w.strong_count(), w.upgrade().is_none())
}
/// ensures: ret == 1
pub fn given(w: &Weak<u8>) -> u8 {
    match w.upgrade() {
        Some(_) => 1,
        None => 1,
    }
}
/// ensures: ret == 1
pub fn given_is_not_known(w: &Weak<u8>) -> u8 {
    match w.upgrade() {
        Some(x) => *x,
        None => 1,
    }
}
/// ensures: ret
pub fn a_cycle_is_never_dropped() -> bool {
    struct C {
        me: RefCell<Option<Rc<C>>>,
    }
    let a = Rc::new(C { me: RefCell::new(None) });
    let w = Rc::downgrade(&a);
    *a.me.borrow_mut() = Some(a.clone());
    drop(a);
    w.upgrade().is_some()
}
"#,
    );
}

/// Nobody writes where another one reads, and `make_mut` makes a copy for that.
#[test]
fn only_the_only_one_is_written() {
    sorted(
        r#"
use std::rc::Rc;
use std::sync::Arc;
/// ensures: ret == x + 1
/// requires: x < 100
pub fn the_only_one(x: u32) -> u32 {
    let mut a = Rc::new(x);
    *Rc::get_mut(&mut a).unwrap() += 1;
    *a
}
/// ensures: ret == 0
pub fn one_of_two_cannot_prove_this() -> u32 {
    let mut a = Rc::new(1u32);
    let _b = a.clone();
    *Rc::get_mut(&mut a).unwrap() += 1;
    0
}
/// ensures: ret == 0
pub fn beside_a_weak_one_cannot_prove_this() -> u32 {
    let mut a = Rc::new(1u32);
    let _b = Rc::downgrade(&a);
    *Rc::get_mut(&mut a).unwrap() += 1;
    0
}
/// ensures: ret == (2, 1)
pub fn made_its_own() -> (u32, u32) {
    let mut a = Rc::new(1u32);
    let b = a.clone();
    *Rc::make_mut(&mut a) += 1;
    (*a, *b)
}
/// ensures: ret == (2, 2)
pub fn made_its_own_cannot_prove_this() -> (u32, u32) {
    let mut a = Rc::new(1u32);
    let b = a.clone();
    *Rc::make_mut(&mut a) += 1;
    (*a, *b)
}
/// ensures: ret == (1, 1)
pub fn made_its_own_counts() -> (usize, usize) {
    let mut a = Rc::new(1u32);
    let b = a.clone();
    *Rc::make_mut(&mut a) += 1;
    (Rc::strong_count(&a), Rc::strong_count(&b))
}
/// ensures: ret.is_none()
pub fn made_its_own_leaves_the_weak_ones() -> Option<Rc<u32>> {
    let mut a = Rc::new(1u32);
    let w = Rc::downgrade(&a);
    *Rc::make_mut(&mut a) += 1;
    w.upgrade()
}
/// ensures: ret.0 == 5 && ret.1 == *b
pub fn made_its_own_given(mut a: Rc<u8>, b: Rc<u8>) -> (u8, u8) {
    *Rc::make_mut(&mut a) = 5;
    (*a, *b)
}
/// ensures: ret.1 == 5
pub fn made_its_own_given_cannot_prove_this(mut a: Rc<u8>, b: Rc<u8>) -> (u8, u8) {
    *Rc::make_mut(&mut a) = 5;
    (*a, *b)
}
/// ensures: ret == 5
pub fn given(mut a: Rc<u8>) -> u8 {
    if let Some(x) = Rc::get_mut(&mut a) {
        *x = 5;
        *a
    } else {
        5
    }
}
/// ensures: ret == 5
pub fn given_cannot_prove_this(mut a: Rc<u8>) -> u8 {
    if let Some(x) = Rc::get_mut(&mut a) {
        *x = 6;
        *a
    } else {
        5
    }
}
/// ensures: ret == Ok(3)
pub fn taken_out() -> Result<u32, Rc<u32>> {
    let a = Rc::new(3u32);
    Rc::try_unwrap(a)
}
/// ensures: ret == 3
pub fn taken_out_of_one_of_two_cannot_prove_this() -> u32 {
    let a = Rc::new(3u32);
    let _b = a.clone();
    Rc::try_unwrap(a).unwrap()
}
/// ensures: ret == *a
pub fn taken_out_or_cloned(a: Rc<u8>) -> u8 {
    Rc::unwrap_or_clone(a)
}
/// ensures: ret == 0
pub fn taken_out_or_cloned_cannot_prove_this(a: Rc<u8>) -> u8 {
    Rc::unwrap_or_clone(a)
}
pub struct Text {
    v: Arc<Vec<u8>>,
}
impl Text {
    /// requires: self.v.len() < 1000
    /// ensures: self.v.len() == old(self.v.len()) + 1
    pub fn push(&mut self, x: u8) {
        Arc::make_mut(&mut self.v).push(x);
    }
    /// ensures: *ret.v == *self.v
    pub fn as_it_is(&self) -> Text {
        Text { v: Arc::clone(&self.v) }
    }
}
/// ensures: ret == (1, 0)
pub fn copied_when_written() -> (usize, usize) {
    let mut a = Text { v: Arc::new(Vec::new()) };
    let b = a.as_it_is();
    a.push(1);
    (a.v.len(), b.v.len())
}
/// ensures: ret == (1, 1)
pub fn copied_when_written_cannot_prove_this() -> (usize, usize) {
    let mut a = Text { v: Arc::new(Vec::new()) };
    let b = a.as_it_is();
    a.push(1);
    (a.v.len(), b.v.len())
}
"#,
    );
}

/// Two that a function is given can be one, and then they have all in common.
#[test]
fn two_that_are_given_can_be_one() {
    sorted(
        r#"
use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;
pub struct S {
    m: Cell<u8>,
    n: u8,
}
pub struct N {
    v: u8,
    next: Option<Rc<N>>,
}
/// ensures: ret
pub fn have_one_value(a: &Rc<u8>, b: &Rc<u8>) -> bool {
    !Rc::ptr_eq(a, b) || **a == **b
}
/// ensures: ret
pub fn have_one_value_for_threads(a: &Arc<u8>, b: &Arc<u8>) -> bool {
    !Arc::ptr_eq(a, b) || **a == **b
}
/// ensures: ret
pub fn have_one_value_cannot_prove_this(a: &Rc<u8>, b: &Rc<u8>) -> bool {
    Rc::ptr_eq(a, b) || **a == **b
}
/// ensures: ret
pub fn have_one_cell(a: &Rc<S>, b: &Rc<S>) -> bool {
    let v = b.m.get();
    a.m.set(v ^ 1);
    match Rc::ptr_eq(a, b) {
        true => b.m.get() == v ^ 1 && a.n == b.n,
        false => b.m.get() == v,
    }
}
/// ensures: ret
pub fn have_one_cell_cannot_prove_this(a: &Rc<S>, b: &Rc<S>) -> bool {
    let v = b.m.get();
    a.m.set(v ^ 1);
    Rc::ptr_eq(a, b) || b.m.get() == v ^ 1
}
/// ensures: ret
pub fn need_not_be_apart_cannot_prove_this(a: &Rc<S>, b: &Rc<S>) -> bool {
    let v = b.m.get();
    a.m.set(v ^ 1);
    b.m.get() == v
}
/// requires: Rc::ptr_eq(a, b)
/// ensures: ret
pub fn are_counted_as_one(a: &Rc<S>, b: &Rc<S>) -> bool {
    let n = Rc::strong_count(a);
    let _c = a.clone();
    Rc::strong_count(b) == n + 1
}
/// requires: !Rc::ptr_eq(a, b)
/// ensures: ret
pub fn are_counted_as_two(a: &Rc<S>, b: &Rc<S>) -> bool {
    let n = Rc::strong_count(b);
    let _c = a.clone();
    Rc::strong_count(b) == n
}
/// ensures: ret
pub fn lead_to_the_same(a: &Rc<N>, b: &Rc<N>) -> bool {
    !Rc::ptr_eq(a, b)
        || a.v == b.v && a.next.as_ref().map(|n| n.v) == b.next.as_ref().map(|n| n.v)
}
/// ensures: ret
pub fn lead_to_the_same_cannot_prove_this(a: &Rc<N>, b: &Rc<N>) -> bool {
    Rc::ptr_eq(a, b) || a.v == b.v
}
/// ensures: ret == 0
pub fn is_written_through_the_other_cannot_prove_this(a: Rc<Cell<u8>>, b: Rc<Cell<u8>>) -> u8 {
    a.set(0);
    b.set(1);
    if Rc::ptr_eq(&a, &b) {
        a.get()
    } else {
        0
    }
}
/// ensures: ret == 1
pub fn is_one_less_without_the_other(a: Rc<u8>, b: Rc<u8>) -> usize {
    let n = Rc::strong_count(&a);
    let one = Rc::ptr_eq(&a, &b);
    drop(b);
    if one {
        Rc::strong_count(&a) + 2 - n
    } else {
        1
    }
}
/// ensures: ret
pub fn are_two_if_each_is_owned(a: Rc<Cell<u8>>, b: Rc<Cell<u8>>) -> bool {
    a.set(1);
    b.set(2);
    a.get() == 1 || Rc::strong_count(&a) >= 2
}
/// ensures: ret
pub fn are_three_if_each_is_owned(a: Rc<u8>, b: Rc<u8>, c: &Rc<u8>) -> bool {
    !Rc::ptr_eq(&a, &b) || !Rc::ptr_eq(&a, c) || Rc::strong_count(c) >= 3
}
/// ensures: ret
pub fn are_three_if_each_is_owned_cannot_prove_this(a: Rc<u8>, b: &Rc<u8>, c: &Rc<u8>) -> bool {
    !Rc::ptr_eq(&a, b) || !Rc::ptr_eq(&a, c) || Rc::strong_count(c) >= 3
}
/// ensures: ret
pub fn are_no_two_if_one_is_the_only_one(a: Rc<Cell<u8>>, mut b: Rc<Cell<u8>>) -> bool {
    a.set(1);
    let Some(c) = Rc::get_mut(&mut b) else { return true };
    c.set(2);
    a.get() == 1
}
/// ensures: ret
pub fn are_two_as_long_as_both_are_there_cannot_prove_this(a: Rc<u8>, b: Rc<u8>) -> bool {
    let one = Rc::ptr_eq(&a, &b);
    drop(a);
    !one || Rc::strong_count(&b) >= 2
}
/// ensures: ret
pub fn can_be_lent_twice_cannot_prove_this(a: &Rc<Cell<u8>>, b: &Rc<Cell<u8>>) -> bool {
    a.set(1);
    b.set(2);
    a.get() == 1 || Rc::strong_count(a) >= 2
}
"#,
    );
}

/// Other code can keep the one it gets, clone what it is lent, and drop what it has.
#[test]
fn what_other_code_does_with_one() {
    sorted(
        r#"
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;
/// ensures: ret == 1
pub fn can_keep_one_cannot_prove_this(f: fn(Rc<u8>)) -> usize {
    let a = Rc::new(1u8);
    f(a.clone());
    Rc::strong_count(&a)
}
/// ensures: ret == 1
pub fn cannot_change_it(f: fn(Rc<u8>)) -> u8 {
    let a = Rc::new(1u8);
    f(a.clone());
    *a
}
/// ensures: ret == 1
pub fn can_write_in_a_cell_cannot_prove_this(f: fn(Rc<Cell<u8>>)) -> u8 {
    let a = Rc::new(Cell::new(1u8));
    f(a.clone());
    a.get()
}
/// ensures: ret
pub fn leaves_the_one_that_is_here(f: fn(), a: Rc<u8>) -> bool {
    f();
    Rc::strong_count(&a) >= 1
}
/// ensures: ret
pub fn can_drop_its_own_is_not_known(f: fn(), a: Rc<u8>) -> bool {
    let n = Rc::strong_count(&a);
    f();
    Rc::strong_count(&a) == n
}
/// ensures: ret
pub fn is_not_there_between_two_lines(a: Rc<u8>) -> bool {
    let n = Rc::strong_count(&a);
    Rc::strong_count(&a) == n
}
/// ensures: ret
pub fn another_thread_is_always_there_is_not_known(a: Arc<u8>) -> bool {
    let n = Arc::strong_count(&a);
    Arc::strong_count(&a) == n
}
/// ensures: ret
pub fn can_clone_what_it_is_lent_is_not_known(f: fn(&Rc<u8>)) -> bool {
    let a = Rc::new(1u8);
    f(&a);
    Rc::strong_count(&a) == 1
}
/// ensures: ret
pub fn finds_it_in_a_cell_is_not_known(c: &RefCell<Option<Rc<u8>>>, g: fn()) -> bool {
    let a = Rc::new(1);
    let Ok(mut has) = c.try_borrow_mut() else { return true };
    *has = Some(a.clone());
    drop(has);
    g();
    Rc::strong_count(&a) == 2
}
/// ensures: ret == 5
pub fn has_none_if_this_is_the_only_one(f: fn(Rc<u8>)) -> u8 {
    let mut a = Rc::new(1u8);
    f(a.clone());
    if let Some(x) = Rc::get_mut(&mut a) {
        *x = 5;
        *a
    } else {
        5
    }
}
"#,
    );
}

/// A clone of what has some of them in it is one more of each.
#[test]
fn a_clone_of_what_has_them_in_it() {
    sorted(
        r#"
use std::rc::Rc;
#[derive(Clone)]
pub struct S {
    a: Rc<u8>,
    b: Vec<Rc<u8>>,
    c: String,
}
/// ensures: ret == (2, 2, 2)
pub fn of_a_struct(x: u8) -> (usize, usize, usize) {
    let s = S { a: Rc::new(x), b: vec![Rc::new(x), Rc::new(1)], c: String::new() };
    let t = s.clone();
    (Rc::strong_count(&s.a), Rc::strong_count(&t.b[0]), Rc::strong_count(&t.b[1]))
}
/// ensures: ret == 1
pub fn of_a_struct_cannot_prove_this(x: u8) -> usize {
    let s = S { a: Rc::new(x), b: vec![], c: String::new() };
    let t = s.clone();
    Rc::strong_count(&t.a)
}
/// ensures: ret == if k { 2 } else { 1 }
pub fn of_an_option(x: u8, k: bool) -> usize {
    let a = Rc::new(x);
    let o = if k { Some(&a) } else { None };
    let c = o.cloned();
    let n = Rc::strong_count(&a);
    drop(c);
    n
}
/// ensures: ret == 2
pub fn of_an_option_cannot_prove_this(x: u8, k: bool) -> usize {
    let a = Rc::new(x);
    let o = if k { Some(&a) } else { None };
    let _c = o.cloned();
    Rc::strong_count(&a)
}
/// ensures: ret == 2
pub fn of_a_box(x: u8) -> usize {
    let a = Box::new(Rc::new(x));
    let b = a.clone();
    Rc::strong_count(&b)
}
/// ensures: ret == 2
pub fn of_an_array() -> usize {
    let a = [Rc::new(1u8), Rc::new(2u8)];
    let _b = a.clone();
    Rc::strong_count(&a[1])
}
/// ensures: ret == 1
pub fn of_a_tuple_cannot_prove_this() -> usize {
    let a = (Rc::new(1u8), 3u8);
    let _b = a.clone();
    Rc::strong_count(&a.0)
}
/// ensures: ret == 3
pub fn of_a_vec(x: u8) -> usize {
    let a = Rc::new(x);
    let v = vec![a.clone()];
    let w = v.clone();
    Rc::strong_count(&w[0])
}
/// ensures: ret == 2
pub fn of_a_vec_cannot_prove_this(x: u8) -> usize {
    let a = Rc::new(x);
    let v = vec![a.clone()];
    let w = v.clone();
    Rc::strong_count(&w[0])
}
/// ensures: ret == 3
pub fn of_a_slice(x: u8) -> usize {
    let a = Rc::new(x);
    let v = [a.clone()];
    let w = v.to_vec();
    Rc::strong_count(&w[0])
}
/// ensures: ret == 4
pub fn to_fill_a_vec(x: u8) -> usize {
    let a = Rc::new(x);
    let v = vec![a.clone(); 3];
    Rc::strong_count(&v[2])
}
/// ensures: ret == 3
pub fn to_fill_a_vec_cannot_prove_this(x: u8) -> usize {
    let a = Rc::new(x);
    let v = vec![a.clone(); 3];
    Rc::strong_count(&v[2])
}
/// ensures: ret == 1
pub fn to_fill_none(x: u8) -> usize {
    let a = Rc::new(x);
    let _v = vec![a.clone(); 0];
    Rc::strong_count(&a)
}
/// ensures: ret == 3
pub fn to_go_behind(x: u8) -> usize {
    let a = Rc::new(x);
    let mut v = vec![a.clone()];
    v.extend_from_slice(&[a.clone()][..]);
    Rc::strong_count(&v[1])
}
/// ensures: ret == (2, 2, 1)
pub fn as_many_as_are_asked_for(x: u8) -> (usize, usize, usize) {
    let a = [Rc::new(x), Rc::new(x), Rc::new(x)];
    let b: Vec<Rc<u8>> = a.iter().take(2).cloned().collect();
    (Rc::strong_count(&a[0]), Rc::strong_count(&b[1]), Rc::strong_count(&a[2]))
}
/// ensures: ret == 2
pub fn as_many_as_are_asked_for_cannot_prove_this(x: u8) -> usize {
    let a = [Rc::new(x), Rc::new(x)];
    let mut i = a.iter().cloned();
    let _k = i.next();
    Rc::strong_count(&a[1])
}
/// ensures: ret.len() == v.len()
pub fn of_any_number(v: &[Rc<u8>]) -> Vec<Rc<u8>> {
    v.to_vec()
}
/// ensures: ret == 0
pub fn dropped_any_number(v: Vec<Rc<u8>>) -> u8 {
    drop(v);
    0
}
/// ensures: ret == 2
pub fn of_any_number_is_not_known(mut v: Vec<Rc<u8>>) -> usize {
    let a = Rc::new(1);
    v.push(a.clone());
    let w = v.clone();
    let n = Rc::strong_count(&a);
    std::mem::forget((v, w));
    n
}
/// ensures: ret == 2
pub fn dropped_any_number_is_not_known(mut v: Vec<Rc<u8>>) -> usize {
    let a = Rc::new(1);
    v.push(a.clone());
    drop(v);
    Rc::strong_count(&a)
}
/// requires: v.len() == 2 && !Rc::ptr_eq(&v[0], &v[1])
/// ensures: ret == 1
pub fn of_two_apart(v: &[Rc<u8>]) -> usize {
    let n = Rc::strong_count(&v[0]);
    let _w = v.to_vec();
    Rc::strong_count(&v[0]) - n
}
/// requires: v.len() == 2
/// ensures: ret == 1
pub fn of_two_that_can_be_one_is_not_known(v: &[Rc<u8>]) -> usize {
    let n = Rc::strong_count(&v[0]);
    let _w = v.to_vec();
    Rc::strong_count(&v[0]) - n
}
"#,
    );
}

/// What the book builds of them: trees, lists with one tail, counters that are shared.
#[test]
fn what_is_built_of_them() {
    sorted(
        r#"
use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};
pub struct Node {
    v: u32,
    kids: RefCell<Vec<Rc<Node>>>,
    up: RefCell<Weak<Node>>,
}
fn node(v: u32, kids: Vec<Rc<Node>>) -> Rc<Node> {
    Rc::new(Node { v, kids: RefCell::new(kids), up: RefCell::new(Weak::new()) })
}
/// ensures: ret == 1
pub fn a_tree_with_its_parents() -> usize {
    let leaf = node(3, vec![]);
    let branch = node(5, vec![Rc::clone(&leaf)]);
    *leaf.up.borrow_mut() = Rc::downgrade(&branch);
    assert!(leaf.up.borrow().upgrade().map(|p| p.v) == Some(5));
    assert!(Rc::strong_count(&branch) == 1 && Rc::weak_count(&branch) == 1);
    assert!(Rc::strong_count(&leaf) == 2 && branch.kids.borrow().len() == 1);
    drop(branch);
    assert!(leaf.up.borrow().upgrade().is_none());
    Rc::strong_count(&leaf)
}
/// ensures: ret == 2
pub fn a_tree_that_is_gone_cannot_prove_this() -> usize {
    let leaf = node(3, vec![]);
    let branch = node(5, vec![Rc::clone(&leaf)]);
    drop(branch);
    Rc::strong_count(&leaf)
}
pub enum List {
    Cons(i32, Rc<List>),
    Nil,
}
use List::*;
/// ensures: ret == 3
pub fn lists_with_one_tail() -> usize {
    let a = Rc::new(Cons(5, Rc::new(Cons(10, Rc::new(Nil)))));
    let _b = Cons(3, Rc::clone(&a));
    drop(Cons(4, Rc::clone(&a)));
    let _c = Cons(4, Rc::clone(&a));
    Rc::strong_count(&a)
}
pub struct Shared {
    n: Rc<Cell<u64>>,
}
impl Shared {
    /// ensures: self.n.get() == old(self.n.get()).wrapping_add(1)
    pub fn bump(&self) {
        self.n.set(self.n.get().wrapping_add(1));
    }
    /// ensures: ret.n.get() == self.n.get() && Rc::ptr_eq(&ret.n, &self.n)
    pub fn share(&self) -> Shared {
        Shared { n: self.n.clone() }
    }
}
/// ensures: ret == 2
pub fn two_that_count_together() -> u64 {
    let a = Shared { n: Rc::new(Cell::new(0)) };
    let b = a.share();
    a.bump();
    b.bump();
    a.n.get()
}
/// ensures: ret == 1
pub fn two_that_count_together_cannot_prove_this() -> u64 {
    let a = Shared { n: Rc::new(Cell::new(0)) };
    let b = a.share();
    a.bump();
    b.bump();
    a.n.get()
}
pub struct Stack {
    head: Option<Rc<Item>>,
}
pub struct Item {
    x: u8,
    next: Option<Rc<Item>>,
}
impl Stack {
    /// ensures: ret.head.is_some()
    pub fn with(&self, x: u8) -> Stack {
        Stack { head: Some(Rc::new(Item { x, next: self.head.clone() })) }
    }
    pub fn tail(&self) -> Stack {
        Stack { head: self.head.as_ref().and_then(|n| n.next.clone()) }
    }
    pub fn head(&self) -> Option<&u8> {
        self.head.as_ref().map(|n| &n.x)
    }
}
/// ensures: ret == (2, 3)
pub fn a_stack_that_stays_as_it_was() -> (u8, u8) {
    let s = Stack { head: None }.with(1).with(2).with(3);
    let t = s.tail();
    (*t.head().unwrap_or(&0), *s.head().unwrap_or(&0))
}
/// ensures: ret == 3
pub fn a_stack_that_stays_as_it_was_cannot_prove_this() -> u8 {
    let s = Stack { head: None }.with(1).with(2).with(3);
    let t = s.tail();
    *t.head().unwrap_or(&0)
}
"#,
    );
}

/// An own one that was put into a given one goes with that, if nobody else has it.
#[test]
fn own_ones_in_a_given_one() {
    sorted(
        r#"
use std::cell::RefCell;
use std::rc::Rc;
pub struct N {
    next: Option<Rc<N>>,
    all: Vec<Rc<N>>,
    c: RefCell<Vec<Rc<N>>>,
}
fn one() -> Rc<N> {
    Rc::new(N { next: None, all: Vec::new(), c: RefCell::new(Vec::new()) })
}
/// ensures: ret == 2
pub fn in_a_field_is_not_known(mut p: Rc<N>) -> usize {
    let own = one();
    let Some(n) = Rc::get_mut(&mut p) else { return 2 };
    n.next = Some(own.clone());
    drop(p);
    Rc::strong_count(&own)
}
/// ensures: ret == 2
pub fn in_a_vec_is_not_known(mut p: Rc<N>) -> usize {
    let own = one();
    let Some(n) = Rc::get_mut(&mut p) else { return 2 };
    n.all.push(own.clone());
    drop(p);
    Rc::strong_count(&own)
}
/// ensures: ret == 2
pub fn in_a_cell_is_not_known(p: Rc<N>) -> usize {
    let own = one();
    match p.c.try_borrow_mut() {
        Ok(mut c) => c.push(own.clone()),
        Err(_) => return 2,
    }
    drop(p);
    Rc::strong_count(&own)
}
/// ensures: ret == 2
pub fn when_it_is_replaced_is_not_known(mut p: Rc<N>) -> usize {
    let own = one();
    let Some(n) = Rc::get_mut(&mut p) else { return 2 };
    n.next = Some(own.clone());
    p = one();
    let n = Rc::strong_count(&own);
    drop(p);
    n
}
/// ensures: ret == 2
pub fn in_a_box_cannot_prove_this(mut p: Box<N>) -> usize {
    let own = one();
    p.all = vec![own.clone()];
    drop(p);
    Rc::strong_count(&own)
}
/// ensures: ret == 2
pub fn as_long_as_it_is_there(mut p: Rc<N>) -> usize {
    let own = one();
    let Some(n) = Rc::get_mut(&mut p) else { return 2 };
    n.next = Some(own.clone());
    let n = Rc::strong_count(&own);
    drop(p);
    n
}
"#,
    );
}

/// The same for what an own one has: a pointer to that leads nowhere then.
#[test]
fn what_goes_with_one_is_gone() {
    sorted(
        r#"
use std::cell::RefCell;
use std::rc::Rc;
pub struct N {
    next: Option<Rc<N>>,
    b: Box<u8>,
    c: RefCell<Vec<Rc<N>>>,
}
fn of(b: Box<u8>) -> Rc<N> {
    Rc::new(N { next: None, b, c: RefCell::new(Vec::new()) })
}
/// ensures: ret == 1
pub fn with_the_last_one_cannot_prove_this() -> u8 {
    let b = Box::new(1);
    let q: *const u8 = &*b;
    let own = of(b);
    drop(own);
    unsafe { *q }
}
/// ensures: ret == 1
pub fn not_with_one_of_two() -> u8 {
    let b = Box::new(1);
    let q: *const u8 = &*b;
    let own = of(b);
    drop(own.clone());
    let x = unsafe { *q };
    drop(own);
    x
}
/// ensures: ret == 1
pub fn in_a_given_one_is_not_known(mut p: Rc<N>) -> u8 {
    let b = Box::new(1);
    let q: *const u8 = &*b;
    let own = of(b);
    let Some(n) = Rc::get_mut(&mut p) else { return 1 };
    n.next = Some(own);
    drop(p);
    unsafe { *q }
}
/// ensures: ret == 1
pub fn in_a_given_one_as_long_as_it_is_there(mut p: Rc<N>) -> u8 {
    let b = Box::new(1);
    let q: *const u8 = &*b;
    let own = of(b);
    let Some(n) = Rc::get_mut(&mut p) else { return 1 };
    n.next = Some(own);
    let x = unsafe { *q };
    drop(p);
    x
}
/// ensures: ret == 1
pub fn when_it_is_replaced_is_not_known(p: &mut Rc<N>) -> u8 {
    let b = Box::new(1);
    let q: *const u8 = &*b;
    let own = of(b);
    let Some(n) = Rc::get_mut(p) else { return 1 };
    n.next = Some(own);
    *p = of(Box::new(3));
    unsafe { *q }
}
/// ensures: ret == 1
pub fn in_a_given_vec_is_not_known(mut p: Vec<Rc<N>>) -> u8 {
    let b = Box::new(1);
    let q: *const u8 = &*b;
    let own = of(b);
    p.push(own);
    drop(p);
    unsafe { *q }
}
/// ensures: ret == 1
pub fn where_others_find_it_is_not_known(p: Rc<N>, g: fn()) -> u8 {
    let b = Box::new(1);
    let q: *const u8 = &*b;
    let own = of(b);
    match p.c.try_borrow_mut() {
        Ok(mut c) => c.push(own),
        Err(_) => return 1,
    }
    g();
    unsafe { *q }
}
"#,
    );
}

/// They are compared by what is in them. One need not be asked whether it equals itself.
#[test]
fn what_is_compared_is_what_is_in_them() {
    sorted(
        r#"
use std::cell::Cell;
use std::rc::Rc;
pub struct Never(u8);
impl PartialEq for Never {
    fn eq(&self, _: &Never) -> bool {
        false
    }
}
impl Eq for Never {}
#[derive(PartialEq)]
pub struct Plain {
    v: u8,
    w: Option<u8>,
    c: Cell<u8>,
    r: Rc<u8>,
}
/// ensures: ret == (a.v == b.v && a.w == b.w && a.c.get() == b.c.get() && *a.r == *b.r)
pub fn by_what_is_in_it(a: &Rc<Plain>, b: &Rc<Plain>) -> bool {
    a == b
}
/// ensures: ret == (a.v == b.v)
pub fn by_what_is_in_it_cannot_prove_this(a: &Rc<Plain>, b: &Rc<Plain>) -> bool {
    a == b
}
/// ensures: ret
pub fn with_itself(a: Rc<Plain>) -> bool {
    let b = a.clone();
    a == b
}
/// ensures: ret
pub fn with_itself_cannot_prove_this(a: Rc<f32>) -> bool {
    let b = a.clone();
    a == b
}
/// ensures: !ret
pub fn may_not_be_asked_is_not_known() -> bool {
    let a = Rc::new(Never(1));
    let b = a.clone();
    a == b
}
/// ensures: !ret
pub fn is_asked_of_two() -> bool {
    let a = Rc::new(Never(1));
    let b = Rc::new(Never(1));
    a == b
}
/// ensures: !ret
pub fn may_not_be_asked_of_given_ones_is_not_known(a: &Rc<Never>, b: &Rc<Never>) -> bool {
    a == b
}
/// ensures: ret == (*a < *b)
pub fn by_order(a: Rc<u8>, b: Rc<u8>) -> bool {
    a < b
}
/// ensures: ret == (*a == *b)
pub fn in_an_option(a: Rc<u8>, b: Rc<u8>) -> bool {
    Some(a) == Some(b)
}
"#,
    );
}

/// Of slices, texts and traits, and what is known of one without looking into it.
#[test]
fn of_slices_texts_and_traits() {
    sorted(
        r#"
use std::rc::Rc;
use std::sync::Arc;
/// ensures: ret == 3
pub fn a_slice() -> usize {
    let v: Rc<[u8]> = Rc::from(vec![1u8, 2, 3]);
    v.len()
}
/// ensures: ret == 3
pub fn an_array_as_a_slice() -> usize {
    let a: Rc<[u8]> = Rc::new([1u8, 2, 3]);
    a.len()
}
/// ensures: ret == 3
pub fn a_text() -> usize {
    let v: Arc<str> = "abc".into();
    let w = v.clone();
    drop(v);
    w.len()
}
pub trait T {
    fn t(&self) -> u8;
}
impl T for u8 {
    fn t(&self) -> u8 {
        *self
    }
}
/// ensures: ret == 4
pub fn a_trait() -> u8 {
    let a: Rc<dyn T> = Rc::new(4u8);
    a.t()
}
/// ensures: ret == 5
pub fn a_trait_cannot_prove_this() -> u8 {
    let a: Rc<dyn T> = Rc::new(4u8);
    a.t()
}
/// ensures: ret == 7
pub fn of_a_value() -> u8 {
    let a: Rc<u8> = 7u8.into();
    let b = Rc::from(7u8);
    if a == b {
        *a
    } else {
        0
    }
}
/// ensures: ret == 0
pub fn of_nothing() -> u8 {
    let a: Arc<u8> = Default::default();
    *a
}
/// ensures: ret == (8, 16)
pub fn sizes() -> (usize, usize) {
    (std::mem::size_of::<Rc<u8>>(), std::mem::size_of::<Rc<[u8]>>())
}
/// ensures: ret == a.0
pub fn a_field(a: Rc<(u8, u8)>) -> u8 {
    a.0
}
/// ensures: ret == 1
pub fn a_raw_pointer_is_not_known() -> u8 {
    let a = Rc::new(1u8);
    let p: *const u8 = &*a;
    drop(a);
    unsafe { *p }
}
/// invariant: self.x < 10
pub struct Small {
    x: u8,
}
impl Small {
    pub fn new() -> Rc<Small> {
        Rc::new(Small { x: 3 })
    }
    pub fn of_cannot_prove_this(x: u8) -> Rc<Small> {
        Rc::new(Small { x })
    }
    /// ensures: ret < 10
    pub fn get(self: &Rc<Small>) -> u8 {
        self.x
    }
}
/// ensures: ret < 10
pub fn with_an_invariant(a: Rc<Small>) -> u8 {
    a.x
}
/// ensures: ret < 9
pub fn with_an_invariant_cannot_prove_this(a: Rc<Small>) -> u8 {
    a.x
}
"#,
    );
}

/// `retain` drops those that go, and `==` asks what is behind two of them as deep as it takes.
#[test]
fn some_of_those_in_a_vec() {
    sorted(
        r#"
use std::cell::Cell;
use std::rc::Rc;
pub struct Odd(u8);
impl PartialEq for Odd {
    fn eq(&self, other: &Odd) -> bool {
        self.0 % 2 == other.0 % 2
    }
}
pub struct Mark<'a>(u8, &'a Cell<u8>);
impl Drop for Mark<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get().wrapping_mul(3).wrapping_add(self.0));
    }
}
/// ensures: ret == 1
pub fn those_that_go_are_counted(k: u8) -> usize {
    let a = Rc::new(1u8);
    let mut v = vec![a.clone(), a.clone(), Rc::new(k)];
    v.retain(|x| !Rc::ptr_eq(x, &a));
    Rc::strong_count(&a) * v.len()
}
/// requires: k < 9
/// ensures: ret == 2
pub fn one_that_stays(k: u8) -> usize {
    let a = Rc::new(k);
    let mut v = vec![a.clone(), Rc::new(9)];
    v.retain(|x| **x < 9);
    Rc::strong_count(&a) * v.len()
}
/// ensures: ret == 1
pub fn when_the_first_goes_is_not_known() -> usize {
    let a = Rc::new(1u8);
    let mut v = vec![a.clone(), a.clone()];
    v.retain(|_| Rc::strong_count(&a) < 3);
    v.len()
}
/// ensures: ret == 0
pub fn that_both_go_is_not_known() -> usize {
    let a = Rc::new(1u8);
    let mut v = vec![a.clone(), a.clone()];
    v.retain(|_| Rc::strong_count(&a) < 3);
    v.len()
}
/// ensures: ret <= 1
pub fn one_goes_at_least() -> usize {
    let a = Rc::new(1u8);
    let mut v = vec![a.clone(), a.clone()];
    v.retain(|_| Rc::strong_count(&a) < 3);
    v.len()
}
/// ensures: ret == 5
pub fn in_the_order_that_they_are_in() -> u8 {
    let c = Cell::new(0);
    let mut v = vec![Mark(1, &c), Mark(7, &c), Mark(2, &c)];
    v.retain_mut(|m| m.0 == 7);
    std::mem::forget(v);
    c.get()
}
/// ensures: ret == (a.0 % 2 == b.0 % 2)
pub fn as_somebody_wrote(a: Odd, b: Odd) -> bool {
    Some(Rc::new(a)) == Some(Rc::new(b))
}
/// ensures: ret == (a.0 == b.0)
pub fn as_somebody_wrote_cannot_prove_this(a: Odd, b: Odd) -> bool {
    Some(Rc::new(a)) == Some(Rc::new(b))
}
"#,
    );
}

/// What a given one has goes only with the last of it. As long as it stays, so do the others.
#[test]
fn those_that_go_with_a_given_one() {
    sorted(
        r#"
use std::cell::Cell;
use std::rc::{Rc, Weak};
use std::sync::Arc;
pub struct Node {
    value: u8,
    seen: Cell<u8>,
    next: Option<Rc<Node>>,
}
/// requires: Rc::strong_count(&p) > 1 && !Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&q))
pub fn others_stay(p: Rc<Node>, q: Rc<Node>) -> usize {
    drop(p);
    Rc::strong_count(&q)
}
/// requires: Rc::strong_count(&p) > 1
/// ensures: ret == old(Rc::strong_count(&q))
pub fn others_stay_cannot_prove_this(p: Rc<Cell<u8>>, q: Rc<Cell<u8>>) -> usize {
    drop(p);
    Rc::strong_count(&q)
}
/// requires: !Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&q))
pub fn it_may_have_had_the_other_is_not_known(p: Rc<Node>, q: Rc<Node>) -> usize {
    drop(p);
    Rc::strong_count(&q)
}
/// requires: !Rc::ptr_eq(&p, &q)
/// ensures: ret + 1 == old(Rc::strong_count(&q))
pub fn it_had_the_other_cannot_prove_this(p: Rc<Node>, q: Rc<Node>) -> usize {
    drop(p);
    Rc::strong_count(&q)
}
/// requires: Rc::strong_count(&p) == 1 && p.next.is_none()
/// ensures: ret == 1
pub fn one_that_has_no_more(p: Rc<Node>) -> usize {
    let a = Rc::new(Node { value: 1, seen: Cell::new(0), next: None });
    let b = a.clone();
    drop(p);
    drop(b);
    Rc::strong_count(&a)
}
/// requires: Rc::strong_count(&p) > 1
/// ensures: ret == 7
pub fn what_is_in_it_stays(p: Rc<Node>) -> u8 {
    let w = Rc::downgrade(&p);
    p.seen.set(7);
    drop(p);
    w.upgrade().map_or(7, |n| n.seen.get())
}
/// requires: Rc::strong_count(&p) > 1 && Rc::strong_count(&q) > 1 && !Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&k))
/// requires: !Rc::ptr_eq(&p, &k) && !Rc::ptr_eq(&q, &k)
pub fn after_two(p: Rc<Node>, q: Rc<Node>, k: &Rc<Node>) -> usize {
    drop(p);
    drop(q);
    Rc::strong_count(k)
}
/// requires: Rc::strong_count(&p) > 1 && !Rc::ptr_eq(&p, &q)
/// requires: !Rc::ptr_eq(&p, &k) && !Rc::ptr_eq(&q, &k)
/// ensures: ret == old(Rc::strong_count(&k))
pub fn after_two_is_not_known(p: Rc<Node>, q: Rc<Node>, k: &Rc<Node>) -> usize {
    drop(p);
    drop(q);
    Rc::strong_count(k)
}
/// requires: Rc::strong_count(&p) > 1 && !Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&q))
pub fn somebody_else_ran_is_not_known(p: Rc<Node>, q: Rc<Node>, f: &dyn Fn(u8)) -> usize {
    drop(p);
    f(q.value);
    Rc::strong_count(&q)
}
/// requires: Rc::strong_count(&p) > 1 && !Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&q))
pub fn one_that_is_no_other(p: Rc<Node>, q: Rc<Node>, keep: bool) -> usize {
    if keep {
        std::mem::forget(p);
    } else {
        drop(p);
    }
    Rc::strong_count(&q)
}
/// requires: !Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&q)) || !keep
pub fn dropped_on_one_way(p: Rc<Node>, q: Rc<Node>, keep: bool) -> usize {
    let n = Rc::strong_count(&q);
    if keep {
        std::mem::forget(p);
        return Rc::strong_count(&q);
    }
    drop(p);
    n
}
/// requires: Rc::strong_count(&p) > 2 && !Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&q)) + 1
pub fn a_clone_after_it_cannot_prove_this(p: Rc<Node>, q: Rc<Node>) -> usize {
    drop(p);
    let r = q.clone();
    let n = Rc::strong_count(&r);
    drop(r);
    n + Rc::strong_count(&q) - n
}
/// requires: Rc::strong_count(&p) == 1 && !Rc::ptr_eq(&p, &q)
/// requires: p.next.as_ref().is_some_and(|n| Rc::ptr_eq(n, &q))
/// ensures: ret == old(Rc::strong_count(&q))
pub fn that_led_to_the_other_is_not_known(p: Rc<Node>, q: Rc<Node>) -> usize {
    drop(p);
    Rc::strong_count(&q)
}
/// requires: v.len() == 0
/// ensures: ret == old(Rc::strong_count(k))
pub fn a_vec_of_none(v: Vec<Rc<Node>>, k: &Rc<Node>) -> usize {
    drop(v);
    Rc::strong_count(k)
}
/// ensures: ret == old(Rc::strong_count(k))
pub fn a_vec_of_some_is_not_known(v: Vec<Rc<Node>>, k: &Rc<Node>) -> usize {
    drop(v);
    Rc::strong_count(k)
}
"#,
    );
}

/// Two that are one are one more together. What other code did after that is not known.
#[test]
fn a_change_of_the_other_is_not_missed() {
    sorted(
        r#"
use std::rc::Rc;
use std::sync::Arc;
/// requires: Rc::ptr_eq(&p, &q)
/// ensures: ret >= 3
pub fn one_more_of_the_other_is_not_known(p: Rc<u8>, q: Rc<u8>, f: &dyn Fn()) -> usize {
    f();
    let c = p.clone();
    f();
    let n = Rc::strong_count(&q);
    drop(c);
    n
}
/// requires: Rc::ptr_eq(&p, &q)
/// ensures: ret.1 >= 3
pub fn both_ways_is_not_known(p: Rc<u8>, q: Rc<u8>, f: &dyn Fn()) -> (usize, usize) {
    f();
    let c = p.clone();
    f();
    let all = (Rc::strong_count(&q), Rc::strong_count(&p));
    drop(c);
    all
}
/// requires: Rc::ptr_eq(&p, &q)
/// ensures: ret >= 4
pub fn one_more_of_the_other_cannot_prove_this(p: Rc<u8>, q: Rc<u8>, f: &dyn Fn()) -> usize {
    f();
    let c = p.clone();
    f();
    let n = Rc::strong_count(&q);
    drop(c);
    n
}
/// requires: Rc::ptr_eq(&p, &q)
/// ensures: ret == old(Rc::strong_count(&q)) + 1
pub fn nobody_ran_in_between(p: Rc<u8>, q: Rc<u8>) -> usize {
    let c = p.clone();
    let n = Rc::strong_count(&q);
    drop(c);
    n
}
/// requires: Arc::ptr_eq(&p, &q)
/// ensures: ret >= 3
pub fn of_an_arc_is_not_known(p: Arc<u8>, q: Arc<u8>) -> usize {
    let c = p.clone();
    let n = Arc::strong_count(&q);
    drop(c);
    n
}
/// requires: Arc::ptr_eq(&p, &q)
/// ensures: ret >= 4
pub fn of_an_arc_cannot_prove_this(p: Arc<u8>, q: Arc<u8>) -> usize {
    let c = p.clone();
    let n = Arc::strong_count(&q);
    drop(c);
    n
}
/// requires: Arc::ptr_eq(&p, &q)
/// ensures: ret >= 2
pub fn there_are_two_is_not_known(p: Arc<u8>, q: Arc<u8>) -> usize {
    Arc::strong_count(&q)
}
/// requires: Arc::ptr_eq(&p, &q)
/// ensures: ret >= 3
pub fn there_are_two_cannot_prove_this(p: Arc<u8>, q: Arc<u8>) -> usize {
    Arc::strong_count(&q)
}
/// requires: Arc::ptr_eq(&p, &q)
/// ensures: ret.is_err()
pub fn not_the_only_one_is_not_known(p: Arc<u8>, q: Arc<u8>) -> Result<u8, Arc<u8>> {
    let r = Arc::try_unwrap(p);
    drop(q);
    r
}
/// requires: Arc::ptr_eq(&p, &q)
/// ensures: ret.is_err()
pub fn the_only_one_left_cannot_prove_this(p: Arc<u8>, q: Arc<u8>) -> Result<u8, Arc<u8>> {
    drop(p);
    Arc::try_unwrap(q)
}
"#,
    );
}

/// How the library makes them is not said there, so nothing can be said of that either.
#[test]
fn their_own_fields_are_not_there() {
    none_is_proved(
        r#"
use std::rc::Rc;
/// ensures: ret == a.ptr.value
pub fn a_field(a: Rc<u8>) -> u8 {
    *a
}
/// ensures: a.ptr.strong.get() >= 1
pub fn a_count(a: Rc<u8>) -> u8 {
    *a
}
"#,
    );
}
