//! Loops over lists and trees that are made of boxes, with nothing written about them.
//!
//! Such a loop ends when there is less of the tree with each round, and what it leaves behind is
//! all that its `&mut` was ever led to. Both are easy to get wrong for a claim that only fails
//! after more rounds than are tried one by one, so that is where the false ones here fail.

use crate::support::{none_is_proved, sorted, told_apart};

const LIST: &str = r#"
pub struct Node { v: u32, next: Option<Box<Node>> }
pub struct Tree { v: u32, l: Option<Box<Tree>>, r: Option<Box<Tree>> }
"#;

#[test]
fn a_loop_over_a_list_ends() {
    sorted(&format!(
        "{LIST}{}",
        r#"
pub struct List { head: Option<Box<Node>>, len: usize }
impl List {
    pub fn new() -> List { List { head: None, len: 0 } }
    pub fn push(&mut self, v: u32) {
        let next = self.head.take();
        self.head = Some(Box::new(Node { v, next }));
        self.len = self.len.wrapping_add(1);
    }
    pub fn pop(&mut self) -> Option<u32> {
        let n = self.head.take()?;
        self.head = n.next;
        self.len = self.len.wrapping_sub(1);
        Some(n.v)
    }
    pub fn count(&self) -> usize {
        let mut n = 0usize;
        let mut at = &self.head;
        while let Some(t) = at { n = n.wrapping_add(1); at = &t.next }
        n
    }
    pub fn reverse(&mut self) {
        let mut out = None;
        let mut at = self.head.take();
        while let Some(mut t) = at { at = t.next.take(); t.next = out; out = Some(t) }
        self.head = out;
    }
    pub fn push_back(&mut self, v: u32) {
        let mut at = &mut self.head;
        while let Some(t) = at { at = &mut t.next }
        *at = Some(Box::new(Node { v, next: None }));
    }
    pub fn get(&self, i: usize) -> Option<&u32> {
        let mut at = self.head.as_ref();
        for _ in 0..i { at = at?.next.as_ref() }
        at.map(|n| &n.v)
    }
    pub fn iter(&self) -> Iter<'_> { Iter { at: self.head.as_deref() } }
    pub fn sum(&self) -> u32 {
        let mut t = 0u32;
        for x in self.iter() { t = t.wrapping_add(x) }
        t
    }
}
pub struct Iter<'a> { at: Option<&'a Node> }
impl<'a> Iterator for Iter<'a> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        let n = self.at?;
        self.at = n.next.as_deref();
        Some(n.v)
    }
}
impl Drop for List {
    fn drop(&mut self) {
        let mut at = self.head.take();
        while let Some(mut n) = at { at = n.next.take() }
    }
}
// Each round takes from the one and goes on with the other.
pub fn by_turns(a: Option<Box<Node>>, b: Option<Box<Node>>) {
    let (mut a, mut b) = (a, b);
    while let Some(n) = a { a = b; b = n.next; }
}
pub fn sum_fails_cannot_prove_this(a: &Node) -> u32 {
    let (mut at, mut t) = (Some(a), 0u32);
    while let Some(n) = at { t += n.v; at = n.next.as_deref() }
    t
}
"#
    ));
}

#[test]
fn a_loop_down_a_tree_ends() {
    sorted(&format!(
        "{LIST}{}",
        r#"
impl Tree {
    pub fn insert(&mut self, x: u32) {
        let mut at = self;
        loop {
            let side = if x < at.v { &mut at.l } else { &mut at.r };
            match side {
                Some(t) => at = t,
                None => {
                    *side = Some(Box::new(Tree { v: x, l: None, r: None }));
                    return;
                }
            }
        }
    }
    pub fn has(&self, x: u32) -> bool {
        let mut at = Some(self);
        while let Some(t) = at {
            if t.v == x { return true }
            at = if x < t.v { t.l.as_deref() } else { t.r.as_deref() };
        }
        false
    }
    pub fn least(&self) -> u32 {
        let mut t = self;
        while let Some(l) = &t.l { t = l }
        t.v
    }
    pub fn least_but_one_cannot_prove_this(&self) -> u32 {
        let mut t = self;
        while let Some(l) = &t.l { t = l }
        t.v - 1
    }
}
"#
    ));
}

/// What is left does not get less, or can lead back to where it was.
#[test]
fn a_loop_that_need_not_end_is_not_said_to() {
    sorted(&format!(
        "{LIST}{}",
        r#"
pub struct Ring<'a> { v: u32, next: Option<&'a Ring<'a>> }
pub fn round_is_not_known(r: &Ring) -> u32 {
    let (mut n, mut at) = (0u32, Some(r));
    while let Some(x) = at { n = n.wrapping_add(x.v); at = x.next }
    n
}
pub fn owned_is_not_known(r: Ring) -> u32 {
    let (mut n, mut at) = (0u32, r);
    while let Some(x) = at.next { n = n.wrapping_add(x.v); at = Ring { v: 0, next: x.next } }
    n
}
pub fn grows_is_not_known(mut a: Option<Box<Node>>) {
    while let Some(n) = a { a = Some(Box::new(Node { v: 0, next: Some(n) })) }
}
pub fn stays_is_not_known(mut a: Option<Box<Node>>) {
    while let Some(n) = a { a = Some(Box::new(Node { v: 0, next: n.next })) }
}
pub fn to_and_fro_is_not_known(a: &mut Option<Box<Node>>, b: &mut Option<Box<Node>>) {
    let (mut a, mut b) = (a, b);
    while let Some(_) = a { std::mem::swap(&mut a, &mut b); }
}
pub fn over_and_over_is_not_known(a: &mut Option<Box<Node>>) {
    let mut c: Option<Box<Node>> = None;
    loop {
        match c.take() {
            Some(n) => { c = n.next; *a = Some(Box::new(Node { v: 0, next: a.take() })); }
            None => { c = a.take(); if c.is_none() { return } }
        }
    }
}
pub fn drains(a: &mut Option<Box<Node>>) { while let Some(n) = a.take() { *a = n.next } }
pub fn puts_back_is_not_known(a: &mut Option<Box<Node>>) {
    while let Some(n) = a.take() {
        *a = n.next;
        if n.v == 1 { *a = Some(Box::new(Node { v: 1, next: a.take() })) }
    }
}
"#
    ));
}

/// A `&mut` that a loop moves on has been at each of the places where it was led to.
#[test]
fn what_a_loop_wrote_through_a_reference_that_it_moves_is_not_as_it_was() {
    none_is_proved(&format!(
        "{LIST}{}",
        r#"
spec! { ensures: ret }
pub fn first(a: &mut Node) -> bool {
    a.v = 1;
    { let mut at = &mut *a; loop { at.v = 2; match &mut at.next { Some(n) => at = n, None => break } } }
    a.v == 1
}
spec! { requires: a.v == 1, ensures: ret }
pub fn below(a: &mut Tree, x: u32) -> bool {
    let (mut at, mut n) = (&mut *a, 0u32);
    while let Some(t) = if x < n { &mut at.l } else { &mut at.r } { at = t; n = n.wrapping_add(1) }
    at.v = 3;
    a.v != 3
}
spec! { ensures: ret }
pub fn raw(a: &mut Option<Box<Node>>) -> bool {
    let p = a as *mut Option<Box<Node>>;
    let mut at = unsafe { &mut *p };
    while let Some(n) = at { at = &mut n.next }
    let was = unsafe { (*p).is_none() };
    *at = Some(Box::new(Node { v: 1, next: None }));
    unsafe { (*p).is_none() == was }
}
spec! { ensures: ret }
pub fn in_an_array(n: usize) -> bool {
    let mut a = [0u32; 40];
    { let (mut at, mut i) = (&mut a[0], 0); while i < n { if i >= 30 { *at = 1 } at = &mut a[i % 40]; i += 1 } }
    a[31] == 0
}
spec! { ensures: ret == 0 }
pub fn in_a_loop(n: usize) -> i32 {
    let (mut a, mut b, mut c) = (0, 0, 0);
    { let (mut at, mut i) = (&mut a, 0);
      while i < n { *at = 1; if i == 20 { at = &mut b } if i == 37 { at = &mut c } i += 1; } }
    c
}
spec! { ensures: ret == 0 }
pub fn after_it(n: usize) -> i32 {
    let (mut a, mut c) = (0, 0);
    { let (mut at, mut i) = (&mut a, 0); while i < n { if i == 37 { at = &mut c } i += 1; } *at = 1; }
    c
}
spec! { ensures: ret == 0 }
pub fn in_an_option(n: usize) -> i32 {
    let (mut a, mut c) = (0, 0);
    { let (mut at, mut i) = (Some(&mut a), 0);
      while i < n { if i == 37 { at = Some(&mut c) } i += 1; }
      if let Some(x) = at { *x = 1; } }
    c
}
// A tuple does not say itself what is in it.
spec! { ensures: ret == 0 }
pub fn in_a_tuple(n: usize) -> i32 {
    let (mut a, mut c) = (0, 0);
    { let (mut at, mut i) = ((1, Some(&mut a)), 0);
      while i < n { if i == 37 { at = (2, Some(&mut c)) } i += 1; }
      if let Some(x) = at.1 { *x = 1; } }
    c
}
pub struct Holds<'a> { r: &'a mut u32, n: u32 }
spec! { ensures: ret == 2 }
pub fn in_a_struct(n: usize) -> u32 {
    let (mut a, mut c) = (1, 2);
    { let (mut x, mut i) = (Holds { r: &mut a, n: 0 }, 0);
      while i < n { if i == 30 { x = Holds { r: &mut c, n: 1 } } i += 1 }
      *x.r = 5; }
    c
}
spec! { ensures: ret == 0 }
pub fn swapped(n: usize) -> i32 {
    let (mut a, mut c) = (0, 0);
    { let (mut x, mut y, mut i) = (&mut a, &mut c, 0);
      while i < n { if i == 37 { std::mem::swap(&mut x, &mut y) } i += 1; }
      *x = 1; }
    c
}
spec! { ensures: ret == 3 }
pub fn pushed_to(n: usize) -> usize {
    let (mut a, mut c) = (vec![0u32; 3], vec![0u32; 3]);
    { let (mut at, mut i) = (&mut a, 0); while i < n { if i == 37 { at = &mut c } i += 1; } at.push(1); }
    c.len()
}
spec! { ensures: ret == 0 }
pub fn part_of_a_row(n: usize) -> u32 {
    let (mut a, mut c) = ([0u32; 3], [0u32; 3]);
    { let (mut at, mut i) = (&mut a[..], 0); while i < n { if i == 37 { at = &mut c[1..] } i += 1; } at[0] = 1; }
    c[1]
}
spec! { ensures: ret == 2 }
pub fn in_a_loop_within_one(n: usize) -> i32 {
    let (mut a, mut c) = (1, 2);
    { let (mut x, mut i) = (&mut a, 0);
      while i < n { let mut j = 0; while j < n { if j == 37 { x = &mut c } j += 1 } i += 1; }
      *x = 5; }
    c
}
spec! { ensures: ret == 2 }
pub fn in_the_next_loop(n: usize) -> i32 {
    let (mut a, mut c) = (1, 2);
    { let (mut x, mut i) = (&mut a, 0);
      while i < n { if i == 30 { x = &mut c } i += 1 }
      let mut j = 0;
      while j < n { if j == 30 { *x = 5 } j += 1 } }
    c
}
spec! { ensures: ret == 2 }
pub fn through_another(n: usize) -> i32 {
    let (mut a, mut c) = (1, 2);
    { let mut r: &mut i32 = &mut a;
      { let (rr, mut i) = (&mut r, 0); while i < n { if i == 30 { *rr = &mut c; break } i += 1 } }
      *r = 5; }
    c
}
spec! { ensures: ret == 3 }
pub fn boxed(a: Box<[u32]>) -> usize {
    let mut a = a;
    if a.len() != 3 { return 3 }
    { let mut b: Box<[u32]> = Box::new([1]);
      let (mut at, mut spare, mut i) = (&mut a, &mut b, 0);
      while i < 5 { std::mem::swap(&mut at, &mut spare); i += 1 }
      *at = Box::new([1, 2]);
      *spare = Box::new([1, 2]); }
    a.len()
}
"#
    ));
}

/// What no `&mut` of a loop was led to is as it was.
#[test]
fn what_a_loop_did_not_lead_a_reference_to_is_as_it_was() {
    sorted(
        r#"
pub fn another(n: usize) {
    let (mut a, mut b) = ([0u32; 4], 7);
    { let (mut at, mut i) = (&mut a[0], 0); while i < n { *at = 1; at = &mut a[i % 4]; i += 1 } }
    assert!(b == 7);
    b = 1;
    assert!(b == 1);
}
pub fn one_of_them_cannot_prove_this(n: usize) {
    let mut a = [0u32; 4];
    { let (mut at, mut i) = (&mut a[0], 0); while i < n { *at = 1; at = &mut a[i % 4]; i += 1 } }
    assert!(a[0] == 0);
}
"#,
    );
}

/// What was in a box can be moved out of it. The box itself is freed after that, and what was in
/// it is not.
#[test]
fn a_box_that_was_emptied_is_freed_without_what_was_in_it() {
    told_apart(
        r#"
pub struct Chain { v: u32, l: Option<Box<Chain>> }
spec! { ensures: ret == old(t.v) }
pub fn taken_apart(t: Box<Chain>) -> u32 { let Chain { v, l } = *t; drop(l); v }
spec! { ensures: ret == 0 }
pub fn taken_apart_cannot_prove_this(t: Box<Chain>) -> u32 { let Chain { v, l } = *t; drop(l); v }

pub struct Two { a: Box<u32>, b: Box<u32> }
spec! { ensures: ret == old(*t.b) }
pub fn one_is_kept(t: Box<Two>) -> u32 { let x = { let Two { a: _a, b } = *t; b }; *x }

spec! { ensures: true }
pub fn the_box_is_gone_cannot_prove_this(t: Box<u32>) -> u32 {
    let p = Box::into_raw(t);
    let b = unsafe { Box::from_raw(p) };
    let _u = *b;
    drop(b);
    unsafe { *p }
}
spec! { ensures: true }
pub fn what_was_moved_out_is_gone_cannot_prove_this(t: Box<Two>) -> u32 {
    let p = Box::into_raw(t);
    { let b = unsafe { Box::from_raw(p) }; let Two { a, b } = *b; let _x = (a, b); }
    unsafe { *(*p).b }
}
spec! { requires: *t < 5, ensures: ret < 5 }
pub fn both_were_read_before(t: Box<u32>) -> u32 {
    let p = Box::into_raw(t);
    let b = unsafe { Box::from_raw(p) };
    let r = unsafe { *p };
    let u = *b;
    r | u
}
"#,
    );
}
