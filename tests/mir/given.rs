//! What a raw pointer leads to that the function was given, by what `valid(p, n)` says of it.

use crate::support::{none_is_proved, told_apart};

#[test]
fn a_pointer_leads_to_as_many_values_as_are_promised() {
    told_apart(
        r#"
/// requires: valid(p, 1)
/// ensures: ret == *p
pub unsafe fn one(p: *const u32) -> u32 { unsafe { *p } }
/// requires: valid(p, 1)
pub unsafe fn one_cannot_prove_this(p: *const u32) -> u32 { unsafe { *p.add(1) } }

/// requires: valid(p, n) && i < n
/// ensures: ret == *p.add(i)
pub unsafe fn at(p: *const u64, n: usize, i: usize) -> u64 { let _ = n; unsafe { p.add(i).read() } }
/// requires: valid(p, n) && i <= n
pub unsafe fn at_cannot_prove_this(p: *const u64, n: usize, i: usize) -> u64 {
    let _ = n;
    unsafe { p.add(i).read() }
}

/// requires: valid(p, 1)
/// ensures: ret == *p + 1
pub unsafe fn before_cannot_prove_this(p: *const u64) -> u64 { unsafe { *p.sub(1) } }

/// requires: valid(p, 4)
pub unsafe fn wide(p: *const u8) -> u32 { unsafe { p.cast::<u32>().read_unaligned() } }
/// requires: valid(p, 4)
pub unsafe fn wide_cannot_prove_this(p: *const u8) -> u32 { unsafe { p.cast::<u32>().read() } }
/// requires: valid(p, 3)
pub unsafe fn wider_cannot_prove_this(p: *const u8) -> u32 {
    unsafe { p.cast::<u32>().read_unaligned() }
}

/// requires: valid(p, n)
/// ensures: !p.is_null() && n <= isize::MAX as usize / 8
pub unsafe fn promised(p: *const u64, n: usize) { let _ = (p, n); }
/// requires: valid(p, n)
/// ensures: n < isize::MAX as usize / 8
pub unsafe fn promised_cannot_prove_this(p: *const u64, n: usize) { let _ = (p, n); }

/// requires: valid(p.as_ptr(), n) && n > 0
/// ensures: ret == *p.as_ptr()
pub unsafe fn non_null(p: core::ptr::NonNull<u32>, n: usize) -> u32 {
    let _ = n;
    unsafe { p.as_ptr().read() }
}
/// requires: valid(p.as_ptr(), n)
pub unsafe fn non_null_cannot_prove_this(p: core::ptr::NonNull<u32>, n: usize) -> u32 {
    let _ = n;
    unsafe { p.as_ptr().read() }
}
"#,
    );
}

#[test]
fn a_pointer_that_may_be_null_leads_somewhere_if_it_is_not() {
    told_apart(
        r#"
/// requires: p.is_null() || valid(p, 1)
/// ensures: p.is_null() || ret == *p
/// ensures: !p.is_null() || ret == 0
pub unsafe fn or_null(p: *const u32) -> u32 { if p.is_null() { 0 } else { unsafe { *p } } }
/// requires: p.is_null() || valid(p, 1)
pub unsafe fn or_null_cannot_prove_this(p: *const u32) -> u32 { unsafe { *p } }

/// requires: out.is_null() || valid(out, 1)
/// ensures: out.is_null() || *out == x
pub unsafe fn put(out: *mut u32, x: u32) { if !out.is_null() { unsafe { *out = x; } } }
/// requires: out.is_null() || valid(out, 1)
/// ensures: out.is_null() || *out == x
pub unsafe fn put_cannot_prove_this(out: *mut u32, x: u32) {
    if !out.is_null() { unsafe { *out = x & 1; } }
}
"#,
    );
}

#[test]
fn what_is_written_through_a_given_pointer_is_there_afterwards() {
    told_apart(
        r#"
/// requires: valid(p, n)
/// ensures: (0..n).all(|i| *p.add(i) == 0)
pub unsafe fn clear(p: *mut u8, n: usize) {
    let mut i = 0;
    /// invariant: i <= n
    /// invariant: (0..i).all(|k| *p.add(k) == 0)
    while i < n { unsafe { p.add(i).write(0); } i += 1; }
}
/// requires: valid(p, n)
/// ensures: (0..n).all(|i| *p.add(i) == 0)
pub unsafe fn clear_cannot_prove_this(p: *mut u8, n: usize) {
    let mut i = 0;
    /// invariant: i <= n
    /// invariant: (0..i).all(|k| *p.add(k) == 0)
    while i + 1 < n { unsafe { p.add(i).write(0); } i += 1; }
}

/// requires: valid(d, n) && valid(s, n)
/// ensures: (0..n).all(|i| *d.add(i) == *s.add(i))
/// ensures: (0..n).all(|i| *s.add(i) == old(*s.add(i)))
pub unsafe fn copy(d: *mut u8, s: *const u8, n: usize) {
    unsafe { core::ptr::copy_nonoverlapping(s, d, n) }
}
/// requires: valid(d, n) && valid(s, n)
/// ensures: (0..n).all(|i| *d.add(i) == old(*d.add(i)))
pub unsafe fn copy_cannot_prove_this(d: *mut u8, s: *const u8, n: usize) {
    unsafe { core::ptr::copy_nonoverlapping(s, d, n) }
}

/// requires: valid(a, 1) && valid(b, 1)
/// ensures: *a == old(*b) && *b == old(*a)
pub unsafe fn swap(a: *mut i32, b: *mut i32) { unsafe { let t = *a; *a = *b; *b = t; } }
/// requires: valid(a, 1) && valid(b, 1)
/// ensures: *a == old(*b) && *b == old(*a)
pub unsafe fn swap_cannot_prove_this(a: *mut i32, b: *mut i32) { unsafe { *a = *b; *b = *a; } }

/// requires: valid(p, 1) && *x == 5
/// ensures: *x == 5 && *p == 7
pub unsafe fn others(p: *mut u32, x: &mut u32) { let _ = x; unsafe { *p = 7; } }

/// requires: valid(p, n)
/// ensures: ret.len() == n
/// ensures: (0..n).all(|i| ret[i] == *p.add(i))
pub unsafe fn slice<'a>(p: *const u32, n: usize) -> &'a [u32] {
    unsafe { core::slice::from_raw_parts(p, n) }
}
/// requires: valid(p, n) && n < 1000
pub unsafe fn slice_cannot_prove_this<'a>(p: *const u32, n: usize) -> &'a [u32] {
    unsafe { core::slice::from_raw_parts(p, n + 1) }
}
"#,
    );
}

#[test]
fn two_pointers_can_be_at_both_ends() {
    told_apart(
        r#"
/// requires: valid(start, end.offset_from(start) as usize) && start < end
/// ensures: ret == *start
pub unsafe fn front(start: *const u8, end: *const u8) -> u8 { let _ = end; unsafe { *start } }
/// requires: valid(start, end.offset_from(start) as usize)
pub unsafe fn front_cannot_prove_this(start: *const u8, end: *const u8) -> u8 {
    let _ = end;
    unsafe { *start }
}

/// requires: valid(p, n) && end == p.add(n) && n > 0
/// ensures: ret == *p.add(n - 1)
pub unsafe fn last(p: *const u16, end: *const u16, n: usize) -> u16 {
    let _ = (p, n);
    unsafe { *end.sub(1) }
}
/// requires: valid(p, n) && end == p.add(n) && n > 0
pub unsafe fn last_cannot_prove_this(p: *const u16, end: *const u16, n: usize) -> u16 {
    let _ = (p, n);
    unsafe { *end }
}

/// requires: valid(start, end.offset_from(start) as usize) && end.offset_from(start) < 1000
/// ensures: ret == end.offset_from(start) as u32
pub unsafe fn count(start: *const u8, end: *const u8) -> u32 {
    let mut p = start;
    let mut n = 0;
    /// invariant: p <= end && start <= p && n == p.offset_from(start) as u32
    while p < end { unsafe { p = p.add(1); } n += 1; }
    n
}
/// requires: valid(start, end.offset_from(start) as usize) && end.offset_from(start) < 1000
/// ensures: ret < end.offset_from(start) as u32
pub unsafe fn count_cannot_prove_this(start: *const u8, end: *const u8) -> u32 {
    let mut p = start;
    let mut n = 0;
    /// invariant: p <= end && start <= p && n == p.offset_from(start) as u32
    while p < end { unsafe { p = p.add(1); } n += 1; }
    n
}

pub struct Bytes { start: *const u8, end: *const u8 }
impl Bytes {
    /// requires: valid(self.start, self.end.offset_from(self.start) as usize)
    /// ensures: ret as isize == self.end.offset_from(self.start)
    pub fn len(&self) -> usize { self.end as usize - self.start as usize }
    /// requires: valid(self.start, self.end.offset_from(self.start) as usize)
    /// ensures: ret > 0
    pub fn len_cannot_prove_this(&self) -> usize { self.end as usize - self.start as usize }

    /// requires: valid(self.start, self.end.offset_from(self.start) as usize)
    /// ensures: old(self.start) == self.start || ret == Some(*old(self.start))
    pub fn next(&mut self) -> Option<u8> {
        if self.start < self.end {
            let b = unsafe { *self.start };
            self.start = unsafe { self.start.add(1) };
            Some(b)
        } else {
            None
        }
    }
    /// requires: valid(self.start, self.end.offset_from(self.start) as usize)
    pub fn next_cannot_prove_this(&mut self) -> u8 {
        let b = unsafe { *self.start };
        self.start = unsafe { self.start.add(1) };
        b
    }
}
"#,
    );
}

#[test]
fn a_caller_has_what_it_gives() {
    told_apart(
        r#"
/// requires: valid(p, n) && n < 1000
/// ensures: ret <= 255 * n as u32
pub unsafe fn sum(p: *const u8, n: usize) -> u32 {
    let mut s = 0u32;
    let mut i = 0;
    /// invariant: i <= n && s <= 255 * i as u32
    while i < n { s += unsafe { *p.add(i) } as u32; i += 1; }
    s
}
/// requires: xs.len() < 1000
/// ensures: ret <= 255 * xs.len() as u32
pub fn total(xs: &[u8]) -> u32 { unsafe { sum(xs.as_ptr(), xs.len()) } }
/// requires: xs.len() < 999
pub fn total_cannot_prove_this(xs: &[u8]) -> u32 { unsafe { sum(xs.as_ptr(), xs.len() + 1) } }
"#,
    );
}

/// Two `*const` can be the same, and so can two `*mut` where nothing is.
#[test]
fn only_what_may_be_written_is_alone() {
    told_apart(
        r#"
/// requires: valid(p, 1) && valid(q, 1)
/// ensures: !ret
pub unsafe fn apart(p: *mut u32, q: *mut u32) -> bool { p == q }
/// requires: valid(p, 1) && valid(q, 1)
/// ensures: !ret
pub unsafe fn same_cannot_prove_this(p: *const u32, q: *const u32) -> bool { p == q }
/// requires: valid(p, n) && valid(q, n)
/// ensures: !ret
pub unsafe fn empty_cannot_prove_this(p: *mut u32, q: *mut u32, n: usize) -> bool {
    let _ = n;
    p == q
}
/// requires: valid(p, 1) && valid(q, 1)
/// ensures: !ret
pub unsafe fn beside_cannot_prove_this(p: *mut u32, q: *mut u32) -> bool {
    unsafe { p.add(1) == q }
}
"#,
    );
}

/// What a clause does not say is not made up.
#[test]
fn what_nobody_said_of_a_pointer_is_not_known() {
    none_is_proved(
        r#"
pub unsafe fn nothing(p: *const u32) -> u32 { unsafe { *p } }
/// requires: !p.is_null()
pub unsafe fn not_null(p: *const u32) -> u32 { unsafe { *p } }
/// requires: valid(p, 1)
pub unsafe fn another(p: *const u32, q: *const u32) -> u32 { unsafe { *p + *q } }
/// requires: valid(p, 1)
/// ensures: ret == *p
pub unsafe fn aliased(p: *const u32, q: *mut u32) -> u32 { unsafe { let x = *p; *q = 1; x } }
/// requires: valid(p, 1)
pub unsafe fn written(p: *const u32) { unsafe { *p.cast_mut() = 1 } }
/// requires: valid(p, 1) && valid(q, 1)
pub unsafe fn moved(p: *const Box<u32>, q: *const Box<u32>) {
    unsafe { drop(p.read()); drop(q.read()); }
}
/// requires: valid(p, 1)
pub unsafe fn freed(p: *mut u32) { unsafe { drop(Box::from_raw(p)) } }
/// requires: valid(p, usize::MAX)
pub unsafe fn too_many(p: *const u64) -> u64 { unsafe { *p.add(5) } }
/// requires: valid(p, 1)
pub unsafe fn unsized_(p: *const [u8]) -> usize { unsafe { (&*p).len() } }
/// ensures: valid(p, 1)
pub unsafe fn promised(p: *const u8) { let _ = p; }
"#,
    );
    // A function of the crate with this name is the one that is meant.
    none_is_proved(
        r#"
pub fn valid(p: *const u32, n: usize) -> bool { !p.is_null() && n == 1 }
/// requires: valid(p, 1)
pub unsafe fn own(p: *const u32) -> u32 { unsafe { *p } }
/// requires: valid(p, 1)
pub unsafe fn other(p: *const u32) -> u32 { unsafe { *p + 0 } }
"#,
    );
}
