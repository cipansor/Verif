//! Arrays as long as a const parameter says, and the methods that move elements about.

use crate::random::{self, Program};
use crate::support::{none_is_proved, told_apart};
use std::fmt::Write;

/// Every place of the table is looked at, and what was written over it before and after.
#[test]
fn a_table_is_looked_up() {
    told_apart(
        r#"
const T: [u8; 13] = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9];
fn by_hand(i: usize) -> u8 {
    match i { 0 | 9 => 3, 1 | 3 => 1, 2 => 4, 4 | 8 | 10 => 5, 5 | 12 => 9, 6 => 2, 7 => 6, _ => 8 }
}
spec! { requires: i < 13, ensures: ret }
pub fn read(i: usize) -> bool { T[i] == by_hand(i) }
spec! { requires: i < 13, ensures: !ret }
pub fn read_cannot_prove_this(i: usize) -> bool { T[i] == by_hand(i) }

spec! { requires: i < 13 && j < 13, ensures: ret == if i == j { x } else if i == 7 { 77 } else { T[i] } }
pub fn written(i: usize, j: usize, x: u8) -> u8 { let mut t = T; t[7] = 76; t[7] = 77; t[j] = x; t[i] }
spec! { requires: i < 13 && j < 13, ensures: ret == if i == j { x } else { T[i] } }
pub fn written_cannot_prove_this(i: usize, j: usize, x: u8) -> u8 { let mut t = T; t[7] = 77; t[j] = x; t[i] }

spec! { requires: i < 13 && j < 13, ensures: ret == if i == 7 { 77 } else if i == j { x } else { T[i] } }
pub fn written_first(i: usize, j: usize, x: u8) -> u8 { let mut t = T; t[j] = x; t[7] = 77; t[i] }
spec! { requires: i < 13 && j < 13, ensures: ret == if i == j { x } else if i == 7 { 77 } else { T[i] } }
pub fn written_first_cannot_prove_this(i: usize, j: usize, x: u8) -> u8 { let mut t = T; t[j] = x; t[7] = 77; t[i] }

spec! { requires: s.len() == 20 && i < 20, ensures: ret == if i >= 4 && i < 14 { 1 } else { old(s[i]) } }
pub fn over_an_input(s: &mut [u8], i: usize) -> u8 {
    s[4] = 1; s[5] = 1; s[6] = 1; s[7] = 1; s[8] = 1; s[9] = 1; s[10] = 1; s[11] = 1; s[12] = 1; s[13] = 1;
    s[i]
}
spec! { requires: s.len() == 20 && i < 20, ensures: ret == if i >= 4 && i < 15 { 1 } else { old(s[i]) } }
pub fn over_an_input_cannot_prove_this(s: &mut [u8], i: usize) -> u8 {
    s[4] = 1; s[5] = 1; s[6] = 1; s[7] = 1; s[8] = 1; s[9] = 1; s[10] = 1; s[11] = 1; s[12] = 1; s[13] = 1;
    s[i]
}
"#,
    );
}

#[test]
fn an_array_is_as_long_as_its_parameter() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret == N }
pub fn length<const N: usize>(a: &[u8; N]) -> usize { a.len() }

spec! { requires: true, ensures: ret == M }
pub fn length_cannot_prove_this<const N: usize, const M: usize>(a: &[u8; N], _b: &[u8; M]) -> usize { a.len() }

spec! { requires: i < N, ensures: ret == a[i] }
pub fn element<const N: usize>(a: [u8; N], i: usize) -> u8 { a[i] }

spec! { requires: i <= N, ensures: true }
pub fn element_cannot_prove_this<const N: usize>(a: [u8; N], i: usize) -> u8 { a[i] }

spec! { requires: N > 2, ensures: ret.len() == N && ret[2] == 7 && ret.iter().all(|x| *x == 7) }
pub fn repeated<const N: usize>() -> [u8; N] { [7; N] }

spec! { requires: true, ensures: ret.iter().all(|x| *x == 8) }
pub fn repeated_cannot_prove_this<const N: usize>() -> [u8; N] { [7; N] }

spec! { requires: true, ensures: ret == (a == b) }
pub fn equal<const N: usize>(a: [u16; N], b: [u16; N]) -> bool { a == b }

spec! { requires: true, ensures: ret == 4 * N }
pub fn bytes<const N: usize>(_a: &[u32; N]) -> usize { core::mem::size_of::<[u32; N]>() }

spec! { requires: true, ensures: ret != 40 }
pub fn bytes_cannot_prove_this<const N: usize>(_a: &[u32; N]) -> usize { core::mem::size_of::<[u32; N]>() }

spec! { requires: true, ensures: match ret { Some(a) => s.len() == N, None => s.len() != N } }
pub fn whole<const N: usize>(s: &[u8]) -> Option<[u8; N]> { <[u8; N]>::try_from(s).ok() }

spec! { requires: true, ensures: ret.is_some() == (s.len() >= N) }
pub fn whole_cannot_prove_this<const N: usize>(s: &[u8]) -> Option<[u8; N]> { <[u8; N]>::try_from(s).ok() }
"#,
    );
}

#[test]
fn a_struct_holds_an_array_of_its_parameter() {
    told_apart(
        r#"
pub struct Stack<const CAP: usize> { items: [u32; CAP], pub len: usize }
impl<const CAP: usize> Stack<CAP> {
    spec! { requires: true, ensures: ret.len == 0 }
    pub fn new() -> Self { Stack { items: [0; CAP], len: 0 } }

    spec! {
        requires: self.len < CAP,
        ensures: self.len == old(self.len) + 1,
        ensures: self.items[self.len - 1] == x,
        ensures: self.len == 1 || self.items[0] == old(self.items[0]),
    }
    pub fn push(&mut self, x: u32) { self.items[self.len] = x; self.len += 1; }

    spec! { requires: self.len <= CAP, ensures: true }
    pub fn push_cannot_prove_this(&mut self, x: u32) { self.items[self.len] = x; self.len += 1; }

    spec! {
        requires: self.len <= CAP,
        ensures: self.len <= CAP,
        ensures: if old(self.len) == 0 { ret.is_none() } else { ret == Some(self.items[self.len]) }
    }
    pub fn pop(&mut self) -> Option<u32> {
        if self.len == 0 { return None; }
        self.len -= 1;
        Some(self.items[self.len])
    }

    spec! { requires: true, ensures: ret == CAP - self.len }
    pub fn left_cannot_prove_this(&self) -> usize { CAP - self.len }

    spec! { requires: self.len <= CAP, ensures: ret == CAP - self.len }
    pub fn left(&self) -> usize { self.items.len() - self.len }
}

spec! { requires: N > 0, ensures: ret == 5 }
pub fn through<const N: usize>() -> u32 {
    let mut s = Stack::<N>::new();
    s.push(5);
    s.pop().unwrap()
}

spec! { requires: true, ensures: ret == 5 }
pub fn through_cannot_prove_this<const N: usize>() -> u32 {
    let mut s = Stack::<N>::new();
    s.push(5);
    s.pop().unwrap()
}
"#,
    );
}

/// The two lengths have names that are the same, and are not the same number.
#[test]
fn a_parameter_of_a_callee_is_not_the_one_of_its_name_here() {
    told_apart(
        r#"
fn inner<const N: usize>(a: &[u8; N]) -> usize { N + a.len() }

spec! { requires: M < 100, ensures: ret == 2 * M + 8 }
pub fn outer<const M: usize, const N: usize>(a: &[u8; M], b: &[u8; 4], _c: &[u8; N]) -> usize {
    inner(a) + inner(b)
}

spec! { requires: M < 100 && N < 100, ensures: ret == 2 * N + 8 }
pub fn outer_cannot_prove_this<const M: usize, const N: usize>(a: &[u8; M], b: &[u8; 4], _c: &[u8; N]) -> usize {
    inner(a) + inner(b)
}
"#,
    );
    // Neither the length that a type leaves out nor a constant is what the function calls so.
    none_is_proved(
        r#"
pub const fn made() -> usize { 3 * 5 }
pub const CAP: usize = made();
pub struct Default8<const CAP: usize = 8> { pub a: [u8; CAP] }
pub struct Holds { pub inner: Default8, pub other: [u8; CAP] }

spec! { requires: true, ensures: ret }
pub fn left_out<const CAP: usize>(x: &Holds) -> bool { x.inner.a.len() == CAP }

spec! { requires: true, ensures: ret }
pub fn constant<const CAP: usize>(x: &Holds) -> bool { x.other.len() == CAP }
"#,
    );
}

/// `f::<{ usize::MAX }>(None)` is a call that compiles, whatever arrays the type names.
#[test]
fn a_length_is_bounded_only_where_there_is_such_an_array() {
    told_apart(
        r#"
use std::marker::PhantomData;
spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn there<const N: usize>(_a: &[u8; N]) -> usize { N }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn wide<const N: usize>(_a: [u32; N]) -> usize { N * 4 }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn wider_cannot_prove_this<const N: usize>(_a: [u32; N]) -> usize { N * 5 }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn of_nothing_cannot_prove_this<const N: usize>(_a: &[(); N]) -> usize { N }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn by_value<const N: usize>(a: Option<[u8; N]>) -> usize { match a { Some(a) => a.len(), None => N } }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn found<const N: usize>(a: Option<&[u8; N]>) -> usize { match a { Some(a) => a.len(), None => 0 } }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn none_cannot_prove_this<const N: usize>(a: Option<&[u8; N]>) -> usize { match a { Some(a) => a.len(), None => N } }

spec! { requires: true, ensures: if a.is_some() { a.unwrap().len() == N } else { ret <= isize::MAX as usize } }
pub fn said_of_one_cannot_prove_this<const N: usize>(a: Option<&[u8; N]>) -> usize { N }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn named_cannot_prove_this<const N: usize>(_a: PhantomData<[u8; N]>) -> usize { N }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn vec_cannot_prove_this<const N: usize>(a: &Vec<[u8; N]>) -> usize { if a.is_empty() { N } else { 0 } }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn slice_cannot_prove_this<const N: usize>(_a: &[[u8; N]]) -> usize { N }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn raw_cannot_prove_this<const N: usize>(_a: *const [u8; N]) -> usize { N }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn made<const N: usize>(b: bool) -> usize { if b { let a = [0u8; N]; a.len() } else { 0 } }

spec! { requires: true, ensures: ret <= isize::MAX as usize }
pub fn not_made_cannot_prove_this<const N: usize>(b: bool) -> usize { if b { let a = [0u8; N]; a.len() } else { N } }

spec! { requires: true, ensures: ret.1 <= isize::MAX as usize }
pub fn returned<const N: usize>() -> ([u8; N], usize) { ([0; N], N) }

spec! { requires: true, ensures: ret.1 <= isize::MAX as usize }
pub fn returned_cannot_prove_this<const N: usize>() -> (Option<&'static [u8; N]>, usize) { (None, N) }
"#,
    );
}

#[test]
fn a_chunk_of_a_slice_is_an_array_of_it() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret.is_some() == (s.len() >= N) }
pub fn chunk<const N: usize>(s: &[u8]) -> Option<&[u8; N]> { s.first_chunk::<N>() }

spec! { requires: true, ensures: ret.is_some() == (s.len() > N) }
pub fn chunk_cannot_prove_this<const N: usize>(s: &[u8]) -> Option<&[u8; N]> { s.first_chunk::<N>() }

spec! { requires: true, ensures: ret == if s.len() >= 4 { s[s.len() - 4] } else { 0 } }
pub fn last(s: &[u8]) -> u8 { match s.last_chunk::<4>() { Some(c) => c[0], None => 0 } }

spec! { requires: true, ensures: ret == if s.len() >= 4 { s[s.len() - 1] } else { 0 } }
pub fn last_cannot_prove_this(s: &[u8]) -> u8 { match s.last_chunk::<4>() { Some(c) => c[0], None => 0 } }

spec! { requires: true, ensures: ret == if s.len() >= 4 { s.len() - 4 } else { 0 } }
pub fn rest(s: &[u8]) -> usize { match s.split_first_chunk::<4>() { Some((_, r)) => r.len(), None => 0 } }

spec! { requires: s.len() >= 6, ensures: ret == (s[s.len() - 4], s.len() - 4) }
pub fn rest_in_front(s: &[u8]) -> (u8, usize) {
    match s.split_last_chunk::<4>() { Some((r, c)) => (c[0], r.len()), None => (0, 0) }
}

spec! { requires: true, ensures: ret.is_some() == (k <= s.len()) }
pub fn checked(s: &[u8], k: usize) -> Option<(&[u8], &[u8])> { s.split_at_checked(k) }

spec! { requires: true, ensures: ret.is_some() }
pub fn checked_cannot_prove_this(s: &[u8], k: usize) -> Option<(&[u8], &[u8])> { s.split_at_checked(k) }
"#,
    );
}

#[test]
fn elements_that_are_moved_about_are_where_rust_puts_them() {
    told_apart(
        r#"
spec! { requires: x.len() > 2, ensures: x[0] == old(x[x.len() - 1]) && x[1] == old(x[x.len() - 2]) }
pub fn turned(x: &mut [u8]) { x.reverse(); }

spec! { requires: x.len() > 2, ensures: x[0] == old(x[x.len() - 2]) }
pub fn turned_cannot_prove_this(x: &mut [u8]) { x.reverse(); }

spec! { requires: true, ensures: ret == [3, 2, 9] }
pub fn turned_and_written() -> [u8; 3] { let mut a = [1, 2, 3]; a.reverse(); a[2] = 9; a }

spec! { requires: k < x.len(), ensures: x[0] == old(x[k]) }
pub fn rotated(x: &mut [u8], k: usize) { x.rotate_left(k); }

spec! { requires: true, ensures: true }
pub fn rotated_cannot_prove_this(x: &mut [u8], k: usize) { x.rotate_left(k); }

spec! { requires: k < x.len(), ensures: x[k] == old(x[0]) }
pub fn rotated_back(x: &mut [u8], k: usize) { x.rotate_right(k); }

spec! { requires: x.len() >= 8 && d <= 4, ensures: x[d] == old(x[4]) }
pub fn within(x: &mut [u8], d: usize) { x.copy_within(4..8, d); }

spec! { requires: x.len() >= 8 && d <= 5, ensures: true }
pub fn within_cannot_prove_this(x: &mut [u8], d: usize) { x.copy_within(4..8, d); }

spec! { requires: x.len() == y.len() && k < x.len(), ensures: x[k] == old(y[k]) && y[k] == old(x[k]) }
pub fn exchanged(x: &mut [u8], y: &mut [u8], k: usize) { x.swap_with_slice(y); }

spec! { requires: x.len() > 0, ensures: true }
pub fn exchanged_cannot_prove_this(x: &mut [u8], y: &mut [u8]) { x.swap_with_slice(y); }
"#,
    );
}

#[test]
fn an_array_is_made_of_what_a_closure_returns() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret == [2, 3] }
pub fn mapped() -> [u16; 2] { [1u8, 2].map(|x| x as u16 + 1) }

spec! { requires: i < N, ensures: ret.len() == N && ret[i] == a[i] as u16 + 1 }
pub fn each_mapped<const N: usize>(a: [u8; N], i: usize) -> [u16; N] { a.map(|x| x as u16 + 1) }

spec! { requires: true, ensures: ret.len() == N }
pub fn each_mapped_cannot_prove_this<const N: usize>(a: [u8; N]) -> [u8; N] { a.map(|x| x + 1) }

spec! { requires: true, ensures: ret == [0, 2, 4] }
pub fn made() -> [usize; 3] { std::array::from_fn(|i| i * 2) }

spec! { requires: true, ensures: ret == [0, 2, 5] }
pub fn made_cannot_prove_this() -> [usize; 3] { std::array::from_fn(|i| i * 2) }

spec! { requires: N > 5, ensures: ret.len() == N && ret[5] == 6 }
pub fn each_made<const N: usize>() -> [usize; N] { core::array::from_fn(|i| i + 1) }

spec! { requires: true, ensures: *ret[1] == a[1] }
pub fn borrowed(a: &[u8; 3]) -> [&u8; 3] { a.each_ref() }

spec! { requires: true, ensures: *ret[1] == a[2] }
pub fn borrowed_cannot_prove_this(a: &[u8; 3]) -> [&u8; 3] { a.each_ref() }
"#,
    );
}

/// Programs that cut an array of six and move its elements about.
struct Writer {
    seed: u64,
    out: String,
}

impl Writer {
    fn roll(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.seed >> 33) % n as u64) as usize
    }

    /// A number up to `most`, which depends on the input or not.
    fn upto(&mut self, most: &str) -> String {
        let k = self.roll(5);
        match self.roll(5) {
            0 => format!("(a as usize).min({most})"),
            1 => format!("(b as usize + {}).min({most})", k),
            2 => format!("(a as usize * b as usize) % ({most} + 1)"),
            3 => format!("({most} - (b as usize).min({most}))"),
            // Now and then too much.
            _ => format!("{k}usize"),
        }
    }

    /// The whole array, or a part of it that depends on the input.
    fn slice(&mut self) -> String {
        let (i, j) = (self.upto("6"), self.upto("6"));
        match self.roll(6) {
            0 => "x[..]".into(),
            1 => format!("x[{i}..]"),
            2 => format!("x[..{j}]"),
            3 => format!("x[{i}.min({j})..{i}.max({j})]"),
            4 => "x[1..]".to_string(),
            _ => "x[..5]".to_string(),
        }
    }

    fn statement(&mut self) {
        let s = self.slice();
        let k = self.upto("s.len()");
        let line = match self.roll(16) {
            0 | 1 => "s.reverse();".into(),
            2 => format!("s.rotate_left({k});"),
            3 => format!("s.rotate_right({k});"),
            4 | 5 => {
                let to = self.upto("s.len()");
                format!("let k = {k}; let n = {to}; s.copy_within(k.min(n)..k.max(n), k.min(n) / 2);")
            }
            6 => format!("let k = {k}; s.copy_within(k.., 0);"),
            7 => "let m = s.len() / 2; let (p, q) = s.split_at_mut(m); let n = q.len(); q[..m].swap_with_slice(&mut p[..]); if n > m { q[n - 1] ^= 9; }".into(),
            8 => "if let Some(c) = s.first_chunk_mut::<3>() { c.reverse(); c[0] = c[0].wrapping_add(1); }".into(),
            9 => "if let Some((c, r)) = s.split_first_chunk_mut::<2>() { c[1] ^= r.len() as u8; r.reverse(); }".into(),
            10 => "if let Some((r, c)) = s.split_last_chunk_mut::<2>() { c.swap(0, 1); if let Some(y) = r.first_mut() { *y = c[0]; } }".into(),
            11 => format!("if let Some((p, q)) = s.split_at_mut_checked({k} + 1) {{ p.reverse(); q.fill(a); }}"),
            12 => format!("let k = {k}; if k < s.len() {{ s[k] = b.wrapping_mul(7); }}"),
            13 => "x = x.map(|v| v.wrapping_mul(3) ^ a);".into(),
            14 => "let y = x; x = std::array::from_fn(|i| y[(i + b as usize) % 6].wrapping_add(i as u8));".into(),
            _ => "let y = x.each_ref(); let t = *y[a as usize]; x[5] = t;".into(),
        };
        let _ = match line.contains("s.") {
            true => writeln!(self.out, "    {{ let s = &mut {s}; {line} }}"),
            false => writeln!(self.out, "    {{ {line} }}"),
        };
    }

    fn program(seed: u64) -> Program {
        let mut w = Writer { seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15), out: String::new() };
        (0..5).for_each(|_| _ = w.roll(2));
        w.out += "    let mut x = [a, 20, b.wrapping_mul(50), 40, a ^ b, 60u8];\n";
        let n = 2 + w.roll(4);
        (0..n).for_each(|_| w.statement());
        w.out += "    let h = x[0] ^ x[1].rotate_left(1) ^ x[2].rotate_left(2);\n";
        w.out += "    h ^ x[3].rotate_left(3) ^ x[4].rotate_left(4) ^ x[5].rotate_left(5)\n";
        Program { text: w.out, loops: 0, outside: false }
    }
}

#[test]
fn random_moves_of_elements_are_what_rust_does() {
    random::sweep("arrays", 150, Writer::program);
}
