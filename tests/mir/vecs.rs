//! What several elements are looked for, taken out, put in and made into something else with.

use crate::random::{self, Program};
use crate::support::{none_is_proved, told_apart};
use std::fmt::Write;

/// Which of several equal ones is found is not said.
#[test]
fn a_search_finds_what_is_there_in_a_sorted_slice() {
    told_apart(
        r#"
spec! { requires: a.is_sorted(), ensures: ret.is_ok() == a.contains(&x) }
pub fn there(a: &[u32], x: u32) -> Result<usize, usize> { a.binary_search(&x) }

spec! { requires: a.is_sorted(), ensures: match ret { Ok(i) => i < a.len() && a[i] == x, Err(i) => i <= a.len() && (i == a.len() || a[i] > x) && (i == 0 || a[i - 1] < x) } }
pub fn at(a: &[u32], x: u32) -> Result<usize, usize> { a.binary_search(&x) }

spec! { requires: a.is_sorted(), ensures: match ret { Ok(i) => i == 0 || a[i - 1] < x, Err(i) => true } }
pub fn at_first_cannot_prove_this(a: &[u32], x: u32) -> Result<usize, usize> { a.binary_search(&x) }

spec! { requires: a.is_sorted(), ensures: ret <= a.len() && (0..ret).all(|k| a[k] < x) && (ret..a.len()).all(|k| a[k] >= x) }
pub fn first(a: &[u32], x: u32) -> usize { a.partition_point(|y| *y < x) }

spec! { requires: a.is_sorted(), ensures: match ret { Ok(i) => i < a.len() && a[i] == x, Err(i) => i <= a.len() } }
pub fn by(a: &[u32], x: u32) -> Result<usize, usize> { a.binary_search_by(|y| y.cmp(&x)) }

spec! { requires: a.windows(2).all(|w| w[0] >= w[1]), ensures: match ret { Ok(i) => i < a.len() && a[i] == x, Err(i) => i <= a.len() } }
pub fn by_rev(a: &[u32], x: u32) -> Result<usize, usize> { a.binary_search_by(|y| x.cmp(y)) }

spec! { requires: a.windows(2).all(|w| w[0].0 <= w[1].0), ensures: match ret { Some(v) => a.contains(&(k, v)), None => a.iter().all(|e| e.0 != k) } }
pub fn map(a: &[(u32, u32)], k: u32) -> Option<u32> { a.binary_search_by_key(&k, |e| e.0).ok().map(|i| a[i].1) }

spec! { requires: a.is_sorted() && a.len() < 1000, ensures: a.is_sorted() }
pub fn insert(a: &mut Vec<u32>, x: u32) { let i = match a.binary_search(&x) { Ok(i) | Err(i) => i }; a.insert(i, x); }

spec! { requires: a.is_sorted() && a.len() < 1000, ensures: a.is_sorted() }
pub fn insert_cannot_prove_this(a: &mut Vec<u32>, x: u32) { let i = match a.binary_search(&x) { Ok(i) => i, Err(_) => 0 }; a.insert(i, x); }
"#,
    );
}

/// Of a slice that is not in the order that is relied on the library says nothing.
#[test]
fn a_search_of_an_unsorted_slice_finds_nothing() {
    none_is_proved(
        r#"
spec! { requires: true, ensures: ret.is_ok() == a.contains(&x) }
pub fn there(a: &[u32], x: u32) -> Result<usize, usize> { a.binary_search(&x) }
spec! { requires: true, ensures: ret <= a.len() }
pub fn first(a: &[u32], x: u32) -> usize { a.partition_point(|y| *y < x) }
spec! { requires: a.is_sorted(), ensures: match ret { Ok(i) => i < a.len() && a[i] == x, Err(i) => i <= a.len() } }
pub fn by_rev(a: &[u32], x: u32) -> Result<usize, usize> { a.binary_search_by(|y| x.cmp(y)) }
spec! { requires: true, ensures: ret <= a.len() }
pub fn nowhere(a: &[u32], x: u32) -> usize { a.partition_point(|y| *y < x) }
spec! { requires: a.is_sorted(), ensures: true }
pub fn panics(a: &[u32]) -> usize { a.partition_point(|y| 10 / *y > 1) }
spec! { requires: a.is_sorted(), ensures: ret == a.contains(&x) }
pub fn not_an_order(a: &[u32], x: u32) -> bool { a.binary_search_by(|y| y.cmp(&x).reverse()).is_ok() }
"#,
    );
}

/// What goes wrong whatever such a search returns is still found, and so is what never does.
#[test]
fn a_search_of_an_unsorted_slice_can_return_anything() {
    told_apart(
        r#"
spec! { requires: true, ensures: true }
pub fn asked(a: &[u32], x: u32) -> bool { a.binary_search(&x).is_ok() }

spec! { requires: true, ensures: true }
pub fn looked_up(a: &[u32], x: u32) -> u32 {
    match a.binary_search(&x) { Ok(i) => a.get(i).copied().unwrap_or(0), Err(_) => 0 }
}

spec! { requires: true, ensures: true }
pub fn past_the_end_cannot_prove_this(a: &[u32], x: u32) -> u32 {
    match a.binary_search(&x) { Ok(i) => a[i], Err(i) => a[i] }
}

spec! { requires: true, ensures: true }
pub fn elsewhere_cannot_prove_this(a: &[u32], x: u32) -> usize { a.binary_search(&x).unwrap_or(0) / x as usize }
"#,
    );
}

#[test]
fn a_vec_is_what_is_left_after_taking_some_out() {
    told_apart(
        r#"
spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 && ret == old(v[1]) as u32 + old(v[2]) as u32 && v[1] == old(v[3]) && v[0] == old(v[0]) }
pub fn drained(v: &mut Vec<u8>) -> u32 { let mut n = 0; for x in v.drain(1..3) { n += x as u32; } n }

spec! { requires: v.len() >= 5, ensures: v[1] == old(v[2]) }
pub fn drained_cannot_prove_this(v: &mut Vec<u8>) { v.drain(1..3); }

spec! { requires: true, ensures: true }
pub fn drained2_cannot_prove_this(v: &mut Vec<u8>, a: usize, b: usize) { v.drain(a..b); }

spec! { requires: true, ensures: v.is_empty() && ret.len() == old(v.len()) }
pub fn drained_all(v: &mut Vec<u8>) -> Vec<u8> { v.drain(..).collect() }

spec! { requires: v.len() > 3, ensures: v.len() == 3 && ret.len() == old(v.len()) - 3 && ret[0] == old(v[3]) }
pub fn off(v: &mut Vec<u8>) -> Vec<u8> { v.split_off(3) }

spec! { requires: v.len() > 2, ensures: true }
pub fn off_cannot_prove_this(v: &mut Vec<u8>) -> Vec<u8> { v.split_off(4) }

spec! { requires: n < 1000, ensures: v.len() == n && (n <= old(v.len()) || v[n - 1] == 7) && (n == 0 || old(v.len()) == 0 || v[0] == old(v[0])) }
pub fn sized(v: &mut Vec<u8>, n: usize) { v.resize(n, 7); }

spec! { requires: n < 1000, ensures: n == 0 || v[n - 1] == 7 }
pub fn sized_cannot_prove_this(v: &mut Vec<u8>, n: usize) { v.resize(n, 7); }
"#,
    );
}

#[test]
fn a_vec_gets_all_of_another() {
    told_apart(
        r#"
spec! { requires: v.len() > 0 && w.len() > 0, ensures: v.len() == old(v.len()) + old(w.len()) && w.is_empty() && v[old(v.len())] == old(w[0]) }
pub fn app(v: &mut Vec<u8>, w: &mut Vec<u8>) { v.append(w); }

spec! { requires: v.len() > 0 && w.len() > 0, ensures: v[0] == old(w[0]) }
pub fn app_cannot_prove_this(v: &mut Vec<u8>, w: &mut Vec<u8>) { v.append(w); }

spec! { requires: n < 1000 && v.len() < 1000, ensures: v.len() == old(v.len()) + n && (n == 0 || v[v.len() - 1] == n - 1) }
pub fn ext(v: &mut Vec<usize>, n: usize) { v.extend(0..n); }

spec! { requires: true, ensures: v.len() == old(v.len()) + n }
pub fn ext_cannot_prove_this(v: &mut Vec<usize>, n: usize) { v.extend(0..n); }

spec! { requires: s.len() < 100, ensures: ret == s.len() }
pub fn borrowed(s: &[u8]) -> usize { let mut v: Vec<u8> = s.to_owned(); v.extend(s.iter()); v.len() - s.len() }

spec! { requires: true, ensures: ret.len() == s.len()  }
pub fn copied(s: &[u8]) -> Vec<u8> { let mut v = Vec::with_capacity(s.len()); v.extend(s.iter().copied()); v }
"#,
    );
}

#[test]
fn slices_are_joined() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret == "a-b-c" }
pub fn join() -> String { ["a", "b", "c"].join("-") }

spec! { requires: true, ensures: ret == "abc" }
pub fn join_cannot_prove_this() -> String { ["a", "b", "c"].join("-") }

spec! { requires: true, ensures: ret == [1, 2, 0, 3] }
pub fn join2() -> Vec<u8> { [&[1u8, 2][..], &[3][..]].join(&0) }

spec! { requires: true, ensures: ret == "xyxyxy" }
pub fn rep() -> String { "xy".repeat(3) }

spec! { requires: true, ensures: match ret { Some(r) => r.len() + 2 == s.len(), None => true } }
pub fn strip(s: &str) -> Option<&str> { s.strip_prefix("0x") }

spec! { requires: true, ensures: ret.is_some() == s.starts_with("0y") }
pub fn strip_cannot_prove_this(s: &str) -> Option<&str> { s.strip_prefix("0x") }

spec! { requires: true, ensures: ret.len() == 6 }
pub fn concat(s: [u8; 3]) -> Vec<u8> { [s, s].concat() }

spec! { requires: true, ensures: ret.len() == 6 }
pub fn twice(s: [u8; 3]) -> Vec<u8> { s.repeat(2) }
"#,
    );
}

#[test]
fn a_slice_is_made_an_array_where_it_is_as_long() {
    told_apart(
        r#"
spec! { requires: true, ensures: s.len() != 4 || ret == Some([s[0], s[1], s[2], s[3]]), ensures: ret.is_some() == (s.len() == 4) }
pub fn an_option(s: &[u8]) -> Option<[u8; 4]> { <[u8; 4]>::try_from(s).ok() }

spec! { requires: s.len() >= 8, ensures: ret == s[4] as u32 * 256 * 256 * 256 + s[5] as u32 * 256 * 256 + s[6] as u32 * 256 + s[7] as u32 }
pub fn a_word(s: &[u8]) -> u32 { u32::from_be_bytes(s[4..8].try_into().unwrap()) }

spec! { requires: s.len() >= 8, ensures: true }
pub fn a_word_cannot_prove_this(s: &[u8]) -> u32 { u32::from_be_bytes(s[4..].try_into().unwrap()) }

spec! { requires: s.len() == 4, ensures: ret[3] == s[3] }
pub fn a_reference(s: &[u8]) -> &[u8; 4] { s.try_into().unwrap() }

spec! { requires: s.len() == 4, ensures: s[3] == 9 }
pub fn a_mutable_one(s: &mut [u8]) { let a: &mut [u8; 4] = s.try_into().unwrap(); a[3] = 9; }

spec! { requires: true, ensures: ret.is_ok() == (s.len() == 3) }
pub fn a_vec(s: Vec<u8>) -> Result<[u8; 3], Vec<u8>> { s.try_into() }

spec! { requires: true, ensures: ret.is_ok() }
pub fn a_vec_cannot_prove_this(s: Vec<u8>) -> Result<[u8; 3], Vec<u8>> { s.try_into() }
"#,
    );
}

#[test]
fn a_sequence_is_made_another_kind_of_one() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret == [1, 2, 3] }
pub fn of_an_array() -> Vec<u8> { Vec::from([1, 2, 3]) }

spec! { requires: true, ensures: ret == s }
pub fn of_a_slice(s: &[u8]) -> Vec<u8> { s.into() }

spec! { requires: true, ensures: ret.len() == s.len() }
pub fn of_a_string(s: String) -> Vec<u8> { s.into_bytes() }

spec! { requires: true, ensures: ret.len() == s.len() }
pub fn a_box(s: &[u8]) -> Box<[u8]> { s.into() }

spec! { requires: true, ensures: ret.len() == 3 }
pub fn as_a_slice(s: &[u8; 3]) -> &[u8] { s.as_ref() }

spec! { requires: true, ensures: ret.len() == s.len() }
pub fn as_bytes(s: &str) -> &[u8] { s.as_ref() }

spec! { requires: true, ensures: ret.len() == s.len() }
pub fn a_vec_as_a_slice(s: &Vec<u8>) -> &[u8] { s.as_ref() }

spec! { requires: true, ensures: ret.len() == s.len() }
pub fn boxed(s: Vec<u8>) -> Box<[u8]> { s.into_boxed_slice() }

spec! { requires: true, ensures: ret.len() == s.len() }
pub fn as_a_mutable_slice(s: &mut Vec<u8>) -> &mut [u8] { s.as_mut() }

spec! { requires: true, ensures: ret == [1, 2, 4] }
pub fn of_an_array_cannot_prove_this() -> Vec<u8> { Vec::from([1, 2, 3]) }

spec! { requires: s.len() > 0, ensures: ret[0] == 2 }
pub fn as_a_mutable_slice_cannot_prove_this(s: &mut Vec<u8>) -> &mut [u8] { let t: &mut [u8] = s.as_mut(); t[0] = 1; t }
"#,
    );
}

/// What a `Drain` that is never dropped leaves behind is not said.
#[test]
fn a_drain_that_is_forgotten_says_nothing_of_the_vec() {
    none_is_proved(
        r#"
spec! { requires: v.len() == 5, ensures: v.len() == 3 }
pub fn forgotten(v: &mut Vec<u8>) { std::mem::forget(v.drain(1..3)); }
spec! { requires: v.len() == 5, ensures: v.len() == 3 }
pub fn in_a_pair(v: &mut Vec<u8>) { std::mem::forget((v.drain(1..3), 1)); }
spec! { requires: v.len() == 5, ensures: v.len() == 3 }
pub fn kept(v: &mut Vec<u8>) { let _it = std::mem::ManuallyDrop::new(v.drain(1..3)); }
spec! { requires: v.len() == 5, ensures: v.len() == 3 }
pub fn leaked(v: &mut Vec<u8>) { Box::leak(Box::new(v.drain(1..3))); }
struct W<'a> { d: std::vec::Drain<'a, u8>, n: u8 }
spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn forget_struct(v: &mut Vec<u8>) { let w = W { d: v.drain(1..3), n: 1 }; std::mem::forget(w); }
spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn forget_closure(v: &mut Vec<u8>) { let d = v.drain(1..3); std::mem::forget(move || d.len()); }
fn hide<T>(t: T) { std::mem::forget(t); }
spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn in_a_call(v: &mut Vec<u8>) { hide(v.drain(1..3).map(|x| x + 1)); }
"#,
    );
}

#[test]
fn a_vec_is_drained_once_the_iterator_is_dropped() {
    told_apart(
        r#"
spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 && ret == old(v[1]) }
pub fn first(v: &mut Vec<u8>) -> u8 { v.drain(1..3).next().unwrap() }

spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn dropped(v: &mut Vec<u8>) { drop(v.drain(1..3)); }

spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn dropped2(v: &mut Vec<u8>) { let a = (1, v.drain(1..3)); let _b = a; }

spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn mapped(v: &mut Vec<u8>) -> u32 { v.drain(1..3).map(|x| x as u32).sum() }

spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn boxed(v: &mut Vec<u8>) { let _b = Box::new(v.drain(1..3)); }

spec! { requires: v.len() >= 5, ensures: v.len() == if c { old(v.len()) - 2 } else { old(v.len()) } }
pub fn sometimes(v: &mut Vec<u8>, c: bool) { if c { v.drain(1..3); } }

spec! { requires: v.len() >= 5, ensures: v.len() == if c { old(v.len()) - 2 } else { old(v.len()) } }
pub fn option(v: &mut Vec<u8>, c: bool) { let _d = if c { Some(v.drain(1..3)) } else { None }; }

spec! { requires: v.len() >= 5 && w.len() < 10, ensures: v.len() == old(v.len()) - 2 && w.len() == old(w.len()) + 2 && w[old(w.len())] == old(v[1]) }
pub fn moved(v: &mut Vec<u8>, w: &mut Vec<u8>) { w.extend(v.drain(1..3)); }

spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn rev(v: &mut Vec<u8>) -> Vec<u8> { v.drain(1..3).rev().collect() }

spec! { requires: v.len() >= 5, ensures: v.len() == 3 }
pub fn twice(v: &mut Vec<u8>) { v.drain(1..3); v.truncate(3); }

struct W<'a> { d: std::vec::Drain<'a, u8>, n: u8 }

spec! { requires: v.len() >= 5, ensures: v.len() == old(v.len()) - 2 }
pub fn in_struct(v: &mut Vec<u8>) -> u8 { let mut w = W { d: v.drain(1..3), n: 1 }; w.n += w.d.next().unwrap() / 2; w.n }

spec! { requires: v.len() == 6, ensures: v.len() == 0 }
pub fn looped(v: &mut Vec<u8>) { while !v.is_empty() { v.drain(..2); } }

spec! { requires: v.len() == 6, ensures: v.len() == 1 }
pub fn looped_cannot_prove_this(v: &mut Vec<u8>) { while !v.is_empty() { v.drain(..2); } }
"#,
    );
}

/// Programs that take out of a `Vec` of a few elements, put in and look for some.
struct Writer {
    seed: u64,
    out: String,
}

impl Writer {
    fn roll(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.seed >> 33) % n as u64) as usize
    }

    /// A number up to the length, which depends on the input or not.
    fn upto(&mut self) -> String {
        let k = self.roll(4);
        match self.roll(5) {
            0 => "(a as usize).min(v.len())".into(),
            1 => format!("(b as usize + {k}) % (v.len() + 1)"),
            2 => format!("v.len().saturating_sub({k})"),
            3 => "(v.len() - (b as usize).min(v.len()))".to_string(),
            // Now and then too much.
            _ => format!("{k}usize"),
        }
    }

    fn range(&mut self) -> String {
        let (i, j) = (self.upto(), self.upto());
        match self.roll(5) {
            0 => "..".into(),
            1 => format!("{i}.."),
            2 => format!("..{j}"),
            3 => format!("{j}..{i}"),
            _ => format!("{{ let (i, j) = ({i}, {j}); i.min(j)..i.max(j) }}"),
        }
    }

    fn statement(&mut self) {
        let (r, k, n) = (self.range(), self.upto(), self.roll(4));
        let line = match self.roll(21) {
            0 | 1 => format!("let r = {r}; v.drain(r);"),
            2 => format!("let r = {r}; let w: Vec<u8> = v.drain(r).collect(); v.extend(w.iter());"),
            3 => format!("let r = {r}; let mut d = v.drain(r); let t = d.next(); drop(d); v.push(t.unwrap_or(9));"),
            4 => format!("let r = {r}; let mut d = v.drain(r); let t = d.next_back(); drop(d); v.insert(0, t.unwrap_or(9));"),
            5 => format!("let r = {r}; let t = v.drain(r).fold(0u8, |t, y| t.rotate_left(1) ^ y); v.push(t);"),
            6 => format!("let k = {k}; let mut w = v.split_off(k); w.append(&mut v); v = w;"),
            7 => format!("let k = {k}; let w = v.split_off(k); v.push(w.len() as u8); v.extend_from_slice(&w);"),
            8 => format!("let k = {k}; v.resize(k + {n}, a);"),
            9 => "v = [&v[..], &[b, 3]].concat();".into(),
            10 => "v = [&v[..], &[b, 3]].join(&7);".into(),
            11 => format!("v.truncate(4); v = v.repeat({n});"),
            12 => format!("v.extend((0..{n}u8).map(|i| i.wrapping_add(a)));"),
            13 => "v.extend(Some(a).filter(|x| *x > 100));".into(),
            14 => "if let Some(w) = v.strip_prefix(&[a]) { v = w.to_vec(); }".into(),
            15 => "if let Some(w) = v.strip_suffix(&[3u8][..]) { v = w.into(); }".into(),
            16 => "let h: Result<[u8; 3], _> = v[..].try_into(); if let Ok(h) = h { v.extend(h); }".into(),
            17 => format!("let k = {k}; if let Ok(h) = <&[u8; 2]>::try_from(&v[k..]) {{ v = Vec::from(*h); }}"),
            18 => format!("let k = {k}; if k < v.len() {{ v.remove(k); }} else {{ v.push(b); }}"),
            19 => "let t = [2u8, 30, 70, 200]; let i = match t.binary_search(&a) { Ok(i) => i, Err(i) => 100 + i }; v.push(i as u8);".into(),
            _ => "let t = [2u8, 30, 70, 200]; v.push(t.partition_point(|y| *y < b) as u8);".into(),
        };
        let _ = writeln!(self.out, "    {{ {line} }}");
    }

    fn program(seed: u64) -> Program {
        let mut w = Writer { seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15), out: String::new() };
        (0..5).for_each(|_| _ = w.roll(2));
        w.out += "    let mut v = vec![a, 20, b.wrapping_mul(50), a ^ b, 60u8];\n";
        w.out += "    v.truncate(3 + (b % 3) as usize);\n";
        let n = 1 + w.roll(4);
        (0..n).for_each(|_| w.statement());
        w.out += "    let n = v.len() as u8;\n    v.truncate(8);\n";
        w.out += "    v.iter().fold(n, |h, x| h.rotate_left(1) ^ x)\n";
        Program { text: w.out, loops: 0, outside: false }
    }
}

#[test]
fn random_changes_of_a_vec_are_what_rust_does() {
    random::sweep("vecs", 150, Writer::program);
}
