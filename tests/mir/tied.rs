//! Loops in which more than one number changes, and nothing is written over them.
//!
//! How the numbers go together is seen in one round and shown for every other.

use crate::support::told_apart;

#[test]
fn two_indices_that_meet() {
    told_apart(
        r#"
/// ensures: a.len() == old(a.len()) && (0..a.len()).all(|k| a[k] == old(a[a.len() - 1 - k]))
pub fn reverse(a: &mut [u8]) {
    if a.is_empty() { return; }
    let (mut i, mut j) = (0, a.len() - 1);
    while i < j { a.swap(i, j); i += 1; j -= 1; }
}
/// ensures: (0..a.len()).all(|k| a[k] == old(a[a.len() - 1 - k]))
pub fn reverse_from_the_length(a: &mut [u8]) {
    let (mut i, mut j) = (0, a.len());
    while i < j { j -= 1; a.swap(i, j); i += 1; }
}
/// ensures: ret == (0..a.len()).all(|k| a[k] == a[a.len() - 1 - k])
pub fn palindrome(a: &[u8]) -> bool {
    let (mut i, mut j) = (0, a.len());
    while i < j { j -= 1; if a[i] != a[j] { return false; } i += 1; }
    true
}

/// ensures: (0..a.len()).all(|k| a[k] == old(a[a.len() - 1 - k]))
pub fn reverse_cannot_prove_this(a: &mut [u8]) {
    if a.is_empty() { return; }
    let (mut i, mut j) = (0, a.len() - 1);
    while i + 1 < j { a.swap(i, j); i += 1; j -= 1; }
}
/// ensures: ret == (0..a.len()).all(|k| a[k] == a[a.len() - 1 - k])
pub fn palindrome_cannot_prove_this(a: &[u8]) -> bool {
    let (mut i, mut j) = (0, a.len());
    while i + 2 < j { j -= 1; if a[i] != a[j] { return false; } i += 1; }
    true
}
"#,
    );
}

#[test]
fn an_index_that_goes_by_more_than_another() {
    told_apart(
        r#"
/// requires: out.len() >= 2 * xs.len() && xs.len() < 1000
/// ensures: ret == 2 * xs.len()
pub fn hex(xs: &[u8], out: &mut [u8]) -> usize {
    let mut k = 0;
    for x in xs { out[k] = x >> 4; out[k + 1] = x & 15; k += 2; }
    k
}
/// requires: xs.len() % 2 == 0 && out.len() == xs.len() / 2
pub fn from_hex(xs: &[u8], out: &mut [u8]) {
    let (mut i, mut k) = (0, 0);
    while i < xs.len() { out[k] = xs[i] << 4 | xs[i + 1] & 15; i += 2; k += 1; }
}
/// requires: xs.len() % 4 == 0 && out.len() * 4 == xs.len()
pub fn words(xs: &[u8], out: &mut [u32]) {
    let (mut i, mut k) = (0, 0);
    while i + 4 <= xs.len() {
        out[k] = u32::from_le_bytes([xs[i], xs[i + 1], xs[i + 2], xs[i + 3]]);
        i += 4;
        k += 1;
    }
}
/// requires: rgb.len() == 3 * out.len()
pub fn gray(rgb: &[u8], out: &mut [u8]) {
    let mut j = 0;
    for o in out.iter_mut() {
        *o = ((rgb[j] as u32 + rgb[j + 1] as u32 + rgb[j + 2] as u32) / 3) as u8;
        j += 3;
    }
}
/// requires: a.len() == b.len()
/// ensures: (0..a.len()).all(|i| b[i] == a[a.len() - 1 - i])
pub fn from_behind(a: &[u8], b: &mut [u8]) {
    let mut j = a.len();
    for i in 0..a.len() { j -= 1; b[j] = a[i]; }
}

/// requires: out.len() + 1 >= 2 * xs.len() && xs.len() < 1000
pub fn hex_cannot_prove_this(xs: &[u8], out: &mut [u8]) {
    let mut k = 0;
    for x in xs { out[k] = x >> 4; out[k + 1] = x & 15; k += 2; }
}
/// requires: xs.len() % 4 == 0 && out.len() * 4 + 4 == xs.len()
pub fn words_cannot_prove_this(xs: &[u8], out: &mut [u32]) {
    let (mut i, mut k) = (0, 0);
    while i + 4 <= xs.len() {
        out[k] = u32::from_le_bytes([xs[i], xs[i + 1], xs[i + 2], xs[i + 3]]);
        i += 4;
        k += 1;
    }
}
/// requires: a.len() == b.len()
pub fn from_behind_cannot_prove_this(a: &[u8], b: &mut [u8]) {
    let mut j = a.len();
    for i in 0..a.len() { j -= 1; b[j] = a[i]; if j == 5 { j -= 1; } }
}
"#,
    );
}

/// How far an index goes in a round need not be a constant.
#[test]
fn the_rows_of_a_matrix() {
    told_apart(
        r#"
/// requires: m.len() == w * h && w < 60000 && h < 60000
pub fn by_index(m: &mut [u8], w: usize, h: usize) {
    for y in 0..h { for x in 0..w { m[y * w + x] = 0; } }
}
/// requires: m.len() == w * h && w < 60000 && h < 60000
pub fn where_a_row_begins(m: &mut [u8], w: usize, h: usize) {
    let mut at = 0;
    for _ in 0..h { for x in 0..w { m[at + x] = 0; } at += w; }
}
/// requires: m.len() == w * h && w < 60000 && h < 60000
pub fn slices(m: &mut [u8], w: usize, h: usize) {
    let (mut at, mut y) = (0, 0);
    while y < h { m[at..at + w].fill(1); at += w; y += 1; }
}

/// requires: m.len() == w * h && w < 60000 && h < 60000
pub fn slices_cannot_prove_this(m: &mut [u8], w: usize, h: usize) {
    let (mut at, mut y) = (0, 0);
    while y < h { m[at..at + w].fill(1); at += w + 1; y += 1; }
}
/// requires: m.len() == w * h && w < 60000 && h < 60000
pub fn by_index_cannot_prove_this(m: &mut [u8], w: usize, h: usize) {
    for y in 0..h { for x in 0..w { m[y * h + x] = 0; } }
}
"#,
    );
}

/// Of a sum it is only known how much it grows by at most, and that is enough for that it fits.
#[test]
fn a_sum_and_how_many_there_were() {
    told_apart(
        r#"
/// requires: xs.len() <= 1000
/// ensures: ret <= 255 * xs.len() as u32
pub fn sum(xs: &[u8]) -> u32 { let mut s = 0; for x in xs { s += *x as u32; } s }
/// requires: xs.len() <= 65536
/// ensures: true
pub fn all_that_fits(xs: &[u16]) -> u32 { let mut s = 0; for x in xs { s += u32::from(*x); } s }
/// requires: !xs.is_empty() && xs.len() < 1000
/// ensures: ret <= 255
pub fn mean(xs: &[u8]) -> u32 {
    let (mut s, mut n) = (0, 0);
    for x in xs { s += *x as u32; n += 1; }
    s / n
}
/// requires: xs.len() < 1000
/// ensures: ret.0 <= 3 * ret.1
pub fn stars(xs: &[u8]) -> (u32, u32) {
    let (mut s, mut n) = (0, 0);
    for x in xs { if *x < 4 { s += *x as u32; } n += 1; }
    (s, n)
}
/// ensures: ret == xs.len()
pub fn count(xs: &[u8]) -> usize { let mut n = 0; for _ in xs { n += 1; } n }

/// requires: xs.len() <= 1000
/// ensures: ret <= 254 * xs.len() as u32
pub fn sum_cannot_prove_this(xs: &[u8]) -> u32 { let mut s = 0; for x in xs { s += *x as u32; } s }
/// requires: xs.len() < 1000
/// ensures: ret.0 <= 2 * ret.1
pub fn stars_cannot_prove_this(xs: &[u8]) -> (u32, u32) {
    let (mut s, mut n) = (0, 0);
    for x in xs { if *x < 4 { s += *x as u32; } n += 1; }
    (s, n)
}
/// ensures: ret == xs.len()
pub fn count_cannot_prove_this(xs: &[u8]) -> usize {
    let mut n = 0;
    for x in xs { if *x != 7 { n += 1; } }
    n
}
"#,
    );
}

/// What is returned for `n` is guessed to be there after `n` rounds, for each `n`.
#[test]
fn what_is_returned_for_as_many_rounds() {
    told_apart(
        r#"
/// ensures: ret == a as u64 * b as u64
pub fn multiply(a: u32, b: u32) -> u64 {
    let (mut s, mut n) = (0, b);
    while n > 0 { s += a as u64; n -= 1; }
    s
}
/// requires: a <= 1000 && b <= 1000 && n <= 1000
/// ensures: ret == a + b * n
pub fn along(a: u64, b: u64, n: u64) -> u64 { let mut s = a; for _ in 0..n { s += b; } s }
/// requires: n <= 40000
/// ensures: ret == n * n
pub fn odd_numbers(n: u32) -> u32 {
    let (mut s, mut k) = (0, 1);
    for _ in 0..n { s += k; k += 2; }
    s
}
/// requires: n < 64
/// ensures: ret == 1 << n
pub fn power_of_two(n: u32) -> u64 { let mut s = 1; for _ in 0..n { s *= 2; } s }
/// requires: n < 32
/// ensures: ret == (1 << n) - 1
pub fn ones(n: u32) -> u32 { let mut s = 0; for _ in 0..n { s = s << 1 | 1; } s }
/// ensures: ret == x.count_ones()
pub fn bits_set(mut x: u32) -> u32 { let mut n = 0; while x != 0 { x &= x - 1; n += 1; } n }
/// ensures: ret == 32 - x.leading_zeros()
pub fn bits_used(mut x: u32) -> u32 { let mut n = 0; while x != 0 { x >>= 1; n += 1; } n }
/// requires: b != 0
/// ensures: ret.0 as u64 * b as u64 + ret.1 as u64 == a as u64 && ret.1 < b
pub fn divide(a: u32, b: u32) -> (u32, u32) {
    let (mut q, mut r) = (0, a);
    while r >= b { r -= b; q += 1; }
    (q, r)
}

/// ensures: ret == a as u64 * b as u64 + 1
pub fn multiply_cannot_prove_this(a: u32, b: u32) -> u64 {
    let (mut s, mut n) = (0, b);
    while n > 0 { s += a as u64; n -= 1; }
    s
}
/// requires: a <= 1000 && b <= 1000 && n <= 1000
/// ensures: ret == a + b * n
pub fn along_cannot_prove_this(a: u64, b: u64, n: u64) -> u64 {
    let mut s = a;
    for i in 0..n { if i != 7 { s += b; } }
    s
}
/// ensures: ret == 31 - x.leading_zeros()
pub fn bits_used_cannot_prove_this(mut x: u32) -> u32 {
    let mut n = 0;
    while x > 1 { x >>= 1; n += 1; }
    n
}
"#,
    );
}

#[test]
fn what_the_numbers_so_far_come_to() {
    told_apart(
        r#"
/// requires: n <= 40000
/// ensures: ret == n * (n + 1) / 2
pub fn up_to(n: u32) -> u32 { let mut s = 0; for i in 1..=n { s += i; } s }
/// requires: n <= 40000
/// ensures: ret == n * (n + 1) / 2
pub fn down_from(n: u32) -> u32 { let mut s = 0; for i in (1..=n).rev() { s += i; } s }
/// requires: n <= 40000
/// ensures: ret == n * (n + 1) / 2
pub fn an_index(n: u32) -> u32 {
    let (mut s, mut k) = (0, 1);
    while k <= n { s += k; k += 1; }
    s
}
/// requires: n <= 40000
/// ensures: ret == n * (n + 1) / 2
pub fn the_argument_itself(mut n: u32) -> u32 {
    let mut s = 0;
    while n > 0 { s += n; n -= 1; }
    s
}
/// requires: n <= 1000
/// ensures: ret == n * (n + 1) * (2 * n + 1) / 6
pub fn squares(n: u64) -> u64 {
    let (mut s, mut k) = (0, 1);
    while k <= n { s += k * k; k += 1; }
    s
}

/// requires: n <= 40000
/// ensures: ret == n * (n + 1) / 2
pub fn up_to_cannot_prove_this(n: u32) -> u32 { let mut s = 0; for i in 1..n { s += i; } s }
/// requires: n <= 40000
/// ensures: ret == n * (n + 1) / 2
pub fn the_argument_itself_cannot_prove_this(mut n: u32) -> u32 {
    let mut s = 0;
    while n > 1 { s += n; n -= 1; }
    s
}
/// requires: n <= 1000
/// ensures: ret == n * (n + 1) * (2 * n + 1) / 6
pub fn squares_cannot_prove_this(n: u64) -> u64 {
    let (mut s, mut k) = (0, 1);
    while k <= n { s += k * k + 1; k += 1; }
    s
}
"#,
    );
}

/// `k <= n` leaves `k` at `n + 1`, and there is none for the largest number of the type.
#[test]
fn an_index_that_goes_one_beyond() {
    told_apart(
        r#"
/// requires: n < u64::MAX
/// ensures: ret > n
pub fn beyond(n: u64) -> u64 { let mut k = 1; while k <= n { k += 1; } k }
/// requires: 0 < n && n < u8::MAX
/// ensures: ret == n + 1
pub fn just_beyond(n: u8) -> u8 { let mut k = 1; while k <= n { k += 1; } k }

/// ensures: ret > n
pub fn beyond_cannot_prove_this(n: u8) -> u8 {
    let mut k = 1;
    while k <= n { assert!(n != u8::MAX || k < 3); k += 1; }
    k
}
/// ensures: true
pub fn a_wide_one_cannot_prove_this(n: u128) -> u128 {
    let mut k: u128 = 1;
    while k <= n { assert!(n != u128::MAX); k += 1; }
    k
}
"#,
    );
}

/// How long a vector is is a number as well.
#[test]
fn a_vector_that_gets_more_than_one_in_a_round() {
    told_apart(
        r#"
/// requires: xs.len() <= 1000
/// ensures: ret.len() == 2 * xs.len()
pub fn halves(xs: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for b in xs { v.push(b >> 4); v.push(b & 15); }
    v
}
/// requires: xs.len() <= 1000
/// ensures: ret.len() == 2 * xs.len()
pub fn by_index(xs: &[u8]) -> Vec<u8> {
    let (mut v, mut i) = (Vec::new(), 0);
    while i < xs.len() { v.push(xs[i] >> 4); v.push(xs[i] & 15); i += 1; }
    v
}
/// requires: xs.len() <= 1000
/// ensures: ret.len() <= 2 * xs.len()
pub fn escaped(xs: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for &b in xs { if b == b'"' { v.push(b'\\'); } v.push(b); }
    v
}

/// requires: xs.len() <= 1000
/// ensures: ret.len() == 2 * xs.len()
pub fn halves_cannot_prove_this(xs: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for b in xs { v.push(b >> 4); if *b != 7 { v.push(b & 15); } }
    v
}
/// requires: 0 < xs.len() && xs.len() <= 1000
/// ensures: ret.len() < 2 * xs.len()
pub fn escaped_cannot_prove_this(xs: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for &b in xs { if b == b'"' { v.push(b'\\'); } v.push(b); }
    v
}
"#,
    );
}

/// The items of a row go to the one or to the other, or to none of them.
#[test]
fn two_share_what_a_third_one_does() {
    crate::support::sorted(
        r#"
/// ensures: ret.0.len() + ret.1.len() == s.len()
pub fn halves(s: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let (mut a, mut b) = (Vec::new(), Vec::new());
    for x in s { if *x < 9 { a.push(*x) } else { b.push(*x) } }
    (a, b)
}
/// ensures: ret.0.len() + ret.1.len() == s.len()
pub fn halves_cannot_prove_this(s: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let (mut a, mut b) = (Vec::new(), Vec::new());
    for x in s { if *x < 9 { a.push(*x) } else if *x > 9 { b.push(*x) } }
    (a, b)
}
/// ensures: ret <= s.len()
pub fn some(s: &[u8]) -> usize {
    let (mut a, mut b, mut i) = (0usize, 0usize, 0);
    while i < s.len() {
        if s[i] < 9 { a += 1; } else if s[i] > 9 { b += 1; }
        i += 1;
    }
    a + b
}
/// ensures: ret < s.len() || ret == 0
pub fn some_cannot_prove_this(s: &[u8]) -> usize {
    let (mut a, mut b, mut i) = (0usize, 0usize, 0);
    while i < s.len() {
        if s[i] < 9 { a += 1; } else if s[i] > 9 { b += 1; }
        i += 1;
    }
    a + b
}
/// ensures: ret == s.len() + 5
pub fn shortened(mut s: &[u8]) -> usize {
    let (mut a, mut b) = (2usize, 3usize);
    while let [x, rest @ ..] = s {
        if *x < 9 { a += 1; } else { b += 1; }
        s = rest;
    }
    a + b
}
/// requires: s.len() < 200
/// ensures: ret as usize == s.len()
pub fn narrow(s: &[u8]) -> u8 {
    let (mut a, mut b) = (0u8, 0u8);
    for x in s { if *x < 9 { a += 1; } else { b += 1; } }
    a + b
}
/// requires: s.len() < 200
pub fn narrow_cannot_prove_this(s: &[u8]) -> u8 {
    let (mut a, mut b) = (250u8, 3u8);
    for x in s { if *x < 9 { a += 1; } else { b += 1; } }
    a + b
}
"#,
    );
}
