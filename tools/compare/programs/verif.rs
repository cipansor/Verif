// What verif is given: each function with its contract.
//
// `//@` starts a program: its name, its kind, and the change that breaks it.

//@ sat_add | arithmetic | u16::MAX - b => u16::MAX
spec! { ensures: ret as u32 == (a as u32 + b as u32).min(65535) }
pub fn sat_add(a: u16, b: u16) -> u16 {
    if a > u16::MAX - b { u16::MAX } else { a + b }
}

//@ midpoint | arithmetic | a + (b - a) / 2 => (a + b) / 2
spec! { requires: a <= b, ensures: ret as u64 == (a as u64 + b as u64) / 2 }
pub fn midpoint(a: u32, b: u32) -> u32 {
    a + (b - a) / 2
}

//@ round_up | arithmetic | !(a - 1) => !a
spec! {
    requires: a > 0 && a & (a - 1) == 0 && x <= u32::MAX - a,
    ensures: ret & (a - 1) == 0 && ret >= x && ret - x < a,
}
pub fn round_up(x: u32, a: u32) -> u32 {
    (x + (a - 1)) & !(a - 1)
}

//@ abs_diff | arithmetic | a > b => a < b
spec! { ensures: ret as i64 == if a > b { a as i64 - b as i64 } else { b as i64 - a as i64 } }
pub fn abs_diff(a: i32, b: i32) -> u32 {
    if a > b { (a as i64 - b as i64) as u32 } else { (b as i64 - a as i64) as u32 }
}

//@ is_power | arithmetic | x != 0 && => true ||
spec! { ensures: ret == (0..32).any(|k| x == 1 << k) }
pub fn is_power(x: u32) -> bool {
    x != 0 && x & (x - 1) == 0
}

//@ swap_bytes | arithmetic | 0xff00) => 0xf000)
spec! {
    ensures: ret & 0xff == x >> 24 && (ret >> 8) & 0xff == (x >> 16) & 0xff,
    ensures: (ret >> 16) & 0xff == (x >> 8) & 0xff && ret >> 24 == x & 0xff,
}
pub fn swap_bytes(x: u32) -> u32 {
    (x << 24) | ((x << 8) & 0xff0000) | ((x >> 8) & 0xff00) | (x >> 24)
}

//@ days_in_month | arithmetic | 4 | 6 | 9 | 11 => 4 | 6 | 9
spec! {
    requires: 1 <= m && m <= 12,
    ensures: 28 <= ret && ret <= 31,
    ensures: (ret == 31) == (m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12),
    ensures: (ret == 29) == (m == 2 && y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)),
}
pub fn days_in_month(y: u16, m: u8) -> u8 {
    match m {
        2 => if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) { 29 } else { 28 },
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

//@ isqrt | loops | <= n as u32 => < n as u32
spec! {
    ensures: ret as u32 * ret as u32 <= n as u32,
    ensures: (n as u32) < (ret as u32 + 1) * (ret as u32 + 1),
}
pub fn isqrt(n: u16) -> u16 {
    let mut r: u16 = 0;
    spec! { invariant: r <= 255 && r as u32 * r as u32 <= n as u32, variant: 255 - r }
    while (r as u32 + 1) * (r as u32 + 1) <= n as u32 {
        r += 1;
    }
    r
}

//@ sum_to | loops | i <= n => i < n
spec! { requires: n < 65535, ensures: ret * 2 == n * (n + 1) }
pub fn sum_to(n: u32) -> u32 {
    let mut s = 0;
    let mut i = 1;
    spec! { invariant: 1 <= i && i <= n + 1 && s * 2 == i * (i - 1), variant: n + 1 - i }
    while i <= n {
        s += i;
        i += 1;
    }
    s
}

//@ divide | loops | r >= b => r > b
spec! { requires: b > 0, ensures: ret.1 < b, ensures: a as u32 == ret.0 as u32 * b as u32 + ret.1 as u32 }
pub fn divide(a: u16, b: u16) -> (u16, u16) {
    let mut q: u16 = 0;
    let mut r: u16 = a;
    spec! { invariant: r <= a && q <= a - r && a as u32 == q as u32 * b as u32 + r as u32, variant: r }
    while r >= b {
        r -= b;
        q += 1;
    }
    (q, r)
}

//@ log2 | recursion | 1 + log2(x / 2) => log2(x / 2)
spec! {
    requires: x > 0,
    decreases: x,
    ensures: ret < 32 && 1 << ret <= x && (x as u64) < 2u64 << ret,
}
pub fn log2(x: u32) -> u32 {
    if x == 1 { 0 } else { 1 + log2(x / 2) }
}

//@ next_light | types | Light::Yellow => Light::Red => Light::Yellow => Light::Green
pub enum Light { Red, Green, Yellow }
spec! {
    ensures: matches!(ret, Light::Green) == matches!(l, Light::Red),
    ensures: matches!(ret, Light::Red) == matches!(l, Light::Yellow),
}
pub fn next_light(l: Light) -> Light {
    match l {
        Light::Red => Light::Green,
        Light::Green => Light::Yellow,
        Light::Yellow => Light::Red,
    }
}

//@ intersect | types | if a.y1 < b.y1 => if a.y1 > b.y1
pub struct Rect { pub x0: u16, pub y0: u16, pub x1: u16, pub y1: u16 }
pub fn inside(r: &Rect, x: u16, y: u16) -> bool {
    r.x0 <= x && x < r.x1 && r.y0 <= y && y < r.y1
}
spec! {
    ensures: match ret {
        Some(r) => inside(&r, x, y) == (inside(a, x, y) && inside(b, x, y)),
        None => !(inside(a, x, y) && inside(b, x, y)),
    },
}
pub fn intersect(a: &Rect, b: &Rect, x: u16, y: u16) -> Option<Rect> {
    let x0 = if a.x0 > b.x0 { a.x0 } else { b.x0 };
    let y0 = if a.y0 > b.y0 { a.y0 } else { b.y0 };
    let x1 = if a.x1 < b.x1 { a.x1 } else { b.x1 };
    let y1 = if a.y1 < b.y1 { a.y1 } else { b.y1 };
    if x0 < x1 && y0 < y1 { Some(Rect { x0, y0, x1, y1 }) } else { None }
}

//@ transfer | types | to.balance = to.balance + amount => to.balance = amount
pub struct Account { pub balance: u32 }
spec! {
    ensures: from.balance as u64 + to.balance as u64
        == old(from.balance) as u64 + old(to.balance) as u64,
    ensures: !ret || from.balance as u64 == old(from.balance) as u64 - amount as u64,
}
pub fn transfer(from: &mut Account, to: &mut Account, amount: u32) -> bool {
    if from.balance < amount || to.balance > u32::MAX - amount {
        return false;
    }
    from.balance = from.balance - amount;
    to.balance = to.balance + amount;
    true
}

//@ ring_push | types | self.len = self.len + 1 => self.head = self.len + 1
pub struct Ring { pub buf: [u8; 8], pub head: usize, pub len: usize }
impl Ring {
    spec! {
        requires: self.head < 8 && self.len <= 8,
        ensures: self.head < 8 && self.len <= 8 && ret == (old(self.len) < 8),
        ensures: !ret || self.len == old(self.len) + 1
            && self.buf[(self.head + old(self.len)) % 8] == v,
        ensures: (0..8).all(|i| i >= old(self.len)
            || self.buf[(self.head + i) % 8] == old(self.buf[(self.head + i) % 8])),
    }
    pub fn ring_push(&mut self, v: u8) -> bool {
        if self.len == 8 {
            return false;
        }
        let at = (self.head + self.len) % 8;
        self.buf[at] = v;
        self.len = self.len + 1;
        true
    }
}

//@ hex_digit | types | c - 97 + 10 => c - 97 + 9
spec! {
    ensures: ret.is_some() == (48 <= c && c <= 57 || 97 <= c && c <= 102),
    ensures: ret.is_none_or(|v| v < 16 && c == if v < 10 { v + 48 } else { v - 10 + 97 }),
}
pub fn hex_digit(c: u8) -> Option<u8> {
    match c {
        48..=57 => Some(c - 48),
        97..=102 => Some(c - 97 + 10),
        _ => None,
    }
}

//@ read_u32 | slices | (b[2] as u32) << 16 => (b[2] as u32) << 8
spec! {
    ensures: ret & 0xff == b[0] as u32 && (ret >> 8) & 0xff == b[1] as u32,
    ensures: (ret >> 16) & 0xff == b[2] as u32 && ret >> 24 == b[3] as u32,
}
pub fn read_u32(b: &[u8; 4]) -> u32 {
    (b[0] as u32) | (b[1] as u32) << 8 | (b[2] as u32) << 16 | (b[3] as u32) << 24
}

//@ max | slices | xs[i] > m => xs[i] > m && i != 6
spec! {
    requires: xs.len() > 0,
    ensures: xs.iter().all(|x| *x <= ret) && xs.contains(&ret),
}
pub fn max(xs: &[u8]) -> u8 {
    let mut m = xs[0];
    let mut i = 1;
    spec! {
        invariant: 1 <= i && i <= xs.len(),
        invariant: (0..i).all(|k| xs[k] <= m) && xs[..i].contains(&m),
        variant: xs.len() - i,
    }
    while i < xs.len() {
        if xs[i] > m {
            m = xs[i];
        }
        i += 1;
    }
    m
}

//@ find | slices | let mut i = 0 => let mut i = 1
spec! { ensures: ret == xs.iter().position(|x| *x == v) }
pub fn find(xs: &[u8], v: u8) -> Option<usize> {
    let mut i = 0;
    spec! { invariant: i <= xs.len() && (0..i).all(|k| xs[k] != v), variant: xs.len() - i }
    while i < xs.len() {
        if xs[i] == v {
            return Some(i);
        }
        i += 1;
    }
    None
}

//@ binary_search | slices | hi = mid; => hi = mid - 1;
spec! { requires: xs.is_sorted(), ensures: ret == xs.contains(&v) }
pub fn binary_search(xs: &[u32], v: u32) -> bool {
    let mut lo = 0;
    let mut hi = xs.len();
    spec! {
        invariant: lo <= hi && hi <= xs.len(),
        invariant: (0..lo).all(|k| xs[k] < v) && (hi..xs.len()).all(|k| xs[k] > v),
        variant: hi - lo,
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if xs[mid] == v {
            return true;
        } else if xs[mid] < v {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    false
}

//@ is_sorted | slices | xs[i - 1] > xs[i] => xs[i - 1] >= xs[i]
spec! { ensures: ret == xs.is_sorted() }
pub fn is_sorted(xs: &[u32]) -> bool {
    let mut i = 1;
    spec! { invariant: 1 <= i && (1..i).all(|k| k >= xs.len() || xs[k - 1] <= xs[k]), variant: xs.len() - i.min(xs.len()) }
    while i < xs.len() {
        if xs[i - 1] > xs[i] {
            return false;
        }
        i += 1;
    }
    true
}

//@ fill | slices | i < xs.len() => i + 1 < xs.len()
spec! { ensures: xs.len() == old(xs.len()) && xs.iter().all(|x| *x == v) }
pub fn fill(xs: &mut Vec<u8>, v: u8) {
    let mut i = 0;
    spec! { invariant: i <= xs.len() && xs.len() == old(xs.len()) && (0..i).all(|k| xs[k] == v), variant: xs.len() - i }
    while i < xs.len() {
        xs[i] = v;
        i += 1;
    }
}

//@ reverse | slices | i < n / 2 => i < n / 2 && i < 3
spec! {
    ensures: xs.len() == old(xs.len()),
    ensures: (0..xs.len()).all(|k| xs[k] == old(xs[xs.len() - 1 - k])),
}
pub fn reverse(xs: &mut Vec<u8>) {
    let n = xs.len();
    let mut i = 0;
    spec! {
        invariant: i <= n / 2 && n == xs.len() && n == old(xs.len()),
        invariant: (0..n).all(|k| xs[k] == if k < i || k >= n - i { old(xs[xs.len() - 1 - k]) } else { old(xs[k]) }),
        variant: n / 2 - i,
    }
    while i < n / 2 {
        let t = xs[i];
        xs[i] = xs[n - 1 - i];
        xs[n - 1 - i] = t;
        i += 1;
    }
}

//@ sum | slices | s += xs[i] as u32 => s += xs[i] as u32 / 2
spec! { requires: 0 < xs.len() && xs.len() <= 1000, ensures: ret as usize <= 255 * xs.len() && ret >= xs[0] as u32 }
pub fn sum(xs: &[u8]) -> u32 {
    let mut s: u32 = 0;
    let mut i = 0;
    spec! { invariant: i <= xs.len() && s as usize <= 255 * i && (i == 0 || s >= xs[0] as u32), variant: xs.len() - i }
    while i < xs.len() {
        s += xs[i] as u32;
        i += 1;
    }
    s
}

//@ insertion_sort | slices | xs[j - 1] > xs[j] => xs[j - 1] < xs[j]
spec! { ensures: xs.len() == old(xs.len()) && xs.is_sorted() }
pub fn insertion_sort(xs: &mut Vec<u8>) {
    let mut i = 1;
    spec! {
        invariant: 1 <= i && xs.len() == old(xs.len()),
        invariant: (0..xs.len()).all(|b| b >= i || (0..b).all(|a| xs[a] <= xs[b])),
        variant: xs.len() - i.min(xs.len()),
    }
    while i < xs.len() {
        let mut j = i;
        spec! {
            invariant: j <= i && i < xs.len() && xs.len() == old(xs.len()),
            invariant: (0..i + 1).all(|b| b == j || (0..b).all(|a| a == j || xs[a] <= xs[b])),
            invariant: (j + 1..i + 1).all(|b| xs[j] <= xs[b]),
            variant: j,
        }
        while j > 0 && xs[j - 1] > xs[j] {
            let t = xs[j];
            xs[j] = xs[j - 1];
            xs[j - 1] = t;
            j -= 1;
        }
        i += 1;
    }
}

//@ count_above | iterators | **x > t => **x >= t
spec! { ensures: ret == xs.iter().filter(|x| **x > t).count() }
pub fn count_above(xs: &[u8; 6], t: u8) -> usize {
    let mut n = 0;
    for x in xs.iter().filter(|x| **x > t) {
        n += 1;
    }
    n
}

//@ smallest | iterators | xs.iter().min() => xs.iter().max()
spec! { requires: xs.len() > 0, ensures: xs.iter().all(|x| ret <= *x) && xs.contains(&ret) }
pub fn smallest(xs: &[u8; 6]) -> u8 {
    *xs.iter().min().unwrap()
}

//@ larger | traits | a.area() >= b.area() => a.area() <= b.area()
pub trait Shape { fn area(&self) -> u32; }
pub struct Square(pub u16);
pub struct Oblong(pub u16, pub u16);
impl Shape for Square { fn area(&self) -> u32 { self.0 as u32 * self.0 as u32 } }
impl Shape for Oblong { fn area(&self) -> u32 { self.0 as u32 * self.1 as u32 } }
fn larger_of<A: Shape, B: Shape>(a: &A, b: &B) -> u32 {
    if a.area() >= b.area() { a.area() } else { b.area() }
}
spec! { ensures: ret >= a.area() && ret >= b.area() && (ret == a.area() || ret == b.area()) }
pub fn larger(a: &Square, b: &Oblong) -> u32 {
    larger_of(a, b)
}

//@ twice | closures | |v| v.wrapping_add(k) => |v| v.wrapping_sub(k)
fn apply<F: Fn(u8) -> u8>(f: F, x: u8) -> u8 { f(f(x)) }
spec! { ensures: ret == x.wrapping_add(k).wrapping_add(k) }
pub fn twice(x: u8, k: u8) -> u8 {
    apply(|v| v.wrapping_add(k), x)
}

//@ push_pop | collections | (v.pop(), v.len()) => (v.pop(), v.len() + 1)
spec! { requires: xs.len() < 100, ensures: ret.0 == Some(b) && ret.1 == old(xs.len()) + 1 }
pub fn push_pop(xs: &mut Vec<u8>, a: u8, b: u8) -> (Option<u8>, usize) {
    let v = xs;
    v.push(a);
    v.push(b);
    (v.pop(), v.len())
}

//@ add_mod | wide | carry || sum >= m => sum >= m
spec! {
    requires: a < m && b < m,
    ensures: ret as u128 == (a as u128 + b as u128) % m as u128,
}
pub fn add_mod(a: u64, b: u64, m: u64) -> u64 {
    let (sum, carry) = a.overflowing_add(b);
    if carry || sum >= m { sum.wrapping_sub(m) } else { sum }
}

//@ clock | wide | s / 60 % 60 => s / 60 % 24
spec! { ensures: ret.0 * 3600 + ret.1 * 60 + ret.2 == s && ret.1 < 60 && ret.2 < 60 }
pub fn clock(s: u32) -> (u32, u32, u32) {
    (s / 3600, s / 60 % 60, s % 60)
}

//@ mul_high | wide | a0 * b1 + (mid & 0xffff_ffff) => a0 * b1
spec! {
    requires: a < 1 << 63 && b < 1 << 63,
    ensures: ret as u128 == a as u128 * b as u128 >> 64,
}
pub fn mul_high(a: u64, b: u64) -> u64 {
    let (a1, a0) = (a >> 32, a & 0xffff_ffff);
    let (b1, b0) = (b >> 32, b & 0xffff_ffff);
    let mid = a1 * b0 + ((a0 * b0) >> 32);
    let low = a0 * b1 + (mid & 0xffff_ffff);
    a1 * b1 + (mid >> 32) + (low >> 32)
}

//@ unit | floating point | else { 0.0 } => else { x }
spec! { ensures: 0.0 <= ret && ret <= 1.0 && (!(0.0 <= x && x <= 1.0) || ret == x) }
pub fn unit(x: f32) -> f32 {
    if x > 1.0 { 1.0 } else if x > 0.0 { x } else { 0.0 }
}

//@ to_byte | floating point | t * 255.0 => t * 256.0
spec! {
    requires: 0.0 <= t && t <= 1.0,
    ensures: ret as f32 <= t * 255.0 && t * 255.0 < ret as f32 + 1.0,
}
pub fn to_byte(t: f32) -> u8 {
    (t * 255.0) as u8
}

//@ middle | floating point | b - a => b + a
spec! { requires: -1.0e6 <= a && a <= b && b <= 1.0e6, ensures: a <= ret && ret <= b }
pub fn middle(a: f32, b: f32) -> f32 {
    a + (b - a) * 0.5
}

//@ magnitude | floating point | 1 << 63 => 1 << 62
spec! { ensures: ret == x.abs() || x.is_nan() }
pub fn magnitude(x: f64) -> f64 {
    f64::from_bits(x.to_bits() & !(1 << 63))
}

//@ copy | raw pointers | i < from.len() => i + 1 < from.len()
spec! { requires: from.len() == to.len(), ensures: (0..to.len()).all(|i| to[i] == from[i]) }
pub fn copy(from: &[u8], to: &mut [u8]) {
    let (p, q) = (from.as_ptr(), to.as_mut_ptr());
    let mut i = 0;
    spec! { invariant: i <= from.len() && (0..i).all(|k| to[k] == from[k]), variant: from.len() - i }
    while i < from.len() {
        // SAFETY: `i` is below the length of both.
        unsafe { *q.add(i) = *p.add(i) };
        i += 1;
    }
}

//@ swap_at | raw pointers | p.add(j) => p.add(i)
spec! {
    requires: i < s.len() && j < s.len(),
    ensures: s[i] == old(s[j]) && s[j] == old(s[i]),
}
pub fn swap_at(s: &mut [u32], i: usize, j: usize) {
    let p = s.as_mut_ptr();
    // SAFETY: both are below the length.
    unsafe { core::ptr::swap(p.add(i), p.add(j)) }
}

//@ first_word | raw pointers | u32::from_le => u32::from_be
spec! {
    requires: s.len() >= 4,
    ensures: ret == s[0] as u32 | (s[1] as u32) << 8 | (s[2] as u32) << 16 | (s[3] as u32) << 24,
}
pub fn first_word(s: &[u8]) -> u32 {
    // SAFETY: there are four bytes, and they need not be aligned.
    u32::from_le(unsafe { s.as_ptr().cast::<u32>().read_unaligned() })
}
