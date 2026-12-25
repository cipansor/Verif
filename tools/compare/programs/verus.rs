// The functions of `verif.rs` for Verus, with what its proofs need.
//
// From `hint` to `end` is what is there for the proof alone: a lemma, an assertion, a function that
// is only for the specification. An `axiom` and an `assume_specification` are assumed and not
// proved: what a function of the standard library does that the one of Verus says nothing about,
// and that floating point is calculated as IEEE 754 says. The code itself is the same, but for
// `set` and `swap`, which stand for assignments through an index.

//@ sat_add
fn sat_add(a: u16, b: u16) -> (ret: u16)
    ensures ret == if a + b <= 65535 { a + b } else { 65535 },
{
    if a > u16::MAX - b { u16::MAX } else { a + b }
}

//@ midpoint
fn midpoint(a: u32, b: u32) -> (ret: u32)
    requires a <= b,
    ensures ret == (a + b) / 2,
{
    a + (b - a) / 2
}

//@ round_up
fn round_up(x: u32, a: u32) -> (ret: u32)
    requires a > 0, a & ((a - 1) as u32) == 0, x + a <= u32::MAX,
    ensures ret & ((a - 1) as u32) == 0, ret >= x, ret - x < a,
{
    // hint
    assert(a > 0 && a & sub(a, 1) == 0 && x <= sub(0xffff_ffff, a) ==> {
        let ret = add(x, sub(a, 1)) & !sub(a, 1);
        ret & sub(a, 1) == 0 && ret >= x && sub(ret, x) < a
    }) by (bit_vector);
    // end
    (x + (a - 1)) & !(a - 1)
}

//@ abs_diff
fn abs_diff(a: i32, b: i32) -> (ret: u32)
    ensures ret == if a > b { a - b } else { b - a },
{
    if a > b { (a as i64 - b as i64) as u32 } else { (b as i64 - a as i64) as u32 }
}

//@ is_power
fn is_power(x: u32) -> (ret: bool)
    ensures ret == exists|k: u32| k < 32 && x == 1u32 << k,
{
    // hint
    proof {
        assert(x != 0 && x & sub(x, 1) == 0 ==> x == 1u32 << 0 || x == 1u32 << 1 || x == 1u32 << 2
            || x == 1u32 << 3 || x == 1u32 << 4 || x == 1u32 << 5 || x == 1u32 << 6
            || x == 1u32 << 7 || x == 1u32 << 8 || x == 1u32 << 9 || x == 1u32 << 10
            || x == 1u32 << 11 || x == 1u32 << 12 || x == 1u32 << 13 || x == 1u32 << 14
            || x == 1u32 << 15 || x == 1u32 << 16 || x == 1u32 << 17 || x == 1u32 << 18
            || x == 1u32 << 19 || x == 1u32 << 20 || x == 1u32 << 21 || x == 1u32 << 22
            || x == 1u32 << 23 || x == 1u32 << 24 || x == 1u32 << 25 || x == 1u32 << 26
            || x == 1u32 << 27 || x == 1u32 << 28 || x == 1u32 << 29 || x == 1u32 << 30
            || x == 1u32 << 31) by (bit_vector);
        assert(forall|k: u32| k < 32 && x == #[trigger] (1u32 << k)
            ==> x != 0 && x & sub(x, 1) == 0) by (bit_vector);
    }
    // end
    x != 0 && x & (x - 1) == 0
}

//@ swap_bytes
fn swap_bytes(x: u32) -> (ret: u32)
    ensures
        ret & 0xff == x >> 24, (ret >> 8) & 0xff == (x >> 16) & 0xff,
        (ret >> 16) & 0xff == (x >> 8) & 0xff, ret >> 24 == x & 0xff,
{
    // hint
    assert({
        let ret = (x << 24) | ((x << 8) & 0xff0000) | ((x >> 8) & 0xff00) | (x >> 24);
        ret & 0xff == x >> 24 && (ret >> 8) & 0xff == (x >> 16) & 0xff
            && (ret >> 16) & 0xff == (x >> 8) & 0xff && ret >> 24 == x & 0xff
    }) by (bit_vector);
    // end
    (x << 24) | ((x << 8) & 0xff0000) | ((x >> 8) & 0xff00) | (x >> 24)
}

//@ days_in_month
fn days_in_month(y: u16, m: u8) -> (ret: u8)
    requires 1 <= m <= 12,
    ensures
        28 <= ret <= 31,
        ret == 31 <==> (m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12),
        ret == 29 <==> (m == 2 && y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)),
{
    match m {
        2 => if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) { 29 } else { 28 },
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

//@ isqrt
fn isqrt(n: u16) -> (ret: u16)
    ensures ret * ret <= n, n < (ret + 1) * (ret + 1),
{
    let mut r: u16 = 0;
    while (r as u32 + 1) * (r as u32 + 1) <= n as u32
        invariant
            r <= 255, r * r <= n,
            // hint
            (r + 1) * (r + 1) <= 65536,
            // end
        decreases 256 - r,
    {
        // hint
        assert(r < 255) by (nonlinear_arith)
            requires r <= 255, (r + 1) * (r + 1) <= n, n <= 65535;
        assert((r + 2) * (r + 2) <= 65536) by (nonlinear_arith) requires r < 255;
        // end
        r += 1;
    }
    r
}

//@ sum_to
fn sum_to(n: u32) -> (ret: u32)
    requires n < 65535,
    ensures ret * 2 == n * (n + 1),
{
    let mut s = 0;
    let mut i = 1;
    while i <= n
        invariant n < 65535, 1 <= i <= n + 1, s * 2 == i * (i - 1),
        decreases n + 1 - i,
    {
        // hint
        assert(i * (i - 1) <= 65534 * 65533 && (i + 1) * i == i * (i - 1) + 2 * i)
            by (nonlinear_arith) requires 1 <= i <= 65534;
        // end
        s += i;
        i += 1;
    }
    // hint
    assert(i == n + 1 && (n + 1) * n == n * (n + 1)) by (nonlinear_arith)
        requires n < i <= n + 1;
    // end
    s
}

//@ divide
fn divide(a: u16, b: u16) -> (ret: (u16, u16))
    requires b > 0,
    ensures ret.1 < b, a == ret.0 * b + ret.1,
{
    let mut q: u16 = 0;
    let mut r: u16 = a;
    while r >= b
        invariant b > 0, r <= a, q <= a - r, a == q * b + r,
        decreases r,
    {
        // hint
        assert((q + 1) * b == q * b + b) by (nonlinear_arith);
        // end
        r -= b;
        q += 1;
    }
    (q, r)
}

//@ log2
// hint
spec fn power(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 2 * power((k - 1) as nat) }
}
// end
fn log2(x: u32) -> (ret: u32)
    requires x > 0,
    ensures ret < 32, power(ret as nat) <= x < 2 * power(ret as nat),
    decreases x,
{
    // hint
    proof { reveal_with_fuel(power, 34); }
    // end
    if x == 1 { 0 } else { 1 + log2(x / 2) }
}

//@ next_light
pub enum Light { Red, Green, Yellow }
fn next_light(l: Light) -> (ret: Light)
    ensures ret is Green <==> l is Red, ret is Red <==> l is Yellow,
{
    match l {
        Light::Red => Light::Green,
        Light::Green => Light::Yellow,
        Light::Yellow => Light::Red,
    }
}

//@ intersect
pub struct Rect { pub x0: u16, pub y0: u16, pub x1: u16, pub y1: u16 }
pub open spec fn inside(r: &Rect, x: u16, y: u16) -> bool {
    r.x0 <= x && x < r.x1 && r.y0 <= y && y < r.y1
}
fn intersect(a: &Rect, b: &Rect, x: u16, y: u16) -> (ret: Option<Rect>)
    ensures match ret {
        Some(r) => inside(&r, x, y) == (inside(a, x, y) && inside(b, x, y)),
        None => !(inside(a, x, y) && inside(b, x, y)),
    },
{
    let x0 = if a.x0 > b.x0 { a.x0 } else { b.x0 };
    let y0 = if a.y0 > b.y0 { a.y0 } else { b.y0 };
    let x1 = if a.x1 < b.x1 { a.x1 } else { b.x1 };
    let y1 = if a.y1 < b.y1 { a.y1 } else { b.y1 };
    if x0 < x1 && y0 < y1 { Some(Rect { x0, y0, x1, y1 }) } else { None }
}

//@ transfer
pub struct Account { pub balance: u32 }
fn transfer(from: &mut Account, to: &mut Account, amount: u32) -> (ret: bool)
    ensures
        final(from).balance + final(to).balance == old(from).balance + old(to).balance,
        ret ==> final(from).balance == old(from).balance - amount,
{
    if from.balance < amount || to.balance > u32::MAX - amount {
        return false;
    }
    from.balance = from.balance - amount;
    to.balance = to.balance + amount;
    true
}

//@ ring_push
pub struct Ring { pub buf: [u8; 8], pub head: usize, pub len: usize }
impl Ring {
    pub fn ring_push(&mut self, v: u8) -> (ret: bool)
        requires old(self).head < 8, old(self).len <= 8,
        ensures
            final(self).head < 8, final(self).len <= 8, ret == (old(self).len < 8),
            ret ==> final(self).len == old(self).len + 1
                && final(self).buf[(final(self).head + old(self).len) % 8] == v,
            forall|i: int| 0 <= i < old(self).len ==>
                #[trigger] final(self).buf[(final(self).head + i) % 8]
                    == old(self).buf[(final(self).head + i) % 8],
    {
        if self.len == 8 {
            return false;
        }
        let at = (self.head + self.len) % 8;
        self.buf[at] = v;
        self.len = self.len + 1;
        true
    }
}

//@ hex_digit
fn hex_digit(c: u8) -> (ret: Option<u8>)
    ensures
        ret is Some <==> (48 <= c <= 57 || 97 <= c <= 102),
        ret matches Some(v) ==> v < 16 && c == if v < 10 { v + 48 } else { v - 10 + 97 },
{
    match c {
        48..=57 => Some(c - 48),
        97..=102 => Some(c - 97 + 10),
        _ => None,
    }
}

//@ read_u32
fn read_u32(b: &[u8; 4]) -> (ret: u32)
    ensures
        ret & 0xff == b[0], (ret >> 8) & 0xff == b[1],
        (ret >> 16) & 0xff == b[2], ret >> 24 == b[3],
{
    // hint
    let ghost (b0, b1, b2, b3) = (b[0], b[1], b[2], b[3]);
    assert({
        let ret = (b0 as u32) | (b1 as u32) << 8 | (b2 as u32) << 16 | (b3 as u32) << 24;
        ret & 0xff == b0 && (ret >> 8) & 0xff == b1 && (ret >> 16) & 0xff == b2 && ret >> 24 == b3
    }) by (bit_vector);
    // end
    (b[0] as u32) | (b[1] as u32) << 8 | (b[2] as u32) << 16 | (b[3] as u32) << 24
}

//@ max
fn max(xs: &[u8]) -> (ret: u8)
    requires xs.len() > 0,
    ensures
        forall|k: int| 0 <= k < xs.len() ==> xs[k] <= ret,
        exists|k: int| 0 <= k < xs.len() && xs[k] == ret,
{
    let mut m = xs[0];
    let mut i = 1;
    while i < xs.len()
        invariant
            1 <= i <= xs.len(),
            forall|k: int| 0 <= k < i ==> xs[k] <= m,
            exists|k: int| 0 <= k < i && xs[k] == m,
        decreases xs.len() - i,
    {
        if xs[i] > m {
            m = xs[i];
        }
        i += 1;
    }
    m
}

//@ find
fn find(xs: &[u8], v: u8) -> (ret: Option<usize>)
    ensures match ret {
        Some(i) => i < xs.len() && xs[i as int] == v && forall|k: int| 0 <= k < i ==> xs[k] != v,
        None => forall|k: int| 0 <= k < xs.len() ==> xs[k] != v,
    },
{
    let mut i = 0;
    while i < xs.len()
        invariant i <= xs.len(), forall|k: int| 0 <= k < i ==> xs[k] != v,
        decreases xs.len() - i,
    {
        if xs[i] == v {
            return Some(i);
        }
        i += 1;
    }
    None
}

//@ binary_search
fn binary_search(xs: &[u32], v: u32) -> (ret: bool)
    requires forall|i: int, j: int| 0 <= i <= j < xs.len() ==> xs[i] <= xs[j],
    ensures ret == exists|k: int| 0 <= k < xs.len() && xs[k] == v,
{
    let mut lo = 0;
    let mut hi = xs.len();
    while lo < hi
        invariant
            lo <= hi <= xs.len(),
            forall|i: int, j: int| 0 <= i <= j < xs.len() ==> xs[i] <= xs[j],
            forall|k: int| 0 <= k < lo ==> xs[k] < v,
            forall|k: int| hi <= k < xs.len() ==> xs[k] > v,
        decreases hi - lo,
    {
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

//@ is_sorted
fn is_sorted(xs: &[u32]) -> (ret: bool)
    ensures ret == forall|k: int| 1 <= k < xs.len() ==> xs[k - 1] <= #[trigger] xs[k],
{
    let mut i = 1;
    while i < xs.len()
        invariant 1 <= i, forall|k: int| 1 <= k < i && k < xs.len() ==> xs[k - 1] <= #[trigger] xs[k],
        decreases xs.len() - i,
    {
        if xs[i - 1] > xs[i] {
            return false;
        }
        i += 1;
    }
    true
}

//@ fill
fn fill(xs: &mut Vec<u8>, v: u8)
    ensures
        final(xs).len() == old(xs).len(),
        forall|k: int| 0 <= k < final(xs).len() ==> final(xs)[k] == v,
{
    let mut i = 0;
    while i < xs.len()
        invariant
            i <= xs.len(), xs.len() == old(xs).len(),
            forall|k: int| 0 <= k < i ==> xs[k] == v,
        decreases xs.len() - i,
    {
        xs.set(i, v);
        i += 1;
    }
}

//@ reverse
fn reverse(xs: &mut Vec<u8>)
    ensures
        final(xs).len() == old(xs).len(),
        forall|k: int| 0 <= k < final(xs).len() ==>
            final(xs)[k] == old(xs)[old(xs).len() - 1 - k],
{
    let n = xs.len();
    let mut i = 0;
    while i < n / 2
        invariant
            i <= n / 2, n == xs.len(), n == old(xs).len(),
            forall|k: int| 0 <= k < n ==> xs[k]
                == if k < i || k >= n - i { old(xs)[n - 1 - k] } else { old(xs)[k] },
        decreases n / 2 - i,
    {
        let t = xs[i];
        let last = xs[n - 1 - i];
        xs.set(i, last);
        xs.set(n - 1 - i, t);
        i += 1;
    }
}

//@ sum
fn sum(xs: &[u8]) -> (ret: u32)
    requires 0 < xs.len() <= 1000,
    ensures ret <= 255 * xs.len(), ret >= xs[0],
{
    let mut s: u32 = 0;
    let mut i = 0;
    while i < xs.len()
        invariant i <= xs.len() <= 1000, s <= 255 * i, i == 0 || s >= xs[0],
        decreases xs.len() - i,
    {
        s += xs[i] as u32;
        i += 1;
    }
    s
}

//@ insertion_sort
fn insertion_sort(xs: &mut Vec<u8>)
    ensures
        final(xs).len() == old(xs).len(),
        forall|a: int, b: int| 0 <= a <= b < final(xs).len() ==> final(xs)[a] <= final(xs)[b],
{
    let mut i = 1;
    while i < xs.len()
        invariant
            1 <= i, xs.len() == old(xs).len(),
            forall|a: int, b: int| 0 <= a <= b < i && b < xs.len() ==> xs[a] <= xs[b],
        decreases xs.len() - i,
    {
        let mut j = i;
        while j > 0 && xs[j - 1] > xs[j]
            invariant
                j <= i < xs.len(), xs.len() == old(xs).len(),
                forall|a: int, b: int| 0 <= a <= b <= i && a != j && b != j ==> xs[a] <= xs[b],
                forall|b: int| j < b <= i ==> xs[j as int] <= xs[b],
            decreases j,
        {
            let t = xs[j];
            let before = xs[j - 1];
            xs.set(j, before);
            xs.set(j - 1, t);
            j -= 1;
        }
        i += 1;
    }
}

//@ count_above
// hint
use vstd::std_specs::iter::*;

proof fn same_count(xs: Seq<u8>, refs: Seq<&u8>, keep: Seq<bool>, t: u8)
    requires
        refs.len() == xs.len(), keep.len() == xs.len(),
        forall|j: int| 0 <= j < xs.len() ==> *refs[j] == xs[j],
        forall|j: int| 0 <= j < xs.len() ==> keep[j] == (xs[j] > t),
    ensures refs.filter_index(|j: int| keep[j]).len() == xs.filter(|x: u8| x > t).len(),
    decreases xs.len(),
{
    reveal(Seq::filter_index);
    reveal(Seq::filter);
    if xs.len() > 0 {
        same_count(xs.drop_last(), refs.drop_last(), keep.drop_last(), t);
        let a = |j: int| keep[j];
        let b = |j: int| keep.drop_last()[j];
        same_index(refs.drop_last(), a, b);
    }
}

proof fn same_index(refs: Seq<&u8>, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires forall|j: int| 0 <= j < refs.len() ==> #[trigger] a(j) == #[trigger] b(j),
    ensures refs.filter_index(a) == refs.filter_index(b),
    decreases refs.len(),
{
    reveal(Seq::filter_index);
    if refs.len() > 0 { same_index(refs.drop_last(), a, b); }
}

proof fn before_is_less(refs: Seq<&u8>, keep: Seq<bool>, j: int)
    requires 0 <= j < refs.len(), keep.len() == refs.len(), keep[j],
    ensures refs[..j].filter_index(|i: int| keep[i]).len() < refs.filter_index(|i: int| keep[i]).len(),
    decreases refs.len(),
{
    reveal(Seq::filter_index);
    let f = |i: int| keep[i];
    let last = refs.drop_last();
    if j == refs.len() - 1 {
        assert(refs[..j] =~= last);
    } else {
        let less = keep.drop_last();
        before_is_less(last, less, j);
        assert(last[..j] =~= refs[..j]);
        same_index(last[..j], f, |i: int| less[i]);
        same_index(last, f, |i: int| less[i]);
    }
}
// end

fn count_above(xs: &[u8; 6], t: u8) -> (ret: usize)
    ensures ret == xs@.filter(|x: u8| x > t).len(),
{
    let mut n = 0;
    let all = xs.iter();
    // hint
    let ghost refs = IteratorSpec::remaining(&all);
    // end
    let kept = all.filter(|x: &&u8|
        // hint
        -> (b: bool)
        ensures b == (**x > t)
        // end
        { **x > t });
    // hint
    let ghost keep = filter_keep(kept);
    let ghost seq = IteratorSpec::remaining(&kept);
    // end
    for x in it: kept
        invariant
            n == it.index(),
            it.snapshot@ == kept,
            it.seq() == seq,
            seq.len() <= 6,
    {
        n += 1;
    }
    // hint
    proof {
        assert forall|j: int| 0 <= j < 6 implies keep[j] == (xs@[j] > t) by {
            if keep[j] {
                let before = refs[..j].filter_index(|i: int| keep[i]);
                before_is_less(refs, keep, j);
                assert(IteratorSpec::produces(&kept)[before.len() as int]);
            }
        }
        same_count(xs@, refs, keep, t);
    }
    // end
    n
}

//@ smallest
fn smallest(xs: &[u8; 6]) -> (ret: u8)
    ensures forall|k: int| 0 <= k < 6 ==> ret <= xs[k], exists|k: int| 0 <= k < 6 && xs[k] == ret,
{
    *xs.iter().min().unwrap()
}

//@ larger
pub trait Shape {
    // hint
    spec fn size(&self) -> int;
    // end
    fn area(&self) -> (ret: u32)
        ensures ret == self.size();
}
pub struct Square(pub u16);
pub struct Oblong(pub u16, pub u16);
impl Shape for Square {
    open spec fn size(&self) -> int { self.0 * self.0 }
    fn area(&self) -> u32 {
        // hint
        assert(self.0 * self.0 <= 65535 * 65535) by (nonlinear_arith)
            requires self.0 <= 65535;
        // end
        self.0 as u32 * self.0 as u32
    }
}
impl Shape for Oblong {
    open spec fn size(&self) -> int { self.0 * self.1 }
    fn area(&self) -> u32 {
        // hint
        assert(self.0 * self.1 <= 65535 * 65535) by (nonlinear_arith)
            requires self.0 <= 65535, self.1 <= 65535;
        // end
        self.0 as u32 * self.1 as u32
    }
}
fn larger_of<A: Shape, B: Shape>(a: &A, b: &B) -> (ret: u32)
    ensures ret >= a.size(), ret >= b.size(), ret == a.size() || ret == b.size(),
{
    if a.area() >= b.area() { a.area() } else { b.area() }
}
fn larger(a: &Square, b: &Oblong) -> (ret: u32)
    ensures ret >= a.size(), ret >= b.size(), ret == a.size() || ret == b.size(),
{
    larger_of(a, b)
}

//@ twice | { v.wrapping_add(k) } => { v.wrapping_sub(k) }
// hint
spec fn plus(x: u8, k: u8) -> u8 { ((x + k) % 256) as u8 }
// end
fn apply<F: Fn(u8) -> u8>(f: F, x: u8) -> (ret: u8)
    requires forall|v: u8| f.requires((v,)),
    ensures exists|v: u8| f.ensures((x,), v) && f.ensures((v,), ret),
{
    f(f(x))
}
fn twice(x: u8, k: u8) -> (ret: u8)
    ensures ret == plus(plus(x, k), k),
{
    apply(|v: u8| -> (r: u8) ensures r == plus(v, k) { v.wrapping_add(k) }, x)
}

//@ push_pop
fn push_pop(xs: &mut Vec<u8>, a: u8, b: u8) -> (ret: (Option<u8>, usize))
    requires old(xs).len() < 100,
    ensures ret.0 == Some(b), ret.1 == old(xs).len() + 1,
{
    let v = xs;
    v.push(a);
    v.push(b);
    (v.pop(), v.len())
}

//@ add_mod
// hint
pub assume_specification [u64::overflowing_add] (x: u64, y: u64) -> (ret: (u64, bool))
    ensures ret.0 == (x + y) % 0x1_0000_0000_0000_0000, ret.1 == (x + y > u64::MAX);
// end
fn add_mod(a: u64, b: u64, m: u64) -> (ret: u64)
    requires a < m, b < m,
    ensures ret == (a + b) % m as int,
{
    let (sum, carry) = a.overflowing_add(b);
    // hint
    proof {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, a + b - m, m as int);
        assert(m * 1 + (a + b - m) == a + b);
        if a + b >= m { vstd::arithmetic::div_mod::lemma_small_mod((a + b - m) as nat, m as nat); }
        else { vstd::arithmetic::div_mod::lemma_small_mod((a + b) as nat, m as nat); }
    }
    // end
    if carry || sum >= m { sum.wrapping_sub(m) } else { sum }
}

//@ clock
fn clock(s: u32) -> (ret: (u32, u32, u32))
    ensures ret.0 * 3600 + ret.1 * 60 + ret.2 == s, ret.1 < 60, ret.2 < 60,
{
    (s / 3600, s / 60 % 60, s % 60)
}

//@ mul_high
fn mul_high(a: u64, b: u64) -> (ret: u64)
    requires a < 0x8000_0000_0000_0000, b < 0x8000_0000_0000_0000,
    ensures ret == a * b / 0x1_0000_0000_0000_0000,
{
    let (a1, a0) = (a >> 32, a & 0xffff_ffff);
    let (b1, b0) = (b >> 32, b & 0xffff_ffff);
    // hint
    assert(forall|x: u64| #[trigger] (x >> 32) == x / 0x1_0000_0000) by (bit_vector);
    assert(forall|x: u64| #[trigger] (x & 0xffff_ffff) == x % 0x1_0000_0000) by (bit_vector);
    assert(a1 * b0 <= 0x7fff_ffff * 0xffff_ffff) by (nonlinear_arith)
        requires a1 <= 0x7fff_ffff, b0 <= 0xffff_ffff;
    assert(a0 * b1 <= 0xffff_ffff * 0x7fff_ffff) by (nonlinear_arith)
        requires a0 <= 0xffff_ffff, b1 <= 0x7fff_ffff;
    assert(a1 * b1 <= 0x7fff_ffff * 0x7fff_ffff) by (nonlinear_arith)
        requires a1 <= 0x7fff_ffff, b1 <= 0x7fff_ffff;
    assert(a0 * b0 <= 0xffff_ffff * 0xffff_ffff) by (nonlinear_arith)
        requires a0 <= 0xffff_ffff, b0 <= 0xffff_ffff;
    assert(a * b == a1 * b1 * 0x1_0000_0000_0000_0000 + (a1 * b0 + a0 * b1) * 0x1_0000_0000 + a0 * b0)
        by (nonlinear_arith)
        requires a == a1 * 0x1_0000_0000 + a0, b == b1 * 0x1_0000_0000 + b0;
    // end
    let mid = a1 * b0 + ((a0 * b0) >> 32);
    let low = a0 * b1 + (mid & 0xffff_ffff);
    a1 * b1 + (mid >> 32) + (low >> 32)
}

//@ unit
// hint
use vstd::std_specs::cmp::gt_ensures;
broadcast axiom fn compares_as_ieee(x: f32, y: f32, o: bool)
    ensures #[trigger] gt_ensures(x, y, o) ==> o == (x > y);
// end
fn unit(x: f32) -> (ret: f32)
    ensures 0.0f32 <= ret <= 1.0f32, 0.0f32 <= x <= 1.0f32 ==> ret.ieee_eq(x),
{
    // hint
    broadcast use compares_as_ieee;
    assert(0.0f32 <= 1.0f32 && 0.0f32 <= 0.0f32 && 1.0f32 <= 1.0f32) by (bit_vector);
    assert(x > 1.0f32 ==> !(x <= 1.0f32)) by (bit_vector);
    assert(x > 0.0f32 ==> x.ieee_eq(x)) by (bit_vector);
    assert(x > 0.0f32 && !(x > 1.0f32) ==> 0.0f32 <= x <= 1.0f32) by (bit_vector);
    assert(!(x > 0.0f32) && 0.0f32 <= x ==> 0.0f32.ieee_eq(x)) by (bit_vector);
    // end
    if x > 1.0 { 1.0 } else if x > 0.0 { x } else { 0.0 }
}

//@ to_byte
// hint
use vstd::float::float_cast_spec;
use vstd::std_specs::ops::{mul_ensures, MulSpec};
broadcast axiom fn can_multiply(x: f32, y: f32)
    ensures #[trigger] x.mul_req(y);
broadcast axiom fn multiplies_as_ieee(x: f32, y: f32, o: f32)
    ensures #[trigger] mul_ensures(x, y, o) ==> o == x * y;
broadcast axiom fn casts_as_ieee(x: f32, n: u8)
    ensures #[trigger] float_cast_spec(x, n) ==> n == x as u8;
// end
fn to_byte(t: f32) -> (ret: u8)
    requires 0.0f32 <= t <= 1.0f32,
    ensures ret as f32 <= t * 255.0f32, t * 255.0f32 < ret as f32 + 1.0f32,
{
    // hint
    broadcast use {can_multiply, multiplies_as_ieee, casts_as_ieee};
    assert(0.0f32 <= t <= 1.0f32 ==> ((t * 255.0f32) as u8) as f32 <= t * 255.0f32
        && t * 255.0f32 < ((t * 255.0f32) as u8) as f32 + 1.0f32) by (bit_vector);
    // end
    (t * 255.0) as u8
}

//@ middle
// hint
use vstd::std_specs::ops::*;
broadcast axiom fn can_calculate(x: f32, y: f32)
    ensures #[trigger] x.add_req(y), #[trigger] x.sub_req(y), #[trigger] x.mul_req(y);
broadcast axiom fn adds_as_ieee(x: f32, y: f32, o: f32)
    ensures #[trigger] add_ensures(x, y, o) ==> o == x + y;
broadcast axiom fn subtracts_as_ieee(x: f32, y: f32, o: f32)
    ensures #[trigger] sub_ensures(x, y, o) ==> o == x - y;
broadcast axiom fn multiplies_as_ieee(x: f32, y: f32, o: f32)
    ensures #[trigger] mul_ensures(x, y, o) ==> o == x * y;
#[verifier::rlimit(infinity)]
proof fn is_between(a: f32, b: f32)
    requires -1.0e6f32 <= a <= b <= 1.0e6f32,
    ensures a <= a + (b - a) * 0.5f32 <= b,
{
    assert(-1.0e6f32 <= a <= b <= 1.0e6f32 ==> a <= a + (b - a) * 0.5f32 <= b) by (bit_vector);
}
// end
fn middle(a: f32, b: f32) -> (ret: f32)
    requires -1.0e6f32 <= a <= b <= 1.0e6f32,
    ensures a <= ret <= b,
{
    // hint
    broadcast use {can_calculate, adds_as_ieee, subtracts_as_ieee, multiplies_as_ieee};
    proof { is_between(a, b); }
    // end
    a + (b - a) * 0.5
}

//@ magnitude
// hint
pub assume_specification [f64::to_bits] (x: f64) -> (ret: u64)
    ensures ret == f64_to_bits(x);
pub assume_specification [f64::from_bits] (x: u64) -> (ret: f64)
    ensures f64_to_bits(ret) == x;
// end
fn magnitude(x: f64) -> (ret: f64)
    ensures f64_to_bits(ret) == f64_to_bits(x) % 0x8000_0000_0000_0000,
{
    // hint
    assert(forall|x: u64| #[trigger] (x & !0x8000_0000_0000_0000) == x % 0x8000_0000_0000_0000) by (bit_vector);
    assert(1u64 << 63 == 0x8000_0000_0000_0000) by (bit_vector);
    // end
    f64::from_bits(x.to_bits() & !(1 << 63))
}

//@ copy
fn copy(from: &[u8], to: &mut [u8])
    requires from.len() == old(to).len(),
    ensures final(to)@ == from@,
{
    let (p, q) = (from.as_ptr(), to.as_mut_ptr());
    let mut i = 0;
    while i < from.len()
        invariant i <= from.len(), from.len() == to.len(), forall|k: int| 0 <= k < i ==> to[k] == from[k],
        decreases from.len() - i,
    {
        // SAFETY: `i` is below the length of both.
        unsafe { *q.add(i) = *p.add(i) };
        i += 1;
    }
}

//@ swap_at
fn swap_at(s: &mut [u32], i: usize, j: usize)
    requires i < old(s).len(), j < old(s).len(),
    ensures final(s)[i as int] == old(s)[j as int], final(s)[j as int] == old(s)[i as int],
{
    let p = s.as_mut_ptr();
    // SAFETY: both are below the length.
    unsafe { core::ptr::swap(p.add(i), p.add(j)) }
}

//@ first_word
fn first_word(s: &[u8]) -> (ret: u32)
    requires s.len() >= 4,
    ensures ret == s[0] as u32 | (s[1] as u32) << 8 | (s[2] as u32) << 16 | (s[3] as u32) << 24,
{
    // SAFETY: there are four bytes, and they need not be aligned.
    u32::from_le(unsafe { s.as_ptr().cast::<u32>().read_unaligned() })
}
