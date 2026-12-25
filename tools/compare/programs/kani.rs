// What Kani is given beside the functions of `verif.rs`: a harness for each, and an
// invariant for the loops that do not end within a few steps.
//
// A harness checks what the contract says. Where the contract is about a slice of any
// length, the harness is about every slice of up to eight elements, which is how Kani is
// used: `bounded` marks those, and with them what was not shown.

//@ sat_add
#[kani::proof]
fn check() {
    let (a, b): (u16, u16) = (kani::any(), kani::any());
    let ret = sat_add(a, b);
    assert!(ret as u32 == (a as u32 + b as u32).min(65535));
}

//@ midpoint
#[kani::proof]
fn check() {
    let (a, b): (u32, u32) = (kani::any(), kani::any());
    kani::assume(a <= b);
    let ret = midpoint(a, b);
    assert!(ret as u64 == (a as u64 + b as u64) / 2);
}

//@ round_up
#[kani::proof]
fn check() {
    let (x, a): (u32, u32) = (kani::any(), kani::any());
    kani::assume(a > 0 && a & (a - 1) == 0 && x <= u32::MAX - a);
    let ret = round_up(x, a);
    assert!(ret & (a - 1) == 0 && ret >= x && ret - x < a);
}

//@ abs_diff
#[kani::proof]
fn check() {
    let (a, b): (i32, i32) = (kani::any(), kani::any());
    let ret = abs_diff(a, b);
    assert!(ret as i64 == if a > b { a as i64 - b as i64 } else { b as i64 - a as i64 });
}

//@ is_power
#[kani::proof]
#[kani::unwind(33)]
fn check() {
    let x: u32 = kani::any();
    let ret = is_power(x);
    let mut any = false;
    for k in 0..32 {
        any |= x == 1 << k;
    }
    assert!(ret == any);
}

//@ swap_bytes
#[kani::proof]
fn check() {
    let x: u32 = kani::any();
    let ret = swap_bytes(x);
    assert!(ret & 0xff == x >> 24 && (ret >> 8) & 0xff == (x >> 16) & 0xff);
    assert!((ret >> 16) & 0xff == (x >> 8) & 0xff && ret >> 24 == x & 0xff);
}

//@ days_in_month
#[kani::proof]
fn check() {
    let (y, m): (u16, u8) = (kani::any(), kani::any());
    kani::assume(1 <= m && m <= 12);
    let ret = days_in_month(y, m);
    assert!(28 <= ret && ret <= 31);
    assert!((ret == 31) == (m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12));
    assert!((ret == 29) == (m == 2 && y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)));
}

//@ isqrt
//@ loop #[kani::loop_invariant(r <= 255 && r as u32 * r as u32 <= n as u32)]
#[kani::proof]
fn check() {
    let n: u16 = kani::any();
    let ret = isqrt(n);
    assert!(ret as u32 * ret as u32 <= n as u32);
    assert!((n as u32) < (ret as u32 + 1) * (ret as u32 + 1));
}

//@ sum_to
//@ loop #[kani::loop_invariant(1 <= i && i <= n + 1 && s as u64 * 2 == i as u64 * (i as u64 - 1))]
#[kani::proof]
fn check() {
    let n: u32 = kani::any();
    kani::assume(n < 65535);
    let ret = sum_to(n);
    assert!(ret * 2 == n * (n + 1));
}

//@ divide
//@ loop #[kani::loop_invariant(r <= a && q <= a - r && a as u32 == q as u32 * b as u32 + r as u32)]
#[kani::proof]
fn check() {
    let (a, b): (u16, u16) = (kani::any(), kani::any());
    kani::assume(b > 0);
    let ret = divide(a, b);
    assert!(ret.1 < b);
    assert!(a as u32 == ret.0 as u32 * b as u32 + ret.1 as u32);
}

//@ log2
#[kani::proof]
#[kani::unwind(33)]
fn check() {
    let x: u32 = kani::any();
    kani::assume(x > 0);
    let ret = log2(x);
    assert!(ret < 32 && 1 << ret <= x && (x as u64) < 2u64 << ret);
}

//@ next_light
#[kani::proof]
fn check() {
    let k: u8 = kani::any();
    kani::assume(k < 3);
    let light = || match k {
        0 => Light::Red,
        1 => Light::Green,
        _ => Light::Yellow,
    };
    let ret = next_light(light());
    assert!(matches!(ret, Light::Green) == matches!(light(), Light::Red));
    assert!(matches!(ret, Light::Red) == matches!(light(), Light::Yellow));
}

//@ intersect
#[kani::proof]
fn check() {
    let rect = || Rect { x0: kani::any(), y0: kani::any(), x1: kani::any(), y1: kani::any() };
    let (a, b, x, y) = (rect(), rect(), kani::any(), kani::any());
    match intersect(&a, &b, x, y) {
        Some(r) => assert!(inside(&r, x, y) == (inside(&a, x, y) && inside(&b, x, y))),
        None => assert!(!(inside(&a, x, y) && inside(&b, x, y))),
    }
}

//@ transfer
#[kani::proof]
fn check() {
    let (f, t, amount): (u32, u32, u32) = (kani::any(), kani::any(), kani::any());
    let (mut from, mut to) = (Account { balance: f }, Account { balance: t });
    let ret = transfer(&mut from, &mut to, amount);
    assert!(from.balance as u64 + to.balance as u64 == f as u64 + t as u64);
    assert!(!ret || from.balance as u64 == f as u64 - amount as u64);
}

//@ ring_push
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let mut r = Ring { buf: kani::any(), head: kani::any(), len: kani::any() };
    kani::assume(r.head < 8 && r.len <= 8);
    let (buf, len, v) = (r.buf, r.len, kani::any());
    let ret = r.ring_push(v);
    assert!(r.head < 8 && r.len <= 8 && ret == (len < 8));
    assert!(!ret || r.len == len + 1 && r.buf[(r.head + len) % 8] == v);
    for i in 0..8 {
        assert!(i >= len || r.buf[(r.head + i) % 8] == buf[(r.head + i) % 8]);
    }
}

//@ hex_digit
#[kani::proof]
fn check() {
    let c: u8 = kani::any();
    let ret = hex_digit(c);
    assert!(ret.is_some() == (48 <= c && c <= 57 || 97 <= c && c <= 102));
    assert!(ret.is_none_or(|v| v < 16 && c == if v < 10 { v + 48 } else { v - 10 + 97 }));
}

//@ read_u32
#[kani::proof]
fn check() {
    let b: [u8; 4] = kani::any();
    let ret = read_u32(&b);
    assert!(ret & 0xff == b[0] as u32 && (ret >> 8) & 0xff == b[1] as u32);
    assert!((ret >> 16) & 0xff == b[2] as u32 && ret >> 24 == b[3] as u32);
}

//@ max | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let all: [u8; 8] = kani::any();
    let xs = kani::slice::any_slice_of_array(&all);
    kani::assume(xs.len() > 0);
    let ret = max(xs);
    assert!(xs.iter().all(|x| *x <= ret) && xs.iter().any(|x| *x == ret));
}

//@ find | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let all: [u8; 8] = kani::any();
    let (xs, v) = (kani::slice::any_slice_of_array(&all), kani::any());
    let ret = find(xs, v);
    assert!(ret == xs.iter().position(|x| *x == v));
}

//@ binary_search | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let all: [u32; 8] = kani::any();
    let (xs, v) = (kani::slice::any_slice_of_array(&all), kani::any());
    kani::assume((1..xs.len()).all(|i| xs[i - 1] <= xs[i]));
    let ret = binary_search(xs, v);
    assert!(ret == xs.iter().any(|x| *x == v));
}

//@ is_sorted | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let all: [u32; 8] = kani::any();
    let xs = kani::slice::any_slice_of_array(&all);
    let ret = is_sorted(xs);
    assert!(ret == (1..xs.len()).all(|i| xs[i - 1] <= xs[i]));
}

//@ fill | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let (all, n, v): ([u8; 8], usize, u8) = (kani::any(), kani::any(), kani::any());
    kani::assume(n <= 8);
    let mut xs = all[..n].to_vec();
    fill(&mut xs, v);
    assert!(xs.len() == n && xs.iter().all(|x| *x == v));
}

//@ reverse | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let (all, n): ([u8; 8], usize) = (kani::any(), kani::any());
    kani::assume(n <= 8);
    let mut xs = all[..n].to_vec();
    reverse(&mut xs);
    assert!(xs.len() == n && (0..n).all(|k| xs[k] == all[n - 1 - k]));
}

//@ sum | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let all: [u8; 8] = kani::any();
    let xs = kani::slice::any_slice_of_array(&all);
    kani::assume(0 < xs.len());
    let ret = sum(xs);
    assert!(ret as usize <= 255 * xs.len() && ret >= xs[0] as u32);
}

//@ insertion_sort | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let (all, n): ([u8; 8], usize) = (kani::any(), kani::any());
    kani::assume(n <= 8);
    let mut xs = all[..n].to_vec();
    insertion_sort(&mut xs);
    assert!(xs.len() == n && (1..n).all(|i| xs[i - 1] <= xs[i]));
}

//@ count_above
#[kani::proof]
#[kani::unwind(7)]
fn check() {
    let (xs, t): ([u8; 6], u8) = (kani::any(), kani::any());
    let ret = count_above(&xs, t);
    assert!(ret == xs.iter().filter(|x| **x > t).count());
}

//@ smallest
#[kani::proof]
#[kani::unwind(7)]
fn check() {
    let xs: [u8; 6] = kani::any();
    let ret = smallest(&xs);
    assert!(xs.iter().all(|x| ret <= *x) && xs.contains(&ret));
}

//@ larger
#[kani::proof]
fn check() {
    let (a, b) = (Square(kani::any()), Oblong(kani::any(), kani::any()));
    let ret = larger(&a, &b);
    assert!(ret >= a.area() && ret >= b.area() && (ret == a.area() || ret == b.area()));
}

//@ twice
#[kani::proof]
fn check() {
    let (x, k): (u8, u8) = (kani::any(), kani::any());
    assert!(twice(x, k) == x.wrapping_add(k).wrapping_add(k));
}

//@ push_pop | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let (all, n, a, b): ([u8; 8], usize, u8, u8) =
        (kani::any(), kani::any(), kani::any(), kani::any());
    kani::assume(n <= 8);
    let mut xs = all[..n].to_vec();
    let ret = push_pop(&mut xs, a, b);
    assert!(ret.0 == Some(b) && ret.1 == n + 1);
}

//@ add_mod
#[kani::proof]
fn check() {
    let (a, b, m): (u64, u64, u64) = (kani::any(), kani::any(), kani::any());
    kani::assume(a < m && b < m);
    let ret = add_mod(a, b, m);
    assert!(ret as u128 == (a as u128 + b as u128) % m as u128);
}

//@ clock
#[kani::proof]
fn check() {
    let s: u32 = kani::any();
    let ret = clock(s);
    assert!(ret.0 * 3600 + ret.1 * 60 + ret.2 == s && ret.1 < 60 && ret.2 < 60);
}

//@ mul_high
#[kani::proof]
fn check() {
    let (a, b): (u64, u64) = (kani::any(), kani::any());
    kani::assume(a < 1 << 63 && b < 1 << 63);
    let ret = mul_high(a, b);
    assert!(ret as u128 == (a as u128 * b as u128) >> 64);
}

//@ unit
#[kani::proof]
fn check() {
    let x: f32 = kani::any();
    let ret = unit(x);
    assert!(0.0 <= ret && ret <= 1.0 && (!(0.0 <= x && x <= 1.0) || ret == x));
}

//@ to_byte
#[kani::proof]
fn check() {
    let t: f32 = kani::any();
    kani::assume(0.0 <= t && t <= 1.0);
    let ret = to_byte(t);
    assert!(ret as f32 <= t * 255.0 && t * 255.0 < ret as f32 + 1.0);
}

//@ middle
#[kani::proof]
fn check() {
    let (a, b): (f32, f32) = (kani::any(), kani::any());
    kani::assume(-1.0e6 <= a && a <= b && b <= 1.0e6);
    let ret = middle(a, b);
    assert!(a <= ret && ret <= b);
}

//@ magnitude
#[kani::proof]
fn check() {
    let x: f64 = kani::any();
    let ret = magnitude(x);
    assert!(ret == x.abs() || x.is_nan());
}

//@ copy | bounded
#[kani::proof]
#[kani::unwind(9)]
fn check() {
    let (from, mut to, n): ([u8; 8], [u8; 8], usize) = (kani::any(), kani::any(), kani::any());
    kani::assume(n <= 8);
    copy(&from[..n], &mut to[..n]);
    assert!((0..n).all(|i| to[i] == from[i]));
}

//@ swap_at | bounded
#[kani::proof]
fn check() {
    let (mut all, n): ([u32; 8], usize) = (kani::any(), kani::any());
    let (i, j): (usize, usize) = (kani::any(), kani::any());
    kani::assume(n <= 8 && i < n && j < n);
    let (a, b) = (all[i], all[j]);
    swap_at(&mut all[..n], i, j);
    assert!(all[i] == b && all[j] == a);
}

//@ first_word | bounded
#[kani::proof]
fn check() {
    let all: [u8; 8] = kani::any();
    let s = kani::slice::any_slice_of_array(&all);
    kani::assume(s.len() >= 4);
    let ret = first_word(s);
    assert!(ret == s[0] as u32 | (s[1] as u32) << 8 | (s[2] as u32) << 16 | (s[3] as u32) << 24);
}
