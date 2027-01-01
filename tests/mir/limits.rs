//! Numbers of which not each is allowed: a `NonZero` is not 0, a `Duration` has less than a
//! second in its nanoseconds, and a `Layout` is aligned to a power of two.

use crate::support::{SPEC, agrees, none_is_proved, rustc, sweep, told_apart};
use std::alloc::Layout;
use std::fmt::Write;
use std::time::Duration;

#[test]
fn a_number_that_is_not_0_is_none() {
    told_apart(
        r#"
use std::num::{NonZero, NonZeroU8, NonZeroU32, NonZeroI32, NonZeroUsize};
spec! { ensures: ret == 100 / n.get() }
pub fn part(n: NonZeroU32) -> u32 { 100 / n.get() }
spec! { ensures: ret > 1 }
pub fn part_cannot_prove_this(n: NonZeroU32) -> u32 { n.get() }

spec! { ensures: ret.is_some() == (x != 0) && (x == 0 || ret.unwrap().get() == x) }
pub fn made(x: u32) -> Option<NonZeroU32> { NonZeroU32::new(x) }
spec! { ensures: ret.is_some() }
pub fn made_cannot_prove_this(x: u32) -> Option<NonZeroU32> { NonZeroU32::new(x) }

spec! { requires: x != 0, ensures: ret.get() == x }
pub fn unchecked(x: u32) -> NonZeroU32 { unsafe { NonZeroU32::new_unchecked(x) } }
spec! { ensures: ret.get() == x }
pub fn unchecked_cannot_prove_this(x: u32) -> NonZeroU32 {
    unsafe { NonZeroU32::new_unchecked(x) }
}

spec! { ensures: ret.get() == x.max(1) }
pub fn least(x: u8) -> NonZeroU8 { NonZeroU8::new(x).unwrap_or(NonZeroU8::MIN) }
spec! { ensures: ret.get() == x }
pub fn least_cannot_prove_this(x: u8) -> NonZeroU8 { NonZeroU8::new(x).unwrap_or(NonZeroU8::MIN) }

spec! { ensures: ret.get() == 5 }
pub fn constant() -> NonZeroU8 { const N: NonZeroU8 = NonZeroU8::new(5).unwrap(); N }
spec! { ensures: ret.get() == 4 }
pub fn constant_cannot_prove_this() -> NonZeroU8 {
    const N: NonZeroU8 = NonZeroU8::new(5).unwrap();
    N
}

spec! { ensures: ret == n.get().leading_zeros() && ret < 64 }
pub fn zeros(n: NonZero<u64>) -> u32 { n.leading_zeros() }
spec! { ensures: ret < 63 }
pub fn zeros_cannot_prove_this(n: NonZero<u64>) -> u32 { n.leading_zeros() }

spec! { ensures: ret.get() > n.get() || n.get() == u8::MAX }
pub fn more(n: NonZeroU8) -> NonZeroU8 { n.saturating_add(1) }
spec! { ensures: ret.get() > n.get() }
pub fn more_cannot_prove_this(n: NonZeroU8) -> NonZeroU8 { n.saturating_add(1) }

spec! { ensures: ret.is_some() == (n.get() < 128) && (ret.is_none() || ret.unwrap().get() == n.get() * 2) }
pub fn twice(n: NonZeroU8) -> Option<NonZeroU8> { n.checked_mul(NonZeroU8::new(2).unwrap()) }
spec! { ensures: ret.is_some() }
pub fn twice_cannot_prove_this(n: NonZeroU8) -> Option<NonZeroU8> {
    n.checked_mul(NonZeroU8::new(2).unwrap())
}

spec! { ensures: ret == a.get().max(b.get()) }
pub fn larger(a: NonZeroUsize, b: NonZeroUsize) -> usize {
    if a < b { b.into() } else { usize::from(a) }
}
spec! { ensures: ret == a.get() }
pub fn larger_cannot_prove_this(a: NonZeroUsize, b: NonZeroUsize) -> usize {
    if a < b { b.into() } else { usize::from(a) }
}

// What a loop leaves in one is not 0 either.
spec! { ensures: ret <= 7 }
pub fn halved(s: &[u8], mut n: NonZeroUsize) -> usize {
    for _ in s {
        if let Some(m) = NonZeroUsize::new(n.get() / 2) { n = m; }
    }
    7 / n.get()
}
spec! { ensures: ret <= 7 }
pub fn halved_cannot_prove_this(s: &[u8], mut n: usize) -> usize {
    for _ in s { n = n / 2; }
    7 / n
}

pub struct Parts { pub by: Option<NonZeroI32>, pub all: Vec<NonZeroU8> }
spec! { ensures: true }
pub fn inside(p: &Parts) -> i32 {
    let by = p.by.map_or(1, |n| n.get());
    let mut t = 0u32;
    for x in &p.all { t ^= 256 / x.get() as u32; }
    (t as i32).wrapping_div(by)
}
spec! { ensures: ret != 0 }
pub fn inside_cannot_prove_this(p: &Parts) -> i32 { p.by.map_or(1, |n| n.get()) - 1 }

spec! { ensures: true }
pub fn printed(n: NonZeroU8) -> String { format!("{n} {n:?}") }
"#,
    );
}

/// 0 gets in no other way: rustc has a place for `None` in there.
/// `NonZeroU32` is another name of `NonZero<u32>`, and rustc prints that one. Where the field is
/// of a type that is called so and is the crate's own, they have nothing to do with each other.
#[test]
fn a_number_that_is_not_0_has_two_names() {
    told_apart(
        r#"
use std::marker::PhantomData;
pub struct Idx<T> { raw: core::num::NonZeroU32, of: PhantomData<fn() -> T> }
impl<T> Idx<T> {
    spec! { ensures: ret as u64 + 1 == self.raw.get() as u64 }
    pub fn index(&self) -> usize { self.raw.get() as usize - 1 }
    spec! { ensures: ret < 9 }
    pub fn index_cannot_prove_this(&self) -> usize { self.raw.get() as usize - 1 }
    spec! { requires: i < 1000, ensures: ret.index() == i }
    pub fn new(i: usize) -> Self {
        Idx { raw: core::num::NonZeroU32::new(i as u32 + 1).unwrap(), of: PhantomData }
    }
    spec! { requires: i < 1000, ensures: ret.index() == i + 1 }
    pub fn new_cannot_prove_this(i: usize) -> Self {
        Idx { raw: core::num::NonZeroU32::new(i as u32 + 1).unwrap(), of: PhantomData }
    }
}
spec! { ensures: ret == xs.get(at.index()).copied() }
pub fn find(xs: &[u8], at: &Idx<u8>) -> Option<u8> { xs.get(at.index()).copied() }
spec! { ensures: ret == xs.get(at.index() + 1).copied() }
pub fn find_cannot_prove_this(xs: &[u8], at: &Idx<u8>) -> Option<u8> { xs.get(at.index()).copied() }

pub mod own {
    pub struct NonZeroU32(pub u32);
    pub struct Of<T> { pub raw: NonZeroU32, pub of: T }
    impl<T> Of<T> {
        spec! { ensures: ret == self.raw.0 }
        pub fn raw(&self) -> u32 { self.raw.0 }
        spec! { ensures: ret != 0 }
        pub fn raw_cannot_prove_this(&self) -> u32 { self.raw.0 }
    }
}
"#,
    );
}

#[test]
fn a_number_that_is_not_0_is_not_made_of_bytes() {
    none_is_proved(
        r#"
use std::num::NonZeroU32;
spec! { ensures: true }
pub fn transmuted_cannot_prove_this(n: u32) -> NonZeroU32 { unsafe { std::mem::transmute(n) } }
spec! { ensures: true }
pub fn zeroed_cannot_prove_this() -> NonZeroU32 { unsafe { std::mem::zeroed() } }
spec! { ensures: ret == 0 }
pub fn read_cannot_prove_this(n: &u32) -> u32 {
    let p = n as *const u32 as *const NonZeroU32;
    unsafe { (*p).get() }
}
"#,
    );
}

#[test]
fn a_time_is_seconds_and_less_than_one_more() {
    told_apart(
        r#"
use std::time::Duration;
spec! { ensures: ret.as_nanos() == d.as_secs() as u128 * 1_000_000_000 + d.subsec_nanos() as u128 }
pub fn same(d: Duration) -> Duration { d }
spec! { ensures: ret < 999_999_999 }
pub fn below_a_second_cannot_prove_this(d: Duration) -> u32 { d.subsec_nanos() }
spec! { ensures: ret < 1_000_000_000 }
pub fn below_a_second(d: Duration) -> u32 { d.subsec_nanos() }

spec! { ensures: ret.as_millis() == ms as u128 }
pub fn millis(ms: u64) -> Duration { Duration::from_millis(ms) }
spec! { ensures: ret.as_micros() == ms as u128 }
pub fn millis_cannot_prove_this(ms: u64) -> Duration { Duration::from_millis(ms) }

spec! { ensures: ret <= limit && ret <= d }
pub fn capped(d: Duration, limit: Duration) -> Duration { if d > limit { limit } else { d } }
spec! { ensures: ret < limit }
pub fn capped_cannot_prove_this(d: Duration, limit: Duration) -> Duration {
    if d > limit { limit } else { d }
}

spec! {
    requires: a.as_secs() < 1000 && b.as_secs() < 1000,
    ensures: ret.as_nanos() == a.as_nanos() + b.as_nanos(),
}
pub fn sum(a: Duration, b: Duration) -> Duration { a + b }
// The sum of two can be more than there is.
spec! { ensures: ret >= a }
pub fn sum_cannot_prove_this(a: Duration, b: Duration) -> Duration { a + b }

spec! { ensures: ret.is_some() == (b <= a) }
pub fn left(a: Duration, b: Duration) -> Option<Duration> { a.checked_sub(b) }
spec! { ensures: ret == Duration::ZERO }
pub fn left_cannot_prove_this(a: Duration, b: Duration) -> Duration { a - b }

spec! { requires: a.as_secs() < 1000, ensures: ret.as_secs() < 2001 && ret > a }
pub fn more(a: Duration) -> Duration {
    let mut b = a * 2;
    b += Duration::from_millis(1500) / 2;
    b
}
spec! { requires: a.as_secs() < 1000, ensures: ret.as_secs() < 2000 }
pub fn more_cannot_prove_this(a: Duration) -> Duration {
    let mut b = a * 2;
    b += Duration::from_millis(1500) / 2;
    b
}

spec! { ensures: ret.as_nanos() * 3 <= d.as_nanos() }
pub fn part(d: Duration) -> Duration { d / 3 }
spec! { ensures: ret <= d }
pub fn part_cannot_prove_this(d: Duration, k: u32) -> Duration { d / k }

spec! { requires: n < 1_000_000_000, ensures: ret.subsec_nanos() == n }
pub fn new(s: u64, n: u32) -> Duration { Duration::new(s, n) }
spec! { requires: n < 1_000_000_001, ensures: ret.subsec_nanos() == n }
pub fn new_cannot_prove_this(s: u64, n: u32) -> Duration { Duration::new(s, n) }

pub struct Timer { pub left: Duration, pub rounds: u32 }
spec! { ensures: t.left <= old(t.left) }
pub fn tick(t: &mut Timer, by: Duration) {
    t.left = t.left.saturating_sub(by);
    t.rounds = t.rounds.wrapping_add(1);
}
spec! { ensures: t.left < old(t.left) }
pub fn tick_cannot_prove_this(t: &mut Timer, by: Duration) { t.left = t.left.saturating_sub(by); }

spec! { ensures: true }
pub fn printed(d: Duration) -> String { format!("{d:?}") }
"#,
    );
}

/// What each operation does to times at the ends of what there is, against the library itself.
#[test]
fn random_times_are_added_up_as_the_library_does() {
    if rustc().is_none() {
        return;
    }
    let (seed, cases, mut dice) = sweep(60);
    let mut text = format!("{SPEC}use std::time::Duration;\n");
    let mut wanted = Vec::new();
    let mut shown = Vec::new();
    let is = |name: &str, d: Duration| {
        format!(
            "{name}.as_secs() == {} && {name}.subsec_nanos() == {}",
            d.as_secs(),
            d.subsec_nanos()
        )
    };
    for i in 0..cases as usize {
        let mut time = || {
            let some = dice.roll(100_000) as u64 * 77_777;
            let secs = [0, 1, u64::MAX, u64::MAX - 1, u64::MAX / 2, some][dice.roll(6)];
            let nanos =
                [0, 1, 999_999_999, 500_000_000, (some % 1_000_000_000) as u32][dice.roll(5)];
            Duration::new(secs, nanos)
        };
        let (a, b) = (time(), time());
        let some = dice.roll(1 << 30) as u32;
        let k = [0, 1, 2, 3, 1000, u32::MAX, some][dice.roll(7)];
        let x = [0, 1, 999, 1_000_000_000, u64::MAX, u64::from(some) * 12_345][dice.roll(6)];
        let gives = |d: Option<Duration>| d.map(|d| ("Duration", is("ret", d)));
        let may = |d: Option<Duration>| {
            let is = d.map_or("ret.is_none()".into(), |d| {
                format!("ret.is_some() && {}", is("ret.unwrap()", d))
            });
            Some(("Option<Duration>", is))
        };
        let (body, gives) = match dice.roll(21) {
            0 => ("a + b", gives(a.checked_add(b))),
            1 => ("a - b", gives(a.checked_sub(b))),
            2 => ("a * k", gives(a.checked_mul(k))),
            3 => ("k * a", gives(a.checked_mul(k))),
            4 => ("a / k", gives(a.checked_div(k))),
            5 => ("a.checked_add(b)", may(a.checked_add(b))),
            6 => ("a.checked_sub(b)", may(a.checked_sub(b))),
            7 => ("a.checked_mul(k)", may(a.checked_mul(k))),
            8 => ("a.checked_div(k)", may(a.checked_div(k))),
            9 => ("a.saturating_add(b)", gives(Some(a.saturating_add(b)))),
            10 => ("a.saturating_sub(b)", gives(Some(a.saturating_sub(b)))),
            11 => ("a.saturating_mul(k)", gives(Some(a.saturating_mul(k)))),
            12 => ("a.abs_diff(b)", gives(Some(a.abs_diff(b)))),
            13 => ("Duration::from_millis(x)", gives(Some(Duration::from_millis(x)))),
            14 => ("Duration::from_micros(x)", gives(Some(Duration::from_micros(x)))),
            15 => ("Duration::from_nanos(x)", gives(Some(Duration::from_nanos(x)))),
            16 => {
                let nanos = b.subsec_nanos().saturating_mul(k.min(4));
                let more = Duration::from_nanos(nanos.into());
                let all = Duration::from_secs(a.as_secs()).checked_add(more);
                (
                    "Duration::new(a.as_secs(), b.subsec_nanos().saturating_mul(k.min(4)))",
                    gives(all),
                )
            }
            17 => ("a.as_millis()", Some(("u128", format!("ret == {}", a.as_millis())))),
            18 => ("a.as_micros()", Some(("u128", format!("ret == {}", a.as_micros())))),
            19 => ("a.subsec_micros()", Some(("u32", format!("ret == {}", a.subsec_micros())))),
            _ => ("a < b", Some(("bool", format!("ret == {}", a < b)))),
        };
        let given = format!("{} && {} && k == {k} && x == {x}", is("a", a), is("b", b));
        let mut add = |name: String, holds: bool, ret: &str, says: &str| {
            let _ = writeln!(text, "/// requires: {given}\n/// ensures: {says}");
            let _ = writeln!(
                text,
                "pub fn {name}(a: Duration, b: Duration, k: u32, x: u64) -> {ret} {{ {body} }}"
            );
            wanted.push((name, i, holds));
        };
        match &gives {
            None => add(format!("panics{i}"), false, "Duration", "true"),
            Some((ret, says)) => {
                add(format!("good{i}"), true, ret, says);
                add(format!("bad{i}"), false, ret, &format!("!({says})"));
            }
        }
        shown.push(format!("{body} with {given}"));
    }
    let dir = std::env::temp_dir().join(format!("verif-times-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    agrees(&dir, &text, &wanted, |i| shown[i].clone());
}

#[test]
fn a_layout_is_a_size_and_a_power_of_two() {
    told_apart(
        r#"
use std::alloc::{Layout, LayoutError};
spec! { requires: align.is_power_of_two() && size <= 1000 && align <= 4096, ensures: ret == size }
pub fn has_its_size(size: usize, align: usize) -> usize {
    Layout::from_size_align(size, align).unwrap().size()
}
spec! { requires: align.is_power_of_two(), ensures: ret == size }
pub fn has_its_size_cannot_prove_this(size: usize, align: usize) -> usize {
    Layout::from_size_align(size, align).unwrap().size()
}
spec! { ensures: ret.is_ok() }
pub fn made_cannot_prove_this(size: usize, align: usize) -> Result<Layout, LayoutError> {
    Layout::from_size_align(size, align)
}
spec! { requires: size <= 64, ensures: ret.size() == size && ret.align() == 8 }
pub fn unchecked(size: usize) -> Layout {
    unsafe { Layout::from_size_align_unchecked(size, 8) }
}
spec! { ensures: ret.size() == size }
pub fn unchecked_cannot_prove_this(size: usize) -> Layout {
    unsafe { Layout::from_size_align_unchecked(size, 8) }
}
spec! { ensures: ret.0 == 24 && ret.1 == 8 && ret.2 == 4 }
pub fn of_types() -> (usize, usize, usize) {
    let l = Layout::array::<u64>(3).unwrap();
    (l.size(), l.align(), Layout::new::<u32>().align())
}
spec! { ensures: ret == (n <= isize::MAX as usize / 4) }
pub fn many(n: usize) -> bool { Layout::array::<u32>(n).is_ok() }
spec! { ensures: ret }
pub fn many_cannot_prove_this(n: usize) -> bool { Layout::array::<u32>(n).is_ok() }
spec! { ensures: ret.is_power_of_two() && l.size() <= isize::MAX as usize }
pub fn given(l: Layout) -> usize { l.align() }
spec! { ensures: ret <= 4096 }
pub fn given_cannot_prove_this(l: Layout) -> usize { l.align() }
spec! { ensures: ret.align() == l.align() && ret.size() % l.align() == 0 && ret.size() >= l.size() }
pub fn padded(l: Layout) -> Layout { l.pad_to_align() }
spec! { ensures: ret.size() == l.size() }
pub fn padded_cannot_prove_this(l: Layout) -> Layout { l.pad_to_align() }
spec! { ensures: ret == (a.size() == b.size() && a.align() == b.align()) }
pub fn same(a: Layout, b: Layout) -> bool { a == b }
spec! { ensures: ret == (a.size() == b.size()) }
pub fn same_cannot_prove_this(a: Layout, b: Layout) -> bool { a == b }
"#,
    );
}

/// None is made of bytes, whatever they are.
#[test]
fn a_layout_is_not_made_of_bytes() {
    none_is_proved(
        r#"
use std::alloc::Layout;
spec! { ensures: ret.align().is_power_of_two() }
pub fn transmuted_cannot_prove_this(n: [usize; 2]) -> Layout { unsafe { std::mem::transmute(n) } }
spec! { ensures: ret.is_power_of_two() }
pub fn read_cannot_prove_this(n: &[usize; 2]) -> usize {
    unsafe { *(n as *const [usize; 2] as *const Layout) }.align()
}
"#,
    );
}

/// Which there are, and how large each is with what it takes until the next one, as the library
/// itself says it.
#[test]
fn the_largest_layout_is_that_of_the_library() {
    const MOST: usize = isize::MAX as usize;
    let mut text = String::from("use std::alloc::Layout;\n");
    let (mut wanted, mut shown) = (Vec::new(), Vec::new());
    for size in [0, 1, 7, 8, MOST - 8, MOST - 7, MOST - 6, MOST, usize::MAX] {
        for align in [0, 1, 2, 3, 8, 4096, 1 << 62, 1 << 63] {
            let real = Layout::from_size_align(size, align).ok().map(|l| l.pad_to_align().size());
            let i = shown.len();
            for (name, holds) in [("good", true), ("bad", false)] {
                let name = format!("{name}{i}");
                let ret = real.map(|n| if holds { n } else { n ^ 1 });
                let is = if real.is_none() && !holds { "ret.is_some()" } else { "ret == " };
                let says = if is.ends_with(' ') { format!("{is}{ret:?}") } else { is.into() };
                let _ = writeln!(
                    text,
                    "/// requires: size == {size} && align == {align}\n/// ensures: {says}\n\
                     pub fn {name}(size: usize, align: usize) -> Option<usize> {{\n    \
                     Layout::from_size_align(size, align).ok().map(|l| l.pad_to_align().size())\n}}"
                );
                wanted.push((name, i, holds));
            }
            shown.push(format!("{size} bytes at {align}: {real:?}"));
        }
    }
    let dir = std::env::temp_dir().join(format!("verif-layouts-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    agrees(&dir, &text, &wanted, |i| shown[i].clone());
}
