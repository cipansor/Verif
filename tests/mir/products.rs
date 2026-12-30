//! Products and quotients of numbers that are not known, as wide as they come.
//!
//! No circuit of a 64-bit product is searched in the time these take. They are decided by
//! what is known of every product (`src/smt/facts.rs`), and the ones that do not hold by an
//! input that goes against them.

use crate::support::told_apart;

/// That a product fits can be said in a wider type, as a division, or by asking.
#[test]
fn a_product_that_fits_can_be_asked_for_in_any_way() {
    told_apart(
        r#"
spec! {
    requires: a as u64 * b as u64 <= 0xffff_ffff,
    ensures: ret as u64 == a as u64 * b as u64,
}
pub fn wider(a: u32, b: u32) -> u32 { a * b }
spec! { requires: a as u64 * b as u64 <= 0x1_0000_0000, ensures: true }
pub fn wider_cannot_prove_this(a: u32, b: u32) -> u32 { a * b }

spec! { ensures: ret == (a as u64 * b as u64 > 0xffff_ffff) }
pub fn divided(a: u32, b: u32) -> bool { b != 0 && a > u32::MAX / b }
spec! { ensures: ret == (a as u64 * b as u64 > 0xffff_0000) }
pub fn divided_cannot_prove_this(a: u32, b: u32) -> bool { b != 0 && a > u32::MAX / b }

spec! {
    ensures: match ret {
        Some(x) => x as u64 == a as u64 * b as u64,
        None => a as u64 * b as u64 > 0xffff_ffff,
    },
}
pub fn checked(a: u32, b: u32) -> Option<u32> { a.checked_mul(b) }
spec! {
    ensures: match ret {
        Some(x) => x as u64 == a as u64 * b as u64,
        None => a as u64 * b as u64 > 0x1_0000_0000,
    },
}
pub fn checked_cannot_prove_this(a: u32, b: u32) -> Option<u32> { a.checked_mul(b) }

spec! {
    requires: a as i64 * b as i64 <= 0x7fff_ffff && a as i64 * b as i64 >= -0x8000_0000,
    ensures: ret as i64 == a as i64 * b as i64,
}
pub fn signed(a: i32, b: i32) -> i32 { a * b }
spec! {
    requires: a as i64 * b as i64 <= 0x7fff_ffff && a as i64 * b as i64 >= -0x8000_0001,
    ensures: true,
}
pub fn signed_cannot_prove_this(a: i32, b: i32) -> i32 { a * b }

spec! { requires: b == 0 || a <= u64::MAX / b, ensures: ret == a * b }
pub fn widest(a: u64, b: u64) -> u64 { a * b }
spec! { requires: b == 0 || a <= u64::MAX / b + 1, ensures: true }
pub fn widest_cannot_prove_this(a: u64, b: u64) -> u64 { a * b }

spec! { requires: b != 0, ensures: ret >= a }
pub fn saturated(a: u64, b: u64) -> u64 { a.saturating_mul(b) }
spec! { ensures: ret >= a }
pub fn saturated_cannot_prove_this(a: u64, b: u64) -> u64 { a.saturating_mul(b) }
"#,
    );
}

/// Rows and columns, there and back.
#[test]
fn an_index_into_rows_is_within_them_and_can_be_taken_apart() {
    told_apart(
        r#"
spec! { requires: x < w && y < h && w <= 4096 && h <= 4096, ensures: ret < w * h }
pub fn index(x: usize, y: usize, w: usize, h: usize) -> usize { y * w + x }
spec! { requires: x <= w && y < h && w <= 4096 && h <= 4096, ensures: ret < w * h }
pub fn index_cannot_prove_this(x: usize, y: usize, w: usize, h: usize) -> usize { y * w + x }

spec! { requires: x < w && y < h && w * h <= cells.len(), ensures: true }
pub fn cell(cells: &[u8], x: usize, y: usize, w: usize, h: usize) -> u8 { cells[y * w + x] }
spec! { requires: x < w && y <= h && w * h <= cells.len(), ensures: true }
pub fn cell_cannot_prove_this(cells: &[u8], x: usize, y: usize, w: usize, h: usize) -> u8 {
    cells[y * w + x]
}

spec! {
    requires: b > 0 && a < 1000 && b < 1000 && c < b,
    ensures: ret.0 == a && ret.1 == c,
}
pub fn apart(a: usize, b: usize, c: usize) -> (usize, usize) {
    let i = a * b + c;
    (i / b, i % b)
}
spec! {
    requires: b > 0 && a < 1000 && b < 1000 && c <= b,
    ensures: ret.0 == a && ret.1 == c,
}
pub fn apart_cannot_prove_this(a: usize, b: usize, c: usize) -> (usize, usize) {
    let i = a * b + c;
    (i / b, i % b)
}
"#,
    );
}

/// Down and up to a multiple, by hand and by the library.
#[test]
fn a_number_is_rounded_to_a_multiple() {
    told_apart(
        r#"
spec! { requires: b > 0, ensures: ret <= a && a - ret < b && ret % b == 0 }
pub fn down(a: u32, b: u32) -> u32 { a - a % b }
spec! { requires: b > 0, ensures: ret < a }
pub fn down_cannot_prove_this(a: u32, b: u32) -> u32 { a - a % b }

spec! {
    requires: b > 0 && a < 100_000 && b < 1000,
    ensures: ret * b >= a && ret * b < a + b,
}
pub fn div_ceil(a: usize, b: usize) -> usize { a.div_ceil(b) }
spec! { requires: b > 0 && a < 100_000 && b < 1000, ensures: ret * b > a }
pub fn div_ceil_cannot_prove_this(a: usize, b: usize) -> usize { a.div_ceil(b) }

spec! {
    requires: b > 0 && a < 100_000 && b < 1000,
    ensures: ret * b >= a && ret * b < a + b,
}
pub fn by_hand(a: usize, b: usize) -> usize { (a + b - 1) / b }
spec! { requires: b > 0 && a < 100_000 && b < 1000, ensures: ret * b >= a }
pub fn by_hand_cannot_prove_this(a: usize, b: usize) -> usize { (a + b) / b - 1 }

spec! {
    requires: b > 0 && a < 100_000 && b < 1000,
    ensures: ret >= a && ret < a + b && ret % b == 0,
}
pub fn next(a: usize, b: usize) -> usize { a.next_multiple_of(b) }
spec! { requires: b > 0 && a < 100_000 && b < 1000, ensures: ret > a }
pub fn next_cannot_prove_this(a: usize, b: usize) -> usize { a.next_multiple_of(b) }
"#,
    );
}

/// The quotient times the divisor, and the rest.
#[test]
fn a_division_is_undone_by_a_product() {
    told_apart(
        r#"
spec! { requires: b > 0, ensures: ret.0 * b + ret.1 == a && ret.1 < b }
pub fn unsigned(a: u64, b: u64) -> (u64, u64) { (a / b, a % b) }
spec! { requires: b > 0, ensures: ret.0 * b + ret.1 == a && ret.1 < b - 1 }
pub fn unsigned_cannot_prove_this(a: u64, b: u64) -> (u64, u64) { (a / b, a % b) }

spec! {
    requires: b != 0 && !(a == i64::MIN && b == -1),
    ensures: ret.0 * b + ret.1 == a,
}
pub fn signed(a: i64, b: i64) -> (i64, i64) { (a / b, a % b) }
spec! { requires: b != 0 && !(a == i64::MIN && b == -1), ensures: ret.1 >= 0 }
pub fn signed_cannot_prove_this(a: i64, b: i64) -> (i64, i64) { (a / b, a % b) }

spec! { requires: b != 0 && !(a == i32::MIN && b == -1), ensures: ret == a }
pub fn undone(a: i32, b: i32) -> i32 { a / b * b + a % b }
spec! { requires: b != 0, ensures: ret == a }
pub fn undone_cannot_prove_this(a: i32, b: i32) -> i32 { a / b * b + a % b }

spec! { requires: b > 0 && a < 1000 && b < 1000, ensures: ret == a }
pub fn redone(a: usize, b: usize) -> usize { a * b / b }
spec! { requires: b > 0 && a < 1000 && b < 1000, ensures: ret == a }
pub fn redone_cannot_prove_this(a: usize, b: usize) -> usize { a / b * b }
"#,
    );
}

/// A slice takes no more than `isize::MAX` bytes, so its length times the size of what is in
/// it does not wrap. It may take all of them.
#[test]
fn a_slice_is_no_larger_than_memory() {
    told_apart(
        r#"
spec! { ensures: ret <= 0x7fff_ffff_ffff_ffff }
pub fn floats(s: &[f32]) -> usize { std::mem::size_of::<f32>() * s.len() }
spec! { ensures: ret < 0x7fff_ffff_ffff_fffc }
pub fn floats_cannot_prove_this(s: &[f32]) -> usize { std::mem::size_of::<f32>() * s.len() }

spec! { ensures: ret <= 0x7fff_ffff_ffff_ffff }
pub fn arrays(s: &mut [[u16; 3]]) -> usize { std::mem::size_of::<[u16; 3]>() * s.len() }
spec! { ensures: ret < 0x7fff_ffff_ffff_fffa }
pub fn arrays_cannot_prove_this(s: &mut [[u16; 3]]) -> usize {
    std::mem::size_of::<[u16; 3]>() * s.len()
}

spec! { ensures: ret <= 0x7fff_ffff_ffff_ffff }
pub fn generic(s: &[char]) -> usize { bytes(s) }
fn bytes<T: Copy>(s: &[T]) -> usize { std::mem::size_of::<T>() * s.len() }
spec! { ensures: ret <= 0x7fff_ffff_ffff_fff0 }
pub fn generic_cannot_prove_this(s: &[char]) -> usize { bytes(s) }
"#,
    );
}
