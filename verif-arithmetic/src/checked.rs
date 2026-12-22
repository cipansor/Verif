//! Arithmetic on `u32` that never panics and never wraps around.

/// `a + b`, or `None` when it is too large.
pub const fn checked_add(a: u32, b: u32) -> Option<u32> {
    a.checked_add(b)
}

/// `a - b`, or `None` when it is negative.
pub const fn checked_sub(a: u32, b: u32) -> Option<u32> {
    a.checked_sub(b)
}

/// `a * b`, or `None` when it is too large.
pub const fn checked_mul(a: u32, b: u32) -> Option<u32> {
    a.checked_mul(b)
}

/// `a / b`, or `None` when `b` is 0.
pub const fn checked_div(a: u32, b: u32) -> Option<u32> {
    a.checked_div(b)
}

/// `a % b`, or `None` when `b` is 0.
pub const fn checked_rem(a: u32, b: u32) -> Option<u32> {
    a.checked_rem(b)
}

/// `a + b`, or the largest `u32` when that is too large.
pub const fn saturating_add(a: u32, b: u32) -> u32 {
    a.saturating_add(b)
}

/// `a - b`, or 0 when that is negative.
pub const fn saturating_sub(a: u32, b: u32) -> u32 {
    a.saturating_sub(b)
}

/// `a * b / d`, or `None` when `d` is 0 or the result is too large. The product itself may
/// be larger than a `u32`: `mul_div(100_000, 100_000, 100_000)` is `Some(100_000)`.
pub const fn mul_div(a: u32, b: u32, d: u32) -> Option<u32> {
    if d == 0 {
        return None;
    }
    let q = a as u64 * b as u64 / d as u64;
    if q > u32::MAX as u64 { None } else { Some(q as u32) }
}
