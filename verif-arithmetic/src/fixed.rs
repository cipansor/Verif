//! Numbers with 16 bits before the binary point and 16 after it.

/// `self.0 / 65536`, a number from -32768 to just under 32768.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Fixed(pub i32);

impl Fixed {
    /// What the bits of 1 are.
    pub const SCALE: i32 = 1 << 16;
    /// 1.
    pub const ONE: Fixed = Fixed(Self::SCALE);
    /// 0.
    pub const ZERO: Fixed = Fixed(0);
    /// The largest number.
    pub const MAX: Fixed = Fixed(i32::MAX);
    /// The smallest number.
    pub const MIN: Fixed = Fixed(i32::MIN);

    /// The number closest to `v`. It is `v` itself from -32768 to 32767.
    pub const fn from_int(v: i32) -> Fixed {
        if v > i32::MAX >> 16 {
            Fixed::MAX
        } else if v < i32::MIN >> 16 {
            Fixed::MIN
        } else {
            Fixed(v << 16)
        }
    }

    /// The number without its fraction: -0.5 becomes 0, as `as` does it.
    pub const fn to_int(self) -> i32 {
        self.0 / Self::SCALE
    }

    /// The number with these bits.
    pub const fn from_bits(bits: i32) -> Fixed {
        Fixed(bits)
    }

    /// The bits.
    pub const fn to_bits(self) -> i32 {
        self.0
    }

    /// The sum, or the largest or smallest number when it is beyond that.
    pub const fn saturating_add(self, other: Fixed) -> Fixed {
        Fixed(self.0.saturating_add(other.0))
    }

    /// The difference, or the largest or smallest number when it is beyond that.
    pub const fn saturating_sub(self, other: Fixed) -> Fixed {
        Fixed(self.0.saturating_sub(other.0))
    }

    /// `k` times the number, or the largest or smallest number when that is beyond it.
    pub const fn saturating_mul_int(self, k: i32) -> Fixed {
        Fixed(self.0.saturating_mul(k))
    }

    /// The number divided by `k`, rounded towards 0. `None` when `k` is 0, and when the
    /// result is too large, which is only for [`MIN`](Fixed::MIN) divided by -1.
    pub const fn checked_div_int(self, k: i32) -> Option<Fixed> {
        match self.0.checked_div(k) {
            Some(bits) => Some(Fixed(bits)),
            None => None,
        }
    }
}
