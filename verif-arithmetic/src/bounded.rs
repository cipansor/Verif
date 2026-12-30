//! A number that is known to be in a range.

/// A number from `MIN` to `MAX`, both included.
///
/// There is no way to make one that is outside, and none at all when `MIN > MAX`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bounded<const MIN: u64, const MAX: u64>(u64);

impl<const MIN: u64, const MAX: u64> Bounded<MIN, MAX> {
    /// `MIN`.
    pub const LOW: u64 = MIN;
    /// `MAX`.
    pub const HIGH: u64 = MAX;

    /// `v`, or `None` when it is outside the range.
    pub const fn new(v: u64) -> Option<Self> {
        if MIN <= v && v <= MAX { Some(Bounded(v)) } else { None }
    }

    /// The number.
    pub const fn get(self) -> u64 {
        self.0
    }

    /// The number in the range that is closest to `v`, or `None` when the range is empty.
    pub const fn clamp(v: u64) -> Option<Self> {
        Self::new(if v < MIN {
            MIN
        } else if v > MAX {
            MAX
        } else {
            v
        })
    }

    /// The sum, or `None` when it is outside the range.
    pub const fn add(self, other: Self) -> Option<Self> {
        match self.0.checked_add(other.0) {
            Some(sum) => Self::new(sum),
            None => None,
        }
    }

    /// The difference, or `None` when it is outside the range.
    pub const fn sub(self, other: Self) -> Option<Self> {
        match self.0.checked_sub(other.0) {
            Some(difference) => Self::new(difference),
            None => None,
        }
    }
}
