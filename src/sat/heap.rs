//! The variables that are not decided yet, the most active first.

use crate::sat::VARS;
use crate::table::{Table, constructor};

pub(super) struct Heap {
    item: Table<u32, VARS>,
    len: usize,
    /// Where a variable is in `item`, plus one. Zero when it is not.
    at: Table<u32, VARS>,
    activity: Table<f32, VARS>,
    /// What being in a conflict adds. Zero before the first `reset`, as everything in an
    /// unused engine is, so that it takes no room in the image of a program.
    step: f32,
}

/// Activities are scaled down before they reach this.
const LARGE: f32 = 1e20;

impl Heap {
    constructor! {
        pub(super) fn new() -> Heap {
            Heap {
                item: Table::new(0),
                len: 0,
                at: Table::new(0),
                activity: Table::new(0.0),
                step: 0.0,
            }
        }
    }

    /// Forget everything about the first `vars` variables.
    pub(super) fn reset(&mut self, vars: usize) {
        self.at[..vars].fill(0);
        self.activity[..vars].fill(0.0);
        self.len = 0;
        self.step = 1.0;
    }

    pub(super) fn insert(&mut self, v: u32) {
        if self.at[v as usize] == 0 {
            self.len += 1;
            self.up(self.len - 1, v);
        }
    }

    pub(super) fn pop(&mut self) -> Option<u32> {
        let last = self.len.checked_sub(1)?;
        let top = self.item[0];
        let v = self.item[last];
        self.at[top as usize] = 0;
        self.len = last;
        if last > 0 {
            self.down(v);
        }
        Some(top)
    }

    /// A conflict was about this variable.
    pub(super) fn bump(&mut self, v: usize, vars: usize) {
        self.activity[v] += self.step;
        if self.activity[v] > LARGE {
            self.activity[..vars].iter_mut().for_each(|a| *a /= LARGE);
            self.step /= LARGE;
        }
        if self.at[v] != 0 {
            self.up(self.at[v] as usize - 1, v as u32);
        }
    }

    /// Make what is bumped from now on count for more than what was.
    pub(super) fn decay(&mut self) {
        self.step /= 0.95;
    }

    /// Put `v` at `i` or above.
    fn up(&mut self, mut i: usize, v: u32) {
        while i > 0 {
            let above = self.item[(i - 1) / 2];
            if self.activity[above as usize] >= self.activity[v as usize] {
                break;
            }
            self.put(i, above);
            i = (i - 1) / 2;
        }
        self.put(i, v);
    }

    /// Put `v` at the top or below.
    fn down(&mut self, v: u32) {
        let mut i = 0;
        loop {
            let mut child = 2 * i + 1;
            if child >= self.len {
                break;
            }
            let activity = |k: usize| self.activity[self.item[k] as usize];
            if child + 1 < self.len && activity(child + 1) > activity(child) {
                child += 1;
            }
            if self.activity[v as usize] >= activity(child) {
                break;
            }
            self.put(i, self.item[child]);
            i = child;
        }
        self.put(i, v);
    }

    fn put(&mut self, i: usize, v: u32) {
        self.item[i] = v;
        self.at[v as usize] = i as u32 + 1;
    }
}
