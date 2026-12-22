//! Fixed-size storage, and exclusive use of what is stored in it.
//!
//! Every size in the engine is a constant. Without `std` a table is part of a `static`, so
//! nothing is ever allocated. With `std` it is on the heap, one per thread, and the
//! memory it reserves is only used as it is written.

use core::ops::{Deref, DerefMut};

#[cfg(not(feature = "std"))]
pub(crate) struct Table<T, const N: usize>([T; N]);

#[cfg(feature = "std")]
pub(crate) struct Table<T, const N: usize>(std::boxed::Box<[T; N]>);

impl<T: Copy, const N: usize> Table<T, N> {
    #[cfg(not(feature = "std"))]
    pub(crate) const fn new(fill: T) -> Self {
        Table([fill; N])
    }

    #[cfg(feature = "std")]
    pub(crate) fn new(fill: T) -> Self {
        let Ok(b) = std::vec![fill; N].into_boxed_slice().try_into() else { unreachable!() };
        Table(b)
    }
}

impl<T, const N: usize> Deref for Table<T, N> {
    type Target = [T; N];
    fn deref(&self) -> &[T; N] {
        &self.0
    }
}

impl<T, const N: usize> DerefMut for Table<T, N> {
    fn deref_mut(&mut self) -> &mut [T; N] {
        &mut self.0
    }
}

/// Define a constructor that is `const` where the value it makes is a `static`.
macro_rules! constructor {
    ($(#[$meta:meta])* $vis:vis fn $name:ident($($arg:ident: $ty:ty),*) -> $ret:ty $body:block) => {
        // It only ever runs in the compiler, where a stack is as large as it has to be.
        #[cfg(not(feature = "std"))]
        #[allow(unknown_lints, renamed_and_removed_lints, clippy::large_stack_frames)]
        $(#[$meta])*
        $vis const fn $name($($arg: $ty),*) -> $ret $body
        #[cfg(feature = "std")]
        $(#[$meta])*
        $vis fn $name($($arg: $ty),*) -> $ret $body
    };
}
pub(crate) use constructor;

/// A value one caller at a time can use, wherever in the program they are.
///
/// Without `std` the engine is one `static` for the whole program, and nothing says the
/// program has one thread. A second caller waits for the first. An interrupt handler that
/// asks for a proof while the code it interrupted is in the middle of one waits forever,
/// which is a hang and never a wrong answer; keep proofs out of handlers.
#[cfg(not(feature = "std"))]
pub(crate) struct Exclusive<T> {
    taken: core::sync::atomic::AtomicBool,
    value: core::cell::UnsafeCell<T>,
}

// SAFETY: the value is only reached through `with`, which lets one caller in at a time and
// hands what it did over to the next with an acquire and a release of `taken`.
#[cfg(not(feature = "std"))]
unsafe impl<T: Send> Sync for Exclusive<T> {}

#[cfg(not(feature = "std"))]
impl<T> Exclusive<T> {
    pub(crate) const fn new(value: T) -> Self {
        Exclusive {
            taken: core::sync::atomic::AtomicBool::new(false),
            value: core::cell::UnsafeCell::new(value),
        }
    }

    pub(crate) fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        use core::sync::atomic::Ordering;
        /// Gives the value back even when `f` unwinds.
        struct Turn<'a>(&'a core::sync::atomic::AtomicBool);
        impl Drop for Turn<'_> {
            fn drop(&mut self) {
                self.0.store(false, Ordering::Release);
            }
        }
        while !self.take() {
            core::hint::spin_loop();
        }
        let _turn = Turn(&self.taken);
        // SAFETY: `take` returned true, so no other call is between it and the end of its
        // `Turn`, and this is the only place that makes a reference to the value.
        f(unsafe { &mut *self.value.get() })
    }

    #[cfg(target_has_atomic = "8")]
    fn take(&self) -> bool {
        !self.taken.swap(true, core::sync::atomic::Ordering::Acquire)
    }

    /// Without an atomic swap the check and the claim are two steps. The chips that lack
    /// one run a single thread, and an interrupt in between runs to its end first.
    #[cfg(not(target_has_atomic = "8"))]
    fn take(&self) -> bool {
        use core::sync::atomic::Ordering;
        let free = !self.taken.load(Ordering::Acquire);
        if free {
            self.taken.store(true, Ordering::Release);
        }
        free
    }
}
