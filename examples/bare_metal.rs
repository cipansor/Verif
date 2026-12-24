//! The solver in a program without an operating system.
//!
//! `cargo build --no-default-features --example bare_metal --target thumbv7em-none-eabihf`
//! compiles what a device would run: no `std`, no allocator, no `main`. The answers are
//! checked where there is something to print them, by
//! `cargo test --features std --example bare_metal`.

#![no_std]

use verif::prelude::*;

/// The largest command an actuator takes.
pub const MAX_COMMAND: u16 = 3000;

/// The most a command may change at once.
pub const MAX_STEP: u16 = 64;

/// The next command: `wanted`, but no larger than [`MAX_COMMAND`] and no further than
/// [`MAX_STEP`] from `last`.
fn next(last: Var, wanted: Var) -> Var {
    let (top, step) = (word(MAX_COMMAND.into(), 16), word(MAX_STEP.into(), 16));
    let wanted = ite(wanted.gt(top), top, wanted);
    let up = ite((wanted - last).gt(step), last + step, wanted);
    let down = ite((last - wanted).gt(step), last - step, wanted);
    ite(wanted.ge(last), up, down)
}

/// Both limits are kept, whatever is wanted, once they are.
pub fn limits_are_kept() -> Verdict {
    smt::with_fresh(|| {
        let (last, wanted) = (var(16), var(16));
        let command = next(last, wanted);
        let step = ite(command.ge(last), command - last, last - command);
        let kept = command.le_val(MAX_COMMAND.into()) & step.le_val(MAX_STEP.into());
        ensures(requires(last.le_val(MAX_COMMAND.into())), kept).discharge()
    })
}

/// They are not when the last command was beyond the limit already.
pub fn limits_are_restored() -> Verdict {
    smt::with_fresh(|| next(var(16), var(16)).le_val(MAX_COMMAND.into()).prove())
}

/// More than the solver has room for.
pub fn too_much() -> Verdict {
    smt::with_fresh(|| {
        // Whether a number is the product of two others.
        let factor = || smt::truncate(var(32), 64);
        (factor() * factor()).ne(word(3_221_225_473 * 2_863_311_551, 64)).prove()
    })
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    #[test]
    fn the_answers_are_right() {
        assert_eq!(limits_are_kept(), Verdict::Valid);
        let Verdict::Counterexample(c) = limits_are_restored() else { panic!() };
        assert!(c.value_of(0).unwrap() > u128::from(MAX_COMMAND));
        assert_eq!(too_much(), Verdict::Unknown);
    }
}
