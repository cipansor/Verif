//! Models of the `core`/`alloc` calls the executor answers without a body.
//!
//! Each submodule owns one family. A model either writes the call's exact effect
//! into the environment or returns a reason, and the reason makes the path
//! incomplete -- never a guess.

pub(crate) mod container;
pub(crate) mod enums;
pub(crate) mod intrinsic;
pub(crate) mod iter;
pub(crate) mod range;
