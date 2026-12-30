# When and where the check runs

Part of the [`verif` README](../README.md).

There are three ways to have the contracts of a crate checked while you develop or build it,
and one to run a proof in the program itself. Contracts are read from the source and expand to
nothing, so in the first three ways the crate that you ship has nothing of the prover in it.

| | who runs it | what it needs in your crate |
| --- | --- | --- |
| [`cargo verif`](#cargo-verif) | you, or CI | nothing |
| [`verif-wrap`](#verif-wrap) | `cargo build` | nothing |
| [`build.rs`](#buildrs) | `cargo build`, for everybody who builds the crate | a build dependency |
| [on the target](#on-the-target) | your program, while it runs | a dependency, 71 KB of code and 2.0 MB of memory |

## `cargo verif`

```text
cargo install verif --features std
cargo verif
```

It works like `cargo clippy`. Cargo compiles the crate as `cargo check` does, with the
dependencies, features and `cfg`s that it has, and `cargo verif` checks the contracts of what
was compiled. `cargo verif --help` lists the options. The exit code is 0 when every contract
is proved, 1 when one is not, and 2 when the check could not run.

## `verif-wrap`

```text
RUSTC_WORKSPACE_WRAPPER=verif-wrap cargo build
```

Cargo then calls `verif-wrap` where it would call `rustc` for the crates of the workspace. It
runs the compiler and then checks the contracts, and a contract that is not proved fails the
build of that crate. Cargo keeps what it built with a wrapper apart from what it built without
one, so an earlier plain build does not hide the check.

## `build.rs`

With this everybody who builds the crate also checks it, and needs no tool for it. The crate
must have its contracts in one file.

```toml
[dependencies]
verif = "0.3"

[build-dependencies]
verif = { version = "0.3", features = ["std"] }
```

```rust,ignore
// build.rs
use verif::mir::verify;

fn main() {
    println!("cargo::rerun-if-changed=src");
    let rustc = std::env::var("RUSTC").unwrap();
    let opts = verify::extern_options(&rustc, "verif").expect("a build dependency");
    let report = verify::verify_file("src/lib.rs".as_ref(), &[], &opts).unwrap();
    assert!(report.is_clean(), "the contracts do not hold\n{report}");
}
```

A build script runs before the dependencies of the crate are built, so a file that uses other
crates cannot be checked this way. `is_clean` is false when there was no contract to check. The
test `a_build_script_can_check_the_crate_it_builds` in `tests/cargo/` builds a crate with this
script, with a contract that holds and with one that does not, and looks for the prover in the
library.

## On the target

The engine needs no `std`, no allocator and no other program, so it can run in firmware.
`examples/bare_metal.rs` is that, and it is built for `thumbv7em-none-eabihf` by the gate. A
program for that target with the function below and nothing else has 71 KB of code and 2.0 MB of
memory set aside, with `opt-level = "s"`, `lto = true` and `codegen-units = 1`.

```rust
use verif::prelude::*;

/// Whether the configured limits keep every reading in range.
pub fn limits_are_sound(low: u128, high: u128) -> bool {
    verif::smt::with_fresh(|| {
        let x = var(16);
        let clamped = verif::smt::ite(x.gt_val(high), verif::smt::word(high, 16), x);
        (clamped.le_val(high) & x.ge_val(low).implies(clamped.ge_val(low))).prove().is_proved()
    })
}
assert!(limits_are_sound(10, 900));
assert!(!limits_are_sound(900, 10));
```

Use it for a question about every input that depends on values which only the running program
has, such as a calibration table. For a single value an `assert!` is the same check and costs
one comparison, and what is known when the program is built should be proved then.
