# Contributing

Contributions of every size are welcome: a program that `verif` gets wrong, a function of the
standard library that it does not know, a correction of a sentence.

## Running the checks

```sh
sh scripts/gate.sh             # every check there is
sh scripts/gate.sh lint test   # two of them
```

[How it is tested](docs/testing.md) says what each one does. One whose tools are not installed
is left out, and the last line says so. CI runs all of them.

[Layout](docs/layout.md) says where things are, and [How it works](docs/internals.md) why they
are as they are.

## What a change has to keep

- **Never guess.** What is not understood is `Unknown`, `incomplete` or `skipped`. A proof that
  is missing costs somebody an afternoon, and one that is false can cost much more.
- **A test that fails without the change.** Take the change out once and look. For something new
  that can be verified, add two functions: one with a contract that holds, and one with a
  contract that nearly does, whose name ends in `_cannot_prove_this`.
- **An oracle that is not the code itself.** Rust's own arithmetic, a run of the program, z3 or
  the compiler's data can say what is right. A number that was copied from the output cannot.
- **No dependency**, also not for tests or in a feature. Another program can be called by a test
  if the test is left out where it is not installed.
- **The engine without `std` and without an allocator.** `sh scripts/gate.sh small` builds it for
  a microcontroller.
- **`unsafe` only where it is.** `SECURITY.md` lists every use of it, and a test compares the
  list with the code.
- **The oldest compiler that is supported**, 1.85. Something newer needs `rust-version` in
  `Cargo.toml` to be raised in the same change.
- **Documentation that is true.** Every public item has some. The examples in the README and in
  the guide are compiled and verified by the tests.

A false proof is fixed in a commit of its own, and the next one adds a row to
[`SOUNDNESS.md`](SOUNDNESS.md).

## Commits and releases

The first line of a commit is what the release notes will say: they are made from the commits
that touched a crate since its last release, and there is no other changelog. So write what
changes for somebody who uses it. `python3 scripts/publish.py --tag verif-v<version> --notes`
prints them.

The two crates have versions of their own, and a release is a tag that names one of them:
`verif-v0.3.0`, or `verif-arithmetic-v0.2.0`, which has to be released first when `verif` needs
something new in it. Pushing the tag is the whole release. The workflow checks the tag against
the manifest and uploads with a token that crates.io gives it for that one time.

Below 1.0 a change that breaks something, or adds something, raises the second number, and
anything else the third.

## Reporting a bug

Open an issue with the function, what you expected and what was reported. If something false was
`verified`, follow [`SECURITY.md`](SECURITY.md) instead, and do not make it public yet.

## License

What you contribute is licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)).
There is no agreement to sign.
