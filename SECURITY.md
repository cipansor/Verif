# Security Policy

What a `verified` rests on is written down in [`docs/tcb.md`](docs/tcb.md). A false proof is
the kind of vulnerability that this policy is about.

## Reporting a vulnerability

Report vulnerabilities through **GitHub's private vulnerability reporting** on
this repository:

<https://github.com/cipansor/verif/security/advisories/new>

That form is private: only the maintainers see the report until an advisory is
published, and it gives us a place to discuss a fix and request a CVE in one
thread. Please do not open a public issue for a suspected vulnerability.

Include, as far as you can:

- the affected version or commit,
- the smallest input that shows the problem,
- what you expected and what happened,
- and, for a soundness bug, the obligation you believe was discharged wrongly.

## Scope

The interesting class of vulnerability in a verifier is not a crash. It is a
**soundness bug**: an input for which `prove` returns `Valid` (or an obligation
is reported discharged) when the property does not actually hold. A verifier
that lies is worse than one that crashes, because a crash is visible and a false
`Valid` is not — it produces a false assurance in exactly the safety-critical
code this crate is aimed at. Reports of this kind are the most valuable and are
treated as the highest severity.

In scope:

- **Soundness of the engine.** A `Verdict::Valid`, a `Certificate`, or a
  discharged obligation that is not backed by the formula it claims to be about.
  This includes a circuit or a rule that disagrees with Rust's own arithmetic, the
  decision diagram and the SAT solver disagreeing on one formula, and a counterexample
  that does not make the compiled function panic.
- **The `unsafe` code.** It is in the `no_std` build only, where the arenas of the engine
  are statics behind a lock of the crate's own. All of it is:

  - unsafe in `src/table.rs`: `unsafe impl<T: Send> Sync for Exclusive<T>`
  - unsafe in `src/table.rs`: `f(unsafe { &mut *self.value.get() })`

  A way for two callers to be inside `Exclusive::with` at the same time, from two threads or
  from an interrupt, is in scope. An interrupt handler that starts a proof while the code it
  interrupted is in one waits forever, which is documented. A test compares this list with
  the code.
- **The MIR frontend.** `verif::mir` runs `rustc` and reads the MIR it prints. A function
  that is reported `verified` although an input that its `requires` allows breaks its
  contract or makes it panic is in scope, however unusual the function is, unless it needs
  `unsafe` code that breaks Rust's own rules.
- **The exported query.** `smtscript` writes SMT-LIB2 that an external solver
  will read. A formula whose export does not mean what the engine proved is in
  scope.

Out of scope:

- A reported `Unknown`, `Incomplete`, or a refusal. Those are the engine
  declining to answer, which is the intended behaviour at the scaling wall and
  at the frontend's modelling limits.
- A wrong answer from another tool that a test asks, such as z3.
- Anything that requires a modified build of the crate or of `rustc`.
- Denial of service that needs an unbounded input the caller supplies anyway
  (every search has a bound, and the answer there is `Unknown`).

## What this crate does not protect against

Stated plainly, so a report is not spent on a non-goal:

- **It is a verifier, not a sandbox.** It reasons about code you give it; it
  does not contain code you run.
- **The frontend is a development tool.** `verif::mir` is `std`-only and
  shells out to `rustc`. It is not part of the artifact that ships to a
  microcontroller. The embedded engine is.
- **Zero dependencies is a security property, and it is checked in CI.** The
  crate links nothing but `core` (and `std` for the host tools), so there is no
  third-party supply chain inside the verified artifact. The "no
  external dependencies" part of `scripts/gate.sh package` enforces this.

## Supported versions

The crate is pre-1.0. Fixes land on `main` and ship in the next release of
[`verif`](https://crates.io/crates/verif); earlier `0.x` versions do not receive
backports, so the supported version is the latest published one. A report is
answered against the tip of `main`.
