# Security Policy

The trusted computing base — what a `verified` line trusts, and the check behind
each layer — is written down in [`docs/tcb.md`](docs/tcb.md). A soundness bug is a
false `Valid`; that is the vulnerability class this policy is about.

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
  This includes the bit-blaster disagreeing with Rust's own wrapping arithmetic,
  the two engines (`smt` and `sat`/`bitblast`) disagreeing on the same term
  graph, and a counterexample that does not replay against the compiled function.
- **The `unsafe` code.** There are two `unsafe` blocks in `src/`, both in the
  `no_std` build and both taking `&mut` to a `static mut` that the type system
  cannot see: the term arena `CTX` (`src/smt/`) and the CNF/solver pair
  `CNF`/`SOLVER` (`src/sat/`). Each is guarded by the crate's own discipline
  rather than by the compiler — the arenas are `!Send`/`!Sync` and a bare-metal
  build is single-threaded — and a way to reach either that breaks that
  discipline, in particular from more than one thread on bare metal or
  re-entrantly from an interrupt, is in scope. The unsafe-surface gate in
  `scripts/gate.sh` pins the count and requires a `// SAFETY:` justification on every block, so this
  paragraph cannot drift from the code.
- **The MIR frontend.** `verif::mir` shells out to `rustc --emit=mir` and
  parses the textual dump. A crafted or merely unusual input that makes the
  parser accept something it should refuse (rather than failing closed) is in
  scope.
- **The exported query.** `smtscript` writes SMT-LIB2 that an external solver
  will read. A formula whose export does not mean what the engine proved is in
  scope.

Out of scope:

- A reported `Unknown`, `Incomplete`, or a refusal. Those are the engine
  declining to answer, which is the intended behaviour at the scaling wall and
  at the frontend's modelling limits.
- A wrong answer from an oracle (z3, Kani, Verus) that disagrees with a correct
  engine answer. The oracles are test-only and are not dependencies.
- Anything that requires a modified build of the crate or of `rustc`.
- Denial of service that needs an unbounded input the caller supplies anyway
  (the obligation cap and the SAT conflict budget are the documented defences,
  and they answer `Unknown` rather than hanging).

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
  external dependencies" gate in `scripts/gate.sh` enforces this.

## Supported versions

The crate is pre-1.0. Fixes land on `main` and ship in the next release of
[`verif`](https://crates.io/crates/verif); earlier `0.x` versions do not receive
backports, so the supported version is the latest published one. A report is
answered against the tip of `main`.
