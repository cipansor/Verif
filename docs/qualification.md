# Qualification

Part of the [`verif` README](../README.md).

`verif` is not qualified for any standard, and no authority has looked at it. This says what a
qualification would ask for and which part of it is there, for somebody who wants to begin one.

## Why a verifier has to be qualified

The standards for safety-critical software ask how a tool could hide a mistake. For a verifier
the answer is a false proof: a contract is reported as `verified` and does not hold, and
nobody looks again. DO-330, for aircraft, has five levels for that, and ISO 26262-8, for cars,
three classes of confidence.

What is realistic here is the use beside other evidence: DO-330 TQL-5, for a tool that could
fail to find an error but whose output replaces only part of the verification, and TCL 2 or 3
with a validation of the tool in ISO 26262. To replace the tests of a program with proofs would
ask for much more, above all an argument by somebody else that the engine is right.

## What it has to do

| | requirement | what shows it today |
| --- | --- | --- |
| 1 | A function that has an input which breaks its contract is never `verified`. | `tests/mir/random.rs`, which runs random programs and claims something false of each; the `_cannot_prove_this` functions of the corpora; `tests/formulas.rs` with every input, and z3; [`SOUNDNESS.md`](../SOUNDNESS.md) with a test for each time it was wrong |
| 2 | What it does not understand is `incomplete` or `skipped`, with the reason. | the tests in `src/mir/parse/tests/robustness.rs` that change the text of the MIR at random; `a_report_with_an_unknown_path_is_never_clean`, `an_unreadable_ensures_is_reported_not_ignored` |
| 3 | The same source gives the same answer. | `a_report_does_not_depend_on_the_threads`. The time limit of `cargo verif` can turn a proof into `incomplete` on a slow machine, and nothing else depends on it. |
| 4 | It ends, and does not crash. | every table and every search has a bound; `it_stops_when_it_is_told_to`, `a_long_chain_needs_no_stack`, `a_time_limit_ends_in_no_verdict_and_says_so` |
| 5 | A contract that was not checked is reported. | `a_missing_contracted_function_is_reported`, `a_missing_contract_is_not_clean` |
| 6 | It reads what the compiler compiles. | `tools/mir-oracle`, which compares each local, operand and jump with the compiler's own data; the suite on the oldest, the current and the nightly compiler |
| 7 | A counterexample is one. | it is put into the formula again before it is shown, and tests replay those that panic on the compiled function |

[What a proof rests on](tcb.md) goes through the parts in the same way.

## What there is, and what is missing

| | |
| --- | --- |
| requirements | the table above, as a draft |
| design | [How it works](internals.md) and the documentation of each module |
| verification | [the tests](testing.md), which `scripts/gate.sh` and CI run |
| configuration management | git, actions that are pinned to a commit, releases from a tag |
| problem reports | [`SECURITY.md`](../SECURITY.md), [`SOUNDNESS.md`](../SOUNDNESS.md) |
| a plan and a summary for one use of the tool, signed by somebody who is responsible | missing |
| an assessment by somebody outside of the project | missing |

The compiler is a question of its own. `tools/ferrocene/` builds this crate with Ferrocene,
which is qualified. That says nothing about whether `verif` is right.
