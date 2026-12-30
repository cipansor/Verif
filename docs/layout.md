# Repository layout

Part of the [`verif` README](../README.md).

```
.
├── src/
│   ├── lib.rs          what the crate is, and its modules
│   ├── table.rs        fixed-size tables and the lock around the static arenas
│   ├── smt/            terms, their simplification, decision diagrams, and the queries
│   │   └── linear/     arithmetic with whole numbers, by the simplex method
│   ├── sat/            the CNF and the CDCL solver that is asked when the diagrams get large
│   ├── smtscript.rs    a query as SMT-LIB 2, for another solver
│   ├── sym.rs          operators and methods on symbolic words
│   ├── float.rs        floating point, as formulas over its bits
│   ├── quant.rs        quantifiers over a range that is written out
│   ├── mem.rs          a bounded array of words, with symbolic addresses
│   ├── wp/             programs as data, and their weakest preconditions
│   ├── vc.rs           the obligations of a program and what became of each
│   ├── contract.rs     a contract as a precondition and a postcondition
│   ├── proof.rs        a small kernel: theorems as types, and certificates
│   ├── exhaustive.rs   trying every input
│   ├── macros.rs       `spec!`, `contract!` and `verify!`
│   ├── mir/            verification of Rust functions (needs `std`)
│   │   ├── spec/       the source: contracts, layouts, names, `cfg`, macros, and who can name what
│   │   ├── parse/      the MIR that `rustc` prints
│   │   ├── link/       which body and which contract a call is about
│   │   ├── contract/   the expressions of a contract, and their meaning
│   │   ├── exec/       symbolic execution of a function, its obligations and how long it takes
│   │   ├── intrinsics/ the functions of `core` that are modelled by what they compute
│   │   ├── verify/     running the compiler, the checks, the report, the replay tests
│   │   ├── cache.rs    verdicts from an earlier run
│   │   └── outline.rs  what was understood of a dump, for the oracle
│   └── bin/
│       ├── cargo-verif/  the command
│       └── verif-wrap.rs the compiler wrapper
├── verif-arithmetic/   checked arithmetic, bounded integers and fixed point, a crate of its own
├── tests/
│   ├── formulas.rs     the engine against Rust's arithmetic, and against z3
│   ├── float.rs        floating point against that of the machine
│   ├── programs.rs     random programs: the proofs against running them
│   ├── memory.rs       the memory layer against an array
│   ├── mir/            Rust functions with contracts, and what is reported of them
│   ├── cargo/          the commands, on crates that are made for the test
│   ├── soundness.rs    `SOUNDNESS.md` and `SECURITY.md` against the code
│   └── sym.rs          and one file for each of the other modules
├── examples/
│   ├── mir_targets/    three corpora of functions with contracts, true and false
│   └── bare_metal.rs   the engine without `std`, and the others that use it as a library
├── tools/
│   ├── mir-oracle/     the reader of the MIR against the compiler's own data
│   ├── library/        writes the bodies of what the iterators of the library do
│   ├── compare/        the same programs for Kani and Verus, and the script that times all three
│   └── ferrocene/      building with the qualified compiler
├── scripts/
│   ├── gate.sh         every check there is
│   └── publish.py      the release, and the checks of the packages and links beside it
└── docs/               what the README links to, and `notes.md` for who changes the code
```
