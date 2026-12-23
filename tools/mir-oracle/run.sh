#!/bin/sh
# Builds and tests the oracle with the nightly compiler of `VERIF_RUSTC`, and runs it on the
# files that are given, or on the corpora.
set -eu
cd "$(dirname "$0")"
RUSTC="$VERIF_RUSTC"
export RUSTC
cargo test -q
cargo build -q
cd ../..
[ $# -gt 0 ] || set -- examples/mir_targets/*.rs
exec tools/mir-oracle/target/debug/mir-oracle "$@"
