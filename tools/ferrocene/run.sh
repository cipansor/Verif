#!/bin/sh
# Builds what runs on a target with the Ferrocene compiler that `FERROCENE_RUSTC` names.
set -eu
cd "$(dirname "$0")/../.."
RUSTC="$FERROCENE_RUSTC"
export RUSTC
"$RUSTC" --version
for what in "-p verif" "-p verif-arithmetic" "-p verif --example bare_metal"; do
  # shellcheck disable=SC2086
  cargo build -q $what --no-default-features --target thumbv7em-none-eabihf --target-dir target/ferrocene
done
