#!/bin/sh
# Every check of this repository. CI runs the same ones.
#
#   sh scripts/gate.sh             all of them
#   sh scripts/gate.sh lint small  some of them
#
# A check whose tools are not installed is left out, and the last line says which. When it is
# asked for by name it fails instead.
set -eu
cd "$(dirname "$0")/.."

TARGET=thumbv7em-none-eabihf
MSRV="${VERIF_MSRV:-$(sed -n 's/^rust-version = "\(.*\)"/\1/p' Cargo.toml)}"

say() { printf '%s\n' "$*"; }
missing() { say "   not run: $*"; return 9; }

check_lint() {
  cargo fmt --all --check
  cargo clippy -q --workspace --features std --all-targets -- -D warnings
  cargo clippy -q --lib -- -D warnings
  RUSTDOCFLAGS="-D warnings" cargo doc -q --workspace --no-deps
  RUSTDOCFLAGS="-D warnings" cargo doc -q --workspace --no-deps --all-features
}

check_package() {
  python3 scripts/check_doc_links.py
  python3 scripts/check_actions_pinned.py
  sh scripts/check_package.sh
  python3 tools/library/bodies.py | cmp - src/mir/link/library.mir
  # Nothing but this repository is in what a user builds.
  others=$(cargo tree --workspace -e normal,build --all-features --prefix none \
    | sed 's/ (\*)$//' | grep -v "($PWD" || true)
  [ -z "$others" ] || { say "$others"; say "   there is a dependency"; return 1; }
  built=$(git ls-files | grep -E '(^|/)target/|\.(rlib|rmeta|d|o|bc)$|__pycache__' || true)
  [ -z "$built" ] || { say "$built"; say "   something that was built is tracked"; return 1; }
}

check_test() {
  cargo test -q --workspace --features std
}

# The crate without `std`, on this machine and for the smallest one.
check_small() {
  RUST_MIN_STACK=67108864 cargo test -q --lib -- --test-threads=1
  rustup target list --installed | grep -qx "$TARGET" || missing "the target $TARGET" || return
  for what in "-p verif" "-p verif-arithmetic" "-p verif --example bare_metal"; do
    # shellcheck disable=SC2086
    cargo build -q $what --target "$TARGET"
  done
  # The arenas are all zeros at the start. If they were not, the image would hold them.
  data=$(size -A "target/$TARGET/debug/libverif.rlib" 2>/dev/null \
    | awk '$1 ~ /^\.data/ { n += $2 } END { print n + 0 }')
  [ "$data" -lt 4096 ] || { say "   $data bytes of data in the image"; return 1; }
}

check_msrv() {
  rustup run "$MSRV" rustc --version >/dev/null 2>&1 || missing "Rust $MSRV" || return
  VERIF_RUSTC=$(rustup which --toolchain "$MSRV" rustc) \
    cargo "+$MSRV" test -q --workspace --features std --target-dir target/msrv
  rustup target list --toolchain "$MSRV" --installed | grep -qx "$TARGET" \
    || missing "the target $TARGET for Rust $MSRV" || return
  cargo "+$MSRV" check -q --target "$TARGET" --target-dir target/msrv
}

check_z3() {
  python3 -c 'import z3' 2>/dev/null || missing "the Python package z3-solver" || return
  cargo test -q --features std --test formulas z3 -- --ignored --nocapture
}

check_oracle() {
  rustc=$(rustup which --toolchain nightly rustc 2>/dev/null) || missing "a nightly Rust" || return
  for part in rustc-dev llvm-tools; do
    rustup component list --toolchain nightly --installed | grep -q "^$part" \
      || missing "the component $part of the nightly Rust" || return
  done
  VERIF_RUSTC="$rustc" sh tools/mir-oracle/run.sh
}

check_ferrocene() {
  if [ -z "${FERROCENE_RUSTC:-}" ] && command -v criticalup >/dev/null 2>&1; then
    FERROCENE_RUSTC=$(cd tools/ferrocene && criticalup which rustc 2>/dev/null || true)
  fi
  [ -n "${FERROCENE_RUSTC:-}" ] || missing "a Ferrocene compiler (FERROCENE_RUSTC)" || return
  export FERROCENE_RUSTC
  sh tools/ferrocene/run.sh
}

ALL="lint package test small msrv z3 oracle ferrocene"

# One check in a process of its own: `set -e` does nothing in a function whose result is used.
if [ "${1:-}" = --one ]; then
  "check_$2"
  exit
fi

named=$#
[ "$named" -gt 0 ] || set -- $ALL
left_out=
for name in "$@"; do
  case " $ALL " in
    *" $name "*) ;;
    *) say "there is no check \`$name\`, only: $ALL"; exit 2 ;;
  esac
  say "== $name"
  code=0
  sh "$0" --one "$name" || code=$?
  if [ "$code" -eq 9 ] && [ "$named" -eq 0 ]; then
    left_out="$left_out $name"
  elif [ "$code" -ne 0 ]; then
    say "FAILED: $name"
    exit 1
  fi
done
if [ -n "$left_out" ]; then
  say "Passed, but these were not run, for the reasons above:$left_out"
else
  say "Passed: $*"
fi
