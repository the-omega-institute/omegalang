#!/bin/sh
set -eu
if [ "${1-}" = --version ]; then
    echo "compiler-check 1"
    exit 0
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
revision=f5e4a27485eb932f4321b7d71fed8462958ebe7c
digest=2be833469879688ffff787477dc9c373ad28040511205726aa972f8d90c6ea6b
curl -fsSL "https://codeload.github.com/the-omega-institute/mm0/tar.gz/$revision" -o "$work/mm0.tar.gz"
printf '%s  %s\n' "$digest" "$work/mm0.tar.gz" | sha256sum -c -
tar -xzf "$work/mm0.tar.gz" -C "$work"
src="$work/mm0-$revision"
gcc -O2 "$src/mm0-c/main.c" -o "$work/mm0-c"
CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --quiet \
  --manifest-path "$src/mm0-rs/Cargo.toml" --target-dir "$work/mm0-target" --no-default-features --bin mm0-rs
export PATH="$work/mm0-target/debug:$PATH"
export CARGO_TARGET_DIR="$work/target"
cargo test --release --locked
cargo build --release --locked
for program in workspace fire; do
    "$work/target/release/omegalang" build "examples/$program.omega" --diff-test=5000 --out-dir="$work/$program"
    "$work/mm0-c" "$work/$program/proof.mmb" < "$work/$program/target.mm0"
done
