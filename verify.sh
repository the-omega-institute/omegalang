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
if ! command -v bitwuzla >/dev/null; then
    case "$(uname -s)-$(uname -m)" in
        Linux-x86_64) release=Linux-x86_64
            sha=d826fd0ea337f30f988657b44ce3e4867fc81f093f54c8b92178093fad3b4cbb ;;
        Linux-aarch64) release=Linux-arm64
            sha=e44163ff95be98cbaf787990db9a38a7076e2b84dbdafda9007c366e6e031ddd ;;
        Darwin-arm64) release=macOS-arm64
            sha=3fd4d94b30c1bfd0b61a735519b1d4a10af9991c2270424f19d7240085eaf4de ;;
        *) echo "Install bitwuzla for this platform" >&2; exit 1 ;;
    esac
    archive="Bitwuzla-$release-static"
    curl -fsSL "https://github.com/bitwuzla/bitwuzla/releases/download/0.11.1/$archive.zip" -o "$work/solver.zip"
    printf '%s  %s\n' "$sha" "$work/solver.zip" | sha256sum -c -
    unzip -q "$work/solver.zip" "$archive/bin/bitwuzla" -d "$work"
    export PATH="$work/$archive/bin:$PATH"
fi
bitwuzla --version
for program in workspace fire countdown; do
    "$work/target/release/omegalang" build "examples/$program.omega" --diff-test=5000 --out-dir="$work/$program"
    "$work/mm0-c" "$work/$program/proof.mmb" < "$work/$program/target.mm0"
done

"$work/target/release/omegalang" build bootstrap/tokens.omega --emit-module --diff-test=5000 --out-dir="$work/tokens"
"$work/mm0-c" "$work/tokens/proof.mmb" < "$work/tokens/target.mm0"

# Build the seed from the immutable M1 release candidate without sharing
# Cargo fingerprints with the compiler under test.
seed=48739dc7365b8812ba612d927c5ad4293aa7e25e
sha=a747a3996a8108dde77ec4a66df834e5c5e82eccf22b301de3f36e01cd7b9aac
curl -fsSL "https://codeload.github.com/the-omega-institute/omegalang/tar.gz/$seed" -o "$work/seed.tar.gz"
printf '%s  %s\n' "$sha" "$work/seed.tar.gz" | sha256sum -c -
tar -xzf "$work/seed.tar.gz" -C "$work"
cargo build --locked --release --manifest-path "$work/omegalang-$seed/Cargo.toml" --target-dir "$work/seed"
"$work/seed/release/omegalang" build bootstrap/column.omega --out-dir="$work/stage1"
"$work/target/release/omegalang" build bootstrap/column.omega --emit-module --out-dir="$work/stage2"
cmp src/generated.rs "$work/stage2/module.rs"
# Compile the same two pieces as an external library and consumer.
rustc --edition 2024 --crate-type lib --crate-name omega_science "$work/stage2/module.rs" -o "$work/libomega_science.rlib"
printf '%s\n' 'use omega_science::*;' 'include!("stage2/driver.rs");' > "$work/consumer.rs"
rustc --edition 2024 "$work/consumer.rs" --extern "omega_science=$work/libomega_science.rlib" -o "$work/consumer"
printf '%s\n' '0 1 1 1' '1 3 2' '1 1 2' > "$work/inputs"
"$work/consumer" < "$work/inputs" > "$work/linked"
"$work/stage2/native" < "$work/inputs" > "$work/inlined"
cmp "$work/linked" "$work/inlined"
for name in impl.rs target.mm0 proof.mmb; do
    cmp "$work/stage1/$name" "$work/stage2/$name"
done
"$work/mm0-c" "$work/stage2/proof.mmb" < "$work/stage2/target.mm0"
