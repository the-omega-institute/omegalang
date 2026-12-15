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
    "$work/target/release/omegalang" build "examples/$program.omega" --finite --diff-test=5000 --out-dir="$work/$program"
    "$work/mm0-c" "$work/$program/proof.mmb" < "$work/$program/target.mm0"
done

# The seed expands typed folds for the scanner's ASCII runs.
seed=bb09cc6b0acf85dd25dc980a71106d292531c8e6
sha=60fb2b73b7253b500dc70f54a84ec3464ee01294c87cce7c460b21e92623f1cf
curl -fsSL "https://codeload.github.com/the-omega-institute/omegalang/tar.gz/$seed" -o "$work/seed.tar.gz"
printf '%s  %s\n' "$sha" "$work/seed.tar.gz" | sha256sum -c -
tar -xzf "$work/seed.tar.gz" -C "$work"
cargo build --locked --release --manifest-path "$work/omegalang-$seed/Cargo.toml" --target-dir "$work/seed"
# Build each generation from the same hand-written sources and only the
# previous generation's emitted modules. No checkout module enters a rebuild.
for program in column tokens text expr emit word rust decl body operand wiring scanner terminal; do
    "$work/seed/release/omegalang" build "bootstrap/$program.omega" --emit-module --out-dir="$work/seed-$program"
done
previous=seed
for stage in rebuilt next; do
    root="$work/$stage-src"
    mkdir -p "$root/src" "$root/tactics"
    cp Cargo.toml Cargo.lock "$root/"
    cp src/main.rs src/emit.rs src/finite.rs src/column.rs src/front.rs src/limits.rs src/native.rs src/proof.rs src/scout.rs "$root/src/"
    cp tactics/omega_norm.mm1 "$root/tactics/"
    cp "$work/$previous-column/module.rs" "$root/src/generated.rs"
    cp "$work/$previous-tokens/module.rs" "$root/src/generated_tokens.rs"
    cp "$work/$previous-text/module.rs" "$root/src/generated_text.rs"
    cp "$work/$previous-emit/module.rs" "$root/src/generated_emit.rs"
    cp "$work/$previous-word/module.rs" "$root/src/generated_word.rs"
    cp "$work/$previous-rust/module.rs" "$root/src/generated_rust.rs"
    cp "$work/$previous-decl/module.rs" "$root/src/generated_decl.rs"
    cp "$work/$previous-body/module.rs" "$root/src/generated_body.rs"
    cp "$work/$previous-operand/module.rs" "$root/src/generated_operand.rs"
    cp "$work/$previous-wiring/module.rs" "$root/src/generated_wiring.rs"
    cp "$work/$previous-scanner/module.rs" "$root/src/generated_scanner.rs"
    cp "$work/$previous-terminal/module.rs" "$root/src/generated_terminal.rs"
    cp "$work/$previous-expr/module.rs" "$root/src/generated_expr.rs"
    cargo build --locked --release --offline --manifest-path "$root/Cargo.toml" --target-dir "$work/$stage"
    for program in column tokens text expr emit word rust decl body operand wiring scanner terminal; do
        out="$work/$stage-$program"
        prior="$work/$previous-$program"
        "$work/$stage/release/omegalang" build "bootstrap/$program.omega" --finite --emit-module --diff-test=5000 --out-dir="$out"
        for name in impl.rs module.rs driver.rs target.mm0 proof.mm1 proof.mmb; do
            cmp "$prior/$name" "$out/$name"
        done
        if [ "$previous" = rebuilt ]; then
            cmp "$prior/native" "$out/native"
            cmp "$prior/report.json" "$out/report.json"
            diff -qr "$prior/finite" "$out/finite"
        fi
        "$work/mm0-c" "$out/proof.mmb" < "$out/target.mm0"
    done
    previous=$stage
done
cmp src/generated.rs "$work/next-column/module.rs"
cmp src/generated_tokens.rs "$work/next-tokens/module.rs"
cmp src/generated_text.rs "$work/next-text/module.rs"
cmp src/generated_expr.rs "$work/next-expr/module.rs"
cmp src/generated_emit.rs "$work/next-emit/module.rs"
cmp src/generated_word.rs "$work/next-word/module.rs"
cmp src/generated_rust.rs "$work/next-rust/module.rs"
cmp src/generated_decl.rs "$work/next-decl/module.rs"
cmp src/generated_body.rs "$work/next-body/module.rs"
cmp src/generated_operand.rs "$work/next-operand/module.rs"
cmp src/generated_wiring.rs "$work/next-wiring/module.rs"
cmp src/generated_scanner.rs "$work/next-scanner/module.rs"
cmp src/generated_terminal.rs "$work/next-terminal/module.rs"
# Compile the same two pieces as an external library and consumer.
rustc --edition 2024 --crate-type lib --crate-name omega_science "$work/rebuilt-column/module.rs" -o "$work/libomega_science.rlib"
printf '%s\n' 'use omega_science::*;' 'include!("rebuilt-column/driver.rs");' > "$work/consumer.rs"
rustc --edition 2024 "$work/consumer.rs" --extern "omega_science=$work/libomega_science.rlib" -o "$work/consumer"
printf '%s\n' '0 1 1 1' '1 3 2' '1 1 2' > "$work/inputs"
"$work/consumer" < "$work/inputs" > "$work/linked"
"$work/rebuilt-column/native" < "$work/inputs" > "$work/inlined"
cmp "$work/linked" "$work/inlined"
