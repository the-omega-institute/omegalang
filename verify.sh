#!/bin/sh
set -eu
if [ "$#" = 1 ] && [ "$1" = --version ]; then
    echo "compiler-check 2"
    exit 0
fi

new_destination() {
    case "$1" in /*) ;; *) return 1 ;; esac
    [ -n "${1##*/}" ] && [ -d "${1%/*}/" ] && [ ! -e "$1" ] && [ ! -L "$1" ]
}

finish_bootstrap() {
    sha256sum "$1" "$2" || return 1
    cmp "$1" "$2" || return 1
    [ -n "$3" ] || return 0

    # Stage on the destination filesystem. Linking into the parent with the
    # final basename fails atomically even if a directory appeared meanwhile.
    parent=${3%/*}/
    delivery=$(mktemp -d "${parent}.omegalang.XXXXXXXX") || return 1
    staged=$delivery/${3##*/}
    cp "$2" "$staged" || return 1
    cmp "$2" "$staged" || return 1
    [ -x "$staged" ] || return 1
    ln "$staged" "$parent"
}

compare_translation() {
    for name in module.rs impl.rs driver.rs target.mm0 proof.mm1; do
        cmp "$1/$name" "$2/$name" || return 1
    done
}

# The pinned seed uses an older Rust emitter. Keep its proof and driver
# comparisons. All three compilers built from the host use the new emitter.
compare_generation() {
    case "$1" in
        initial|rebuilt|next) ;;
        *) return 1 ;;
    esac
    for name in driver.rs target.mm0 proof.mm1 proof.mmb; do
        cmp "$2/$name" "$3/$name" || return 1
    done
    if [ "$1" != initial ]; then
        cmp "$2/impl.rs" "$3/impl.rs" || return 1
        cmp "$2/module.rs" "$3/module.rs" || return 1
    fi
    if [ "$1" = next ]; then
        cmp "$2/native" "$3/native" || return 1
        cmp "$2/report.json" "$3/report.json" || return 1
        diff -qr "$2/finite" "$3/finite" || return 1
    fi
}

# Cargo dependencies can embed absolute source paths in panic locations.
# Encode the mapping as one argument, even when the cache path has spaces.
compiler_cargo() (
    root=${CARGO_HOME:-"$HOME/.cargo"}
    case "$root" in /*) ;; *) root=$PWD/$root ;; esac
    sep=$(printf '\037')
    flags=${CARGO_ENCODED_RUSTFLAGS-}
    if [ -z "${CARGO_ENCODED_RUSTFLAGS+x}" ]; then
        set -f
        IFS=' '
        for arg in ${RUSTFLAGS-}; do
            flags=${flags:+"$flags$sep"}$arg
        done
    fi
    CARGO_ENCODED_RUSTFLAGS="${flags:+$flags$sep}--remap-path-prefix=${root%/}=/omega/cargo" cargo "$@"
)

dest=
if [ "$#" = 0 ]; then
    ( . ./tests/bootstrap.sh )
elif [ "$#" = 2 ] && [ "$1" = --bootstrap ] && new_destination "$2"; then
    dest=$2
else
    echo 'usage: sh verify.sh [--bootstrap ABSOLUTE_DEST] (new file in an existing directory)' >&2
    exit 2
fi

delivery=
work=$(mktemp -d)
trap 'if [ -n "$delivery" ]; then rm -rf "$delivery"; fi; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Freeze the host and grammar once. Each generation gets its own clean
# source tree and target directory, with modules from its predecessor.
programs="column rewrite statement tokens text expr emit proof_bits word interval program rust decl body operand wiring ssa scanner vocabulary terminal lrat scout validation delivery layout procedure control"
module_name() {
    case "$1" in
        column) module=generated.rs ;;
        *) module=generated_$1.rs ;;
    esac
}
host="$work/host"
mkdir -p "$host/src" "$host/tactics" "$work/bootstrap"
cp Cargo.toml Cargo.lock "$host/"
cp src/main.rs src/emit.rs src/finite.rs src/limits.rs src/native.rs src/proof.rs src/scout.rs "$host/src/"
translator="$work/translator"
mkdir -p "$translator/src"
for shared in column ir backend lexer syntax front delivery; do
    cp "src/$shared.rs" "$translator/src/"
    cp "$translator/src/$shared.rs" "$host/src/"
done
cp src/selfhost.rs "$translator/src/"
cp tactics/omega_norm.mm1 "$host/tactics/"
cp -R "$host/tactics" "$translator/"
for program in $programs; do
    cp "bootstrap/$program.omega" "$work/bootstrap/"
done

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
if [ -z "$dest" ]; then
    export CARGO_TARGET_DIR="$work/target"
    compiler_cargo test --release --locked
    compiler_cargo build --release --locked
else
    # Populate the locked host dependencies for the offline rebuilds.
    cargo fetch --locked --manifest-path "$host/Cargo.toml"
fi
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
check_examples() {
    for program in workspace fire countdown; do
        "$1" build "examples/$program.omega" --finite --diff-test=5000 --out-dir="$work/$program"
        "$work/mm0-c" "$work/$program/proof.mmb" < "$work/$program/target.mm0"
    done
}
if [ -z "$dest" ]; then
    check_examples "$work/target/release/omegalang"
fi

# LRAT uses a computed index and selects two register slots together.
seed=ce2852450da52e59f88734a2e379f50c17c8388d
sha=d6c80e5b744de3e48b0e7f116ee640c5a56530d30b6f2cdee52224cedd74de14
curl -fsSL "https://codeload.github.com/the-omega-institute/omegalang/tar.gz/$seed" -o "$work/seed.tar.gz"
printf '%s  %s\n' "$sha" "$work/seed.tar.gz" | sha256sum -c -
tar -xzf "$work/seed.tar.gz" -C "$work"
cargo build --locked --release --manifest-path "$work/omegalang-$seed/Cargo.toml" --target-dir "$work/seed"
for program in $programs; do
    "$work/seed/release/omegalang" build "$work/bootstrap/$program.omega" --emit-module --out-dir="$work/seed-$program"
done
# The seed target starts with the pinned L0 genesis. Only that authenticated
# prefix enters the translator, never the seed's generated definitions.
head -c 962 "$work/seed-column/target.mm0" > "$translator/genesis.mm0"
printf '%s  %s\n' b557b10b3fea4c2093cdf047bfd69127f3ec264f77ca9c9c9192e29fb3b9e825 "$translator/genesis.mm0" | sha256sum -c -
previous=seed
modules="$work/seed"
for stage in initial rebuilt next; do
    root="$work/$stage-src"
    isolated="$work/$stage-translator"
    cp -R "$host" "$root"
    cp -R "$translator" "$isolated"
    for program in $programs; do
        module_name "$program"
        cp "$modules-$program/module.rs" "$isolated/src/$module"
        cp "$isolated/src/$module" "$root/src/$module"
    done
    rustc --edition 2024 --error-format=short "$isolated/src/selfhost.rs" -o "$isolated/translate"
    compiler_cargo build --locked --release --offline --manifest-path "$root/Cargo.toml" --target-dir "$work/$stage"
    modules="$work/$stage-text"
    for program in $programs; do
        out="$work/$stage-$program"
        prior="$work/$previous-$program"
        "$isolated/translate" "$work/bootstrap/$program.omega" "$modules-$program"
        if [ "$stage" = initial ]; then
            "$work/$stage/release/omegalang" build "$work/bootstrap/$program.omega" --emit-module --out-dir="$out"
        else
            "$work/$stage/release/omegalang" build "$work/bootstrap/$program.omega" --finite --emit-module --diff-test=5000 --out-dir="$out"
        fi
        compare_translation "$modules-$program" "$out"
        compare_generation "$stage" "$prior" "$out"
        "$work/mm0-c" "$out/proof.mmb" < "$out/target.mm0"
    done
    echo "$stage: isolated translation matched for all bootstrap modules"
    previous=$stage
done
if [ -z "$dest" ]; then
    for program in $programs; do
        module_name "$program"
        cmp "src/$module" "$work/next-$program/module.rs"
    done
else
    check_examples "$work/next/release/omegalang"
fi
# Compile the same two pieces as an external library and consumer.
rustc --edition 2024 --crate-type lib --crate-name omega_science "$work/rebuilt-column/module.rs" -o "$work/libomega_science.rlib"
printf '%s\n' 'use omega_science::*;' 'include!("rebuilt-column/driver.rs");' > "$work/consumer.rs"
rustc --edition 2024 "$work/consumer.rs" --extern "omega_science=$work/libomega_science.rlib" -o "$work/consumer"
printf '%s\n' '0 1 1 1' '1 3 2' '1 1 2' > "$work/inputs"
"$work/consumer" < "$work/inputs" > "$work/linked"
"$work/rebuilt-column/native" < "$work/inputs" > "$work/inlined"
cmp "$work/linked" "$work/inlined"
finish_bootstrap "$work/rebuilt/release/omegalang" "$work/next/release/omegalang" "$dest"
