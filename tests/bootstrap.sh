# Sourced in a subshell by the default check. All command boundaries are
# mocked here. verify.sh is an existing executable for the staged mode check.
(
    cargo() {
        [ "$#" -eq 3 ] && [ "$1" = build ] && [ "$2" = --target-dir ] &&
            [ "$3" = '/tmp/a b' ] && [ "$CARGO_ENCODED_RUSTFLAGS" = "$expected" ] || exit 1
        return 42
    }
    check_cargo() {
        if compiler_cargo build --target-dir '/tmp/a b'; then exit 1; else [ "$?" = 42 ]; fi
    }
    unset CARGO_HOME RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
    HOME='/home/with space'
    expected='--remap-path-prefix=/home/with space/.cargo=/omega/cargo'
    check_cargo
    sep=$(printf '\037')
    CARGO_HOME='relative cache'
    RUSTFLAGS='-C  opt-level=2'
    expected="-C${sep}opt-level=2${sep}--remap-path-prefix=$PWD/relative cache=/omega/cargo"
    check_cargo
    CARGO_HOME='/var/cargo root/'
    CARGO_ENCODED_RUSTFLAGS="--cfg${sep}text=\"a b\""
    expected="$CARGO_ENCODED_RUSTFLAGS${sep}--remap-path-prefix=/var/cargo root=/omega/cargo"
    check_cargo
)

for path in relative "$PWD/" "$PWD/verify.sh" "$PWD/verify.sh/child"; do
    if new_destination "$path"; then exit 1; fi
done
new_destination "$PWD/verify.sh/../file" && exit 1
new_destination "$PWD/.unused compiler $$"

# Reject changes to each required output, including the seed's proof.
(
    before='/old files'
    after='/new files'
    cmp() {
        [ "$#" = 2 ] && [ "$1" = "$before/${2##*/}" ] && [ "${2%/*}" = "$after" ] || exit 1
        [ "${2##*/}" != "$change" ]
    }
    diff() {
        [ "$#" = 3 ] && [ "$1" = -qr ] &&
            [ "$2" = "$before/finite" ] && [ "$3" = "$after/finite" ] || exit 1
        [ "$change" != finite ]
    }
    change=none
    compare_translation "$before" "$after"
    for change in module.rs impl.rs driver.rs target.mm0 proof.mm1; do
        if compare_translation "$before" "$after"; then exit 1; fi
    done
    for pass in initial rebuilt next; do
        change=none
        compare_generation "$pass" "$before" "$after"
        for change in driver.rs target.mm0 proof.mm1 proof.mmb impl.rs module.rs native report.json finite; do
            case "$pass/$change" in
                initial/impl.rs|initial/module.rs|initial/native|initial/report.json|initial/finite|rebuilt/native|rebuilt/report.json|rebuilt/finite)
                    compare_generation "$pass" "$before" "$after" ;;
                *)
                    if compare_generation "$pass" "$before" "$after"; then exit 1; fi ;;
            esac
        done
    done
    if compare_generation unknown "$before" "$after"; then exit 1; fi
)

first='/fresh one/release/omegalang'
second='/fresh two/release/omegalang'
target='/output dir/verify.sh'
sha256sum() {
    [ "$#" = 2 ] && [ "$1" = "$first" ] && [ "$2" = "$second" ] || exit 1
    calls=${calls}hash
}
mktemp() {
    [ "$1" = -d ] && [ "$2" = '/output dir/.omegalang.XXXXXXXX' ] || exit 1
    printf '%s\n' "$PWD"
}
cp() {
    [ "$1" = "$second" ] && [ "$2" = "$PWD/verify.sh" ] || exit 1
    calls=${calls}-copy
    [ "$failure" != copy ]
}
cmp() {
    if [ "$1" = "$first" ] && [ "$2" = "$second" ]; then
        calls=${calls}-pair
        [ "$failure" != pair ]
    elif [ "$1" = "$second" ] && [ "$2" = "$PWD/verify.sh" ]; then
        calls=${calls}-staged
        [ "$failure" != staged ]
    else
        exit 1
    fi
}
ln() {
    [ "$#" = 2 ] && [ "$1" = "$PWD/verify.sh" ] && [ "$2" = '/output dir/' ] || exit 1
    calls=${calls}-link
    [ "$failure" != link ]
}

for failure in pair copy staged link; do
    calls=
    if finish_bootstrap "$first" "$second" "$target"; then exit 1; fi
    case "$failure" in
        pair) [ "$calls" = hash-pair ] ;;
        copy) [ "$calls" = hash-pair-copy ] ;;
        staged) [ "$calls" = hash-pair-copy-staged ] ;;
        link) [ "$calls" = hash-pair-copy-staged-link ] ;;
    esac
done
failure=
calls=
finish_bootstrap "$first" "$second" ''
[ "$calls" = hash-pair ]
calls=
finish_bootstrap "$first" "$second" "$target"
[ "$calls" = hash-pair-copy-staged-link ]
