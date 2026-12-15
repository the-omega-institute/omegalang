# Sourced in a subshell by the default check. All command boundaries are
# mocked here. verify.sh is an existing executable for the staged mode check.
for path in relative "$PWD/" "$PWD/verify.sh" "$PWD/verify.sh/child"; do
    if new_destination "$path"; then exit 1; fi
done
new_destination "$PWD/verify.sh/../file" && exit 1
new_destination "$PWD/.unused compiler $$"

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
