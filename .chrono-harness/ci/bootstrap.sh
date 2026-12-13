#!/bin/sh
case "$(/usr/bin/uname -s)" in
    Linux) platform=linux ;;
    Darwin) platform=darwin ;;
    *) echo 'Unsupported installation platform.' >&2; exit 1 ;;
esac
"$(/usr/bin/dirname "$0")/../verification/host/$platform/ci-bootstrap" "$0" "$@" || exit $?
# The template bootstrap installs the Verus archive; the launcher needs its paired rustc.
if [ -x .chrono-harness/bin/verus ]; then
    rustup toolchain install 1.100.1 --profile minimal --no-self-update || exit $?
    .chrono-harness/bin/verus --version
fi
