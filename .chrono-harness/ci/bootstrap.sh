#!/bin/sh
case "$(/usr/bin/uname -s)" in
    Linux) platform=linux ;;
    Darwin) platform=darwin ;;
    *) echo 'Unsupported installation platform.' >&2; exit 1 ;;
esac
exec "$(/usr/bin/dirname "$0")/../verification/host/$platform/ci-bootstrap" "$0" "$@"
