#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Darwin arm64') platform=darwin ;;
    'Linux x86_64') platform=linux ;;
    *) echo 'Unsupported installation platform.' >&2; exit 1 ;;
esac
CHRONO_PUBLIC_SH_ENTRY=$0 exec ".chrono-harness/installer/$platform/chrono-distribution" install-mise --host-root . --request .chrono-harness/installer/request.json
