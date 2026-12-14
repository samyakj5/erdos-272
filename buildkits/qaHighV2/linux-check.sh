#!/usr/bin/env bash
# Run from an authorized Linux checkout. No argument ever selects a remote machine.
set -euo pipefail
umask 077
if [[ $# -ne 1 && ( $# -ne 3 || ${2:-} != --full ) ]]; then
    printf '%s\n' 'Usage: bash linux-check.sh PACKAGE [--full NEW_DIRECTORY]' >&2
    exit 2
fi
qa=$(cd -- "$(dirname -- "$0")" && pwd -P)
pkg=$(cd -- "$1" && pwd -P)
export LC_ALL=C.UTF-8 GOTOOLCHAIN=local GOENV=off GOPROXY=off GOSUMDB=off GOWORK=off
export GO111MODULE=off CGO_ENABLED=0 GOMAXPROCS=1
unset GOFLAGS GOOS GOARCH GOEXPERIMENT PYTHONPATH PYTHONHOME PYTHONOPTIMIZE
python3 -IB "$qa/preflight.py" "$pkg" --linux
(cd "$pkg" && sha256sum --strict --check --quiet SHA256SUMS)
if [[ $# -eq 1 ]]; then
    printf '%s\n' 'Preflight only. No solver or numerical stage was run.'
    exit 0
fi
out=$(realpath -m -- "$3")
if [[ "$out/" == "$pkg/"* ]]; then
    printf '%s\n' 'Choose a new directory outside the source package.' >&2
    exit 2
fi
mkdir -- "$out"
mkdir -- "$out/build" "$out/tmp"
export GOCACHE="$out/build" GOTMPDIR="$out/tmp" TMPDIR="$out/tmp"
start=$SECONDS
(cd "$pkg" && python3 -IBu verify.py --full --keep "$out/results") 2>"$out/stderr.log" | tee "$out/stdout.log"
(cd "$out/results" && sha256sum --strict --check "$pkg/EXPECTED.sha256") | tee "$out/digests.log"
python3 -IB "$qa/preflight.py" "$pkg" --replay "$out/results" --log "$out/stdout.log"
printf 'Verified the staged replay in %d seconds. Records are in %s\n' "$((SECONDS-start))" "$out"
