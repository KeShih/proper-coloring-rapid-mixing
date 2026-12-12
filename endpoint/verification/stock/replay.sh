#!/bin/sh
# Replay the original stock commands in a fresh directory on Linux.
set -eu
input=$(cd "${1:?Directory containing targets.json and three exports required}" && pwd)
work=${2:?New output directory required}
bin=$(cd "${3:?Lean 4.36.0 bin directory required}" && pwd)
test "$(id -u)" -ne 0
mkdir "$work"
cd "$work"
export PATH="$bin:/usr/bin:/bin"
export TMPDIR=$PWD
unset ELAN_TOOLCHAIN LEAN_PATH LEAN_SYSROOT COMPARATOR_BWRAP
lake --version
test -d /run/user
bwrap --version
record_verdict() {
    label=$1
    shift
    rc=0
    "$@" > "$label.log" 2>&1 || rc=$?
    printf '%s\n' "$rc" > "$label.exit"
    printf '%s returned %s\n' "$label" "$rc"
}
record_verdict control lake comparator --config "$input/targets.json" --paranoid \
    --challenge-from-export "$input/wrong.ndjson" --solution-from-export "$input/complete.ndjson"
record_verdict verdict lake comparator --config "$input/targets.json" --paranoid \
    --challenge-from-export "$input/question.ndjson" --solution-from-export "$input/complete.ndjson"
record_verdict check lake check --paranoid --from-export "$input/complete.ndjson"
echo 'Inspect control.log, verdict.log and check.log. Each command has its own .exit file.'
