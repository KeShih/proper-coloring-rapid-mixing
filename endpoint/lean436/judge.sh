#!/bin/sh
# Run from a non-root Linux account with unprivileged user namespaces and bwrap.
set -eu
cd "$(dirname "$0")"
test "$(uname -s)" = Linux
test "$(id -u)" != 0
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
lean --version | grep -F 'version 4.36.0,'
command -v bwrap
cmp comparator.json challenge/targets.json
lake comparator --config comparator.json --paranoid \
  --challenge-from-export challenge/challenge.ndjson --solution-from-export solution.ndjson
if lake comparator --config comparator.json --paranoid \
    --challenge-from-export challenge/negative.ndjson --solution-from-export solution.ndjson > wrong-statement.log 2>&1
then
  echo 'Unexpected acceptance of the altered challenge.' >&2
  exit 1
else
  test "$?" -eq 1
  grep -F "Challenge and solution theorem statement do not match: 'Endpoint.theoremA'" wrong-statement.log
fi
