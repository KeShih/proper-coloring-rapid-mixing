#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(pwd)" = /mnt/run/arena33
test "$(id -u)" -ne 0
export PATH=/mnt/input/lean36/bin:/usr/bin:/bin
export TMPDIR=/mnt/run/arena33
export LEAN_NUM_THREADS=2
export LEAN_ABORT_ON_PANIC=1
unset COMPARATOR_BWRAP LEAN_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
test -x /mnt/run/arena33/arena/.lake/build/bin/lean4lean
test -d /run/user
id
uname -a
grep Cpus_allowed_list /proc/self/status
bwrap --version
lake --version
lean --version
sha256sum /mnt/input/targets.json /mnt/input/question.ndjson /mnt/input/complete.ndjson panel.json \
  arena/.lake/build/bin/lean4lean /mnt/input/lean36/bin/lake \
  /mnt/input/lean36/bin/leanchecker /mnt/input/lean36/bin/leanchecker-paranoid \
  /mnt/input/lean36/bin/nanoda_bin /mnt/input/lean36/bin/con-leche /mnt/input/lean36/bin/con-ron
set -x
exec /usr/bin/time -v stdbuf -oL -eL lake comparator --config panel.json \
    --challenge-from-export /mnt/input/question.ndjson \
    --solution-from-export /mnt/input/complete.ndjson
