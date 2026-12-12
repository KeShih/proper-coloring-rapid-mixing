#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(pwd)" = /mnt/run/arena33
test "$(id -u)" -ne 0
export PATH=/usr/bin:/bin
probe() {
  bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp \
    --dev /dev --proc /proc --clearenv --setenv HOME /tmp --setenv LEAN_ABORT_ON_PANIC 1 \
    --unshare-all --die-with-parent --new-session --chdir /tmp -- "$@"
}
sample=$PWD/init-mod.ndjson
sha256sum "$sample"
echo "Standard-library Nat.mod only, no application code"
echo "Bundled Lean4Lean on Lean 4.33.1 input"
rc=0
probe /mnt/input/lean36/bin/lean4lean --import "$sample" > incompatible.log 2>&1 || rc=$?
cat incompatible.log
echo "Exit code $rc"
test "$rc" != 0
grep -Fq "at Nat.mod: (kernel) unknown constant 'Decidable.intro'" incompatible.log
echo "Lean 4.36 kernel on Lean 4.33.1 input"
probe /mnt/input/lean36/bin/leanchecker --silent --from-export "$sample"
echo "Accepted by Lean"
if [ "${1:-}" = initial ]; then exit 0; fi
echo "Lean4Lean Arena 4.33 on Lean 4.33.1 input"
probe "$PWD/arena/.lake/build/bin/lean4lean" --import "$sample"
echo "Accepted by Lean4Lean Arena"
