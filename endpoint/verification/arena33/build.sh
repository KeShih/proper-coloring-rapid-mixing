#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")" && pwd)
export PATH="$root/lean33/bin:/usr/bin:/bin"
export LEAN_NUM_THREADS=2
unset LEAN_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
cd "$root/arena"
lean --version
lake --version
lake build lean4lean
for repo in . .lake/packages/lean4export .lake/packages/batteries; do
  git -C "$repo" diff --quiet HEAD --
  git -C "$repo" rev-parse HEAD
done
sha256sum .lake/build/bin/lean4lean
ldd .lake/build/bin/lean4lean
