#!/bin/sh
set -eu
cd "$(dirname "$0")"
checkout() {
  repo="$1"
  rev="$2"
  dest="$3"
  if [ ! -e "$dest" ]; then
    git init -q "$dest"
    git -C "$dest" remote add origin "$repo"
  fi
  if ! git -C "$dest" cat-file -e "$rev^{commit}" 2>/dev/null; then
    git -C "$dest" -c pack.threads=2 -c fetch.parallel=1 fetch -q --depth 1 --no-tags origin "$rev"
  fi
  git -C "$dest" checkout -q --detach "$rev"
  test "$(git -C "$dest" rev-parse HEAD)" = "$rev"
  git -C "$dest" diff --quiet HEAD --
  printf '%s  %s\n' "$rev" "$repo"
}
checkout https://github.com/digama0/lean4lean f38a4509971938efcad3474120b64c9b54dcde88 arena
checkout https://github.com/leanprover/lean4export 15f6055e299ad5b89345e533cc2192f4cc00f659 arena/.lake/packages/lean4export
checkout https://github.com/leanprover-community/batteries 4488d40d070b9700d4d5a6aa342f0d40c31b2a2d arena/.lake/packages/batteries
