#!/bin/sh
set -eu
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lean --print-prefix)/lib/lean"
lean --version
"${1:?Supply the 4.33.1-built lean4export binary}" Init -- Nat.mod > init-mod.ndjson
shasum -a 256 init-mod.ndjson
