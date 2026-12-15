#!/usr/bin/env bash
# Export the seven targets, their negative control and a broader 39-root closure.
set -euo pipefail
if [ "$#" != 1 ]; then echo 'Usage: bash proof-checks/export.sh STAGED_DIRECTORY' >&2; exit 2; fi
cd "$1"
export LEAN_ABORT_ON_PANIC=1
unset LEAN_PATH LEAN_SYSROOT
if [ -f reports/compiled/AllSources.olean ]; then
    bin="$(cd optimal-coloring && lean --print-prefix)/bin"
    cd reports
    export LEAN_PATH="$PWD/compiled:$PWD:$(cat leanpath.txt)"
    exporter="${EXPORTER:?Set EXPORTER to the pinned lean4export binary}"
    for module in Unified UnifiedWrong; do
        "$bin/lean" -j1 -o "compiled/$module.olean" "$module.lean"
    done
else
    test -f AUDIT_SHA256SUMS
    lean --version | grep -F 'version 4.36.0'
    lake build +AllSources +Unified +UnifiedWrong
    bin="$(lean --print-prefix)/bin"
    lake env printenv LEAN_PATH >leanpath.txt
    export LEAN_PATH="$(cat leanpath.txt)"
    exporter="$bin/leanexport"
fi
test -x "$exporter"
export LEAN_SYSROOT="$(cd "$bin/.." && pwd)"
export PATH="$bin:$PATH" LEAN_NUM_THREADS=1
claims=()
while IFS= read -r name; do claims+=("$name"); done <target-list.txt
core=()
while IFS= read -r name; do core+=("$name"); done <core.txt
test "${#claims[@]}" -eq 7
test "${#core[@]}" -eq 32
primitives=(Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
mkdir -p export
export_module() {
    local module="$1" name="$2"
    shift 2
    echo "Exporting $module"
    "$exporter" "$module" -- Quot Quot.mk Quot.lift Quot.ind "$@" propext Quot.sound Classical.choice "${primitives[@]}" >"export/$name.part"
    mv "export/$name.part" "export/$name.ndjson"
}
export_module Unified question "${claims[@]}"
export_module UnifiedWrong negative "${claims[@]}"
export_module Claims solution "${claims[@]}"
export_module AllSources extended "${core[@]}" "${claims[@]}"
cp targets.json export/targets.json
cd export
if command -v sha256sum >/dev/null; then sha256sum *.ndjson targets.json >SHA256SUMS; else shasum -a 256 *.ndjson targets.json >SHA256SUMS; fi
cat SHA256SUMS
