#!/bin/sh
# Build both trusted and negative-control challenge exports.
# Use only the built Mathlib package and its dependencies.
set -eu
packages=$(cd "${1:?Provide the .lake/packages directory with built Mathlib}" && pwd)
exporter=${2:?Provide the absolute path to the lean4export executable}
root=$(cd "$(dirname "$0")" && pwd)
cd "$root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_NUM_THREADS=1
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
test -x "$exporter"
unset LEAN_PATH
lean --version
paths=""
for dep in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
  paths="$paths$packages/$dep/.lake/build/lib/lean:"
done
paths="$paths$(lean --print-prefix)/lib/lean"
export LEAN_PATH="$root:$paths"
lean -j1 -o Chain.olean Chain.lean
lean -j1 -o Challenge.olean Challenge.lean
sed 's/^theorem theoremA : TheoremA.{u} := by sorry$/theorem theoremA : True := by sorry/' Challenge.lean > Negative.lean
grep -Fqx 'theorem theoremA : True := by sorry' Negative.lean
lean -j1 -o Negative.olean Negative.lean
export LEAN_PATH="$root:$paths"
challenge_export() {
  "$exporter" "$1" -- Quot Quot.mk Quot.lift Quot.ind Endpoint.polynomial_mixing Endpoint.theoremA \
    propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod \
    Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > "$2.partial"
  mv "$2.partial" "$2"
  shasum -a 256 "$1.lean" "$2"
}
challenge_export Challenge challenge.ndjson
challenge_export Negative negative.ndjson
