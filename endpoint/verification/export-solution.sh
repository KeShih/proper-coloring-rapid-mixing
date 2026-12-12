#!/bin/sh
# Export both conclusions with every primitive requested by the 4.36 Comparator.
set -eu
project=$(cd "${1:?Built release lean directory required}" && pwd)
exporter=${2:?Absolute path to lean4export required}
dest=${3:?New absolute output path required}
case "$dest" in /*) ;; *) echo 'Use an absolute output path' >&2; exit 2 ;; esac
test -x "$exporter"
test ! -e "$dest"
test ! -e "$dest.partial"
cd "$project"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_NUM_THREADS=2
test "$(cat lean-toolchain)" = "$ELAN_TOOLCHAIN"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test -f .lake/build/lib/lean/Endpoint/Conclusion.olean
lean --version
lake env "$exporter" Endpoint.Conclusion -- Endpoint.polynomial_mixing Endpoint.theoremA \
    propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam \
    > "$dest.partial"
test -s "$dest.partial"
mv "$dest.partial" "$dest"
