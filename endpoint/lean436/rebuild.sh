#!/bin/sh
# Run on a scratch copy of the package. This replaces the three local exports.
set -eu
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lean --version | grep -F 'version 4.36.0,'
(
  cd solution
  lake exe cache get
  lake build Endpoint.Conclusion
  lake env leanexport Endpoint.Conclusion -- Quot Quot.mk Quot.lift Quot.ind \
    Endpoint.polynomial_mixing Endpoint.theoremA ColoringFiveQuarters.Ω_nonempty \
    propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div \
    Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
    String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam \
    autoParam semiOutParam outParam > ../solution.ndjson
)
sh challenge/build.sh "$PWD/solution/.lake/packages"
python3 audit-solution.py solution.ndjson
(cd challenge && python3 audit.py challenge.ndjson negative.ndjson)
