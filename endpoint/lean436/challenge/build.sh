#!/bin/sh
# Build challenge and negative control with Lean 4.36.0 and its own leanexport.
set -eu
packages=$(cd "${1:?Path to .lake/packages with prebuilt Mathlib}" && pwd)
root=$(cd "$(dirname "$0")" && pwd)
cd "$root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_NUM_THREADS=1
unset LEAN_PATH
sysroot=$(lean --print-prefix)
"$sysroot/bin/lean" --version | grep -F 'version 4.36.0,'
exporter="$sysroot/bin/leanexport"
test -x "$exporter"
paths=$(python3 - "$packages" <<'PY'
import json, os, subprocess, sys
from pathlib import Path
packages = Path(sys.argv[1])
pin = {p["name"]: p["rev"] for p in json.loads(Path("manifest.json").read_text())["packages"]}
ordered = ["Cli","batteries","Qq","aesop","proofwidgets","importGraph","LeanSearchClient","plausible","mathlib"]
if sorted(ordered) != sorted(pin):
    raise SystemExit("unexpected package set")
paths = []
for name in ordered:
    pkg = packages / name
    sha = subprocess.check_output(["git", "-C", str(pkg), "rev-parse", "HEAD"]).decode().strip()
    if sha != pin[name]:
        raise SystemExit("checkout revision mismatch in " + name)
    paths.append(str(pkg / ".lake/build/lib/lean"))
print(os.pathsep.join(paths))
PY
)
export LEAN_PATH="$root:$paths:$sysroot/lib/lean"
"$sysroot/bin/lean" -j1 -o Chain.olean Chain.lean
"$sysroot/bin/lean" -j1 -o Challenge.olean Challenge.lean
sed 's/^theorem theoremA : TheoremA.{u} := by sorry$/theorem theoremA : True := by sorry/' Challenge.lean > Negative.lean
grep -Fqx 'theorem theoremA : True := by sorry' Negative.lean
"$sysroot/bin/lean" -j1 -o Negative.olean Negative.lean
challenge_export() {
  "$exporter" "$1" -- Quot Quot.mk Quot.lift Quot.ind Endpoint.polynomial_mixing Endpoint.theoremA \
    ColoringFiveQuarters.Ω_nonempty propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow \
    Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
    String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam \
    outParam > "$2.partial"
  mv "$2.partial" "$2"
  shasum -a 256 "$1.lean" "$2"
}
challenge_export Challenge challenge.ndjson
challenge_export Negative negative.ndjson
