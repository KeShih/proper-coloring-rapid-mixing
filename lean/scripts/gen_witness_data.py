#!/usr/bin/env python3
"""Generate lean/ColoringTriangleFree/NumData.lean from verification/witness.json.

Usage (from the directory `lean/`):   python3 scripts/gen_witness_data.py

The witness of Section 6/7 of the paper is stored in `../verification/witness.json`.  This script
checks its SHA-256 digest and the structural facts used by the paper, and writes the data as Lean
terms:

* `bandList : List Nat`  -- `band_numerators` (113 numbers; `ς_z = bandList[z] / 20000`);
* `wPackList : List Nat` -- one natural number per knot `k = 0, …, 720`; the entry
  `W[k][z][a]` (`0 ≤ z < 112`, `0 ≤ a < 17`, scale `10^8`) occupies the 32 bits starting at bit
  `32 * (17 * z + a)`;
* `hPackList : List Nat` -- one natural number per type `z`; the entry `h[z][k]` (scale `10^8`)
  occupies the 32 bits starting at bit `32 * k`.  (The heights are redundant: `h[z][k]` is the sum
  of `W[k][z][0..9]`; Lean proves this equality for the generated data.)

Only the Python standard library is used.  The output is deterministic.
"""
import hashlib
import json
import sys
from pathlib import Path

EXPECTED_SHA256 = "f6a8580d71a1b85122a3915f79e786abb1614908d36b5e30fe753d2709c7ec17"
N, B, SCALE = 720, 112, 100_000_000


def main():
    here = Path(__file__).resolve().parent
    src = here.parent.parent / "verification" / "witness.json"
    dst = here.parent / "ColoringTriangleFree" / "NumData.lean"
    raw = src.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != EXPECTED_SHA256:
        sys.exit(f"witness.json has SHA-256 {digest}, expected {EXPECTED_SHA256}")
    p = json.loads(raw)
    assert p["N"] == N and p["B"] == B and p["scale"] == SCALE and p["s"] == ".1555"
    assert p["occupation_slope"] == ["0.5", "1.245"] and p["cross_tangent"] == ".4"
    band = p["band_numerators"]
    assert p["band_denominator"] == 20000 and len(band) == B + 1
    assert band[0] == 0 and band[-1] == 20000 and all(a < b for a, b in zip(band, band[1:]))
    h, W = p["h"], p["W"]
    assert len(h) == B and all(len(r) == N + 1 for r in h)
    assert len(W) == N + 1 and all(len(b) == B for b in W)
    for k in range(N + 1):
        for z in range(B):
            ww = W[k][z]
            assert len(ww) == 17 and all(type(a) is int and 0 <= a < 2**32 for a in ww)
            assert sum(ww[:10]) == h[z][k]
    for z in range(B):
        assert all(type(a) is int and 0 < a <= SCALE for a in h[z])
        assert h[z] == sorted(h[z]) and h[z][0] >= SCALE // 500

    def pack(values):
        acc = 0
        for i, v in enumerate(values):
            acc |= v << (32 * i)
        return acc

    wpack = [pack([W[k][z][a] for z in range(B) for a in range(17)]) for k in range(N + 1)]
    hpack = [pack(h[z]) for z in range(B)]
    out = []
    out.append("/-")
    out.append("GENERATED FILE -- do not edit.  Produced by `lean/scripts/gen_witness_data.py` from")
    out.append("`verification/witness.json`.")
    out.append(f"SHA-256 of witness.json: {digest}")
    out.append("")
    out.append("`bandList[z]` = `band_numerators[z]` (`ς_z = bandList[z] / 20000`);")
    out.append("`wPackList[k]` packs `W[k][z][a]` (scale `10^8`) at bit offset `32 * (17 * z + a)`;")
    out.append("`hPackList[z]` packs `h[z][k]` (scale `10^8`) at bit offset `32 * k`.")
    out.append("-/")
    out.append("")
    out.append("namespace ColoringTriangleFree.Num")
    out.append("")
    out.append("/-- SHA-256 digest of the file `verification/witness.json` from which this module was")
    out.append("generated. -/")
    out.append(f'def witnessSha256 : String := "{digest}"')
    out.append("")
    out.append("/-- `band_numerators` of the witness: `ς_z = bandList[z] / 20000`. -/")
    out.append("def bandList : List Nat := [" + ", ".join(str(a) for a in band) + "]")
    out.append("")
    out.append("/-- The multipliers `W[k][z][a]`, one packed natural number per knot `k`. -/")
    out.append("def wPackList : List Nat := [")
    out.append(",\n".join("  0x%x" % v for v in wpack))
    out.append("]")
    out.append("")
    out.append("/-- The heights `h[z][k]`, one packed natural number per type `z`. -/")
    out.append("def hPackList : List Nat := [")
    out.append(",\n".join("  0x%x" % v for v in hpack))
    out.append("]")
    out.append("")
    out.append("end ColoringTriangleFree.Num")
    dst.write_text("\n".join(out) + "\n")
    print(f"wrote {dst} ({dst.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
