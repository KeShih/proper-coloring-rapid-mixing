"""Preserve exactly the statement and axiom policy from the official run."""
from pathlib import Path
import json
import sys

base = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
expected = {
    "challenge_module": "Challenge",
    "solution_module": "Endpoint.Conclusion",
    "theorem_names": ["Endpoint.polynomial_mixing", "Endpoint.theoremA", "ColoringFiveQuarters.Ω_nonempty"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
if base != expected:
    raise SystemExit("Unexpected target definition")
base["external_kernels"] = {
    "Lean paranoid": ["/mnt/input/lean36/bin/leanchecker-paranoid", "--silent", "--from-export"],
    "Lean4Lean Arena 4.33": ["/mnt/run/arena33/arena/.lake/build/bin/lean4lean", "--import"],
    "nanoda": ["/mnt/input/lean36/bin/nanoda_bin"],
    "con-leche": ["/mnt/input/lean36/bin/con-leche"],
    "con-ron": ["/mnt/input/lean36/bin/con-ron"],
}
print(json.dumps(base, ensure_ascii=False, indent=2))
