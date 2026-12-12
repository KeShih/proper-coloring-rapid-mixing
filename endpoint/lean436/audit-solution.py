"""Verify the expected shape of a 4.36 solution export."""
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Use Python without -O")

cfg = json.loads(Path("comparator.json").read_text())
targets = set(cfg["theorem_names"])
assert targets == {"Endpoint.polynomial_mixing", "Endpoint.theoremA", "ColoringFiveQuarters.Ω_nonempty"}
for file in sys.argv[1:]:
    names = {0: ()}
    axioms = set()
    goals = {}
    theorems = 0
    keys = {tuple(t.split(".")): t for t in targets}
    with Path(file).open("rb") as fh:
        header = json.loads(next(fh))["meta"]["lean"]
        assert header == {"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "version": "4.36.0"}
        for line in fh:
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            row = json.loads(line)
            if "in" in row:
                val = row.get("str") or row["num"]
                names[row["in"]] = names[val["pre"]] + (val.get("str", val.get("i")),)
            elif "axiom" in row:
                axioms.add(".".join(names[row["axiom"]["name"]]))
            else:
                theorems += 1
                t = row["thm"]
                name = names[t["name"]]
                if name in keys:
                    assert keys[name] not in goals
                    goals[keys[name]] = (t["type"], t["value"])
    assert goals.keys() == targets
    assert axioms == set(cfg["permitted_axioms"]), axioms
    print(file, header, theorems, "theorems")
    for target in sorted(goals):
        print(target, "type and value references", goals[target])
    print("Solution axioms", sorted(axioms))
    print("PASS. The export contains all three targets.")
