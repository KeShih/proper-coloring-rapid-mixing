#!/usr/bin/env python3
"""Verify the local snapshot and the recorded outcomes. This script never invokes Lean."""
import json
import re
from stage import HERE, ROOT, DATA, sources, require, hashes, verify, digest

LOGS = HERE / "logs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = json.loads((DATA / "targets.json").read_text())
CLAIMS = set(TARGETS["theorem_names"])
CORE = set((DATA / "core.txt").read_text().splitlines())
EXIT = json.loads((LOGS / "exits.json").read_text())


def logged(name, *required, code=0):
    require(EXIT.get(name) == code, f"{name} status")
    data = (LOGS / (name + ".log")).read_text()
    for pattern in required:
        require(pattern in data, (name, pattern))
    return data


def axioms(name, wanted):
    text = (LOGS / (name + ".log")).read_text()
    rows = re.findall(r"^'(.+?)' depends on axioms: \[([^\]]+)\]", text, re.M)
    if isinstance(wanted, int):
        require(len(rows) == wanted, name)
    else:
        require(len(rows) == len(wanted) and {key for key, _ in rows} == wanted, name)
    for key, uses in rows:
        require(set(uses.split(", ")) <= ALLOWED, (name, key, uses))


def inspect_exports(prefix):
    info = (LOGS / f"{prefix}-exports.log").read_text()
    sha = hashes(LOGS / f"{prefix}-exports.sha256")
    require(sha["targets.json"] == digest(DATA / "targets.json"), "target config")
    inputs = {"solution": "solution", "extended": "extended",
              "unified": "question", "unifiedWrong": "negative"}
    for kind, filename in inputs.items():
        expected = CLAIMS | CORE if kind == "extended" else CLAIMS
        allowed = ALLOWED | {"sorryAx"} if kind.startswith("unified") else ALLOWED
        section = info.split("\n" + kind + " ", 1)[-1] if not info.startswith(kind + " ") else info
        head, values, found, result = section.splitlines()[:4]
        require(sha[filename + ".ndjson"] in head and result == "PASS", (prefix, kind))
        require(values.endswith(f"targets {len(expected)} axioms {sorted(allowed)}"), values)
        require(found.startswith("Found ") and set(found[6:].split(", ")) == expected, found)


def panel(name, mode="stock", comparator=False):
    kernels = ["Lean default", "Lean paranoid", "con-leche", "con-ron", "nanoda"]
    required = [k + " kernel accepts the solution" for k in kernels]
    if mode == "incompatible":
        required.extend(["unknown constant 'Decidable.intro'", "lean4lean kernel rejected the solution"])
    else:
        which = "Lean4Lean Arena 4.33" if mode == "matched" else "lean4lean"
        required.append(which + " kernel accepts the solution")
    if comparator:
        required.append("Your solution is okay!")
    logged(name, *required, code=int(mode == "incompatible"))


def main():
    verify(HERE, hashes(HERE / "SHA256SUMS"))
    require(digest(ROOT / "paper/v3.pdf") ==
            "2e98ac398a0c74118063c2ff6d57da37714df7575629bd8ba3db6b984c2c19d6", "paper")
    rows, modules = sources()
    print(f"File hashes match for the paper, {len(rows)} package files and the audit bundle.")
    require(CLAIMS == {"PaperClaims.A", "PaperClaims.B", "CountClaims.C", "TreeClaims.D",
                       "PaperClaims.E", "CountClaims.F_count", "PottsClaims.F_mix"}, "statements")
    require(len(CLAIMS | CORE) == 39, "extended targets")
    require(set(TARGETS["permitted_axioms"]) == ALLOWED, "axiom policy")
    question = (DATA / "Unified.lean.in").read_text()
    require(question.count("by sorry") == 7, "challenge")
    proof = (HERE / "Claims.lean").read_text()
    require("sorry" not in proof and "import Unified" not in proof, "proof separation")
    build = logged("build", "Build completed successfully (9814 jobs)")
    built = re.findall(r"\] Built (\S+)", build)
    require(len(built) == len(modules) and set(built) == {m for m, _ in modules}, "build inventory")
    for part in ("endpoint-lean", "optimal-coloring", "spare-one", "zero-spare", "potts"):
        require(EXIT[part + "-Check"] == 0, part)
    axioms("axioms", 420)
    axioms("claims", CLAIMS)
    axioms("targets", CLAIMS | CORE)
    replay = logged("replay", "1107 project modules", "24712 declarations including 18180 theorems",
                    "327 repeated theorem proofs", "31 generated runtime helpers",
                    "Axioms used #[propext, Classical.choice, Quot.sound]")
    require(set(re.findall(r"^Replayed (.+)$", replay, re.M)) == CLAIMS | CORE, "replay targets")
    logged("modules", "replaying Claims", "replaying Announcement")
    print("Recorded build, axiom and replay reports agree.")
    inspect_exports("pinned")
    logged("pinned-negative", "theorem statement do not match: 'PaperClaims.A'", code=1)
    logged("split-question", "Const does not match between challenge and target 'CountClaims.budget'", code=1)
    panel("pinned-matched", "matched", comparator=True)
    panel("pinned-comparator", "incompatible")
    panel("pinned-check", "incompatible")
    print("Matched panel accepted. The cross-version rejection and negative control are recorded.")
    axioms("native-claims", CLAIMS)
    axioms("native-targets", CLAIMS | CORE)
    inspect_exports("native")
    logged("native-negative", "theorem statement do not match: 'PaperClaims.A'", code=1)
    panel("native-comparator", comparator=True)
    panel("native-check")
    panel("native-project")
    selected = (LOGS / "project-export.log").read_text().strip()
    require(selected == "Selected 17638 theorem roots in 1107 project modules.", "project roots")
    project = (LOGS / "project-inspect.log").read_text().splitlines()
    require(hashes(LOGS / "project.sha256")["project.ndjson"] in project[0], "project hash")
    require(project[1] == f"Theorems in export 61335 targets 39 axioms {sorted(ALLOWED)}",
            "project closures")
    require(project[2].startswith("Found ") and set(project[2][6:].split(", ")) == CLAIMS | CORE,
            "project inventory")
    require(project[3] == "PASS", "project inventory result")
    print("All six checks accepted the 4.36.0 exports at all three scopes.")
    linux = {}
    for name in ("project-environment", "local-environment"):
        info = (LOGS / (name + ".log")).read_text()
        require("Lean (version 4.36.0" in info and "bubblewrap" in info, name)
        linux[name] = dict(re.findall(r"^([a-f0-9]{64})  .+/bin/(\S+)$", info, re.M))
    require(len(linux["project-environment"]) == 9 and
            linux["project-environment"] == linux["local-environment"], "Linux tools")
    staged = hashes(LOGS / "source.sha256")
    changes = hashes(DATA / "changed.sha256")
    require(len(staged) == 1116 and changes.keys() <= rows.keys(), "staged inventory")
    for module, path in modules:
        require(changes.get(path, rows[path]) == staged[module.replace(".", "/") + ".lean"], path)
    require(staged["Claims.lean"] == digest(HERE / "Claims.lean"), "source solution")
    require(staged["Unified.lean"] == digest(DATA / "Unified.lean.in"), "source challenge")
    require(staged["targets.json"] == digest(DATA / "targets.json"), "source targets")
    panel("source", comparator=True)
    logged("source", "Building Unified", "Building Claims",
           "Build completed successfully (18810 jobs)", "Build completed successfully (20118 jobs)")
    logged("source-negative", "theorem statement do not match: 'PaperClaims.A'", code=1)
    print("Six source checks accepted. The changed threshold was rejected.")
    print("Evidence checks complete. To run the proof checkers, see REPRODUCE.md.")


if __name__ == "__main__":
    main()
