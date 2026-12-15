#!/usr/bin/env python3
"""Materialize a clean, disposable verification project from the audited files."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA = HERE / "inputs"
LIBS = (
    "Endpoint", "ColoringFiveQuarters", "ColoringTriangleFree",
    "SpareOne", "NoSpare", "Potts", "Optimal", "Announcement",
)


def require(ok, detail):
    if not ok:
        raise SystemExit("Check failed: " + str(detail))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hashes(manifest):
    rows = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        checksum, name = line.split("  ", 1)
        require(re.fullmatch("[0-9a-f]{64}", checksum), name)
        require(name and ".." not in Path(name).parts and not Path(name).is_absolute(), name)
        require(name not in rows, "duplicate " + name)
        rows[name] = checksum
    return rows


def verify(base, rows):
    for path, wanted in rows.items():
        require(digest(base / path) == wanted, path)


def sources():
    rows = hashes(DATA / "sources.sha256")
    require(len(rows) == 1151, "package inventory")
    verify(ROOT, rows)
    modules = {}
    for path in rows:
        if not path.endswith(".lean"):
            continue
        name = path[len("endpoint/lean/"):] if path.startswith("endpoint/lean/") else path.split("/", 1)[1]
        name = name[:-5].replace("/", ".")
        if name.split(".", 1)[0] in LIBS:
            require(name not in modules, name)
            modules[name] = path
    items = sorted(modules.items())
    table = "".join(f"{n}\t{p}\n" for n, p in items)
    require(len(items) == 1105 and table == (DATA / "library.tsv").read_text(), "module inventory")
    return rows, items


def write(directory, name, data):
    path = directory / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data.encode("utf-8") if isinstance(data, str) else data)


def specifications(directory, modules):
    cfg = json.loads((DATA / "targets.json").read_text())
    core = (DATA / "core.txt").read_text().splitlines()
    claims = cfg["theorem_names"]
    targets = core + claims
    require(len(core) == 32 and len(claims) == 7 and len(set(targets)) == 39, "targets")
    write(directory, "target-list.txt", "\n".join(claims) + "\n")
    write(directory, "core.txt", (DATA / "core.txt").read_bytes())
    write(directory, "targets.json", (DATA / "targets.json").read_bytes())
    write(directory, "Claims.lean", (HERE / "Claims.lean").read_bytes())
    imports = "".join(f"import {n}\n" for n, _ in modules) + "import Claims\n"
    checks = "".join(f"#check {n}\n#print axioms {n}\n" for n in targets)
    write(directory, "AllSources.lean", imports + checks)
    question = (DATA / "Unified.lean.in").read_text()
    require(question.count("by sorry") == 7, "question arity")
    negative = question.replace("H.maxDegree + 2 ≤ k", "H.maxDegree + 1 ≤ k", 1)
    require(question != negative, "threshold control")
    write(directory, "Unified.lean", question)
    write(directory, "UnifiedWrong.lean", negative)
    write(directory, "wrong.json", json.dumps(dict(cfg, challenge_module="UnifiedWrong"), indent=2) + "\n")


def flat(source, destination, modules):
    """Give Lake's source sandbox a single project. Keep Lean module names unchanged."""
    for module, path in modules:
        write(destination, module.replace(".", "/") + ".lean", (source / path).read_bytes())
    specifications(destination, modules)
    cfg = source / "endpoint/lean"
    preamble = (cfg / "lakefile.toml").read_text().split("[[lean_lib]]", 1)[0]
    preamble = preamble.replace('name = "coloring_endpoint"', 'name = "coloring_audit"')
    preamble = preamble.replace('defaultTargets = ["Endpoint"]', 'defaultTargets = ["Claims"]')
    # Keep the challenge and its negative control out of the solution.
    libs = LIBS + ("Claims", "Unified", "UnifiedWrong", "AllSources")
    write(destination, "lakefile.toml", preamble + "\n".join(
        f'[[lean_lib]]\nname = "{lib}"\n' for lib in libs))
    manifest = json.loads((cfg / "lake-manifest.json").read_text())
    require(all(p["type"] == "git" for p in manifest["packages"]), "non-Git dependencies")
    manifest["name"] = "coloring_audit"
    write(destination, "lake-manifest.json", json.dumps(manifest, indent=1) + "\n")
    write(destination, "lean-toolchain", (cfg / "lean-toolchain").read_bytes())
    files = sorted(p for p in destination.rglob("*") if p.is_file())
    write(destination, "AUDIT_SHA256SUMS", "".join(
        f"{digest(p)}  {p.relative_to(destination)}\n" for p in files))


def copy_packages(destination, rows):
    for rel in rows:
        write(destination, rel, (ROOT / rel).read_bytes())
    verify(destination, rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("version", choices=["4.33.1", "4.36.0"])
    cli.add_argument("directory", type=Path, help="new directory outside the checkout")
    args = cli.parse_args()
    rows, modules = sources()
    destination = args.directory.resolve()
    require(destination != ROOT and ROOT not in destination.parents, "destination inside checkout")
    destination.mkdir(parents=True, exist_ok=False)
    if args.version == "4.33.1":
        copy_packages(destination, rows)
        specifications(destination / "reports", modules)
        write(destination, "reports/ReplayAll.lean", (HERE / "ReplayAll.lean").read_bytes())
    else:
        with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
            work = Path(tmp)
            copy_packages(work, rows)
            subprocess.run(["git", "apply", "--unidiff-zero", str(DATA / "compat.diff")],
                           cwd=work, check=True)
            changed = hashes(DATA / "changed.sha256")
            require(changed.keys() <= rows.keys(), "unexpected port file")
            verify(work, dict(rows, **changed))
            flat(work, destination, modules)
    print(f"Staged {len(modules)} library modules for Lean {args.version} in {destination}")


if __name__ == "__main__":
    main()
