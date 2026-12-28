#!/usr/bin/env python3
"""Check the pinned Rising archive and the additional Lean proofs together."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "rising"
BUILD = HERE / ".audit-build"
ROOT = "ForestResults"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verify_files(directory):
    seen = set()
    for line in (directory / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        if name in seen or digest(directory / name) != expected:
            raise ValueError(f"Duplicate or modified file in {directory.name}: {name}")
        seen.add(name)
    return seen


def sources():
    files = list(HERE.glob("*.lean"))
    for d in ("Proofs", "Targets", "Bridge"):
        files.extend((HERE / d).rglob("*.lean"))
    return {".".join(p.relative_to(HERE).with_suffix("").parts): p for p in files}


def search_path(modules):
    search = os.environ.get("THIRD_PARTY_LEAN_PATH")
    if search is None:
        raw = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                      cwd=ARCHIVE, text=True).strip()
        search = os.pathsep.join(p for p in raw.split(os.pathsep)
                                 if p and ".lake/packages/" in Path(p).absolute().as_posix())
    paths = [Path(p).resolve() for p in search.split(os.pathsep) if p]
    if not any((p / "Mathlib.olean").is_file() for p in paths):
        raise ValueError("Run lake exe cache get in rising/ first")
    for p in paths:
        for prefix in {m.split(".")[0] for m in modules}:
            if (p / prefix).exists() or (p / (prefix + ".olean")).exists():
                raise ValueError(f"Unexpected project library {prefix} in {p}")
    return os.pathsep.join(map(str, paths))


def verify_report(source, report, count):
    expected = re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M)
    if len(expected) != count or len(set(expected)) != count:
        raise ValueError(f"Expected {count} distinct axiom queries in {source.name}")
    seen = []
    for line in report.read_text().splitlines():
        item = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not item or not set(item[2].split(", ") if item[2] else []) <= ALLOWED:
            raise ValueError(f"Unexpected axiom report: {line}")
        seen.append(item[1])
    if seen != expected:
        raise ValueError(f"Axiom queries differ from the report for {source.name}")
    print(f"{source.name} passed {len(seen)} axiom checks.", flush=True)


def build(src, env, resume):
    # Compile dependencies in source order. The two archives have disjoint
    # module names. The parent archive and toolchain are pinned in SHA256SUMS.
    keys = {}
    active = set()

    def visit(name):
        if name in keys:
            return keys[name]
        if name in active:
            raise ValueError(f"Cyclic import at {name}")
        active.add(name)
        path = src[name]
        imports = re.findall(r"^(?:public )?import (?:all )?([\w.]+)", path.read_text(), re.M)
        deps = [visit(x) for x in imports if x in src]
        signature = sha256((digest(path) + "".join(deps)).encode()).hexdigest()
        obj = (BUILD / path.relative_to(HERE)).with_suffix(".olean")
        key, log = obj.with_suffix(".sha256"), obj.with_suffix(".log")
        cached = (resume and name != ROOT and obj.is_file() and log.is_file()
                  and key.is_file() and key.read_text().strip() == signature)
        if not cached:
            print(f"{len(keys)+1}/{len(src)} {name}", flush=True)
            obj.parent.mkdir(parents=True, exist_ok=True)
            key.unlink(missing_ok=True)
            cmd = ["lean", "-j2", "-o", str(obj), str(path.relative_to(HERE))]
            with log.open("w") as output:
                run = subprocess.run(cmd, env=env, stdout=output, stderr=subprocess.STDOUT)
            if run.returncode or re.search(r"declaration uses .sorry.", log.read_text()):
                raise RuntimeError(f"Lean failed on {name}\n{log.read_text()[-5000:]}")
            key.write_text(signature + "\n")
        active.remove(name)
        keys[name] = signature
        return signature

    visit(ROOT)
    if set(keys) != set(src):
        raise ValueError(f"Files outside {ROOT}: {sorted(set(src) - set(keys))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=2, help="archive build workers")
    parser.add_argument("--resume", action="store_true", help="reuse trusted local audit objects")
    parser.add_argument("--replay", action="store_true", help="run both kernel replays")
    args = parser.parse_args()
    os.chdir(HERE)
    if not args.resume and (BUILD.exists() or (ARCHIVE / ".audit-build").exists()):
        parser.error("Use a clean checkout or --resume for trusted local caches.")
    src = sources()
    old = set(json.loads((ARCHIVE / "imports.json").read_text()))
    verified = verify_files(HERE)
    verify_files(ARCHIVE)
    required = {"../rising/SHA256SUMS", "lean-toolchain", "check.py", "lakefile.toml",
                "lake-manifest.json", "verification/statement-queries.txt",
                "verification/axioms.txt", "verification/statements.txt"}
    required.update(str(p.relative_to(HERE)) for p in src.values())
    if not required <= verified or old.intersection(src):
        raise ValueError("Unpinned or duplicate module")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"Unexpected toolchain: {version}")
    third = search_path(old.union(src))
    env = dict(os.environ, THIRD_PARTY_LEAN_PATH=third)
    cmd = [sys.executable, "-B", "rebuild.py", "-j", str(args.j)]
    subprocess.run(cmd + (["--resume"] if args.resume else []), cwd=ARCHIVE, env=env, check=True)
    base = ARCHIVE / ".audit-build"
    verify_report(ARCHIVE / "AllResults.lean", base / "AllResults.log", 266)
    env["LEAN_PATH"] = os.pathsep.join([str(BUILD), str(base), third])
    build(src, env, args.resume)
    verify_report(src[ROOT], BUILD / (ROOT + ".log"), 23)
    # Ask the *combined* environment for every dependency list again. In particular,
    # --resume never treats a cached build log as evidence of the axioms in an object.
    query = (HERE / "verification/statement-queries.txt").read_text()
    header, body = query.split("\n", 1)
    if header != f"import {ROOT}":
        raise ValueError("Statement queries must import the combined entry point")
    audits = [(ARCHIVE / "AllResults.lean", 266, ARCHIVE / "verification/axioms.txt"),
              (src[ROOT], 23, HERE / "verification/axioms.txt")]
    lines = [header]
    for source, count, _ in audits:
        lines.extend(re.findall(r"^#print axioms \S+$", source.read_text(), re.M))
    lines.append(body)
    result = subprocess.run(["lean", "-j1", "--stdin"], input="\n".join(lines),
                            text=True, env=env, stdout=subprocess.PIPE)
    if result.returncode:
        (BUILD / "query-errors.txt").write_text(result.stdout)
        raise RuntimeError("Lean queries failed. See .audit-build/query-errors.txt")
    output = result.stdout.splitlines(keepends=True)
    print("Rechecking axiom dependencies in the combined environment.", flush=True)
    for source, count, record in audits:
        log = BUILD / (source.stem + ".axioms.txt")
        log.write_text("".join(output[:count]))
        del output[:count]
        verify_report(source, log, count)
        if digest(log) != digest(record):
            raise ValueError(f"Output differs from {record}")
    statements = BUILD / "statements.txt"
    statements.write_text("".join(output))
    if digest(statements) != digest(HERE / "verification/statements.txt"):
        raise ValueError("Output differs from verification/statements.txt")
    print(f"Checked {len(old)} archive modules and {len(src)} additional modules.", flush=True)
    if args.replay:
        for flags in ([], ["--fresh"]):
            subprocess.run(["leanchecker", "--verbose", *flags, ROOT], env=env, check=True)
    verify_files(HERE)
    verify_files(ARCHIVE)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
