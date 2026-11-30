#!/usr/bin/env python3
"""Build the run modules ColoringTriangleFree.NumRun000 ... NumRun179 (the native_decide runs of the
checker), heaviest batches first, at most P at a time.  Run from the directory `lean/`.

usage: python3 scripts/run_checker.py [P]        (default P = 8)

Each module is built by its own `lake build` invocation; its log goes to run_logs/runNNN.log and one
line per module to run_logs/summary.txt.  The batch weights are the box counts of the interval
verification recorded in ../verification/manifest.json (slabs 4b, ..., 4b+3 for module b).
Modules that are already built are not rebuilt by lake.
"""
import concurrent.futures as cf
import json
import subprocess
import sys
import time
from pathlib import Path

BATCH, SLABS = 4, 720


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    here = Path(__file__).resolve().parent.parent
    logs = here / "run_logs"
    logs.mkdir(exist_ok=True)
    per = {}
    for b in json.loads((here.parent / "verification" / "manifest.json").read_text())["batches"]:
        n = b["end"] - b["first"]
        for sl in range(b["first"], b["end"]):
            per[sl] = b["boxes"] / n
    nb = SLABS // BATCH
    weight = {b: sum(per.get(sl, 0) for sl in range(BATCH * b, BATCH * b + BATCH)) for b in range(nb)}
    order = sorted(range(nb), key=lambda b: -weight[b])
    summary = logs / "summary.txt"

    def run(b):
        t0 = time.time()
        with open(logs / f"run{b:03d}.log", "w") as f:
            r = subprocess.run(["lake", "build", f"ColoringTriangleFree.NumRun{b:03d}"], cwd=here,
                               stdout=f, stderr=subprocess.STDOUT)
        line = f"NumRun{b:03d} exit {r.returncode} wall {time.time() - t0:.0f} s\n"
        with open(summary, "a") as s:
            s.write(line)
        return b, r.returncode

    with open(summary, "a") as s:
        s.write(f"start {time.ctime()} workers {workers}\n")
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(run, order))
    bad = [b for b, rc in results if rc != 0]
    with open(summary, "a") as s:
        s.write(f"all done {time.ctime()}; failed: {bad}\n")


if __name__ == "__main__":
    main()
