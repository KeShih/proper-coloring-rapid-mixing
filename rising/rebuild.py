#!/usr/bin/env python3
"""Rebuild the project modules, using only the third-party Lean cache as input."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess

ROOT=Path(__file__).resolve().parent
OUT=ROOT/".audit-build"
DAG=json.loads((ROOT/"imports.json").read_text())
SOURCES={n:ROOT/(n.replace(".","/")+".lean") for n in DAG}
SNAPSHOT={n:sha256(p.read_bytes()).hexdigest() for n,p in SOURCES.items()}

def compile_one(name):
    src=SOURCES[name]
    obj=OUT/(name.replace(".","/")+".olean")
    obj.parent.mkdir(exist_ok=True,parents=True)
    log=obj.with_suffix(".log")
    key=obj.with_suffix(".sha256")
    stamp=sha256((SNAPSHOT[name]+''.join(cache[d] for d in DAG[name])).encode()).hexdigest()
    if args.resume and obj.is_file() and key.is_file() and key.read_text().strip()==stamp:
        return name,stamp
    with log.open("w") as handle:
        run=subprocess.run(["lean","-j1","-o",str(obj),str(src.relative_to(ROOT))],
                           stdout=handle,stderr=subprocess.STDOUT,env=env)
    if run.returncode:
        raise RuntimeError(f"{name} failed\n{log.read_text()[-5000:]}")
    key.write_text(stamp+"\n")
    return name,stamp

def verify_axioms(targets,text):
    expected=set(targets)
    seen=set()
    allowed={'propext','Classical.choice','Quot.sound'}
    for line in text.strip().splitlines():
        result=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line.strip())
        if not result:raise ValueError(line)
        name,axioms=result.groups()
        used=set(axioms.split(', ')) if axioms else set()
        if name in seen or name not in expected or not used <= allowed:raise ValueError(line)
        seen.add(name)
    if seen!=expected:raise ValueError(sorted(expected-seen))

def checked_build():
    graph=TopologicalSorter(DAG)
    graph.prepare()
    ready=[]
    running=set()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while graph.is_active():
            ready.extend(reversed(sorted(graph.get_ready())))
            while ready and len(running)<args.jobs:
                running.add(pool.submit(compile_one,ready.pop()))
            finished,running=wait(running,return_when=FIRST_COMPLETED)
            for job in finished:
                name,stamp=job.result()
                cache[name]=stamp
                graph.done(name)
                if len(cache)%20==0 or len(cache)<=3 or name=="Rising":
                    print(f"{len(cache)}/{len(DAG)} {name}",flush=True)
    assert len(cache)==len(DAG)
    assert all(SNAPSHOT[n]==sha256(p.read_bytes()).hexdigest() for n,p in SOURCES.items())
    targets=re.findall("^#print axioms (.*)$",SOURCES["AllResults"].read_text(),flags=re.M)
    assert len(set(targets))==len(targets)==266
    verify_axioms(targets,(OUT/"AllResults.log").read_text())
    print("All",len(targets),"axiom checks passed.",flush=True)
    print("AllResults.lean SHA-256",SNAPSHOT["AllResults"],flush=True)
    if args.replay:
        subprocess.run(["leanchecker","--fresh","--verbose","AllResults"],check=True,env=env)
        print("Fresh replay passed.",flush=True)

if __name__=="__main__":
    os.chdir(ROOT)
    parser=argparse.ArgumentParser()
    parser.add_argument("-j","--jobs",default=2,type=int)
    parser.add_argument("--resume",action="store_true",help="reuse project objects from this audit directory")
    parser.add_argument("--replay",action="store_true",help="also run leanchecker --fresh on the rebuilt library")
    args=parser.parse_args()
    if args.jobs<1:parser.error("use a positive worker count")
    if not args.resume and OUT.exists():parser.error("choose an unused directory or pass --resume")
    if "THIRD_PARTY_LEAN_PATH" in os.environ:
        dirs=os.environ["THIRD_PARTY_LEAN_PATH"].split(os.pathsep)
    else:
        search=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],text=True).strip()
        dirs=[p for p in search.split(os.pathsep) if p and ".lake/packages/" in str(Path(p).absolute())]
    assert any((Path(p)/"Mathlib").is_dir() for p in dirs)
    libs={n.split(".")[0] for n in DAG}
    for p in dirs:
        for lib in libs:
            assert not (Path(p)/lib).exists() and not (Path(p)/(lib+".olean")).exists(),lib
    OUT.mkdir(exist_ok=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(OUT)]+dirs),LEAN_NUM_THREADS="1")
    print(subprocess.check_output(["lean","--version"],text=True).strip(),flush=True)
    print(f"Rebuilding {len(DAG)} local modules against third-party packages only.",flush=True)
    cache={}
    checked_build()
