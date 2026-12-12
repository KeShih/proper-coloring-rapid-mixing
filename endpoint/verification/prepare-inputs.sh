#!/bin/sh
# Rebuild from the pinned project files or the original archive in a new scratch directory.
set -eu
root=$(cd "$(dirname "$0")" && pwd)
work=${1:?New absolute scratch directory required}
case "$work" in /*) ;; *) echo 'Use an absolute directory' >&2; exit 2 ;; esac
mkdir "$work"
cd "$root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
python3 verify.py --compact
project="$work/release/lean"
if [ -f coloring-endpoint.zip ]; then
  unzip -q coloring-endpoint.zip -d "$work/release"
else
  # Copy only the archived project files. Local .lake caches stay outside the build.
  python3 - "$project" <<'COPY_PROJECT'
from pathlib import Path
import shutil
import sys

project = Path(sys.argv[1])
for row in Path("SOURCE_SHA256SUMS").read_text(encoding="utf-8").splitlines():
    name = Path(row.split("  ", 1)[1])
    if name.is_absolute() or ".." in name.parts:
        raise SystemExit(f"Invalid source path {name}")
    target = project / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(Path("../lean") / name, target)
COPY_PROJECT
fi
(cd "$project" && shasum -a 256 -c "$root/SOURCE_SHA256SUMS") > "$work/source-check.log"
(cd "$project" && lake exe cache get && sh verify.sh) > "$work/rebuild.log" 2>&1
rev=15f6055e299ad5b89345e533cc2192f4cc00f659
git clone --no-checkout https://github.com/leanprover/lean4export.git "$work/lean4export"
git -C "$work/lean4export" checkout --detach "$rev"
(cd "$work/lean4export" && lake build lean4export)
git -C "$work/lean4export" diff --quiet HEAD --
exporter="$work/lean4export/.lake/build/bin/lean4export"
mkdir "$work/inputs"
cp -R challenge/v2 "$work/challenge"
sh "$work/challenge/build.sh" "$project/.lake/packages" "$exporter"
cp "$work/challenge/targets.json" "$work/inputs/"
mv "$work/challenge/challenge.ndjson" "$work/inputs/question.ndjson"
mv "$work/challenge/negative.ndjson" "$work/inputs/wrong.ndjson"
sh export-solution.sh "$project" "$exporter" "$work/inputs/complete.ndjson"
python3 verify.py --inputs "$work/inputs"
