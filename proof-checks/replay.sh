#!/usr/bin/env bash
# Run from the checkout with the output directory created by stage.py as argument.
set -euo pipefail
if [ "$#" != 1 ]; then echo 'Usage: bash proof-checks/replay.sh PATH_TO_STAGED_433' >&2; exit 2; fi
cd "$1"
here="$PWD"
reports="$here/reports"
test -f "$reports/Claims.lean"
test -f "$reports/ReplayAll.lean"
unset LEAN_PATH LEAN_SYSROOT
export LEAN_ABORT_ON_PANIC=1
cd optimal-coloring
lean --version | grep -F 'version 4.33.1'
bin="$(lean --print-prefix)/bin"
lake exe cache get
lake build +Announcement +Potts +NoSpare +SpareOne +Endpoint | tee "$reports/build.log"
lake env printenv LEAN_PATH >"$reports/leanpath.txt"
cd "$here"
mkdir -p "$reports/compiled"
export LEAN_PATH="$reports/compiled:$reports:$(cat "$reports/leanpath.txt")"
export LEAN_NUM_THREADS=1
for file in optimal-coloring/Plain optimal-coloring/Check optimal-coloring/Announcement \
            endpoint/lean/Check endpoint/lean/Audit spare-one/Check zero-spare/Check potts/Check; do
    "$bin/lean" -j1 "$file.lean" | tee "$reports/${file//\//-}.log"
done
cd "$reports"
for module in Claims AllSources; do
    "$bin/lean" -j1 -o "compiled/$module.olean" "$module.lean" | tee "$module.log"
done
# One line per declaration in these two files.
targets=()
while IFS= read -r line; do targets+=("$line"); done < <(cat core.txt target-list.txt)
test "${#targets[@]}" -eq 39
"$bin/lean" -j1 --run ReplayAll.lean AllSources "${targets[@]}" | tee replay.log
grep -F 'Axioms used #[propext, Classical.choice, Quot.sound]' replay.log
"$bin/leanchecker" -v Announcement Claims
echo 'Lean replay succeeded.'
