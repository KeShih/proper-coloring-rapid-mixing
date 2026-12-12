#!/bin/sh
# Run from the project or via sh /path/to/lean/verify.sh.
set -eu
cd "$(dirname "$0")"
lake build
lake env lean -j1 Audit.lean
lake env lean -j1 --run Replay.lean
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean -j1 Check.lean > "$report" || { cat "$report"; exit 1; }
cat "$report"
expected=$(grep -c '^#print axioms ' Check.lean)
awk -v n="$expected" '
  /depends on axioms:/ {
    count++
    if ($0 !~ /\[propext, Classical.choice, Quot.sound\]$/) {
      print "Unexpected dependencies in " $0 > "/dev/stderr"
      failed=1
    }
  }
  END {
    if (failed || count != n || count == 0) exit 1
    print "Dependency checks passed for " count " declarations."
    print "Endpoint.polynomial_mixing and Endpoint.theoremA established."
  }' "$report"
