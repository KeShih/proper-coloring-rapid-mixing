#!/bin/sh
# Reproduce the checks recorded in verification/: build, axiom audit, kernel replay.
set -eu
cd "$(dirname "$0")"
lake build Potts
lake env lean -j1 Check.lean > verification/axioms.txt
lake env lean -j1 --run Replay.lean Potts Potts.toggle Potts.fc Potts.averaged_curvature \
  Potts.averaged_gap Potts.dirichlet_kernel Potts.poincare_of_gap Potts.efron_stein \
  Potts.edge_projection Potts.weight_eq_potts > verification/replay.txt
cat verification/axioms.txt verification/replay.txt
