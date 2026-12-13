#!/bin/sh
# Reproduce the checks recorded in verification/: build, axiom audit, kernel replay.
set -eu
cd "$(dirname "$0")"
lake build Potts
lake env lean -j1 Check.lean > verification/axioms.txt
lake env lean -j1 --run Replay.lean Potts Potts.toggle Potts.averaged_gap Potts.edge_projection \
  Potts.Jerrum.jerrum_polynomial_mixing Potts.Jerrum.potts_metropolis_critical \
  Potts.list_potts_mixing Potts.critical_potts_mixing Potts.Rotor.rotorTest_iff_nonempty \
  Potts.Rotor.rotor_proliferation Potts.Backfill.degree_list_count Potts.WSK.wsk_mixing Potts.WSK.wsk_gap \
  Potts.Hardness.maxCut_gap_reduction \
  Potts.Hardness.gapMaxCut_to_pottsThreshold Potts.Hardness.Samp.gapMaxCut_to_sampler_strong \
  Potts.Hardness.ReductionData.graph_colorable_three \
  Potts.Final.list_potts_fpras Potts.Final.list_potts_fpras_names \
  Potts.Hardness.Ports.portEstimateClaim Potts.Hardness.maxCut_gap_reduction_below \
  Potts.Hardness.gapMaxCut_to_pottsThreshold_below Potts.Hardness.gapMaxCut_to_sampler_below \
  > verification/replay.txt
cat verification/axioms.txt verification/replay.txt
