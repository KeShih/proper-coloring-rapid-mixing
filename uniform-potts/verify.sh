#!/bin/sh
# Run from a checkout of this repository. The shared dependencies are local Lake packages.
set -eu
cd "$(dirname "$0")"
lake build Bit
lake env lean -j1 Bit.lean
lake env lean -j1 --run BitReplay.lean Bit \
  Thermal.theoremG Thermal.Exceptions.corollary_1_1 \
  Bit.color_rational Bit.list_rational \
  Bit.Decision.test_iff Bit.Decision.step_eq \
  Bit.Wire.residual Bit.exceptional_rational \
  Bit.Work.job_ticks Bit.Work.theoremC \
  Bit.Work.theoremFi Bit.Work.corollary_1_1 \
  Bit.Work.polynomial_exceptions
