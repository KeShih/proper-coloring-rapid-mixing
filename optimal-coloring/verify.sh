#!/bin/sh
# Build the v3 mixing proofs, check the explicit chains, and replay the project.
set -eu
cd "$(dirname "$0")"
lake build Announcement
lake env lean -j1 Check.lean
lake env lean -j1 Plain.lean
lake env lean -j1 Announcement.lean
lake env lean -j1 --run ReplayAnnouncement.lean Announcement \
  Optimal.polynomial_mixing_time Optimal.polynomial_mixing \
  Optimal.optimal_mixing_time Optimal.optimal_mixing Optimal.uniform_tensorization
