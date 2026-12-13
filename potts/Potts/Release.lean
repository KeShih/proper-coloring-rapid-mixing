import Potts.M1
import Potts.Jerrum.HardMixing
import Potts.Jerrum.Critical
import Potts.Mixing.HeatBath
import Potts.Mixing.Critical
import Potts.Rotor.Bridge
import Potts.Rotor.Sharp
import Potts.Backfill.DegreeList
import Potts.WSK.Main
import Potts.Hardness.Complexity
import Potts.HardSamp.Decoder
import Potts.HardSamp.Color
import Potts.Counting.FinalRelabel
import Potts.Hardness.Unconditional

/-! # Release root

Unconditional results:
* `Potts.list_potts_mixing`, `Potts.critical_potts_mixing` — polynomial worst-start
  mixing of the single-site heat bath for antiferromagnetic List Potts models at positive
  temperature under the local condition `|L(v)| ≥ Σ_{e ∋ v} (1 - B_e)`.
* `Potts.WSK.wsk_mixing` — the Wang–Swendsen–Kotecký dynamics for proper colorings at
  `q ≥ Δ + 1`.
* `Potts.Jerrum.jerrum_polynomial_mixing`, `Potts.Jerrum.potts_metropolis_critical` —
  Jerrum's original rule at `q ≥ Δ + 2` and the Metropolis chain at positive temperature.
* `Potts.Backfill.degree_list_count` and `Potts.Rotor.*` — exact zero test and counting for
  list colorings with `|L(v)| ≥ deg v`.
* `Potts.M1` — the analytic core: retained-current edge toggle and averaged
  effective-spare curvature.
* `Potts.Final.list_potts_fpras`, `Potts.Final.list_potts_fpras_names` — an FPRAS with exact
  zero test for heterogeneous List Potts models with rational `B_e ∈ [0,1]` under
  `|L(v)| ≥ Σ_{e ∋ v} (1 - B_e)`, with an explicit polynomial bound on random bits.
* `Potts.Hardness.gapMaxCut_to_pottsThreshold_below`,
  `Potts.Hardness.gapMaxCut_to_sampler_below`, `Potts.Hardness.maxCut_gap_reduction_below` —
  for `q ≥ 3`, `Δ ≥ 3`, `0 ≤ B < 1`, `q < (1 - B)Δ`: approximate counting and TV-`1/4`
  sampling on simple triangle-free `Δ`-regular graphs decide the bounded-degree MaxCut gap
  through a fixed gadget reduction. The port premise is proved
  (`Potts.Hardness.Ports.portEstimateClaim`). The complexity reading needs NP-hardness of the
  bounded-degree MaxCut gap (external) and polynomial-time computability of the reduction map
  (informal).

The conditional forms `Potts.Hardness.maxCut_gap_reduction`,
`Potts.Hardness.gapMaxCut_to_pottsThreshold` and
`Potts.Hardness.Samp.gapMaxCut_to_sampler_strong` take `Potts.Hardness.PortEstimate` as a
hypothesis.
-/
