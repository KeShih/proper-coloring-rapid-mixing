import Potts.Hardness.Ports.AsymConc
import Potts.Hardness.Ports.AsymSimple
import Potts.Hardness.Ports.AsymQuenchedAux3

/-! # Layer (ii), §5: quenched phase concentration

Statement moved verbatim from the original `Asymptotic.lean`.

Proof (`AsymQuenched.quenched_main`, files `AsymQuenchedAux1–3`): Markov's inequality on each
configuration bounds `1{ε < gibbsFar} Z²` by `ε⁻¹` times the two-replica mass at joint-table
distance `≥ ε/q²` from the products `Q_s ⊗ Q_t` (projection to one replica is
`q²`-Lipschitz). That mass, summed over **all** configurations, is at most
`(nΔ)! poly(n) e^{n(2M - γ)}` by counting types (01 (3)) and the compactness gap `γ`, while
`tilt2 all ≥ (nΔ)! e^{2n(M - γ/4)}` by Cauchy–Schwarz and `firstMoment_simple`. -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **Quenched phase concentration** (01 line 87, PORTS §5): under the regular tilt the
intact Gibbs mass outside the `ε`-neighbourhood of the dominant tables is at most `ε`
with probability tending to one (two-replica concentration over all configurations,
projection to one replica, Markov). -/
theorem quenched_phase_concentration (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), if ε < gibbsFar q d B σ ε then cfgZ q B σ ^ 2 else 0) /
        tilt2 q B (fun _ : Cfg n (d + 1) => True)) atTop (𝓝 0) :=
  AsymQuenched.quenched_main h ε hε

end

end Potts.Hardness.Ports
