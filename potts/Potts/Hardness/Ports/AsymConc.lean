import Potts.Hardness.Ports.AsymMoments
import Potts.Hardness.Ports.AsymConcAux4

/-! # Layer (ii), §2: two-replica concentration (01 line 85)

Statement moved verbatim from the original `Asymptotic.lean`. The proof is assembled in
`AsymConcAux4.lean` (`AsymConc.twoReplica_concentration_simple`) from the gap `far_gap`,
the core type bound `typeSum_le` (`AsymConcAux3.lean`) and `firstMoment_simple`.
The same file also provides `AsymConc.twoReplica_concentration_regular`, the version with
all configurations in the numerator and the regular tilt in the denominator. -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **Two-replica concentration** (01 line 85): under the simple `Z²`-tilt with two Gibbs
replicas, the joint edge table is `ε`-close to the products `Q_s ⊗ Q_t` with probability
tending to one. Content: compactness of the allowed face, `twoReplica_Phi_eq_max_iff`
(a gap `γ_ε > 0` away from the products), (3) and the two moment bounds. -/
theorem twoReplica_concentration (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then
        ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q,
          ∑ y₂ : Fin n → Fin q,
          (if ε ≤ Metric.infDist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂))
              (prodTables q d B)
            then cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ else 0)
        else 0) / tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1))) atTop (𝓝 0) :=
  AsymConc.twoReplica_concentration_simple h ε hε

end

end Potts.Hardness.Ports
