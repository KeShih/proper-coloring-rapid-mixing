import Potts.Hardness.Ports.Asymptotic
import Potts.Hardness.Ports.Combinatorics

/-!
# Layer (ii): the port estimate (P2)

Root module of layer (ii) (PORTS.md, "The precise conclusion"; 01 (5) for `B > 0`,
02 (6) for `B = 0`): for `q, Δ ≥ 3`, `0 ≤ B < 1`, `q < (1 - B) Δ`, the premise
`PortEstimate q Δ B` holds.

The chain is
`phases` (finite-dimensional, `Ports/{Extremal,Entropy,PottsTable,Tensor,Finite,Phases}`)
→ `exists_stage` (asymptotic, `Ports/Asymptotic`; finite counting in `Ports/Combinatorics`)
→ `portEstimate_of_stages` (diagonal limit, `Ports/Diagonal`).
-/

namespace Potts.Hardness.Ports

/-- **Premise (P2)** in the parameter range, with `Δ = d + 1`. -/
theorem portEstimate_of_paramRange {q d : ℕ} {B : ℝ} (h : ParamRange q d B) :
    PortEstimate q (d + 1) B :=
  portEstimate_of_stages (by have := h.hq; omega) h.hB0 (phases h) (exists_stage h)

/-- **Premise (P2) over the whole parameter range** (`PortEstimateClaim`). -/
theorem portEstimateClaim : PortEstimateClaim := by
  intro q Δ B hq hΔ hB0 hB1 hqΔ
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 1 := ⟨Δ - 1, by omega⟩
  exact portEstimate_of_paramRange ⟨hq, by omega, hB0, hB1, by push_cast at hqΔ; linarith⟩

end Potts.Hardness.Ports
