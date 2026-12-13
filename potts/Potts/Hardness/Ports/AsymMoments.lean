import Potts.Hardness.Ports.AsymDefs
import Potts.Hardness.Ports.AsymMomentsAuxLower

/-! # Layer (ii), §2: first and second moment (01 (4))

Statement moved verbatim from the original `Asymptotic.lean`. The proofs are in the helper
files `AsymMomentsAux*.lean` (namespace `Potts.Hardness.Ports.AsymMoments`):
* `AsymMomentsAuxCount` — exact type counts (`DomMulAct.stabilizer_card`);
* `AsymMomentsAuxStirling` — Stirling bookkeeping, `stir_identity`, `type_upper`/`type_lower`;
* `AsymMomentsAuxSwitch` — the switching bound `simple_fraction_ge` (PORTS §2, §5);
* `AsymMomentsAuxUpper` — the core type bound `typeSum_le` and `secondMoment_le_proof`;
* `AsymMomentsAuxLower` — rounding, continuity and `firstMoment_simple_proof`. -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **(4) of 01, first part.** `E[1_simple Z_G] ≥ e^{nM - o(n)}`: Stirling's formula for
the type count (3) of 01, rounding a table converging to a maximizer `Q_s`, and the
switching bound `e^{o(n)}` on the loss from parallel pairs (PORTS §2, paragraph 2). -/
theorem firstMoment_simple (h : ParamRange q d B) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (Mexp q d B - η)) ≤
      ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgZ q B σ else 0 :=
  AsymMoments.firstMoment_simple_proof h η hη

/-- **(4) of 01, second part.** `E[Z_G²] ≤ e^{2nM + O(log n)}`: Stirling's formula (3)
for `T = K ⊗ K`, `twoReplica_Phi_le`, and polynomially many types. -/
theorem secondMoment_le (h : ParamRange q d B) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∑ σ : Cfg n (d + 1), cfgZ q B σ ^ 2 ≤
      ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (2 * Mexp q d B + η)) :=
  AsymMoments.secondMoment_le_proof h η hη

end

end Potts.Hardness.Ports
