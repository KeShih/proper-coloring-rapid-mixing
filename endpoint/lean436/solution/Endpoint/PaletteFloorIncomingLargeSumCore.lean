import Endpoint.PaletteFloorIncomingSum
import Endpoint.PaletteFloorIncomingLarge

/-! # Normalization of the weighted parent sum -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Inbound
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {Y : I → Finset V} {S : Finset V} {κ r : ℝ} {f : (V → ℕ) → ℝ}

local notation "m" => (rate G q Y S κ r)
local notation "L" => (unifList q)
local notation "X" => (Ω G L)

theorem rate_sum (hq : 0 < q) :
    ∑ v, meanSquare G q f (fun x => m v x * availCard G L x v) =
      (q : ℝ) * meanSquare G q f (weightedCount G q Y S κ r) := by
  rw [meanSquare_sum, ← meanSquare_smul]
  apply congrArg (meanSquare G q f)
  funext x
  unfold weightedCount
  rw [← sum_div, mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)]
  rfl

theorem neighborhood_energy (hdeg : ∀ i, G.degree i + 2 ≤ q) (f : (V → ℕ) → ℝ) :
    ∑ v, ∑ l ∈ G.neighborFinset v, finNormSq X (Qv G L l f) ≤
      (q : ℝ) * finInner X f (Lop G L f) := by
  rw [finInner_Lop_eq_sum_normSq]
  simpa using
    (repeat_energy (G := G) (q := q) (Y := fun _ : Unit => univ) (S := univ)
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
      (fun i => (Nat.le_add_right _ _).trans (hdeg i))
      (fun l => finNormSq X (Qv G L l f)) (fun l => finNormSq_nonneg _ _))

end
end Endpoint.PaletteFloor.Inbound
