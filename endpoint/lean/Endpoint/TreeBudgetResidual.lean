import Endpoint.DrawEstimate

/-! # The extra two powers of the palette size in the correction bound -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.JointReport.Draw
open ReportLaw Thinning Masks

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : V → Option C) (r : Finset V)

local notation "q" => (Fintype.card C : ℝ)

theorem eight_residual_tree {c T : ℝ} {reg : Bool} (hc : 0 < c) (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card + 2 ≤ Fintype.card C)
    (hQ : ∀ w, D.Q w ⊆ s) (hreg : reg → Concentrated (s := s) (ρ := ρ) x r c T) :
    D.Bounds x r (fun w => max (total (D.U x r w) 8) (c * q / 2)) 8 reg
      (factorC c ρ) (12 * q) (correctionC c T / q ^ 2) := by
  have hbase := D.eight_bounds x r hc hT hρ hρ' hs hQ hreg
  refine ⟨hbase.full, hbase.product, ?_⟩
  intro hr
  have hq : 1 ≤ q := by exact_mod_cast (show 1 ≤ Fintype.card C by omega)
  have hpos := zero_lt_one.trans_le hq
  obtain ⟨m, hm, ht⟩ := hreg hr
  have h := D.mean_eight x r hc hpos hm ht
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 12 * q)).trans ?_
  have hu := one_le_u_base x r hρ hρ' hs
  calc
    _ = correctionC c T / q ^ 2 * (1 / q) := by unfold correctionC; field_simp
    _ ≤ correctionC c T / q ^ 2 * u s ρ x r base :=
      mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le zero_lt_one hq).trans
        (by simpa using hu)) (div_nonneg (correctionC_nonneg hT) (sq_nonneg _))

end Endpoint.JointReport.Draw
