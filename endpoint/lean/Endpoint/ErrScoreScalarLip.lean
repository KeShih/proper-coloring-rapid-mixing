import Endpoint.ErrScoreScalarForestWeights
import Endpoint.ScoreSlotsPair

/-! # Variation of the expected restricted masses -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint

open ReportLaw

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace Thinning

/-- Restricting the weights keeps eligibility unchanged, and can only
decrease the jump when eligibility changes. -/
theorem restricted_jump (s r : Finset V) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (x y : V → Option C) (z : Index V C) :
    |u s ρ x r z - u s ρ y r z| ≤
      |ReportLaw.mass s x z - ReportLaw.mass s y z| := by
  have hx := restricted_bounds s ρ x r hρ hρ' z
  have hy := restricted_bounds s ρ y r hρ hρ' z
  by_cases he : ∀ v, (ReportLaw.tests z v).check (x v) = true
  · by_cases hf : ∀ v, (ReportLaw.tests z v).check (y v) = true
    · simp [u, restrictedMass, ReportLaw.mass, he, hf]
    have hm : ReportLaw.mass s y z = 0 := if_neg hf
    have hu : u s ρ y r z = 0 := le_antisymm (hy.2.trans_eq hm) hy.1
    rw [hu, hm, sub_zero, sub_zero, abs_of_nonneg hx.1, abs_of_nonneg (hx.1.trans hx.2)]
    exact hx.2
  have hm : ReportLaw.mass s x z = 0 := if_neg he
  have hu : u s ρ x r z = 0 := le_antisymm (hx.2.trans_eq hm) hx.1
  rw [hu, hm, zero_sub, zero_sub, abs_neg, abs_neg,
    abs_of_nonneg hy.1, abs_of_nonneg (hy.1.trans hy.2)]
  exact hy.2

end Thinning

namespace ScoreSlots

theorem raw_variation (s S : Finset V) (v : V → Option C) (x y : V → C) :
    ∑ z, |ReportLaw.mass s (readSlots v S x) z - ReportLaw.mass s (readSlots v S y) z| ≤
      304 * (Pinning.changed S x y).card := by
  have h (z : Index V C) :
      |ReportLaw.mass s (readSlots v S x) z - ReportLaw.mass s (readSlots v S y) z| ≤
        Thinning.avg s (7/8) (fun Q => length z * |raw s Q S v y z - raw s Q S v x z|) := by
    rw [← Thinning.full_representation, ← Thinning.full_representation]
    unfold Thinning.avg
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun Q _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (Thinning.prob_nonneg s _ (by norm_num)
      (by norm_num) Q)]
    refine mul_le_mul_of_nonneg_left ?_ (Thinning.prob_nonneg s _ (by norm_num) (by norm_num) Q)
    rw [abs_sub_comm]
    exact le_mul_of_one_le_left (abs_nonneg _) (by unfold length; simp)
  refine (sum_le_sum (fun z _ => h z)).trans ?_
  simp only [Thinning.avg]
  rw [sum_comm]
  conv_rhs => rw [← Thinning.avg_const s (7/8) (304 * (Pinning.changed S x y).card)]
  refine sum_le_sum fun Q _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (full_variation s Q S v x y)
    (Thinning.prob_nonneg s _ (by norm_num) (by norm_num) Q)

end ScoreSlots

namespace History.Frame

theorem scalar_lip (A : Frame V C) (i : V) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x y : ↥A.space) :
    ∑ z, |A.scalarRaw i ρ x z - A.scalarRaw i ρ y z| ≤
      304 * A.scalarSlots i x y / Fintype.card C := by
  have hs (u : V → C) : slots (A.memo i) A.graph i u =
      ScoreSlots.readSlots (A.memo i) (A.graph.neighborFinset i) u := by
    funext j
    simp [slots, ScoreSlots.readSlots]
  simp only [scalarRaw, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    ← sum_div, hs]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (ScoreSlots.raw_variation (A.original i) (A.graph.neighborFinset i)
    (A.memo i) x.val y.val)
  exact sum_le_sum fun z _ => Thinning.restricted_jump _ _ hρ hρ'.le _ _ z

end History.Frame
end Endpoint
