import Endpoint.PaletteFloorGraph
import Endpoint.PaletteFloorAttachFlow
import Endpoint.PaletteFloorAttachTransfer
import Endpoint.PaletteFloorAttachSum

/-! # Large attachments at the coarse island scale -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical
namespace Endpoint.PaletteFloor

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {t a C b K κ : ℝ} {I : Finset V} {f : (V → ℕ) → ℝ}

private lemma scale_bounds (ha : 0 < a) (ha' : a ≤ 1 / 2000) (ht : 0 < t)
    (hta : t ≤ a / 100) (hb : 2800 * b ≤ 1) :
    (3 + 2 / a) * t ^ 2 ≤ 3/10000 * a ∧ 2 * (10 * b * t ^ 2) ≤ a / 1000 := by
  have hsq := pow_le_pow_left₀ ht.le hta 2
  have haa : a * a ≤ a * (1/2000) := mul_le_mul_of_nonneg_left ha' ha.le
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3 + 2/a by positivity))
    rw [add_mul, show (2/a)*(a/100)^2 = 2*a/10000 by field_simp; ring]
    linarith only [haa,ha]
  · linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg t), hsq, haa, ha]

theorem partition_attach (h : Parameters C a (3 + 2/a) b K κ)
    (hP : Partition G q t a I) (ha : 0 < a) (ha' : a ≤ 1 / 2000)
    (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (ht : 0 < t) (hta : t ≤ a / 100) (hr : 4 ≤ b * t ^ 2 * q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    (partitionTotals G q I t a κ b f).Φ₂ ≤
      C * (Fintype.card V * Real.exp (-(b * t ^ 2 * q)) +
      (q : ℝ) ^ 2 * blockError (ofPartition t a I hP ha') f) := by
  obtain ⟨he, hl⟩ := scale_bounds ha ha' ht hta h.small
  let r := 10 * b * t ^ 2 * q
  have hr' : 1 ≤ r := by unfold r; linarith
  have hu : 2 * r ≤ a * q / 1000 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg q)]
  have hsum := Attach.sum_large hP hq hdeg ha' f r
  apply le_trans (hsum ?_)
  · have hN : Real.exp (-r) ≤ Real.exp (-(b * t ^ 2 * q)) := by
      apply Real.exp_le_exp.mpr
      unfold r
      linarith
    have hpositive := blockError_nonneg (ofPartition t a I hP ha') f
    have hlarge : (4 : ℝ) ≤ C := by linarith [h.base]
    apply le_trans _ (mul_le_mul_of_nonneg_right hlarge (by positivity))
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hN (by positivity)) le_rfl
  · intro s hs i hi hcontact
    let Y := island G q t a i
    have hU : ((G.neighborFinset s ∩ Y).card : ℝ) ≤ (1 - a/2) * q :=
      (hP.attachment i hi s (mem_sdiff.mp hs).1).le
    have hb : (boundary G Y : ℝ) ≤ 3/10000 * a * (q : ℝ)^2 :=
      ((boundary_of_partition hP hdeg hq ha').edge ⟨i,hi⟩).trans
        (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    exact Attach.transfer hf fun z =>
      Attach.conditional_tail z hdeg (by omega) ha ha' hr' hu hcontact hU hb

end
end Endpoint.PaletteFloor
