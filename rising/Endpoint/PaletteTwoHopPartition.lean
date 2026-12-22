import Endpoint.PaletteTwoHopNormalized
import Endpoint.PaletteTwoHopOutside

/-! # The two-step palette inequality on an island partition -/

open Finset ColoringFiveQuarters Endpoint.PaletteFloor Endpoint.Geometry

namespace Endpoint.TwoHop
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (q : ℕ) (S : Finset V) (f : (V → ℕ) → ℝ)

local notation "X" => (Ω G (unifList q))

def attachment (S₁ : Finset V) (r : ℝ) :=
  test G (range q) f (boundaryWeight G (range q) S S₁ r)

theorem attachment_nonneg (S₁ : Finset V) (r : ℝ) :
    0 ≤ attachment G q S f S₁ r :=
  finE_nonneg _ fun x _ =>
    mul_nonneg (sq_nonneg _) (boundaryWeight_nonneg G (range q) S S₁ r x)

private lemma cost_estimate (S₀ S₁ S₂ : Finset V) (hd : ∀ i, G.degree i + 2 ≤ q)
    (hpart : S \ S₀ ⊆ S₁ ∪ S₂) (hq : 0 < q) (r : ℝ) :
    test G (range q) f (cost G (range q) S S₀ r) / q ≤
      attachment G q S f S₁ (10 * r) + paletteMoment G q S₂ f (10 * r) := by
  rw [moment_eq, attachment, test, test, test, ← finE_add]
  rw [div_eq_inv_mul, ← finE_smul]
  refine finE_mono _ fun x _ => ?_
  have h := cost_div_le G (range q) S S₀ S₁ S₂ (by simpa using hd)
    hpart (by simpa using hq) r x
  rw [card_range] at h
  simpa only [mul_add,div_eq_inv_mul,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left h (sq_nonneg (f x))

theorem path_estimate (S₀ S₁ S₂ : Finset V) (hd : ∀ i, G.degree i + 2 ≤ q) (hq : 0 < q)
    {r χ C : ℝ} (hr : 1 ≤ r) (hsmall : 2800 * r ≤ χ * q) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1)
    (h₀ : ∀ i ∈ S₀, (outside G S i : ℝ) ≤ χ * q / 100)
    (hlink : ∀ s ∈ S, edges G (G.neighborFinset s) (G.neighborFinset s) ≤
      (1 - χ) * (q : ℝ)^2)
    (hpart : S \ S₀ ⊆ S₁ ∪ S₂) (hf : finNormSq X f = 1) (hC : 1318 ≤ C) :
    χ * paletteMoment G q S f r ≤
      C * (attachment G q S f S₁ (10 * r) + paletteMoment G q S₂ f (10 * r) +
        finInner X f (Lop G (unifList q) f) + Fintype.card V * Real.exp (-r)) := by
  have h := normalized G q S f S₀ hd hq hr hsmall hχ hχ' h₀ hlink
  rw [hf, mul_one] at h
  have hD : 0 ≤ finInner X f (Lop G (unifList q) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  have hP := add_nonneg (attachment_nonneg G q S f S₁ (10 * r))
    (moment_nonneg G q S₂ f (10 * r))
  have hN : 0 ≤ (Fintype.card V : ℝ) * Real.exp (-r) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (add_nonneg (add_nonneg hP hD) hN))
  linarith only [h, hP, hD, cost_estimate G q S f S₀ S₁ S₂ hd hpart hq r]

variable (I : Finset V) (t a : ℝ)

/-- Singleton parents with no large attachment, but non-negligible total attachment. -/
def middle := (weak G q t a I).filter fun s =>
  t ^ 2 * q / 100 ≤ (outside G (leftover G q t a I) s : ℝ)

def large := leftover G q t a I \ weak G q t a I

theorem partition_paths (hd : ∀ i, G.degree i + 2 ≤ q) (hq : 0 < q)
    (hp : Partition G q t a I) (ht : t ^ 2 ≤ 1)
    {r C : ℝ} (hr : 1 ≤ r) (hsmall : 2800 * r ≤ t ^ 2 * q)
    (hf : finNormSq X f = 1) (hC : 1318 ≤ C) :
    let S := leftover G q t a I
    t ^ 2 * paletteMoment G q S f r ≤
      C * (attachment G q S f (middle G q I t a) (10 * r) +
        paletteMoment G q (large G q I t a) f (10 * r) +
        finInner X f (Lop G (unifList q) f) + Fintype.card V * Real.exp (-r)) := by
  let S₀ := (weak G q t a I).filter fun s =>
    (outside G (leftover G q t a I) s : ℝ) < t ^ 2 * q / 100
  refine path_estimate G q _ f S₀ _ _ hd hq hr hsmall (sq_nonneg _) ht
    (fun _ hs => (mem_filter.mp hs).2.le) (fun s hs => (hp.sparse s hs).le)
    ?_ hf hC
  intro s hs
  obtain ⟨h, h'⟩ := mem_sdiff.mp hs
  by_cases hw : s ∈ weak G q t a I
  · exact mem_union_left _ (mem_filter.mpr ⟨hw, le_of_not_gt fun e => h' (mem_filter.mpr ⟨hw, e⟩)⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hw⟩)

end
end Endpoint.TwoHop
