import Endpoint.PaletteFloorSplitAux

/-! # Simultaneous palette estimates at the fine and coarse scales -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

universe u

variable {a t ζ C b K κ : ℝ}

theorem strong_bound (ha : 0 < a) (ha' : a ≤ coarse) (ht : 0 < t)
    (hta : t ≤ a/100) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ),
      (∀ v, H.degree v + 2 ≤ m) →
      (K₀ : ℝ) * Real.log (Fintype.card W + (1 : ℝ)) ≤ m → m ≤ 2 * Fintype.card W →
      1000 ≤ m ∧ ∀ (I : Finset W), Partition H m t a I →
      ∀ f : (W → ℕ) → ℝ, finNormSq (Ω H (unifList m)) f = 1 →
      finInner (Ω H (unifList m)) f (Lop H (unifList m) f) ≤
        1 / ((Fintype.card W : ℝ) + 1)^J →
      varyingMass H m (TwoHop.large H m I t a) f
        (fun s => (1/4000000) * separation H m I t a s) ≤
        1 / ((Fintype.card W : ℝ) + 1)^r := by
  have hc := blockC_pos.{u}
  obtain ⟨K₀,J,hK⟩ := floor_budget (L := max 1000 (1 / (a/8000)))
    (show 0 ≤ 4 * (1 + blockC.{u}) by positivity) (show 0 < a / 8000 by positivity) r
  refine ⟨K₀,J,?_⟩
  intro W _ _ _ H _ m hdeg hlo hhi
  obtain ⟨hl, he⟩ := hK _ m Fintype.card_pos hlo hhi
  obtain ⟨hq,hr⟩ := max_le_iff.mp hl
  have hq' : 1000 ≤ m := by exact_mod_cast hq
  refine ⟨hq', ?_⟩
  intro I hP f hf hD
  have hE : 0 ≤ finInner (Ω H (unifList m)) f (Lop H (unifList m) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  have h₁ := ha'.trans coarse_le
  refine (strong_tail hP ha h₁ hq' hdeg ht hta
    ((div_le_iff₀' (by positivity)).mp hr) hf).trans (le_trans ?_ (he _ hE hD))
  have hn : 0 ≤ (Fintype.card W : ℝ) * Real.exp (-(a / 8000 * m)) := by positivity
  have hb := blockError_bound (ofPartition t a I hP h₁) hdeg f
  linear_combination 4 * m^2 * hb + 4 * blockC.{u} * hn +
    4 * m^82 * hE

private theorem four_errors (r : ℕ) {n : ℕ} (hn : 0 < n) :
    4 * (1 / ((n:ℝ)+1)^(r+2)) ≤ 1 / ((n:ℝ)+1)^r := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_add]
  field_simp
  nlinarith

theorem two_scales (h : Coefficients C b K κ)
    (ha : 0 < a) (ha' : a ≤ coarse) (ht : 0 < t) (hta : t ≤ a/100)
    (hz : ζ ≤ 1/10) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ),
      (∀ v, H.degree v + 2 ≤ m) →
      (K₀ : ℝ) * Real.log (Fintype.card W + (1 : ℝ)) ≤ m → m ≤ 2 * Fintype.card W →
      ∀ (I : Finset W), Partition H m t a I → Partition H m t coarse I →
      weak H m t a I ⊆ leftover H m t coarse I →
      ∀ f : (W → ℕ) → ℝ, finNormSq (Ω H (unifList m)) f = 1 →
      finInner (Ω H (unifList m)) f (Lop H (unifList m) f) ≤
        1 / ((Fintype.card W : ℝ) + 1)^J →
      let S := leftover H m t a I
      varyingMass H m S f (siteThreshold H m I t a b) +
        varyingMass H m (S.filter (fun s => degreeIn H S s < ζ * m)) f
          (fun s => sepScale b * separation H m I t a s) ≤
        1 / ((Fintype.card W : ℝ) + 1)^r := by
  have htc : t ≤ coarse / 100 := by linarith
  have hx : 0 < coarse / 100 := by linarith [coarse_pos]
  obtain ⟨K₁,J₁,h₁⟩ := coarse_bound.{u} h ht htc (r+2)
  obtain ⟨K₂,J₂,h₂⟩ := coarse_bound.{u} h hx le_rfl (r+2)
  obtain ⟨K₃,J₃,h₃⟩ := strong_bound.{u} ha ha' ht hta (r+2)
  refine ⟨K₁+K₂+K₃,J₁+J₂+J₃,?_⟩
  intro W _ _ _ H _ m hdeg hlo hhi I hP hP' hw f hf hD S
  have hL (k : ℕ) (hk : k ≤ K₁+K₂+K₃) :
      (k : ℝ) * Real.log (Fintype.card W + (1 : ℝ)) ≤ m :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (Real.log_nonneg (by simp))).trans hlo
  have hJ (j : ℕ) (hj : j ≤ J₁+J₂+J₃) := hD.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp) hj))
  have hm := h₁ W H m hdeg (hL K₁ (by omega)) hhi I hP' f hf (hJ J₁ (by omega))
  obtain ⟨hq,hs⟩ := h₃ W H m hdeg (hL K₃ (by omega)) hhi
  obtain ⟨I',hPaux,_⟩ := nested_islands hdeg (by omega) hx le_rfl le_rfl
    (show coarse < 1 / 10 by linarith [coarse_le])
  have hm' := h₂ W H m hdeg (hL K₂ (by omega)) hhi I' hPaux f hf (hJ J₂ (by omega))
  have ht' := hs I hP f hf (hJ J₃ (by omega))
  refine (add_le_add (first_split hP hw ha (ha'.trans coarse_le) hq)
    (lowMass_split h.base.threshold hP hPaux hz hq ha ha' f)).trans ?_
  exact (add_le_add (add_le_add hm ht') (add_le_add hm' ht')).trans
    (le_trans (by linarith only) (four_errors r (n := Fintype.card W) Fintype.card_pos))

end
end Endpoint.PaletteFloor
