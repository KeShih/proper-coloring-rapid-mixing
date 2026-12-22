import Endpoint.PaletteFloorReturn
import Endpoint.PaletteFloorIncoming
import Endpoint.PaletteFloorBudget

/-! # The palette floor at the coarse scale -/

open Finset ColoringFiveQuarters Endpoint.Geometry
open scoped Classical
namespace Endpoint.PaletteFloor

noncomputable section
universe u

def coarse : ℝ := min (1 / 2000) incomingA

theorem coarse_pos : 0 < coarse := lt_min (by norm_num) incomingA_pos

theorem coarse_le : coarse ≤ 1/2000 := min_le_left _ _

structure Coefficients (C b K κ : ℝ) : Prop where
  base : Parameters C coarse (3 + 2/coarse) b K κ
  incoming : incomingC ≤ C

theorem coefficients_exist : ∃ C b K κ, Coefficients C b K κ := by
  let C := max (max 1318 (highConstant (3 + 2/coarse))) incomingC
  have ha := coarse_pos
  have h₁ : 1318 ≤ C := le_max_of_le_left (le_max_left _ _)
  have h₂ : highConstant (3 + 2/coarse) ≤ C := le_max_of_le_left (le_max_right _ _)
  obtain ⟨b, K, κ, _, _, h⟩ := choose_parameters h₁ h₂ ha.le (by positivity)
    (show 0 < (1:ℝ) by norm_num) (show 0 < (1:ℝ) by norm_num)
  exact ⟨C,b,K,κ,h,le_max_right _ _⟩

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {t C b K κ : ℝ} {I : Finset V} {f : (V → ℕ) → ℝ}

theorem coarse_floor (h : Coefficients C b K κ)
    (hP : Partition G q t coarse I) (hq : incomingQ ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (ht : 0 < t) (hta : t ≤ coarse/100) (hr : 4 ≤ b * t ^ 2 * q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    lowPaletteMass G q (leftover G q t coarse I) f (b * t ^ 2 * q) ≤
      floorFactor.{u} C coarse K κ / t ^ 2 *
        (Fintype.card V * Real.exp (-(b * t ^ 2 * q)) +
        (q : ℝ) ^ 82 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) :=
  partition_floor h.base hP coarse_pos coarse_le (incomingQ_large.trans hq) hdeg ht hta hr hf
    (incoming_bound hP coarse_le (min_le_right _ _) hq hdeg h.base h.incoming f)

theorem coarse_bound (h : Coefficients C b K κ) (ht : 0 < t)
    (hta : t ≤ coarse/100) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ),
      (∀ v, H.degree v + 2 ≤ m) →
      (K₀ : ℝ) * Real.log (Fintype.card W + (1 : ℝ)) ≤ m → m ≤ 2 * Fintype.card W →
      ∀ (I : Finset W), Partition H m t coarse I →
      ∀ f : (W → ℕ) → ℝ, finNormSq (Ω H (unifList m)) f = 1 →
      finInner (Ω H (unifList m)) f (Lop H (unifList m) f) ≤
        1 / ((Fintype.card W : ℝ) + 1)^J →
      lowPaletteMass H m (leftover H m t coarse I) f (b * t ^ 2 * m) ≤
        1 / ((Fintype.card W : ℝ) + 1)^r := by
  have hb := h.base.threshold
  obtain ⟨K₀,J,hK⟩ := floor_budget (L := max (incomingQ : ℝ) (4 / (b * t ^ 2)))
    (div_nonneg h.base.factor_pos.le (sq_nonneg t)) (show 0 < b * t ^ 2 by positivity) r
  refine ⟨K₀,J,?_⟩
  intro W _ _ _ H _ m hdeg hlo hhi I hP f hf hD
  obtain ⟨hl, he⟩ := hK _ m Fintype.card_pos hlo hhi
  obtain ⟨hq,hr⟩ := max_le_iff.mp hl
  have hE : 0 ≤ finInner (Ω H (unifList m)) f (Lop H (unifList m) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  exact (coarse_floor h hP (by exact_mod_cast hq) hdeg ht hta
    ((div_le_iff₀' (by positivity)).mp hr) hf).trans (he _ hE hD)

end
end Endpoint.PaletteFloor
