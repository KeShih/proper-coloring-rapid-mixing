import Endpoint.FineApplicationData

/-! # Joint support data and failure probabilities at fixed scales -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External Endpoint.External.JointSupport
open scoped Classical

namespace Endpoint.PaletteFloor

noncomputable section
universe u

variable {a b C K κ t ζ : ℝ}

theorem support_inputs (h : Coefficients C b K κ)
    (ha : 0 < a) (ha' : a ≤ fineMax b) (ht : 0 < t)
    (ht' : t ≤ seedMax a) (hz : ζ ≤ 1/10) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
      (hdeg : ∀ v, G.degree v + 2 ≤ q),
      (K₀ : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q → q ≤ 2 * Fintype.card V →
      ∀ (I : Finset V) (hJ : Joint G q t a I),
      let D := hJ.data hdeg ht ha (ha'.trans ((fineMax_le b).trans coarse_le))
        h.base.threshold (seedBound ha ht ht') ζ
      JointSupport.Scale D ∧
      ∀ f : (V → ℕ) → ℝ, finNormSq (Ω G (unifList q)) f = 1 →
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
        1 / ((Fintype.card V : ℝ) + 1)^J →
      (∑ s ∈ D.F.S, failMass G q f (roundFloor D) s) + lowFail D f ≤
        1 / ((Fintype.card V : ℝ) + 1)^r := by
  have hc := ha'.trans (fineMax_le b)
  obtain ⟨K₁,J₁,h₁⟩ := two_scales.{u} h ha hc ht (ht'.trans (seedMax_le a)) hz r
  obtain ⟨K₂,_,h₂⟩ := floor_budget (L := supportMin b a t)
    (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) < 1 by norm_num) r
  refine ⟨K₁ + K₂,J₁,?_⟩
  intro V _ _ _ G _ q hdeg hlo hhi I hJ D
  have hL (k : ℕ) (hk : k ≤ K₁ + K₂) :
      (k : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (Real.log_nonneg (by simp))).trans hlo
  have hq := (h₂ _ q Fintype.card_pos (hL K₂ (by omega)) hhi).1
  refine ⟨hJ.data_scale hdeg ht ha (hc.trans coarse_le)
    h.base.threshold (seedBound ha ht ht') ζ ha' hq, ?_⟩
  intro f hf hD
  exact (hJ.fail_le hdeg ht ha (hc.trans coarse_le) h.base.threshold
    (seedBound ha ht ht') ζ f).trans
    (h₁ V G q hdeg (hL K₁ (by omega)) hhi I hJ.1 hJ.2.1 hJ.2.2.2.2.1 f hf hD)

end
end Endpoint.PaletteFloor
