import Endpoint.SweepBadBudget
import Endpoint.LastInputs

/-! # From the multiplicity estimate to the original-law exception budget -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
  Endpoint.External.JointSupport Endpoint.PaletteFloor
open scoped Classical
noncomputable section

namespace Endpoint.Sweep
universe u

variable {a η b C K κ t ζ : ℝ}

def crowdCost {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (D : Data G q) : ℝ :=
  max (D0 D * momentB 1) (2 * (Real.exp 1 - 1) * max (2 / (D.c * D.F.η)) (1 / D.aMin))

def BadEstimate : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (D : Data G q),
    JointSupport.Scale D → ∀ (f : (V → ℕ) → ℝ), finNormSq (Ω G (unifList q)) f = 1 →
    ∀ a : ℝ, finE (Ω G (unifList q)) (Order.exception (crowded G q D.F.S a) f) ≤
      (∑ s ∈ D.F.S, failMass G q f (roundFloor D) s) +
        q * (D.F.S.card * Real.exp (crowdCost D - a * q) + errBound D f)

private lemma twice_pow {n : ℕ} (hn : 0 < n) (r : ℕ) :
    1 / ((n : ℝ) + 1)^(r+1) + 1 / ((n : ℝ) + 1)^(r+1) ≤
      1 / ((n : ℝ) + 1)^r := by
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [pow_succ]
  field_simp
  linarith

theorem crowded_of_badmass (hbad : BadEstimate.{u}) (h : Coefficients C b K κ)
    (hη : 0 < η) (hη' : η ≤ fineMax b) (ht : 0 < t)
    (ht' : t ≤ seedMax η) (hz : ζ ≤ 1/10) (ha : 0 < a) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
      (∀ v, G.degree v + 2 ≤ q) →
      (K₀ : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q → q ≤ 2 * Fintype.card V →
      ∀ (I : Finset V), Joint G q t η I →
      ∀ f : (V → ℕ) → ℝ, finNormSq (Ω G (unifList q)) f = 1 →
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
        1 / ((Fintype.card V : ℝ) + 1)^J →
      finE (Ω G (unifList q)) (Order.exception (crowded G q (leftover G q t η I) a) f) ≤
        1 / ((Fintype.card V : ℝ) + 1)^r := by
  obtain ⟨K₁,J₁,h₁⟩ := union_budget ha (expConstant_nonneg b η t) (r+1)
  obtain ⟨K₂,J₂,h₂⟩ := error_precision.{u} h hη hη' ht ht' hz (J₁ + (r+1))
  refine ⟨K₁ + K₂,J₂,?_⟩
  intro V _ _ _ G _ q hdeg hlo hhi I hJ f hf hD
  have hL (k : ℕ) (hk : k ≤ K₁ + K₂) :
      (k : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (Real.log_nonneg (by simp))).trans hlo
  let D := hJ.data hdeg ht hη (hη'.trans ((fineMax_le b).trans coarse_le))
        h.base.threshold (seedBound hη ht ht') ζ
  obtain ⟨hs,he⟩ := h₂ V G q hdeg (hL K₂ (by omega)) hhi I hJ
  have herr (k : ℕ) (hk : k ≤ J₁ + (r+1)) :
      errBound D f ≤ 1 / ((Fintype.card V : ℝ) + 1)^k :=
    (he f hf hD).trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp) hk))
  refine (hbad V G q D hs f hf a).trans (le_trans (add_le_add
    ((fail_sum_le D f).trans (herr (r+1) (by omega))) ?_) (twice_pow Fintype.card_pos r))
  refine le_trans ?_ (h₁ _ q Fintype.card_pos hhi (hL K₁ (by omega)))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ D.F.S)) (Real.exp_pos _).le)
    (herr J₁ (by omega))) (Nat.cast_nonneg _)

end Endpoint.Sweep
