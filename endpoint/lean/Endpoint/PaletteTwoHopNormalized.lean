import Endpoint.PaletteTwoHop
import Endpoint.PaletteFloorAbsorbGraph

/-! # The sparse-link bound in the normalization of the palette estimate -/

open Finset ColoringFiveQuarters Endpoint.PaletteFloor

namespace Endpoint.TwoHop

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (q : ℕ) (S : Finset V) (f : (V → ℕ) → ℝ)

local notation "X" => (Ω G (unifList q))

theorem moment_eq (r : ℝ) :
    paletteMoment G q S f r = test G (range q) f (Phi G (range q) S r) := by
  unfold paletteMoment test Phi
  simp only [finE, mul_sum, sum_div]
  rw [sum_comm (s := S)]
  rfl

theorem energy_eq :
    energy G (range q) f = finInner X f (Lop G (unifList q) f) := by
  rw [finInner_Lop_eq_sum_normSq]
  rfl

theorem moment_nonneg (r : ℝ) : 0 ≤ paletteMoment G q S f r :=
  sum_nonneg fun _ _ => finE_nonneg _ fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

private lemma scale {p u k e n χ : ℝ} (hp : 0 < p)
    (h : χ * p ^ 2 * u ≤ 4 * p * k + 464 * p ^ 2 * e + 1318 * p ^ 2 * n) :
    χ * u ≤ 4 * (k / p) + 464 * e + 1318 * n := by
  apply (mul_le_mul_iff_right₀ (show 0 < p ^ 2 by positivity)).mp
  rw [mul_add, mul_add, show p ^ 2 * (4 * (k / p)) = 4 * p * k by field_simp]
  linarith only [h]

theorem normalized (S₀ : Finset V) (hd : ∀ i, G.degree i + 2 ≤ q) (hq : 0 < q)
    {r χ : ℝ} (hr : 1 ≤ r) (hsmall : 2800 * r ≤ χ * q) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1)
    (h₀ : ∀ i ∈ S₀, (outside G S i : ℝ) ≤ χ * q / 100)
    (hlink : ∀ s ∈ S, Geometry.edges G (G.neighborFinset s) (G.neighborFinset s) ≤
      (1 - χ) * (q : ℝ)^2) :
    χ * paletteMoment G q S f r ≤
      4 * (test G (range q) f (cost G (range q) S S₀ r) / q) +
      464 * finInner X f (Lop G (unifList q) f) +
      1318 * (Fintype.card V * Real.exp (-r) * finNormSq X f) := by
  have ht := singleton_paths G (range q) S S₀ f (by simpa using hd) r χ hr
    (by simpa using hsmall) hχ hχ' (by simpa using h₀) (by simpa using hlink)
  rw [card_range, ← moment_eq,energy_eq] at ht
  exact scale (by exact_mod_cast hq) ht

/-- When every link is sparse, the charge for entering an island vanishes. -/
theorem all_sparse (hd : ∀ i, G.degree i + 2 ≤ q) (hq : 0 < q)
    {r χ : ℝ} (hr : 1 ≤ r) (hsmall : 2800 * r ≤ χ * q) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1)
    (hlink : ∀ s, Geometry.edges G (G.neighborFinset s) (G.neighborFinset s) ≤
      (1 - χ) * (q : ℝ)^2) :
    χ * lowPaletteMass G q univ f r ≤
      464 * finInner X f (Lop G (unifList q) f) +
      1318 * (Fintype.card V * Real.exp (-r) * finNormSq X f) := by
  have h₀ : ∀ i ∈ (univ : Finset V),
      (outside G univ i : ℝ) ≤ χ * q / 100 := by
    intro i _
    have he : G.neighborFinset i \ univ = ∅ := by ext; simp
    simp only [outside,he,card_empty,Nat.cast_zero]
    positivity
  have ht := normalized G q univ f univ hd hq hr hsmall hχ hχ' h₀ (fun s _ => hlink s)
  apply (mul_le_mul_of_nonneg_left (lowPaletteMass_le univ f r) hχ).trans
  simpa [cost,test,finE] using ht

end
end Endpoint.TwoHop
