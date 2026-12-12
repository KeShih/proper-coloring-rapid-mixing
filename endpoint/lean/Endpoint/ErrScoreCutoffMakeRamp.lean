import Endpoint.HistoryCovMaskLocalSupport

/-! # Squared cutoff with two transition intervals -/

noncomputable section
namespace Endpoint.Cutoff

def ramp (x : ℝ) : ℝ := min 1 (max 0 x)

def scale (a b ρ : ℝ) := max (2*a - 2*ρ)⁻¹ (b/4 - 2*ρ)⁻¹

def diffC (a b ρ : ℝ) := 2 * (scale a b ρ)^2

def root (a b ρ q A M : ℝ) : ℝ :=
  ramp (max ((6*a*q - A) / ((2*a - 2*ρ)*q))
    ((M - b*q/4) / ((b/4 - 2*ρ)*q)))

lemma diffC_nonneg (a b ρ : ℝ) : 0 ≤ diffC a b ρ := by
  unfold diffC
  positivity

lemma root_bounds (a b ρ q A M : ℝ) : 0 ≤ root a b ρ q A M ∧ root a b ρ q A M ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma max_diff {a b c d r : ℝ} (h : |a-c| ≤ r) (k : |b-d| ≤ r) :
    |max a b - max c d| ≤ r := by
  obtain ⟨ha,hc⟩ := abs_le.mp h
  obtain ⟨hb,hd⟩ := abs_le.mp k
  apply abs_le.mpr
  constructor
  · suffices max c d ≤ max a b + r by linarith
    exact max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
  · suffices max a b ≤ max c d + r by linarith
    exact max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])

private lemma ramp_diff {a b r : ℝ} (h : |a-b| ≤ r) : |ramp a - ramp b| ≤ r := by
  have h₀ : 0 ≤ r := (abs_nonneg _).trans h
  have H := max_diff (show |(0 : ℝ) - 0| ≤ r by simpa using h₀) h
  obtain ⟨hl,hu⟩ := abs_le.mp H
  unfold ramp
  apply abs_le.mpr
  have hd (u v : ℝ) (h : u ≤ v + r) : min 1 u ≤ min 1 v + r := by
    rcases le_total 1 v with le|le
    · rw [min_eq_left le]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right h₀)
    · rw [min_eq_right le]
      exact (min_le_right _ _).trans h
  constructor
  · linarith [hd (max 0 b) (max 0 a) (by linarith)]
  · linarith [hd (max 0 a) (max 0 b) (by linarith)]

variable {a b ρ q A M : ℝ} (ha : ρ < a) (hb : 8*ρ < b) (hq : 0 < q)
include ha hb hq

lemma root_zero (hl : 6*a*q ≤ A) (hm : M ≤ b*q/4) : root a b ρ q A M = 0 := by
  have h₁ : 0 < 2*a - 2*ρ := by linarith
  have h₂ : 0 < b/4 - 2*ρ := by linarith
  have hL := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (mul_pos h₁ hq).le
  have hM := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (mul_pos h₂ hq).le
  unfold root ramp
  rw [max_eq_left (max_le hL hM), min_eq_right zero_le_one]

lemma root_one (h : A ≤ 4*a*q + 2*ρ*q ∨ b*q/2 - 2*ρ*q ≤ M) :
    root a b ρ q A M = 1 := by
  have h₁ : 0 < 2*a - 2*ρ := by linarith
  have h₂ : 0 < b/4 - 2*ρ := by linarith
  unfold root ramp
  apply min_eq_left
  refine le_max_of_le_right ?_
  rcases h with h|h
  · exact le_max_of_le_left ((le_div_iff₀ (mul_pos h₁ hq)).mpr (by linarith))
  · exact le_max_of_le_right ((le_div_iff₀ (mul_pos h₂ hq)).mpr (by linarith))

lemma root_diff {A' M' k : ℝ} (_hk : 0 ≤ k) (hA : |A'-A| ≤ k) (hM : |M'-M| ≤ k) :
    |root a b ρ q A' M' - root a b ρ q A M| ≤ scale a b ρ * k / q := by
  have h₁ : 0 < 2*a - 2*ρ := by linarith
  have h₂ : 0 < b/4 - 2*ρ := by linarith
  have aux (d : ℝ) (hd : 0 < d) (hs : d⁻¹ ≤ scale a b ρ) (u : ℝ) (hu : |u| ≤ k) :
      |u / (d*q)| ≤ scale a b ρ * k / q := by
    rw [abs_div, abs_of_pos (mul_pos hd hq), ← div_div, div_eq_inv_mul (|u|) d]
    exact div_le_div_of_nonneg_right (mul_le_mul hs hu (abs_nonneg _)
      ((inv_pos.mpr hd).le.trans hs)) hq.le
  apply ramp_diff
  apply max_diff
  · rw [← sub_div, sub_sub_sub_cancel_left]
    exact aux _ h₁ (le_max_left _ _) _ (by rw [abs_sub_comm]; exact hA)
  · rw [← sub_div, sub_sub_sub_cancel_right]
    exact aux _ h₂ (le_max_right _ _) _ hM

lemma squared_diff {A' M' k : ℝ} (hk : 0 ≤ k) (hA : |A'-A| ≤ k) (hM : |M'-M| ≤ k) :
    (root a b ρ q A' M' ^ 2 - root a b ρ q A M ^ 2) ^ 2 ≤
    diffC a b ρ * (root a b ρ q A M ^ 2 + root a b ρ q A' M' ^ 2) * k^2 / q^2 := by
  have h := root_diff ha hb hq hk hA hM
  have hd := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hd
  rw [sq_sub_sq, mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) ?_
  have he (u v : ℝ) : (u+v)^2 ≤ 2 * (v^2+u^2) := by linarith [sq_nonneg (u-v)]
  refine le_trans (mul_le_mul_of_nonneg_right (he _ _) (sq_nonneg _)) ?_
  unfold diffC
  exact le_of_eq (by ring)

end Endpoint.Cutoff
end
