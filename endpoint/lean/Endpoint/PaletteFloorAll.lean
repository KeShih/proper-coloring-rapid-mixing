import Endpoint.PaletteFloorWeighted
import Endpoint.PaletteWeightsApplication
import Endpoint.PaletteWeightsGraphTotal
import ColoringFiveQuarters.StarOperators

/-! # Summing the high-palette case with the graph weights of Section 7 -/

open Finset ColoringFiveQuarters

namespace Endpoint.PaletteFloor

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C}
  {Y : I → Finset V} {S : Finset V} {κ c : ℝ} (r : ℝ)

noncomputable section

private theorem damped_palette (a d : ℝ) (hd : 1 ≤ d) :
    attenuate (a - d) * a ≤ 2 * d := by
  by_cases ha : a ≤ d
  · simp only [attenuate, max_eq_right (sub_nonpos.mpr ha), neg_zero, Real.exp_zero, one_mul]
    linarith
  rw [attenuate, max_eq_left (sub_nonneg.mpr (not_le.mp ha).le), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - d)) (by linarith : 0 ≤ 2*d)
  nlinarith [mul_nonneg (show 0 ≤ a - d by linarith) (show 0 ≤ d - 1 by linarith)]

variable (ha : IsAggregator (aggregate G Y S P.card κ) c)
include ha

local notation "m" => (commonWeight G P Y S κ r)
local notation "t" => (incomingMass G P Y S κ r)
local notation "w" => (width G Y P.card)
local notation "u" => (rho G P Y S κ r)

theorem damped_bound (x : V → C) (i : I) :
    m x i * islandMean G P (Y i) x ≤ 2 * κ * (w i * u x i) := by
  rw [common_value r ha]
  by_cases hi : 1 ≤ κ * w i
  · rw [islandExcess, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right
      (damped_palette (islandMean G P (Y i) x) (κ * w i) hi)
      (rho_nonneg r ha x i)).trans_eq (by ring)
  · have hu : u x i = 0 := by simp only [rho, aggregate, if_neg hi]
    rw [hu]
    ring_nf
    exact le_rfl

theorem all_damped (hκ : 0 < κ) (hq : 0 < P.card) (x : V → C) :
    ∑ i, m x i * islandMean G P (Y i) x ≤ 8 * κ * ∑ i, ∑ l ∈ Y i, t x i l := by
  have hn (i : I) : 0 ≤ m x i := ha.value_nonneg _ _ i
  have hsum : ∑ i, w i * u x i ≤ 4 * ∑ i, ∑ l ∈ Y i, t x i l :=
    sum_width_aggregate G Y S (by exact_mod_cast hq)
      (fun _ => (attenuate_pos _).le) hn
  refine (sum_le_sum fun i _ => damped_bound r ha x i).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * κ)).trans_eq (by ring)

theorem all_damped_test (hκ : 0 < κ) (hq : 0 < P.card) (f : (V → C) → ℝ) :
    ∑ i, finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * (m x i * islandMean G P (Y i) x)) ≤
      8 * κ * finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * ∑ i, ∑ l ∈ Y i, t x i l) := by
  rw [← finE_sum, ← finE_smul]
  apply finE_mono
  intro x _
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (all_damped r ha hκ hq x) (sq_nonneg _)

theorem all_high_test (hκ : 0 < κ) (hq : 0 < P.card) {d : ℕ}
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hd : ∀ i, Near G P (Y i) d)
    {b χ M : ℝ} (hb : 0 < b) (hχ : 0 ≤ χ) (hM : 0 ≤ M)
    (hedge : ∀ i, (boundary G (Y i) : ℝ) ≤ M * χ * P.card ^ 2) (f : (V → C) → ℝ) :
    ∑ i, finE (Ω G (fun _ => P)) (fun x => f x ^ 2 *
      highMass G P (Y i) b χ (fun s => m s i) x) ≤
      (1 + 8 * M / b + 4 * (40 + 4*Real.exp 6)) *
        (8 * κ * finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * ∑ i, ∑ l ∈ Y i, t x i l)) +
      (2 + 4*(40 + 4*Real.exp 6)) * (4 * P.card) * ∑ i, blockVar G P (Y i) f := by
  have hm (i : I) (x : V → C) : 0 ≤ m x i ∧ m x i ≤ 1 := by
    exact ⟨ha.value_nonneg _ _ _, ha.value_le_one (islandExcess G P Y κ x)
      (b := siteWeight G P r x) (fun _ => attenuate_le _) _⟩
  have ht (i : I) (x y : V → C) (hxy : (univ.filter fun l => x l ≠ y l).card ≤ 2) :
      m x i ≤ Real.exp 6 * m y i := by
    have hdeg (v : V) : G.degree v ≤ P.card := (Nat.le_add_right _ _).trans ((hd i).spare v)
    refine (common_sensitivity r ha hY hq hdeg x y i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hm i y).1)
    have hc : changedCount x y ≤ 2 := by unfold changedCount; exact_mod_cast hxy
    linarith
  have hh := sum_le_sum (s := univ) (fun (i : I) _ =>
    high_test G P (Y i) (hd i) hb hχ hM (hedge i) («m» := fun x => m x i)
      (Real.exp_pos 6).le (fun x _ => hm i x) (fun x _ y _ => ht i x y) f)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  exact hh.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (all_damped_test r ha hκ hq f) (by positivity)) _)

end
end Endpoint.PaletteFloor
