import Optimal.Ball

open Finset
noncomputable section
namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A potential at the live site `j`, depending only on its radius-`m` ball. -/
def ballCost (m : ℕ) (A : ℝ) (s : Finset V) (j : V) : ℝ :=
  A * (2 : ℝ) ^ (ball G s j m).card

theorem ballCost_mono (m : ℕ) {A : ℝ} (hA : 0 ≤ A) {s t : Finset V} (hst : s ⊆ t) (j : V) :
    ballCost G m A s j ≤ ballCost G m A t j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (card_le_card (ball_mono G hst j m))) hA

theorem le_ballCost (m : ℕ) {A : ℝ} (hA : 0 ≤ A) (s : Finset V) (j : V) :
    A ≤ ballCost G m A s j :=
  le_mul_of_one_le_right hA (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

theorem ballCost_le (m : ℕ) {A : ℝ} (hA : 0 ≤ A) (s : Finset V) (j : V) :
    ballCost G m A s j ≤ A * (2 : ℝ) ^ ((G.maxDegree + 1) ^ m) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (card_ball_le G s j m)) hA

/-- Deleting even one vertex of the ball cuts the potential by at least half. -/
theorem ballCost_erase_le_half (m : ℕ) {A : ℝ} (hA : 0 ≤ A) {s : Finset V} {i j : V}
    (hi : i ∈ ball G s j m) : ballCost G m A (s.erase i) j ≤ ballCost G m A s j / 2 := by
  have hlt : (ball G (s.erase i) j m).card < (ball G s j m).card := by
    refine card_lt_card ⟨ball_mono G (erase_subset i s) j m, fun hsub => ?_⟩
    exact (notMem_erase i s) (ball_subset G (s.erase i) j m (hsub hi))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ballCost, ballCost, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlt) hA

/-- In a connected live set larger than the radius, the ball has weight at least
two. The potential saved by deletions in the ball therefore covers one full copy. -/
theorem ballCost_drop {m : ℕ} {c A : ℝ} {s : Finset V} {r : V → ℝ}
    (hc : 0 < c) (hm : 2 ≤ c * ((m : ℝ) - 1)) (hA : 0 ≤ A)
    (hnc : NoCut G s) (hsz : m < s.card) (hr : ∀ i ∈ s, c ≤ r i) :
    1 < ∑ i ∈ s, r i ∧ ∀ j ∈ s, ∑ i ∈ s.erase j, r i * ballCost G m A (s.erase i) j ≤
      ((∑ i ∈ s, r i) - 1) * ballCost G m A s j := by
  have heavy (t : Finset V) (ht : t ⊆ s) (hnt : m ≤ t.card) : 2 ≤ ∑ i ∈ t, r i := by
    calc
      2 ≤ c * ((m : ℝ) - 1) := hm
      _ ≤ c * (t.card : ℝ) := mul_le_mul_of_nonneg_left
        ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hnt)) hc.le
      _ = ∑ _i ∈ t, c := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => hr i (ht hi)
  refine ⟨lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (heavy s (Subset.refl _) hsz.le), ?_⟩
  intro j hj
  have hr0 (i : V) (hi : i ∈ s) : 0 ≤ r i := hc.le.trans (hr i hi)
  have hw := heavy _ (ball_subset G s j m) (le_card_ball G hnc hj hsz)
  let C (t : Finset V) := ballCost G m A t j
  have hC (t : Finset V) : 0 ≤ C t := hA.trans (le_ballCost G m hA t j)
  have hsave : C s ≤ ∑ i ∈ s, r i * (C s - C (s.erase i)) := by
    calc
      C s = 2 * (C s / 2) := by ring
      _ ≤ (∑ i ∈ ball G s j m, r i) * (C s / 2) :=
        mul_le_mul_of_nonneg_right hw (div_nonneg (hC s) (by norm_num))
      _ = ∑ i ∈ ball G s j m, r i * (C s / 2) := sum_mul ..
      _ ≤ ∑ i ∈ ball G s j m, r i * (C s - C (s.erase i)) := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
          (hr0 i (ball_subset G s j m hi))
        have hhalf : C (s.erase i) ≤ C s / 2 := ballCost_erase_le_half G m hA hi
        linarith only [hhalf]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (ball_subset G s j m) fun i hi _ =>
        mul_nonneg (hr0 i hi) (sub_nonneg.mpr (ballCost_mono G m hA (erase_subset i s) j))
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul] at hsave
  calc
    _ ≤ ∑ i ∈ s, r i * C (s.erase i) := sum_le_sum_of_subset_of_nonneg
      (erase_subset j s) fun i hi _ => mul_nonneg (hr0 i hi) (hC _)
    _ ≤ ((∑ i ∈ s, r i) - 1) * C s := by
      rw [sub_mul, one_mul]
      exact le_sub_comm.mp hsave

end Optimal
