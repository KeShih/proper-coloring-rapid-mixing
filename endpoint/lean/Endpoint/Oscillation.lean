import Endpoint.Hamming

/-! # From contraction on functions to total variation -/

open Finset ColoringFiveQuarters
namespace Endpoint
noncomputable section

section Kernel
variable {α : Type*} [DecidableEq α] (S : Finset α) (M : α → α → ℝ)

lemma markovApply_zero {x : α} (hx : x ∈ S) (f : α → ℝ) :
    markovApply S (markovPow S M 0) f x = f x := by
  simp [markovApply, markovPow, hx]

lemma markovApply_succ (t : ℕ) (f : α → ℝ) :
    markovApply S (markovPow S M (t+1)) f =
      markovApply S M (markovApply S (markovPow S M t) f) := by
  ext x
  simp only [markovApply, markovPow, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma markovPow_stationary (hM : IsRevPSDChain S M) (t : ℕ) (f : α → ℝ) :
    finE S (markovApply S (markovPow S M t) f) = finE S f := by
  induction t with
  | zero => exact finE_congr S fun _ hx => markovApply_zero S M hx f
  | succ t ih =>
    rw [markovApply_succ, finE_markovApply hM.row_sum hM.symm, ih]

omit [DecidableEq α] in
/-- The dual witness for the finite sum of absolute values. -/
lemma tv_test (p : α → ℝ) :
    ∃ f : α → ℝ, (∀ x, |f x| ≤ 1) ∧
      2 * tvDist S p = (∑ y ∈ S, p y * f y) - finE S f := by
  let f := fun y => if p y ≥ 1 / (S.card : ℝ) then (1 : ℝ) else -1
  refine ⟨f, fun y => ?_, ?_⟩
  · unfold f
    split <;> norm_num
  unfold tvDist finE
  rw [← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul,
    sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  unfold f
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    ring

end Kernel

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

lemma HamBound.of_bounded {f : (V → C) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    HamBound G L f 2 := by
  intro x _ y _
  by_cases h : x = y
  · subst y
    simp [ham_self]
  · linarith [abs_sub (f x) (f y), hf x, hf y, ham_one h]

variable [Nonempty V]

lemma tv_bound_of_contraction {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (f : (V → C) → ℝ) (K : ℝ), 0 ≤ K → HamBound G L f K →
      HamBound G L (markovApply (Ω G L) (heatBathKernel G L) f) (r * K))
    (t : ℕ) {x : V → C} (hx : x ∈ Ω G L) :
    tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t x y)
      ≤ Fintype.card V * r ^ t := by
  let S := Ω G L
  let P := heatBathKernel G L
  obtain ⟨f, hf, ht⟩ := tv_test S (markovPow S P t x)
  have hM : IsRevPSDChain S P := heatBath_isRevPSD
  have hall : ∀ k : ℕ,
      HamBound G L (markovApply S (markovPow S P k) f) (r ^ k * 2) := by
    intro k
    induction k with
    | zero =>
      intro a ha b hb
      rw [markovApply_zero S P ha, markovApply_zero S P hb, pow_zero, one_mul]
      exact HamBound.of_bounded G L hf a ha b hb
    | succ k ih =>
      rw [markovApply_succ, pow_succ', mul_assoc]
      exact h _ _ (by positivity) ih
  let F := markovApply S (markovPow S P t) f
  have hex : S.Nonempty := ⟨x,hx⟩
  have he : 2 * tvDist S (markovPow S P t x) = finE S (fun y => F x - F y) := by
    rw [ht, finE_sub, finE_const S hex, markovPow_stationary S P hM]
    rfl
  have hd : finE S (fun y => F x - F y) ≤ finE S (fun _ => r ^ t * 2 * Fintype.card V) :=
    finE_mono S fun y hy =>
      ((abs_le.mp (hall t x hx y hy)).2).trans
        (mul_le_mul_of_nonneg_left (ham_le x y) (by positivity))
  rw [finE_const S hex, ← he] at hd
  change tvDist S (markovPow S P t x) ≤ _
  linarith

end
end Endpoint
