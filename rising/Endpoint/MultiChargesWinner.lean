import Endpoint.MultiChargesDef

/-! # Winning charges in state coordinates -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)

local notation "X" => {s // s ∈ Ω (support M) L}
local notation "K" => M.Mode L σ

private theorem row_pair_mem {p : Finset ℕ} {k : K} (hk : k ∈ M.pairRows L σ p)
    {x : X} (hx : M.rows L σ k x ≠ 0) (j : V) :
    x.val j ∈ p ↔ k.1.1.val.1 j ∈ p := by
  obtain ⟨t, ht, _⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [← (mem_filter.mp ht).2, ← (mem_filter.mp hk).2]
  simp only [pair, mem_insert, mem_singleton]
  exact Pinning.Cube.in_pair (join k.1 t) j

private theorem winner_mem (w : V → ℝ) {p : Finset ℕ} {k : K}
    (hk : k ∈ M.pairRows L σ p) {x : X} (hx : M.rows L σ k x ≠ 0)
    {i : V} (hi : i ∈ chooseMin w (M.trees L σ k)) : x.val i ∈ p := by
  have ha := M.active_at L σ hx (choose_spec w (M.trees_nonempty L σ k)).1
  rw [← (mem_filter.mp hk).2]
  simpa [pair] using (ha.2.1 i hi).1

private theorem pair_norm {p : Finset ℕ} (A : Finset K) (a : K → ℝ)
    (ha : A ⊆ M.pairRows L σ p) :
    (∑ k ∈ A, (a k) ^ 2) = ∑ x : X, (∑ k ∈ A, M.rows L σ k x * a k) ^ 2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  have h (l : K) (hl : l ∈ A) :
      (∑ x, M.rows L σ l x * a l * (M.rows L σ k x * a k)) =
        (if k = l then (1 : ℝ) else 0) * (a k * a l) := by
    rw [← M.pair_ortho L σ p k (ha hk) l (ha hl), sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl h]
  simp [hk]

/-- Parseval on the rows winning at the first endpoint. Membership of the
second endpoint in the pair is constant throughout each row's support. -/
theorem winCharge_eq (w : V → ℝ) (p : Finset ℕ) (i j : V) (f : X → ℝ) :
    M.winCharge L σ w p i j f =
      ∑ x : X with x.val i ∈ p ∧ x.val j ∈ p,
        (mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ)
          (fun D => if i ∈ chooseMin w D then factor w D else 0) f x) ^ 2 := by
  unfold winCharge
  rw [M.pair_norm L σ _ _ (filter_subset _ _),
    sum_filter (fun x : X => x.val i ∈ p ∧ x.val j ∈ p)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x.val i ∈ p ∧ x.val j ∈ p
  · rw [if_pos h, sum_filter, mix]
    apply congrArg (fun r : ℝ => r ^ 2)
    refine sum_congr rfl fun k hk => ?_
    by_cases hz : M.rows L σ k x = 0
    · simp [hz]
    have hj := (M.row_pair_mem L σ hk hz j).mp h.2
    by_cases hi : i ∈ chooseMin w (M.trees L σ k) <;>
      simp [hi, hj, slow, multi_factor, div_eq_mul_inv]
  · rw [if_neg h]
    refine sq_eq_zero_iff.mpr (sum_eq_zero fun k hk => ?_)
    obtain ⟨hk, hi, hj⟩ := mem_filter.mp hk
    by_cases hz : M.rows L σ k x = 0
    · rw [hz, zero_mul]
    exact (h ⟨M.winner_mem L σ w hk hz hi, (M.row_pair_mem L σ hk hz j).mpr hj⟩).elim

/-- The same charge as a quadratic form with the squared reciprocal mass
inside the operator. -/
theorem winCharge_bilinear (w : V → ℝ) (p : Finset ℕ) (i j : V) (f : X → ℝ) :
    M.winCharge L σ w p i j f =
      ∑ x : X, mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ)
        (fun D => if i ∈ chooseMin w D ∧ x.val j ∈ p then (factor w D) ^ 2 else 0) f x *
        f x := by
  unfold winCharge mix
  rw [sum_filter]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have he (x : X) :
      M.rows L σ k x * (coeff (M.rows L σ) f k *
        (if i ∈ chooseMin w (M.trees L σ k) ∧ x.val j ∈ p
        then (factor w (M.trees L σ k)) ^ 2 else 0)) * f x =
      M.rows L σ k x * f x * (coeff (M.rows L σ) f k *
        (if i ∈ chooseMin w (M.trees L σ k) ∧ k.1.1.val.1 j ∈ p
        then (factor w (M.trees L σ k)) ^ 2 else 0)) := by
    by_cases hz : M.rows L σ k x = 0
    · simp [hz]
    simp only [M.row_pair_mem L σ hk hz j]
    ring
  rw [sum_congr rfl (fun x _ => he x), ← sum_mul, ← coeff, multi_factor]
  split <;> simp [slow, div_eq_mul_inv]
  ring

end
end Endpoint.Multi
