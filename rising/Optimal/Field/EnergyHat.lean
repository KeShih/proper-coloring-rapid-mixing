import Potts.Forest.Energy

/-! # The Walsh coefficients of a sum of one-site observables -/

open Finset ColoringFiveQuarters Potts Potts.CubeCalc

namespace Optimal.Field

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ}
  {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)}

/-- A single site contributes only in the mode marking its own tree. -/
private theorem site_mode (u : V → ℕ → ℝ) (i : V) (hS : S ⊆ trees G A x a b)
    (hne : S.Nonempty) :
    2 * (∑ T ∈ (trees G A x a b).powerset, chi S T * u i (flip x a b T i)) =
      (∑ D ∈ trees G A x a b, if S = {D} then
        (if i ∈ D then u i (x i) - u i (Equiv.swap a b (x i)) else 0) else 0) *
        2 ^ (trees G A x a b).card := by
  by_cases hi : ∃ D ∈ trees G A x a b, i ∈ D
  · obtain ⟨D, hD, hiD⟩ := hi
    rw [sum_eq_single_of_mem D hD]
    · let c := u i (x i)
      let d := u i (Equiv.swap a b (x i))
      calc
        _ = ∑ T ∈ (trees G A x a b).powerset,
            (chi T S * (c + d) + (chi T S * chi T {D}) * (c - d)) := by
              rw [mul_sum]
              refine sum_congr rfl fun T hT => ?_
              rw [flip_apply_of_mem (mem_powerset.mp hT) hD hiD, chi_comm S T,
                chi_comm T {D}, chi_eq_prod {D}, prod_singleton]
              dsimp [c, d]
              split_ifs <;> ring
        _ = _ := by
          rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_chi hS,
            sum_chi_mul hS (singleton_subset_iff.mpr hD), if_neg hne.ne_empty, if_pos hiD]
          split_ifs <;> ring
    · intro E hE hne'
      have hiE : i ∉ E := fun h => hne' (tree_unique hE hD h hiD)
      simp [hiE]
  · push Not at hi
    have hflip (T : Finset (Finset V)) (hT : T ∈ (trees G A x a b).powerset) :
        chi S T * u i (flip x a b T i) = chi T S * u i (x i) := by
      rw [chi_comm, flip_apply_of_forall (fun D hD => hi D (mem_powerset.mp hT hD))]
    rw [sum_congr rfl hflip, ← sum_mul, sum_chi hS, if_neg hne.ne_empty]
    simp [sum_eq_zero (s := trees G A x a b) (f := fun D =>
      if S = {D} then (if i ∈ D then u i (x i) - u i (Equiv.swap a b (x i)) else 0)
      else 0) (fun D hD => by simp [hi D hD])]

/-- On a nonconstant mode the additive observable has the signed tree
difference as its doubled coefficient when exactly one tree is marked. -/
theorem hat_additive (u : V → ℕ → ℝ) (hS : S ⊆ trees G A x a b) (hne : S.Nonempty) :
    2 * hat G A (fun y => ∑ i, u i (y i)) x a b S =
      ∑ D ∈ trees G A x a b, if S = {D} then
        ∑ i ∈ D, (u i (x i) - u i (Equiv.swap a b (x i))) else 0 := by
  unfold hat
  simp_rw [mul_sum]
  rw [sum_comm, ← mul_div_assoc, div_eq_iff (by positivity), mul_sum]
  simp_rw [site_mode u _ hS hne]
  rw [← sum_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  by_cases h : S = {D} <;> simp [h]

end

end Optimal.Field
