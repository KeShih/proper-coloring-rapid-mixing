import Potts.Forest.Defs

/-! # Helper lemmas for the cube calculus

Algebra of the Walsh characters `chi` on families of trees, and pointwise
behaviour of `flip` relative to the active trees of a state. Two active
trees of the same state that share a vertex coincide
(`Endpoint.Pinning.Cube.Active.sub`), so a vertex lies in at most one
active tree.

All helper lemmas live in the namespace `Potts.CubeCalc` to avoid name
clashes with other workstreams.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace CubeCalc

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Characters -/

/-- The character as a product of signs over the marked family. -/
theorem chi_eq_prod (S T : Finset (Finset V)) :
    chi S T = ∏ D ∈ S, (if D ∈ T then (-1 : ℝ) else 1) := by
  rw [prod_ite, prod_const, prod_const_one, mul_one, chi, filter_mem_eq_inter]

theorem chi_comm (S T : Finset (Finset V)) : chi S T = chi T S := by
  rw [chi, chi, inter_comm]

theorem chi_symmDiff (S A B : Finset (Finset V)) :
    chi S (symmDiff A B) = chi S A * chi S B := by
  simp only [chi_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun D _ => ?_
  by_cases ha : D ∈ A <;> by_cases hb : D ∈ B <;> simp [mem_symmDiff, ha, hb]

theorem chi_mul_self (S T : Finset (Finset V)) : chi S T * chi S T = 1 := by
  rw [chi, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem chi_empty_left (T : Finset (Finset V)) : chi ∅ T = 1 := by
  simp [chi]

theorem chi_empty_right (S : Finset (Finset V)) : chi S ∅ = 1 := by
  simp [chi]

theorem symmDiff_subset_of {K A B : Finset (Finset V)} (hA : A ⊆ K) (hB : B ⊆ K) :
    symmDiff A B ⊆ K := by
  intro D hD
  rcases mem_symmDiff.mp hD with h | h
  · exact hA h.1
  · exact hB h.1

/-- Summing a character over all subfamilies of `K`. -/
theorem sum_chi {K R : Finset (Finset V)} (hR : R ⊆ K) :
    ∑ S ∈ K.powerset, chi S R = if R = ∅ then (2 : ℝ) ^ K.card else 0 := by
  rw [sum_congr rfl fun S _ => chi_eq_prod S R, ← prod_one_add]
  split_ifs with hR0
  · subst hR0
    simp only [notMem_empty, if_false]
    rw [prod_const]
    norm_num
  · obtain ⟨D, hD⟩ := nonempty_iff_ne_empty.mpr hR0
    exact prod_eq_zero (hR hD) (by simp [hD])

/-- Orthogonality of characters on the cube of subfamilies of `K`. -/
theorem sum_chi_mul {K T U : Finset (Finset V)} (hT : T ⊆ K) (hU : U ⊆ K) :
    ∑ S ∈ K.powerset, chi S T * chi S U = if T = U then (2 : ℝ) ^ K.card else 0 := by
  simp_rw [← chi_symmDiff]
  rw [sum_chi (symmDiff_subset_of hT hU)]
  have h : symmDiff T U = ∅ ↔ T = U := by
    rw [← bot_eq_empty, symmDiff_eq_bot]
  simp only [h]

/-! ### Active trees and flips -/

variable {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ}
  {x y : V → ℕ} {a b : ℕ} {S T T₀ : Finset (Finset V)} {D E : Finset V} {i : V}

theorem active_of_mem (hD : D ∈ trees H L x a b) :
    Endpoint.Pinning.Cube.Active H L univ x a b D :=
  Endpoint.Pinning.Cube.mem_trees.mp hD

theorem mem_trees_of_active (hD : Endpoint.Pinning.Cube.Active H L univ x a b D) :
    D ∈ trees H L x a b :=
  Endpoint.Pinning.Cube.mem_trees.mpr hD

/-- Two active trees sharing a vertex are equal. -/
theorem tree_unique (hD : D ∈ trees H L x a b) (hE : E ∈ trees H L x a b)
    (hi : i ∈ D) (hi' : i ∈ E) : D = E :=
  Subset.antisymm ((active_of_mem hD).sub (active_of_mem hE) hi hi')
    ((active_of_mem hE).sub (active_of_mem hD) hi' hi)

theorem flip_apply (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) (i : V) :
    flip x a b T i = if ∃ D ∈ T, i ∈ D then Equiv.swap a b (x i) else x i := rfl

/-- A vertex of an active tree `D` lies in a member of `T ⊆ trees` iff `D ∈ T`. -/
theorem exists_mem_iff (hT : T ⊆ trees H L x a b) (hD : D ∈ trees H L x a b) (hi : i ∈ D) :
    (∃ E ∈ T, i ∈ E) ↔ D ∈ T := by
  refine ⟨?_, fun h => ⟨D, h, hi⟩⟩
  rintro ⟨E, hE, hiE⟩
  rwa [tree_unique hD (hT hE) hi hiE]

/-- Flipping a family of active trees of `x`, evaluated at a vertex of the
active tree `D` of `x`; the flipped state `y` is arbitrary. -/
theorem flip_apply_of_mem (hT : T ⊆ trees H L x a b) (hD : D ∈ trees H L x a b)
    (hi : i ∈ D) (y : V → ℕ) :
    flip y a b T i = if D ∈ T then Equiv.swap a b (y i) else y i := by
  rw [flip_apply]
  by_cases h : D ∈ T
  · rw [if_pos ((exists_mem_iff hT hD hi).mpr h), if_pos h]
  · rw [if_neg (mt (exists_mem_iff hT hD hi).mp h), if_neg h]

theorem flip_apply_of_forall (h : ∀ D ∈ T, i ∉ D) (y : V → ℕ) :
    flip y a b T i = y i := by
  rw [flip_apply, if_neg]
  rintro ⟨D, hD, hi⟩
  exact h D hD hi

theorem swap_mem_pair (a b c : ℕ) :
    (Equiv.swap a b c = a ∨ Equiv.swap a b c = b) ↔ (c = a ∨ c = b) := by
  by_cases ha : c = a
  · subst ha; simp
  by_cases hb : c = b
  · subst hb; simp
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem flip_in_pair (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) (i : V) :
    (flip x a b T i = a ∨ flip x a b T i = b) ↔ (x i = a ∨ x i = b) := by
  rw [flip_apply]
  split_ifs
  · exact swap_mem_pair a b (x i)
  · exact Iff.rfl

theorem swap_ne_self (hab : a ≠ b) {c : ℕ} (hc : c = a ∨ c = b) : Equiv.swap a b c ≠ c := by
  rcases hc with rfl | rfl
  · rw [Equiv.swap_apply_left]; exact hab.symm
  · rw [Equiv.swap_apply_right]; exact hab

theorem flip_comm (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) :
    flip x a b T = flip x b a T := by
  funext i
  rw [flip_apply, flip_apply, Equiv.swap_comm]

theorem flip_self (x : V → ℕ) (a : ℕ) (T : Finset (Finset V)) : flip x a a T = x := by
  funext i
  rw [flip_apply, Equiv.swap_self, Equiv.refl_apply, ite_self]

end

end CubeCalc

end Potts
