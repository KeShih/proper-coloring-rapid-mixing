import Potts.Forest.Defs

/-! # Walsh algebra on abstract orientation cubes

A cube is indexed by a finite family `K` of trees; its points are the
subfamilies `T ⊆ K` and a function on it is any `g : Finset (Finset V) → ℝ`.
This file collects character identities (orthogonality, Parseval), the
Walsh coefficient `cubeHat`, the min-mass operator `cubeOp`, and the squared
current `cubeCur` of such an abstract cube. In state coordinates, with
`g T = f (flip x a b T)` and `K = trees H L x a b`, these are definitionally
`hat`, `pairOp` (after `pairOp_flip`) and the `(a,b)` summand of `cur`.
-/

open Finset

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Characters -/

theorem chi_comm' (S T : Finset (Finset V)) : chi S T = chi T S := by
  rw [chi, chi, inter_comm]

theorem chi_insert_left {A : Finset V} {S : Finset (Finset V)} (hA : A ∉ S)
    (T : Finset (Finset V)) :
    chi (insert A S) T = (if A ∈ T then -1 else 1) * chi S T := by
  unfold chi
  split_ifs with h
  · rw [insert_inter_of_mem h, card_insert_of_notMem (fun h' => hA (mem_inter.mp h').1),
      pow_succ]
    ring
  · rw [insert_inter_of_notMem h, one_mul]

theorem chi_insert_right {A : Finset V} {T : Finset (Finset V)} (hA : A ∉ T)
    (S : Finset (Finset V)) :
    chi S (insert A T) = (if A ∈ S then -1 else 1) * chi S T := by
  rw [chi_comm', chi_insert_left hA, chi_comm']

theorem chi_prod (S T : Finset (Finset V)) :
    chi S T = ∏ D ∈ S, (if D ∈ T then (-1 : ℝ) else 1) := by
  rw [prod_ite, prod_const, prod_const_one, mul_one, chi, filter_mem_eq_inter]

theorem chi_symmDiff_right (S A B : Finset (Finset V)) :
    chi S (symmDiff A B) = chi S A * chi S B := by
  simp only [chi_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun D _ => ?_
  by_cases ha : D ∈ A <;> by_cases hb : D ∈ B <;> simp [mem_symmDiff, ha, hb]

theorem chi_mul_self' (S T : Finset (Finset V)) : chi S T * chi S T = 1 := by
  rw [chi, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem chi_sq' (S T : Finset (Finset V)) : chi S T ^ 2 = 1 := by
  rw [sq, chi_mul_self']

/-- Summing a character over the cube. -/
theorem sum_chi_powerset {K R : Finset (Finset V)} (hR : R ⊆ K) :
    ∑ S ∈ K.powerset, chi S R = if R = ∅ then (2 : ℝ) ^ K.card else 0 := by
  rw [sum_congr rfl fun S _ => chi_prod S R, ← prod_one_add]
  split_ifs with hR0
  · subst hR0
    simp only [notMem_empty, if_false]
    rw [prod_const]
    norm_num
  · obtain ⟨D, hD⟩ := nonempty_iff_ne_empty.mpr hR0
    exact prod_eq_zero (hR hD) (by simp [hD])

/-- Orthogonality of characters. -/
theorem sum_chi_mul_chi {K S S' : Finset (Finset V)} (hS : S ⊆ K) (hS' : S' ⊆ K) :
    ∑ T ∈ K.powerset, chi S T * chi S' T = if S = S' then (2 : ℝ) ^ K.card else 0 := by
  have hsub : symmDiff S S' ⊆ K := by
    intro D hD
    rcases mem_symmDiff.mp hD with h | h
    · exact hS h.1
    · exact hS' h.1
  have e : ∀ T, chi S T * chi S' T = chi T (symmDiff S S') := fun T => by
    rw [chi_symmDiff_right, chi_comm' S, chi_comm' S']
  simp_rw [e]
  rw [sum_chi_powerset hsub]
  have h : symmDiff S S' = ∅ ↔ S = S' := by
    rw [← bot_eq_empty, symmDiff_eq_bot]
  simp only [h]

/-- Parseval for a character expansion on the cube. -/
theorem parseval (K : Finset (Finset V)) (c : Finset (Finset V) → ℝ) :
    ∑ T ∈ K.powerset, (∑ S ∈ K.powerset, chi S T * c S) ^ 2 =
      2 ^ K.card * ∑ S ∈ K.powerset, c S ^ 2 := by
  calc ∑ T ∈ K.powerset, (∑ S ∈ K.powerset, chi S T * c S) ^ 2
      = ∑ T ∈ K.powerset, ∑ S ∈ K.powerset, ∑ S' ∈ K.powerset,
          c S * c S' * (chi S T * chi S' T) := by
        refine sum_congr rfl fun T _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun S _ => sum_congr rfl fun S' _ => by ring
    _ = ∑ S ∈ K.powerset, ∑ S' ∈ K.powerset,
          c S * c S' * ∑ T ∈ K.powerset, chi S T * chi S' T := by
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun S' _ => by rw [mul_sum]
    _ = ∑ S ∈ K.powerset, ∑ S' ∈ K.powerset,
          c S * c S' * (if S = S' then (2 : ℝ) ^ K.card else 0) := by
        refine sum_congr rfl fun S hS => sum_congr rfl fun S' hS' => ?_
        rw [sum_chi_mul_chi (mem_powerset.mp hS) (mem_powerset.mp hS')]
    _ = 2 ^ K.card * ∑ S ∈ K.powerset, c S ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        simp only [mul_ite, mul_zero, sum_ite_eq, hS, if_true]
        ring

/-! ### Coefficients, operator and currents of an abstract cube -/

/-- Walsh coefficient of `g` on the cube of subfamilies of `K`. -/
def cubeHat (K : Finset (Finset V)) (g : Finset (Finset V) → ℝ) (S : Finset (Finset V)) : ℝ :=
  (∑ T ∈ K.powerset, chi S T * g T) / 2 ^ K.card

/-- The min-mass operator at the cube point `T`. -/
def cubeOp (K : Finset (Finset V)) (g : Finset (Finset V) → ℝ) (w : V → ℝ)
    (T : Finset (Finset V)) : ℝ :=
  ∑ S ∈ K.powerset, chi S T * cubeHat K g S / mmin w S

/-- The squared current at `i` of the cube (constant on the cube). -/
def cubeCur (K : Finset (Finset V)) (g : Finset (Finset V) → ℝ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ S ∈ K.powerset, ∑ D ∈ S,
    if Wins w S D ∧ i ∈ D then cubeHat K g S ^ 2 / mass w D ^ 2 else 0

theorem cubeCur_nonneg (K : Finset (Finset V)) (g : Finset (Finset V) → ℝ) (w : V → ℝ)
    (i : V) : 0 ≤ cubeCur K g w i := by
  unfold cubeCur
  refine sum_nonneg fun S _ => sum_nonneg fun D _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- If `i` lies in exactly one tree `X` of the family, its current only sees
modes won by `X`. -/
theorem cubeCur_eq_single {K : Finset (Finset V)} {X : Finset V} {i : V}
    (hiX : i ∈ X) (huniq : ∀ D ∈ K, i ∈ D → D = X) (g : Finset (Finset V) → ℝ)
    (w : V → ℝ) :
    cubeCur K g w i = ∑ S ∈ K.powerset,
      if X ∈ S ∧ Wins w S X then cubeHat K g S ^ 2 / mass w X ^ 2 else 0 := by
  unfold cubeCur
  refine sum_congr rfl fun S hS => ?_
  have hSK := mem_powerset.mp hS
  rw [sum_congr rfl (g := fun D => if X = D then
      (if Wins w S X then cubeHat K g S ^ 2 / mass w X ^ 2 else 0) else 0)]
  · rw [sum_ite_eq]
    by_cases hX : X ∈ S <;> simp [hX]
  · intro D hD
    by_cases hDX : X = D
    · subst hDX
      simp [hiX]
    · have : ¬ i ∈ D := fun h => hDX (huniq D (hSK hD) h).symm
      simp [hDX, this]

end

end Potts.Toggle
