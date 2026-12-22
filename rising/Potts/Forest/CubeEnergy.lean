import Potts.Forest.Basic

/-! # Helper lemmas for the energy identities

The pairing `Σ_x g x · (L_H f)(x)` as a sum of products of Walsh
coefficients, positivity of minimum masses, and the winner calculus for
generic masses. All lemmas live in `Potts.CubeCalc`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace CubeCalc

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ}
  {w : V → ℝ} {S : Finset (Finset V)} {D E : Finset V}

/-! ### Minimum masses and winners -/

theorem mmin_empty (w : V → ℝ) : mmin w ∅ = 0 := by
  simp [mmin]

theorem mmin_nonneg (hw : ∀ i, 0 < w i) (S : Finset (Finset V)) : 0 ≤ mmin w S := by
  unfold mmin
  split_ifs with h
  · exact le_inf' _ _ fun D _ => sum_nonneg fun i _ => (hw i).le
  · exact le_refl 0

theorem mass_pos (hw : ∀ i, 0 < w i) (hD : D.Nonempty) : 0 < mass w D :=
  sum_pos (fun i _ => hw i) hD

theorem mmin_pos (hw : ∀ i, 0 < w i) (hS : S.Nonempty) (hne : ∀ D ∈ S, D.Nonempty) :
    0 < mmin w S := by
  unfold mmin
  rw [dif_pos hS]
  exact (lt_inf'_iff _).mpr fun D hD => mass_pos hw (hne D hD)

theorem wins_unique (hg : Endpoint.Palette.Generic w) (hD : Wins w S D) (hE : Wins w S E) :
    D = E :=
  hg (le_antisymm (hD.2 E hE.1) (hE.2 D hD.1))

theorem exists_wins (w : V → ℝ) (hS : S.Nonempty) : ∃ D, Wins w S D := by
  obtain ⟨D, hD, hmin⟩ := exists_min_image S (mass w) hS
  exact ⟨D, hD, hmin⟩

theorem mmin_eq_of_wins (hD : Wins w S D) : mmin w S = mass w D := by
  unfold mmin
  rw [dif_pos ⟨D, hD.1⟩]
  exact le_antisymm (inf'_le _ hD.1) (le_inf' _ _ hD.2)

/-- Under generic masses the winner sum collapses to the minimum mass. -/
theorem sum_wins (hg : Endpoint.Palette.Generic w) (S : Finset (Finset V)) (q : ℝ) :
    ∑ D ∈ S, (if Wins w S D then q / mass w D else 0) = q / mmin w S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [mmin]
  obtain ⟨D₀, h₀⟩ := exists_wins w hS
  rw [sum_eq_single_of_mem D₀ h₀.1, if_pos h₀, mmin_eq_of_wins h₀]
  intro E _ hE
  rw [if_neg (fun h => hE (wins_unique hg h h₀))]

theorem mul_div_sq_self (m q : ℝ) : m * (q / m ^ 2) = q / m := by
  rcases eq_or_ne m 0 with h | h
  · simp [h]
  · field_simp

/-! ### The pairing with the generator -/

/-- The pairing of `g` with the generator, as a sum of products of Walsh
coefficients over pairs, states and modes. -/
theorem sum_mul_gen_eq (w : V → ℝ) (f g : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω H L, g x * gen H L w f x =
      ∑ p ∈ pairs L, ∑ x ∈ Ω H L, ∑ S ∈ (trees H L x p.1 p.2).powerset,
        hat H L g x p.1 p.2 S * hat H L f x p.1 p.2 S / mmin w S := by
  simp only [gen, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun p hp => ?_)
  have hab : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
  rw [sum_cube (F := fun x => g x * pairOp H L w f x p.1 p.2) hab]
  refine sum_congr rfl fun y _ => ?_
  have h : ∀ T ∈ (trees H L y p.1 p.2).powerset,
      g (flip y p.1 p.2 T) * pairOp H L w f (flip y p.1 p.2 T) p.1 p.2 =
        ∑ S ∈ (trees H L y p.1 p.2).powerset,
          hat H L f y p.1 p.2 S / mmin w S * (chi S T * g (flip y p.1 p.2 T)) := by
    intro T hT
    rw [pairOp_flip w f (mem_powerset.mp hT), mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [sum_congr rfl h, sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, sum_chi_flip]
  have h2 : (2 : ℝ) ^ (trees H L y p.1 p.2).card ≠ 0 := by positivity
  field_simp

/-- The weighted current at one state, under generic masses. -/
theorem sum_w_mul_cur (hg : Endpoint.Palette.Generic w) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    ∑ i, w i * cur H L w f i x =
      ∑ p ∈ pairs L, ∑ S ∈ (trees H L x p.1 p.2).powerset,
        hat H L f x p.1 p.2 S * hat H L f x p.1 p.2 S / mmin w S := by
  simp only [cur, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun p _ => ?_)
  refine sum_comm.trans (sum_congr rfl fun S _ => ?_)
  refine sum_comm.trans ?_
  rw [← sum_wins hg S]
  refine sum_congr rfl fun D _ => ?_
  have e : ∀ i, w i * (if Wins w S D ∧ i ∈ D then
      hat H L f x p.1 p.2 S ^ 2 / mass w D ^ 2 else 0) =
      if i ∈ D then (if Wins w S D then w i * (hat H L f x p.1 p.2 S ^ 2 / mass w D ^ 2)
        else 0) else 0 := by
    intro i
    by_cases hW : Wins w S D <;> by_cases hi : i ∈ D <;> simp [hW, hi]
  rw [sum_congr rfl fun i _ => e i, sum_ite_mem, univ_inter]
  split_ifs with hW
  · rw [← sum_mul]
    change mass w D * _ = _
    rw [mul_div_sq_self, sq]
  · simp

end

end CubeCalc

end Potts
