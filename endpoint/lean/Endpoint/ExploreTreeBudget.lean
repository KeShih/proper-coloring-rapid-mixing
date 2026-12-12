import Endpoint.ExploreTreeSearch

/-! # Stage weights for the discovery search

The direct test receives the parent-specific exponent L. The large
incidence test and all the small bins together use two more units.
The bounds include the empty answer at every stage.
-/

namespace Endpoint.Explore.Search

open Finset Real

variable {A J : Type*} [DecidableEq A] {q : ℕ}
  (M : Search A (Option (Option (Fin q))))

private theorem choices_le_exp (α : A → ℝ) (hα : ∀ i, 0 ≤ α i)
    (p : A × Option (Option (Fin q))) :
    ∑ D ∈ M.choices p, ∏ i ∈ D, α i ≤ exp (∑ i ∈ M.eligible p, α i) := by
  refine le_trans ?_ (subsets_exp _ _ fun i _ => hα i)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun D _ _ => prod_nonneg fun i _ => hα i

/-- Sum the prices of all possible replies at each stage. The total
allowance for a parent is independent of the number of bins. -/
theorem rations (α L : A → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hD : ∀ a, ∑ i ∈ M.eligible (a,none), α i ≤ L a)
    (hL : ∀ a, ∑ i ∈ M.eligible (a,some none), α i ≤ 1)
    (hB : ∀ a (ℓ : Fin q),
      ∑ i ∈ M.eligible (a,some (some ℓ)), α i * exp (M.users i) ≤
        (M.threshold (a,some (some ℓ)) : ℝ) - ((ℓ : ℝ) + 1)) :
    ∃ b : A × Option (Option (Fin q)) → ℝ, (∀ p, 0 < b p) ∧
      (∀ p, ∑ D ∈ M.choices p, ∏ i ∈ D, α i ≤ b p) ∧
      (∀ a, ∏ t : Option (Option (Fin q)), b (a,t) ≤ exp (L a + 2)) := by
  let cost (a : A) : Option (Option (Fin q)) → ℝ
    | none => L a
    | some none => 1
    | some (some ℓ) => exp (-((ℓ : ℝ) + 1))
  refine ⟨fun p => exp (cost p.1 p.2), fun _ => exp_pos _, ?_, ?_⟩
  · rintro ⟨a, _ | (_ | ℓ)⟩
    · exact (M.choices_le_exp α hα (a,none)).trans (exp_le_exp.mpr (hD a))
    · exact (M.choices_le_exp α hα (a,some none)).trans (exp_le_exp.mpr (hL a))
    · exact bin_cost _ α M.users _ ℓ.val (fun i _ => hα i) (hB a ℓ)
  · intro a
    change ∏ t, exp (cost a t) ≤ exp (L a + 2)
    rw [← exp_sum, exp_le_exp, Fintype.sum_option, Fintype.sum_option]
    change L a + (1 + ∑ ℓ : Fin q, exp (-((ℓ : ℝ) + 1))) ≤ L a + 2
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => exp (-(n + 1 : ℝ))) q]
    linarith [bin_series (range q)]

variable [Fintype A] [DecidableEq J]

omit [DecidableEq A] in
/-- Charge an eligible block to its tested positions, keeping the
individual position prices for the direct stage. -/
theorem eligible_le (p : A × Option (Option (Fin q)))
    (users : A → Finset J) (tested : Finset J) (α : A → ℝ) (r : J → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (ht : ∀ i ∈ M.eligible p, ∃ x ∈ tested, x ∈ users i)
    (hh : ∀ x ∈ tested, ∑ i with x ∈ users i, α i ≤ r x) :
    ∑ i ∈ M.eligible p, α i ≤ ∑ x ∈ tested, r x := by
  calc
    _ ≤ ∑ i ∈ M.eligible p, ∑ x ∈ tested, if x ∈ users i then α i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨x,hx,hxi⟩ := ht i hi
      have h (y : J) (_ : y ∈ tested) : 0 ≤ if y ∈ users i then α i else 0 :=
        ite_nonneg (hα i) le_rfl
      simpa only [if_pos hxi] using single_le_sum h hx
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x hx => le_trans ?_ (hh x hx)
      rw [sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        ite_nonneg (hα i) le_rfl

/-- Position prices are used individually in the direct test. Their
common upper bound suffices at the large test and in each small bin. -/
theorem rations_of_positions (α L : A → ℝ) (users : A → Finset J)
    (tested : A × Option (Option (Fin q)) → Finset J) (r : J → ℝ) (R Q : ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (ht : ∀ p, ∀ i ∈ M.eligible p, ∃ x ∈ tested p, x ∈ users i)
    (hh : ∀ p, ∀ x ∈ tested p, ∑ i with x ∈ users i, α i * exp (M.users i) ≤ r x / q)
    (hr : ∀ p, ∀ x ∈ tested p, r x ≤ R) (hR : R ≤ Q) (hQ : 1 ≤ Q)
    (hD : ∀ a, ∑ x ∈ tested (a,none), r x / q ≤ L a)
    (hL : ∀ a, (tested (a,some none)).card * (R / q) ≤ 1)
    (hB : ∀ a (ℓ : Fin q),
      ⌈Q * ((tested (a,some (some ℓ))).card / (q : ℝ) + (ℓ : ℝ) + 1)⌉₊ ≤
        M.threshold (a,some (some ℓ))) :
    ∃ b : A × Option (Option (Fin q)) → ℝ, (∀ p, 0 < b p) ∧
      (∀ p, ∑ D ∈ M.choices p, ∏ i ∈ D, α i ≤ b p) ∧
      (∀ a, ∏ t : Option (Option (Fin q)), b (a,t) ≤ exp (L a + 2)) := by
  let w (i : A) := α i * exp (M.users i)
  have hw (i : A) : 0 ≤ w i := mul_nonneg (hα i) (exp_pos _).le
  have hcost (p) : ∑ i ∈ M.eligible p, w i ≤ ∑ x ∈ tested p, r x / q :=
    M.eligible_le p users (tested p) w (fun x => r x / q) hw (ht p) (hh p)
  have hcap (p) : ∑ i ∈ M.eligible p, w i ≤ (tested p).card * (R / q) := by
    refine (hcost p).trans ?_
    simpa using sum_le_sum (s := tested p) fun x hx =>
      div_le_div_of_nonneg_right (hr p x hx) (Nat.cast_nonneg q)
  have hfirst (p) : ∑ i ∈ M.eligible p, α i ≤ ∑ i ∈ M.eligible p, w i :=
    sum_le_sum fun i _ => le_mul_of_one_le_right (hα i) (one_le_exp (Nat.cast_nonneg _))
  refine M.rations α L hα (fun a => (hfirst _).trans ((hcost _).trans (hD a)))
    (fun a => (hfirst _).trans ((hcap _).trans (hL a))) ?_
  intro a ℓ
  refine (hcap _).trans ((bin_budget _ _ ℓ.val R Q hQ hR).trans ?_)
  exact sub_le_sub (Nat.cast_le.mpr (hB a ℓ)) le_rfl

end Endpoint.Explore.Search
