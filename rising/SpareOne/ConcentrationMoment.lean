import ColoringFiveQuarters.Consequences

/-! # Coordinate moments of a finite product distribution -/

open Finset

namespace SpareOne

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summing out all other draws recovers the marginal at one coordinate. -/
theorem expect_one (A : ι → Finset α) (p : ι → α → ℝ)
    (hn : ∀ i, ∑ x ∈ A i, p i x = 1) (i : ι) (f : α → ℝ) :
    (∑ ω ∈ Fintype.piFinset A, (∏ j, p j (ω j)) * f (ω i)) =
      ∑ x ∈ A i, p i x * f x := by
  let a (k : ι) (x : α) := p k x * (if k = i then f x else 1)
  calc
    _ = ∑ ω ∈ Fintype.piFinset A, ∏ k, a k (ω k) := by
      refine sum_congr rfl fun ω _ => ?_
      simp only [a, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
    _ = ∏ k, ∑ x ∈ A k, a k x := (prod_univ_sum A a).symm
    _ = _ := by
      rw [prod_eq_single i]
      · simp [a]
      · intro k _ hk
        simp [a, hk, hn]
      · simp

/-- Two observables measured on distinct draws have a factored joint moment. -/
theorem expect_two (A : ι → Finset α) (p : ι → α → ℝ)
    (hn : ∀ i, ∑ x ∈ A i, p i x = 1) (i j : ι) (hne : i ≠ j) (f g : α → ℝ) :
    (∑ ω ∈ Fintype.piFinset A, (∏ k, p k (ω k)) * (f (ω i) * g (ω j))) =
      (∑ x ∈ A i, p i x * f x) * (∑ x ∈ A j, p j x * g x) := by
  let a (k : ι) (x : α) :=
    p k x * ((if k = i then f x else 1) * (if k = j then g x else 1))
  calc
    _ = ∑ ω ∈ Fintype.piFinset A, ∏ k, a k (ω k) := by
      refine sum_congr rfl fun ω _ => ?_
      simp only [a, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
    _ = ∏ k, ∑ x ∈ A k, a k x := (prod_univ_sum A a).symm
    _ = _ := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      apply congrArg₂ (· * ·)
      · simp [a, hne]
      · rw [prod_eq_single j]
        · simp [a, hne.symm]
        · intro k hk hkj
          simp [a, hkj, (mem_erase.mp hk).1, hn]
        · simp [hne.symm]

end SpareOne
