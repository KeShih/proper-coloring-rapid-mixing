import Targets.Estimator

/-!
# Est: the easy direction of the zero test

`zeroCase_imp_Z_zero`: if some failed hard-component `C` has `sumFactors C = 0`
(all its hard edges carry weight `0`), then the partition function `Z` vanishes.

This is one direction of target (1) `zero_iff`.  It is fully self contained and
needs only `g.factors` (nonnegativity of the edge activities), not the full
`g.valid` promise.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- `β` is nonnegative on every active edge, by `factors`. -/
theorem beta_nonneg_of_active {g : CountInput} (hf : g.factors)
    {e : Fin g.n × Fin g.n} (he : e ∈ g.activeEdges) : 0 ≤ g.β e.1 e.2 := by
  have hadj : g.graph.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.2
  exact (hf e.1 e.2 hadj).2.1

/-- `β` is nonnegative on every hard edge. -/
theorem beta_nonneg_of_hard {s : Estimator.Setup} (hf : s.g.factors)
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ s.hardEdges) : 0 ≤ s.g.β e.1 e.2 :=
  beta_nonneg_of_active hf (Finset.mem_filter.mp he).1

/-- A hard edge is in particular an active edge. -/
theorem hard_subset_active {s : Estimator.Setup}
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ s.hardEdges) : e ∈ s.g.activeEdges :=
  (Finset.mem_filter.mp he).1

/-- **Easy direction of the zero test.**  A failed component all of whose hard
edges vanish forces every configuration to have a monochromatic zero edge, so
`Z = 0`. -/
theorem zeroCase_imp_Z_zero {s : Estimator.Setup} (hf : s.g.factors)
    (h : s.zeroCase) : s.g.Z = 0 := by
  -- Unpack the failed component `C` and `sumFactors C = 0`.
  obtain ⟨C, hCfail, hsum⟩ := h
  simp only [Estimator.Setup.failed, Finset.mem_filter] at hCfail
  have hnonempty : ¬ (s.proper C).Nonempty := hCfail.2
  -- Every hard edge inside `C` has weight `0` (sum of nonnegatives is zero).
  have hzero : ∀ e ∈ onSet s.hardEdges C, s.g.β e.1 e.2 = 0 := by
    have hnn : ∀ e ∈ onSet s.hardEdges C, 0 ≤ s.g.β e.1 e.2 := by
      intro e he
      exact beta_nonneg_of_hard hf (Finset.mem_filter.mp he).1
    have hsum' : (∑ e ∈ onSet s.hardEdges C, s.g.β e.1 e.2) = 0 := hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum'
  -- Reduce `Z = 0` to: every configuration has edge weight `0`.
  show (∑ x ∈ Fintype.piFinset s.g.L, s.g.edgeWeight x) = 0
  refine Finset.sum_eq_zero ?_
  intro x hx
  -- Restrict `x` to `C`, padding outside with the dummy color `0`.
  set y : Fin s.g.n → ℕ := fun i => if i ∈ C then x i else 0 with hy
  -- `y` lives in the domain of `proper C`.
  have hydom : y ∈ Fintype.piFinset
      (fun i => if i ∈ C then s.g.L i else ({0} : Finset ℕ)) := by
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ C
    · simp only [hy, hi, if_true]
      exact (Fintype.mem_piFinset.mp hx) i
    · simp only [hy, hi, if_false, Finset.mem_singleton]
  -- `C` is failed, so `y` is not proper: some hard edge of `C` is monochromatic.
  have hynp : y ∉ s.proper C := fun hmem => hnonempty ⟨y, hmem⟩
  have hbad : ¬ (∀ e ∈ onSet s.hardEdges C, y e.1 ≠ y e.2) := by
    intro hpred
    exact hynp (by
      simp only [Estimator.Setup.proper, Finset.mem_filter]
      exact ⟨hydom, hpred⟩)
  push_neg at hbad
  obtain ⟨e, he, hyeq⟩ := hbad
  -- The offending edge has both endpoints in `C`.
  have hmf := Finset.mem_filter.mp he
  have he1C : e.1 ∈ C := hmf.2.1
  have he2C : e.2 ∈ C := hmf.2.2
  -- Hence `x` is monochromatic on it.
  have hxeq : x e.1 = x e.2 := by
    have h1 : y e.1 = x e.1 := by simp only [hy, he1C, if_true]
    have h2 : y e.2 = x e.2 := by simp only [hy, he2C, if_true]
    rw [← h1, ← h2]; exact hyeq
  -- It is an active edge of weight `0`, so the edge-weight product vanishes.
  have heact : e ∈ s.g.activeEdges := hard_subset_active hmf.1
  have hβ : s.g.β e.1 e.2 = 0 := hzero e he
  show (∏ e ∈ s.g.activeEdges, if x e.1 = x e.2 then s.g.β e.1 e.2 else 1) = 0
  refine Finset.prod_eq_zero heact ?_
  rw [if_pos hxeq, hβ]

end Forest.Est
