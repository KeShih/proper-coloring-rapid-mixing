import Proofs.EstDegen

/-!
# Est: every hard component has a positive partial count

`partialCount_pos`: for a hard component `C` the set `proper (C.erase (C.min' _))`
is nonempty, so `partialCount C > 0`.  Deleting one vertex of a connected hard
component leaves a graph that is degenerate against the lists `s.g.L`:

* the promise `valid` bounds the hard degree by the list size
  (`hardDeg_le_card`), because every hard edge contributes more than `1 - θ` to
  the effective degree and `hardDeg v * θ < 1`;
* a nonempty `T ⊆ C.erase v₀` cannot be closed under hard adjacency, since
  `C` is one reachability class and `v₀ ∉ T`; the escaping neighbour removes
  one from the degree inside `T`, which therefore drops below the list size.

`Proofs.EstDegen.degeneracy_edge` then produces the colouring, and
`partialCount_pos_of_failed` specializes to the failed components.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## Hard degrees -/

/-- The hard neighbours of `v` in the whole graph. -/
def hardNbr (s : Estimator.Setup) (v : Fin s.g.n) : Finset (Fin s.g.n) :=
  Finset.univ.filter (adjacent s.hardEdges v)

/-- The hard degree of `v`. -/
def hardDeg (s : Estimator.Setup) (v : Fin s.g.n) : ℕ := (hardNbr s v).card

theorem hardDeg_eq (s : Estimator.Setup) (v : Fin s.g.n) :
    hardDeg s v = (hardNbr s v).card := rfl

theorem mem_hardNbr {s : Estimator.Setup} {v j : Fin s.g.n} :
    j ∈ hardNbr s v ↔ adjacent s.hardEdges v j := by
  simp only [hardNbr, Finset.mem_filter, Finset.mem_univ, true_and]

theorem hardNbr_subset_nbr (s : Estimator.Setup) (v : Fin s.g.n) :
    hardNbr s v ⊆ nbr s.g.graph v := by
  intro j hj
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, adj_of_hard_adj s (mem_hardNbr.mp hj)⟩

/-- `θ` is small enough that the whole hard degree still has `hardDeg * θ < 1`. -/
theorem hardDeg_theta_lt_one (s : Estimator.Setup) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (v : Fin s.g.n) : (hardDeg s v : ℚ) * s.θ < 1 := by
  have hnat : hardDeg s v ≤ s.g.n := by
    rw [hardDeg_eq]
    have h := Finset.card_le_univ (hardNbr s v)
    rwa [Fintype.card_fin] at h
  have hn : (hardDeg s v : ℚ) ≤ (s.g.n : ℚ) := by exact_mod_cast hnat
  have hθ0 : 0 < s.θ := theta_pos s hη0
  have hnn : (0 : ℚ) ≤ (s.g.n : ℚ) := by positivity
  have hmm : (0 : ℚ) ≤ (s.g.activeEdges.card : ℚ) := by positivity
  have hnθ : (s.g.n : ℚ) * s.θ < 1 := by
    unfold Estimator.Setup.θ
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    nlinarith [mul_le_of_le_one_right hnn hη1.le, mul_nonneg hnn hmm]
  calc (hardDeg s v : ℚ) * s.θ ≤ (s.g.n : ℚ) * s.θ :=
        mul_le_mul_of_nonneg_right hn hθ0.le
    _ < 1 := hnθ

/-- **The promise beats the hard degree.** -/
theorem hardDeg_le_card (s : Estimator.Setup) (hv : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (v : Fin s.g.n) : hardDeg s v ≤ (s.g.L v).card := by
  have hsd := Finset.sum_sdiff (f := fun k => (1 : ℚ) - s.g.β v k)
    (hardNbr_subset_nbr s v)
  have hrest : 0 ≤ ∑ k ∈ nbr s.g.graph v \ hardNbr s v, ((1 : ℚ) - s.g.β v k) := by
    refine Finset.sum_nonneg ?_
    intro k hk
    have hknbr : k ∈ nbr s.g.graph v := (Finset.mem_sdiff.mp hk).1
    have hadj : s.g.graph.Adj v k := (Finset.mem_filter.mp hknbr).2
    have := (hv.1 v k hadj).2.2
    linarith
  have hlow : (hardDeg s v : ℚ) * (1 - s.θ)
      ≤ ∑ k ∈ hardNbr s v, ((1 : ℚ) - s.g.β v k) := by
    have hstep : (∑ _k ∈ hardNbr s v, ((1 : ℚ) - s.θ))
        ≤ ∑ k ∈ hardNbr s v, ((1 : ℚ) - s.g.β v k) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have := beta_lt_theta_of_hard_adj s hv.1 (mem_hardNbr.mp hk)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hstep
    rw [hardDeg_eq]
    exact hstep
  have hle := hv.2 v
  rw [effective_eq] at hle
  have hθ := hardDeg_theta_lt_one s hη0 hη1 v
  have hexp : (hardDeg s v : ℚ) * (1 - s.θ)
      = (hardDeg s v : ℚ) - (hardDeg s v : ℚ) * s.θ := by ring
  have hkey : (hardDeg s v : ℚ) < ((s.g.L v).card : ℚ) + 1 := by linarith
  have : hardDeg s v < (s.g.L v).card + 1 := by exact_mod_cast hkey
  omega

/-! ## Connectivity gives a surplus vertex -/

/-- Removing one vertex of a hard component makes the hard graph degenerate
against the lists: every nonempty subset has a vertex whose hard degree inside
the subset is below its list size. -/
theorem exists_surplus (s : Estimator.Setup) (hv : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) {v₀ : Fin s.g.n} (hv₀ : v₀ ∈ C) :
    ∀ T ⊆ C.erase v₀, T.Nonempty → ∃ v ∈ T,
      (T.filter (adjacent s.hardEdges v)).card < (s.g.L v).card := by
  intro T hT hTne
  by_contra hcon
  push_neg at hcon
  -- With no surplus vertex, `T` would be closed under hard adjacency.
  have hclosed : ∀ v ∈ T, ∀ j, adjacent s.hardEdges v j → j ∈ T := by
    intro v hvT j hj
    by_contra hjT
    have hjH : j ∈ hardNbr s v := mem_hardNbr.mpr hj
    have hsub : T.filter (adjacent s.hardEdges v) ⊆ (hardNbr s v).erase j := by
      intro k hk
      have hk1 : k ∈ T := (Finset.mem_filter.mp hk).1
      have hk2 : adjacent s.hardEdges v k := (Finset.mem_filter.mp hk).2
      refine Finset.mem_erase.mpr ⟨?_, mem_hardNbr.mpr hk2⟩
      intro hkj
      exact hjT (hkj ▸ hk1)
    have h1 := Finset.card_le_card hsub
    have h2 : ((hardNbr s v).erase j).card = hardDeg s v - 1 := by
      rw [hardDeg_eq]
      exact Finset.card_erase_of_mem hjH
    have h3 : 0 < hardDeg s v := by
      rw [hardDeg_eq]
      exact Finset.card_pos.mpr ⟨j, hjH⟩
    have h4 := hardDeg_le_card s hv hη0 hη1 v
    have h5 := hcon v hvT
    omega
  -- But then `T` swallows the whole component, including `v₀`.
  obtain ⟨a, haT⟩ := hTne
  have haC : a ∈ C := Finset.mem_of_mem_erase (hT haT)
  obtain ⟨i, rfl⟩ := exists_cls_of_mem_components s hC
  have hiT : i ∈ T :=
    reach_closed s T hclosed haT (reach_symm s (mem_cls.mp haC))
  have hv₀T : v₀ ∈ T := reach_closed s T hclosed hiT (mem_cls.mp hv₀)
  exact (Finset.mem_erase.mp (hT hv₀T)).1 rfl

/-! ## Positive partial counts -/

/-- **Every hard component has a positive partial count.** -/
theorem partialCount_pos (s : Estimator.Setup) (hv : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) : 0 < s.partialCount C := by
  unfold Estimator.Setup.partialCount
  by_cases h : C.Nonempty
  · rw [dif_pos h]
    refine Finset.card_pos.mpr ?_
    obtain ⟨y, hymem, hycol⟩ := degeneracy_edge s s.hardEdges (hard_loopless s)
      (C.erase (C.min' h)) (exists_surplus s hv hη0 hη1 hC (C.min'_mem h))
    obtain ⟨x, hx⟩ : ∃ x : Fin s.g.n → ℕ,
        ∀ i, x i = if i ∈ C.erase (C.min' h) then y i else 0 :=
      ⟨fun i => if i ∈ C.erase (C.min' h) then y i else 0, fun _ => rfl⟩
    refine ⟨x, ?_⟩
    simp only [Estimator.Setup.proper, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ C.erase (C.min' h)
      · rw [hx i, if_pos hi, if_pos hi]
        exact hymem i hi
      · rw [hx i, if_neg hi, if_neg hi]
        exact Finset.mem_singleton_self 0
    · intro e he
      have hmf := Finset.mem_filter.mp he
      rw [hx e.1, hx e.2, if_pos hmf.2.1, if_pos hmf.2.2]
      exact hycol e he
  · rw [dif_neg h]
    exact Nat.one_pos

/-- **Every failed component has a positive partial count.** -/
theorem partialCount_pos_of_failed (s : Estimator.Setup) (hv : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) : ∀ C ∈ s.failed, 0 < s.partialCount C := by
  intro C hC
  exact partialCount_pos s hv hη0 hη1 (Finset.mem_filter.mp hC).1

end Forest.Est
