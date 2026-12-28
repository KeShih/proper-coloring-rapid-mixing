import Proofs.EstSeparate

/-!
# Est: the remainder is colorable on its hard edges

Lemma 11.3 restores blanks "using the walk on `F[U]`, colorable by restriction".  Every hard
component inside the remainder passed the test, so it has a proper list coloring; gluing one
coloring per component gives a proper coloring of `F[R]`, hence of `F[U]` for every `U ⊆ R`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- **`F[R]` has a proper list coloring.** -/
theorem remainder_colorable (s : Estimator.Setup) :
    ∃ y : Fin s.g.n → ℕ, (∀ v ∈ s.remainder, y v ∈ s.g.L v) ∧
      ∀ e ∈ onSet s.hardEdges s.remainder, y e.1 ≠ y e.2 := by
  have key : ∀ D : Finset (Fin s.g.n), ∃ y : Fin s.g.n → ℕ,
      (s.proper D).Nonempty → y ∈ s.proper D := by
    intro D
    by_cases hD : (s.proper D).Nonempty
    · obtain ⟨y, hy⟩ := hD
      exact ⟨y, fun _ => hy⟩
    · exact ⟨fun _ => 0, fun h => absurd h hD⟩
  choose w hw using key
  have hgood : ∀ v ∈ s.remainder, w (cls s v) ∈ s.proper (cls s v) := by
    intro v hv
    refine hw _ ?_
    by_contra hne
    have hfail : cls s v ∈ s.failed :=
      Finset.mem_filter.mpr ⟨cls_mem_components s v, hne⟩
    exact (sep_mem_remainder s v).mp hv _ hfail (mem_cls_self s v)
  refine ⟨fun i => w (cls s i) i, fun v hv => ?_, fun e he => ?_⟩
  · have h := (mem_proper_iff.mp (hgood v hv)).1 v
    rwa [if_pos (mem_cls_self s v)] at h
  · obtain ⟨heH, h1, -⟩ := (pf_mem_onSet _ _ e).mp he
    have hadj : adjacent s.hardEdges e.1 e.2 := Or.inl heH
    have hcl : cls s e.1 = cls s e.2 :=
      cls_eq_of_reach s (Relation.ReflTransGen.single hadj)
    have hm1 : e.1 ∈ cls s e.1 := mem_cls_self s e.1
    have hm2 : e.2 ∈ cls s e.1 := by
      rw [hcl]
      exact mem_cls_self s e.2
    have hmem : e ∈ onSet s.hardEdges (cls s e.1) :=
      (pf_mem_onSet _ _ e).mpr ⟨heH, hm1, hm2⟩
    have hne := (mem_proper_iff.mp (hgood e.1 h1)).2 e hmem
    dsimp only
    rw [← hcl]
    exact hne

/-- Restriction to any `U ⊆ R`. -/
theorem colorable_of_subset_remainder (s : Estimator.Setup) {U : Finset (Fin s.g.n)}
    (hU : U ⊆ s.remainder) :
    ∃ y : Fin s.g.n → ℕ, (∀ v ∈ U, y v ∈ s.g.L v) ∧ ∀ e ∈ onSet s.hardEdges U, y e.1 ≠ y e.2 := by
  obtain ⟨y, hyL, hyP⟩ := remainder_colorable s
  refine ⟨y, fun v hv => hyL v (hU hv), fun e he => hyP e ?_⟩
  obtain ⟨h0, h1, h2⟩ := (pf_mem_onSet _ _ e).mp he
  exact (pf_mem_onSet _ _ e).mpr ⟨h0, hU h1, hU h2⟩

end Forest.Est
