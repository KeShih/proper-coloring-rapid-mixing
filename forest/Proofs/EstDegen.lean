import Proofs.EstZeroConv

/-!
# Est: degeneracy colouring for an arbitrary loop-free edge set

`degeneracy_edge` is the edge-set-generic form of `Forest.Est.degeneracy`
(Step 1 of the zero test): for any loop-free `E : EdgeSet s.g.n`, if every
nonempty subset `T` of `S` contains a vertex whose `E`-degree inside `T` is
below its list size, then `S` can be coloured from the lists `s.g.L` with no
monochromatic `E`-edge inside `S`.

The proof is the one of `degeneracy_aux`, with `zeroEdges s` replaced by `E`
and the loop-freeness of active edges replaced by the hypothesis `hloop`.
Instantiating `E := s.hardEdges` is what `Proofs.EstPartial` needs.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- Fuelled form of `degeneracy_edge`. -/
theorem degeneracy_edge_aux (s : Estimator.Setup) (E : EdgeSet s.g.n)
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) :
    ∀ (m : ℕ) (S : Finset (Fin s.g.n)), S.card ≤ m →
      (∀ T ⊆ S, T.Nonempty → ∃ v ∈ T,
          (T.filter (adjacent E v)).card < (s.g.L v).card) →
      ∃ y : Fin s.g.n → ℕ, (∀ i ∈ S, y i ∈ s.g.L i) ∧
        ∀ e ∈ onSet E S, y e.1 ≠ y e.2 := by
  intro m
  induction m with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i hi
      exact absurd hi (by simp)
    · intro e he
      exact absurd (Finset.mem_filter.mp he).2.1 (by simp)
  | succ m ih =>
    intro S hcard hdeg
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro i hi
        exact absurd hi (by simp)
      · intro e he
        exact absurd (Finset.mem_filter.mp he).2.1 (by simp)
    · obtain ⟨v, hvS, hvdeg⟩ := hdeg S Finset.Subset.rfl hne
      have hcard' : (S.erase v).card ≤ m := by
        have h1 : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
        have h2 : 0 < S.card := Finset.card_pos.mpr hne
        omega
      have hdeg' : ∀ T ⊆ S.erase v, T.Nonempty → ∃ v ∈ T,
          (T.filter (adjacent E v)).card < (s.g.L v).card := by
        intro T hT hTne
        exact hdeg T (hT.trans (Finset.erase_subset _ _)) hTne
      obtain ⟨y', hy'mem, hy'col⟩ := ih (S.erase v) hcard' hdeg'
      -- A colour of `L v` missed by the already coloured `E`-neighbours.
      have hBcard :
          (((S.erase v).filter (adjacent E v)).image y').card
            < (s.g.L v).card := by
        calc (((S.erase v).filter (adjacent E v)).image y').card
            ≤ ((S.erase v).filter (adjacent E v)).card := Finset.card_image_le
          _ ≤ (S.filter (adjacent E v)).card := by
              refine Finset.card_le_card ?_
              intro k hk
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hk).1,
                  (Finset.mem_filter.mp hk).2⟩
          _ < (s.g.L v).card := hvdeg
      obtain ⟨c, hcL, hcB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBcard
      obtain ⟨y, hy⟩ : ∃ y : Fin s.g.n → ℕ, ∀ i, y i = if i = v then c else y' i :=
        ⟨fun i => if i = v then c else y' i, fun _ => rfl⟩
      refine ⟨y, ?_, ?_⟩
      · intro i hiS
        by_cases hiv : i = v
        · rw [hy i, if_pos hiv, hiv]
          exact hcL
        · rw [hy i, if_neg hiv]
          exact hy'mem i (Finset.mem_erase.mpr ⟨hiv, hiS⟩)
      · intro e he
        rw [hy e.1, hy e.2]
        have hmf := Finset.mem_filter.mp he
        have heE : e ∈ E := hmf.1
        have he1 : e.1 ∈ S := hmf.2.1
        have he2 : e.2 ∈ S := hmf.2.2
        have hne12 : e.1 ≠ e.2 := hloop e heE
        by_cases h1 : e.1 = v
        · by_cases h2 : e.2 = v
          · exact absurd (h1.trans h2.symm) hne12
          · rw [if_pos h1, if_neg h2]
            intro hcc
            refine hcB (Finset.mem_image.mpr ⟨e.2, ?_, hcc.symm⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, he2⟩, ?_⟩
            refine Or.inl ?_
            have hpair : ((v, e.2) : Fin s.g.n × Fin s.g.n) = e := by rw [← h1]
            exact hpair ▸ heE
        · by_cases h2 : e.2 = v
          · rw [if_neg h1, if_pos h2]
            intro hcc
            refine hcB (Finset.mem_image.mpr ⟨e.1, ?_, hcc⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, he1⟩, ?_⟩
            refine Or.inr ?_
            have hpair : ((e.1, v) : Fin s.g.n × Fin s.g.n) = e := by rw [← h2]
            exact hpair ▸ heE
          · rw [if_neg h1, if_neg h2]
            refine hy'col e ?_
            exact Finset.mem_filter.mpr
              ⟨heE, Finset.mem_erase.mpr ⟨h1, he1⟩, Finset.mem_erase.mpr ⟨h2, he2⟩⟩

/-- **Degeneracy colouring.**  A loop-free edge set whose degrees inside every
nonempty subset of `S` drop below the list sizes admits a list colouring of `S`
with no monochromatic edge inside `S`. -/
theorem degeneracy_edge (s : Estimator.Setup) (E : EdgeSet s.g.n)
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (S : Finset (Fin s.g.n))
    (hdeg : ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T,
        (T.filter (adjacent E v)).card < (s.g.L v).card) :
    ∃ y : Fin s.g.n → ℕ, (∀ i ∈ S, y i ∈ s.g.L i) ∧
      ∀ e ∈ onSet E S, y e.1 ≠ y e.2 :=
  degeneracy_edge_aux s E hloop S.card S le_rfl hdeg

/-- The hard edges are loop free, being active edges. -/
theorem hard_loopless (s : Estimator.Setup) :
    ∀ e ∈ s.hardEdges, e.1 ≠ e.2 :=
  fun _ he => ne_of_mem_activeEdges (hard_subset_active he)

end Forest.Est
