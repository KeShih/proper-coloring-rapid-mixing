import Proofs.EstPartial

/-!
# Est: failed components are tight, and the blank can be moved

First paragraph of Lemma 11.2 (`count:failed`).  Let `C` be a hard component
with no proper colouring (`C ∈ s.failed`).  Then:

* `hardNbr_subset_component`: a component is closed under hard adjacency, so
  the hard neighbours of `v ∈ C` all lie in `C`, indeed in `C.erase v`
  (`hardNbr_subset_erase`), hard adjacency being irreflexive;
* `proper_erase_nonempty`: a one-blank colouring exists for *every* choice of
  blank vertex `v₀ ∈ C` (the proof of `partialCount_pos` with `C.min' _`
  replaced by `v₀`);
* `blocked`: in such a colouring the blank is blocked — every colour of
  `s.g.L v` already occurs on a hard neighbour of `v` — since otherwise the
  blank could be filled in, giving a proper colouring of `C`;
* `tight_of_failed`: hence `(s.g.L v).card = hardDeg s v` for every `v ∈ C`;
* `image_hardNbr`, `injOn_hardNbr`: the neighbour colours are exactly the list
  `s.g.L v`, each occurring once;
* `exchange_blank`: swapping the blank with a hard neighbour `u` turns a
  one-blank colouring with blank `v` into one with blank `u`.

The product formula `P_C = ∏ t_i` is not proved here.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## Membership in `proper` -/

/-- Unfolded membership in `s.proper S`. -/
theorem mem_proper_iff {s : Estimator.Setup} {S : Finset (Fin s.g.n)}
    {x : Fin s.g.n → ℕ} :
    x ∈ s.proper S ↔
      (∀ i, x i ∈ if i ∈ S then s.g.L i else ({0} : Finset ℕ)) ∧
      (∀ e ∈ onSet s.hardEdges S, x e.1 ≠ x e.2) := by
  simp only [Estimator.Setup.proper, Finset.mem_filter, Fintype.mem_piFinset]

/-! ## Components are closed under hard adjacency -/

/-- Hard adjacency is irreflexive: a hard loop would be a loop in the active
edge list. -/
theorem hard_irrefl (s : Estimator.Setup) (v : Fin s.g.n) :
    ¬ adjacent s.hardEdges v v := by
  intro h
  unfold adjacent at h
  rcases h with h | h
  · exact hard_loopless s _ h rfl
  · exact hard_loopless s _ h rfl

theorem notMem_hardNbr_self (s : Estimator.Setup) (v : Fin s.g.n) :
    v ∉ hardNbr s v := fun h => hard_irrefl s v (mem_hardNbr.mp h)

/-- **A hard component is closed under hard adjacency.** -/
theorem hardNbr_subset_component (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) {v : Fin s.g.n} (hv : v ∈ C) :
    hardNbr s v ⊆ C := by
  obtain ⟨i, rfl⟩ := exists_cls_of_mem_components s hC
  intro j hj
  exact mem_cls.mpr ((mem_cls.mp hv).tail (mem_hardNbr.mp hj))

/-- The hard neighbours of `v ∈ C` lie in `C` with `v` removed. -/
theorem hardNbr_subset_erase (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) {v : Fin s.g.n} (hv : v ∈ C) :
    hardNbr s v ⊆ C.erase v := by
  intro j hj
  refine Finset.mem_erase.mpr ⟨?_, hardNbr_subset_component s hC hv hj⟩
  intro hjv
  exact notMem_hardNbr_self s v (hjv ▸ hj)

/-! ## A one-blank colouring at every vertex -/

/-- **Every choice of blank vertex works.**  For a hard component `C` and any
`v₀ ∈ C` there is a proper colouring of `C.erase v₀`. -/
theorem proper_erase_nonempty (s : Estimator.Setup) (hv : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) {v₀ : Fin s.g.n} (hv₀ : v₀ ∈ C) :
    (s.proper (C.erase v₀)).Nonempty := by
  obtain ⟨y, hymem, hycol⟩ := degeneracy_edge s s.hardEdges (hard_loopless s)
    (C.erase v₀) (exists_surplus s hv hη0 hη1 hC hv₀)
  obtain ⟨x, hx⟩ : ∃ x : Fin s.g.n → ℕ,
      ∀ i, x i = if i ∈ C.erase v₀ then y i else 0 :=
    ⟨fun i => if i ∈ C.erase v₀ then y i else 0, fun _ => rfl⟩
  refine ⟨x, ?_⟩
  simp only [Estimator.Setup.proper, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ C.erase v₀
    · rw [hx i, if_pos hi, if_pos hi]
      exact hymem i hi
    · rw [hx i, if_neg hi, if_neg hi]
      exact Finset.mem_singleton_self 0
  · intro e he
    have hmf := Finset.mem_filter.mp he
    rw [hx e.1, hx e.2, if_pos hmf.2.1, if_pos hmf.2.2]
    exact hycol e he

/-! ## The blank is blocked -/

/-- **The blank is blocked.**  In a one-blank colouring of a failed component
every colour of the blank's list already occurs on a hard neighbour. -/
theorem blocked (s : Estimator.Setup) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed)
    {v : Fin s.g.n} (hv : v ∈ C) {x : Fin s.g.n → ℕ} (hx : x ∈ s.proper (C.erase v))
    {c : ℕ} (hc : c ∈ s.g.L v) :
    ∃ j ∈ hardNbr s v, x j = c := by
  by_contra hcon0
  have hcon : ∀ j ∈ hardNbr s v, x j ≠ c := fun j hj hjc => hcon0 ⟨j, hj, hjc⟩
  obtain ⟨-, hCno⟩ := Finset.mem_filter.mp hC
  obtain ⟨hx1, hx2⟩ := mem_proper_iff.mp hx
  obtain ⟨y, hy⟩ : ∃ y : Fin s.g.n → ℕ, ∀ i, y i = if i = v then c else x i :=
    ⟨fun i => if i = v then c else x i, fun _ => rfl⟩
  refine hCno ⟨y, mem_proper_iff.mpr ⟨?_, ?_⟩⟩
  · intro i
    by_cases hiv : i = v
    · rw [hy i, if_pos hiv, hiv, if_pos hv]
      exact hc
    · rw [hy i, if_neg hiv]
      by_cases hiC : i ∈ C
      · rw [if_pos hiC]
        have h := hx1 i
        rw [if_pos (Finset.mem_erase.mpr ⟨hiv, hiC⟩)] at h
        exact h
      · rw [if_neg hiC]
        have h := hx1 i
        rw [if_neg (fun hmem => hiC (Finset.mem_of_mem_erase hmem))] at h
        exact h
  · intro e he
    have hmf := Finset.mem_filter.mp he
    have heE : e ∈ s.hardEdges := hmf.1
    have he1 : e.1 ∈ C := hmf.2.1
    have he2 : e.2 ∈ C := hmf.2.2
    have hne12 : e.1 ≠ e.2 := hard_loopless s e heE
    rw [hy e.1, hy e.2]
    by_cases h1 : e.1 = v
    · by_cases h2 : e.2 = v
      · exact absurd (h1.trans h2.symm) hne12
      · rw [if_pos h1, if_neg h2]
        have hpair : ((v, e.2) : Fin s.g.n × Fin s.g.n) = e := by rw [← h1]
        have hadj : adjacent s.hardEdges v e.2 := Or.inl (hpair ▸ heE)
        intro hcc
        exact hcon e.2 (mem_hardNbr.mpr hadj) hcc.symm
    · by_cases h2 : e.2 = v
      · rw [if_neg h1, if_pos h2]
        have hpair : ((e.1, v) : Fin s.g.n × Fin s.g.n) = e := by rw [← h2]
        have hadj : adjacent s.hardEdges v e.1 := Or.inr (hpair ▸ heE)
        intro hcc
        exact hcon e.1 (mem_hardNbr.mpr hadj) hcc
      · rw [if_neg h1, if_neg h2]
        refine hx2 e (Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩)
        · exact Finset.mem_erase.mpr ⟨h1, he1⟩
        · exact Finset.mem_erase.mpr ⟨h2, he2⟩

/-! ## Tightness -/

/-- The colours of the hard neighbours of the blank cover its list. -/
theorem list_subset_image (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ s.failed) {v : Fin s.g.n} (hv : v ∈ C) {x : Fin s.g.n → ℕ}
    (hx : x ∈ s.proper (C.erase v)) : s.g.L v ⊆ (hardNbr s v).image x := by
  intro c hc
  obtain ⟨j, hj, hjc⟩ := blocked s hC hv hx hc
  exact Finset.mem_image.mpr ⟨j, hj, hjc⟩

/-- **Every vertex of a failed component is tight.** -/
theorem tight_of_failed (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n} (hv : v ∈ C) :
    (s.g.L v).card = hardDeg s v := by
  obtain ⟨hCcomp, -⟩ := Finset.mem_filter.mp hC
  obtain ⟨x, hx⟩ := proper_erase_nonempty s hvalid hη0 hη1 hCcomp hv
  have h1 : (s.g.L v).card ≤ hardDeg s v := by
    calc (s.g.L v).card ≤ ((hardNbr s v).image x).card :=
          Finset.card_le_card (list_subset_image s hC hv hx)
      _ ≤ (hardNbr s v).card := Finset.card_image_le
      _ = hardDeg s v := (hardDeg_eq s v).symm
  have h2 := hardDeg_le_card s hvalid hη0 hη1 v
  omega

/-! ## The neighbour colours are exactly the list, each once -/

/-- **The hard neighbours of the blank carry exactly its list of colours.** -/
theorem image_hardNbr (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n}
    (hv : v ∈ C) {x : Fin s.g.n → ℕ} (hx : x ∈ s.proper (C.erase v)) :
    (hardNbr s v).image x = s.g.L v := by
  have htight := tight_of_failed s hvalid hη0 hη1 hC hv
  refine (Finset.eq_of_subset_of_card_le (list_subset_image s hC hv hx) ?_).symm
  calc ((hardNbr s v).image x).card ≤ (hardNbr s v).card := Finset.card_image_le
    _ = hardDeg s v := (hardDeg_eq s v).symm
    _ = (s.g.L v).card := htight.symm

/-- **Distinct hard neighbours of the blank carry distinct colours.** -/
theorem injOn_hardNbr (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n}
    (hv : v ∈ C) {x : Fin s.g.n → ℕ} (hx : x ∈ s.proper (C.erase v)) :
    Set.InjOn x (hardNbr s v) := by
  refine Finset.injOn_of_card_image_eq ?_
  rw [image_hardNbr s hvalid hη0 hη1 hC hv hx]
  rw [tight_of_failed s hvalid hη0 hη1 hC hv, hardDeg_eq]

/-! ## Moving the blank -/

/-- **Blank exchange.**  Swapping the blank `v` with a hard neighbour `u` turns
a one-blank colouring with blank `v` into one with blank `u`. -/
theorem exchange_blank (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n} (hv : v ∈ C)
    {x : Fin s.g.n → ℕ} (hx : x ∈ s.proper (C.erase v)) {u : Fin s.g.n} (hu : u ∈ hardNbr s v) :
    ∃ x' ∈ s.proper (C.erase u),
      x' v = x u ∧ ∀ i, i ≠ v → i ≠ u → x' i = x i := by
  obtain ⟨hCcomp, -⟩ := Finset.mem_filter.mp hC
  obtain ⟨hx1, hx2⟩ := mem_proper_iff.mp hx
  have huerase : u ∈ C.erase v := hardNbr_subset_erase s hCcomp hv hu
  have huv : u ≠ v := (Finset.mem_erase.mp huerase).1
  have huC : u ∈ C := Finset.mem_of_mem_erase huerase
  have hinj := injOn_hardNbr s hvalid hη0 hη1 hC hv hx
  have himg := image_hardNbr s hvalid hη0 hη1 hC hv hx
  have hxuL : x u ∈ s.g.L v := by
    rw [← himg]
    exact Finset.mem_image_of_mem _ hu
  obtain ⟨x', hx'⟩ : ∃ x' : Fin s.g.n → ℕ,
      ∀ i, x' i = if i = v then x u else if i = u then 0 else x i :=
    ⟨fun i => if i = v then x u else if i = u then 0 else x i, fun _ => rfl⟩
  have hx'v : x' v = x u := by rw [hx' v, if_pos rfl]
  have hx'u : x' u = 0 := by rw [hx' u, if_neg huv, if_pos rfl]
  have hx'other : ∀ i, i ≠ v → i ≠ u → x' i = x i := by
    intro i hiv hiu
    rw [hx' i, if_neg hiv, if_neg hiu]
  refine ⟨x', mem_proper_iff.mpr ⟨?_, ?_⟩, hx'v, hx'other⟩
  · -- the values lie in the lists, and vanish off `C.erase u`
    intro i
    by_cases hiv : i = v
    · have hmem : i ∈ C.erase u := by
        refine Finset.mem_erase.mpr ⟨?_, hiv ▸ hv⟩
        rw [hiv]
        exact fun h => huv h.symm
      rw [if_pos hmem, hiv, hx'v]
      exact hxuL
    · by_cases hiu : i = u
      · have hmem : i ∉ C.erase u := by
          rw [hiu]
          exact fun h => (Finset.mem_erase.mp h).1 rfl
        rw [if_neg hmem, hiu, hx'u]
        exact Finset.mem_singleton_self 0
      · rw [hx'other i hiv hiu]
        by_cases hiC : i ∈ C
        · have hmem : i ∈ C.erase u := Finset.mem_erase.mpr ⟨hiu, hiC⟩
          rw [if_pos hmem]
          have h := hx1 i
          rw [if_pos (Finset.mem_erase.mpr ⟨hiv, hiC⟩)] at h
          exact h
        · have hmem : i ∉ C.erase u := fun h => hiC (Finset.mem_of_mem_erase h)
          rw [if_neg hmem]
          have h := hx1 i
          rw [if_neg (fun hm => hiC (Finset.mem_of_mem_erase hm))] at h
          exact h
  · -- no monochromatic hard edge inside `C.erase u`
    intro e he
    have hmf := Finset.mem_filter.mp he
    have heE : e ∈ s.hardEdges := hmf.1
    have he1 : e.1 ∈ C.erase u := hmf.2.1
    have he2 : e.2 ∈ C.erase u := hmf.2.2
    have h1u : e.1 ≠ u := (Finset.mem_erase.mp he1).1
    have h2u : e.2 ≠ u := (Finset.mem_erase.mp he2).1
    have h1C : e.1 ∈ C := Finset.mem_of_mem_erase he1
    have h2C : e.2 ∈ C := Finset.mem_of_mem_erase he2
    have hne12 : e.1 ≠ e.2 := hard_loopless s e heE
    by_cases h1 : e.1 = v
    · by_cases h2 : e.2 = v
      · exact absurd (h1.trans h2.symm) hne12
      · -- `e.2` is a hard neighbour of `v` other than `u`
        have hpair : ((v, e.2) : Fin s.g.n × Fin s.g.n) = e := by rw [← h1]
        have hadj : adjacent s.hardEdges v e.2 := Or.inl (hpair ▸ heE)
        have h2H : e.2 ∈ hardNbr s v := mem_hardNbr.mpr hadj
        rw [h1, hx'v, hx'other e.2 h2 h2u]
        intro hcc
        exact h2u (hinj hu h2H hcc).symm
    · by_cases h2 : e.2 = v
      · have hpair : ((e.1, v) : Fin s.g.n × Fin s.g.n) = e := by rw [← h2]
        have hadj : adjacent s.hardEdges v e.1 := Or.inr (hpair ▸ heE)
        have h1H : e.1 ∈ hardNbr s v := mem_hardNbr.mpr hadj
        rw [h2, hx'v, hx'other e.1 h1 h1u]
        intro hcc
        exact h1u (hinj hu h1H hcc.symm).symm
      · rw [hx'other e.1 h1 h1u, hx'other e.2 h2 h2u]
        refine hx2 e (Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩)
        · exact Finset.mem_erase.mpr ⟨h1, h1C⟩
        · exact Finset.mem_erase.mpr ⟨h2, h2C⟩

/-! ## Corollary -/

/-- **A blocked one-blank colouring at every vertex of a failed component.** -/
theorem exists_blank_at (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n} (hv : v ∈ C) :
    ∃ x ∈ s.proper (C.erase v), (hardNbr s v).image x = s.g.L v ∧ Set.InjOn x (hardNbr s v) := by
  obtain ⟨hCcomp, -⟩ := Finset.mem_filter.mp hC
  obtain ⟨x, hx⟩ := proper_erase_nonempty s hvalid hη0 hη1 hCcomp hv
  exact ⟨x, hx, image_hardNbr s hvalid hη0 hη1 hC hv hx,
    injOn_hardNbr s hvalid hη0 hη1 hC hv hx⟩

end Forest.Est
