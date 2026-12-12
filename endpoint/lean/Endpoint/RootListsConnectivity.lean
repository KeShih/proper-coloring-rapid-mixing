import Endpoint.Tree

/-! # Connectivity in the presence of forced colours

Two legal colourings can disagree only at sites admitting at least two
colours. The recolouring argument uses spare colours just on this set.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Pinning

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {s : Finset V} {σ x y : V → C}

private lemma root_avoid (x : V → C) (hx : x ∈ pinned G L s σ) (c : C)
    (B : Finset V) (hB : B ⊆ s) (hL : ∀ i ∈ B, G.degree i + 2 ≤ (L i).card) :
    ∃ z ∈ pinned G L s σ, (∀ i ∈ B, z i ≠ c) ∧ ∀ i ∉ B, z i = x i := by
  induction B using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp, by simp⟩
  | @insert i B hi ih =>
    have his := hB (mem_insert_self i B)
    obtain ⟨z, hz, ha, he⟩ := ih (subset_trans (subset_insert _ _) hB)
      (fun j hj => hL j (mem_insert_of_mem hj))
    have hb : ((avail G L z i).erase c).Nonempty := by
      have h := availCard_ge_sub_degree G L z i
      unfold availCard at h
      have hcard := hL i (mem_insert_self i B)
      have hpred : (avail G L z i).card - 1 ≤ ((avail G L z i).erase c).card :=
        pred_card_le_card_erase
      exact card_pos.mp (by omega)
    obtain ⟨b, hbc, hav⟩ := show ∃ b, b ≠ c ∧ b ∈ avail G L z i from
      hb.imp fun _ h => mem_erase.mp h
    refine ⟨recolor z i b, mem_filter.mpr ⟨recolor_mem_Ω (mem_filter.mp hz).1 hav, ?_⟩,
      ?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := by rintro rfl; exact hj his
      simpa [recolor, hji] using (mem_filter.mp hz).2 j hj
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [recolor] using hbc
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        simpa [recolor, hji] using ha j hj
    · intro j hj
      simp only [mem_insert, not_or] at hj
      simpa [recolor, hj.1] using he j hj.2

/-- Tree inversions connect each fibre when all non-forced sites have
two spare colours. The pinned set may include sites with singleton lists. -/
theorem constant_on_pinned_root
    (hL : ∀ i, (L i).card ≤ 1 ∨ G.degree i + 2 ≤ (L i).card)
    (f : (V → C) → ℝ)
    (hf : ∀ e ∈ inversions G L s σ, f e.1 = f e.2)
    (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ) : f x = f y := by
  suffices H : ∀ B ⊆ s, (∀ i ∈ B, G.degree i + 2 ≤ (L i).card) →
      ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ,
        (∀ j ∉ B, x j = y j) → f x = f y by
    refine H (changed s x y) (filter_subset _ _) ?_ x hx y hy ?_
    · intro i hi
      exact (hL i).resolve_left fun h => (mem_filter.mp hi).2 (card_le_one.mp h
        _ (((mem_Ω_iff ..).mp (mem_filter.mp hx).1).1 i)
        _ (((mem_Ω_iff ..).mp (mem_filter.mp hy).1).1 i))
    · intro j hj
      by_cases hjs : j ∈ s
      · exact by_contra fun hne => hj (mem_filter.mpr ⟨hjs, hne⟩)
      · exact ((mem_filter.mp hx).2 j hjs).trans ((mem_filter.mp hy).2 j hjs).symm
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ _ x _ y _ he
    exact congrArg f (funext fun j => he j (notMem_empty _))
  | @insert i B hi ih =>
    intro hB hsize x hx y hy he
    have hBs := subset_trans (subset_insert i B) hB
    have hsize' := fun j (hj : j ∈ B) => hsize j (mem_insert_of_mem hj)
    obtain ⟨z, hz, ha, hz'⟩ := root_avoid x hx (y i) B hBs hsize'
    have hav : y i ∈ avail G L z i := by
      obtain ⟨hl, hp⟩ := (mem_Ω_iff ..).mp (mem_filter.mp hy).1
      refine mem_filter.mpr ⟨hl i, fun j hij => ?_⟩
      by_cases hj : j ∈ B
      · exact ha j hj
      · have hji := (G.ne_of_adj hij).symm
        rw [hz' j hj, he j (by simp [hj, hji])]
        exact (hp _ _ hij).symm
    let w := recolor z i (y i)
    have his := hB (mem_insert_self i B)
    have hw : w ∈ pinned G L s σ := by
      refine mem_filter.mpr ⟨recolor_mem_Ω (mem_filter.mp hz).1 hav, fun j hj => ?_⟩
      have hji : j ≠ i := by rintro rfl; exact hj his
      simpa [w, recolor, hji] using (mem_filter.mp hz).2 j hj
    refine (ih hBs hsize' x hx z hz (fun j hj => (hz' j hj).symm)).trans
      (Eq.trans (b := f w) ?_ (ih hBs hsize' w hw y hy ?_))
    · by_cases h : z i = y i
      · simp [w, recolor, ← h]
      · have hd : changed s z w = {i} := by
          ext j
          by_cases hji : j = i <;> simp [changed, w, recolor, hji, h, his]
        apply hf (z, w)
        refine mem_inversions.mpr ⟨⟨hz, hw⟩, ?_⟩
        unfold TreeFlip
        rw [hd]
        constructor
        · rw [coe_singleton]
          exact SimpleGraph.IsTree.of_subsingleton
        · simp
    · intro j hj
      by_cases hji : j = i
      · simp [hji, w, recolor]
      · simp [w, recolor, hji, hz' j hj, he j (by simp [hji, hj])]

end Endpoint.Pinning
