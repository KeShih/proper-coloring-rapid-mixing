import Endpoint.DeletionEnergy
import Endpoint.Leaf

/-! # Change in the spare of an active tree after deleting a full-list leaf -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Palette.LeafEnergy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ}
  {v i : V} {a b : ℕ} {d : Finset V} {x : ↥(pinned G L s σ)}

/-- The two extensions contribute opposite corrections at a surviving neighbor. -/
def correction (G : SimpleGraph V) [DecidableRel G.Adj] (_s : Finset V)
    (_e : V → Option ℕ) (v : V) (p : Finset ℕ) (D : Finset V) (x : V → ℕ) : ℝ :=
  ∑ _i ∈ D.filter (G.Adj v), if x v ∈ p then 1 else (-1 : ℝ)

lemma child_residual (hs : v ∈ s) (hi : i ≠ v) (c : ℕ) :
    residual (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c) i =
      residual G L s σ i := by
  have h : (G.deleteIncidenceSet v).neighborFinset i \ s.erase v = G.neighborFinset i \ s := by
    ext j
    by_cases hj : j = v
    · simp [hj, hs, SimpleGraph.deleteIncidenceSet_adj]
    · simp [hj, hi, SimpleGraph.deleteIncidenceSet_adj]
  unfold Pinning.residual
  rw [h]
  congr 1
  exact image_congr fun j hj => Function.update_of_ne
    (show j ≠ v by rintro rfl; exact (mem_sdiff.mp hj).2 hs) _ _

omit [Fintype V] in
lemma child_neighbors (hi : i ≠ v) (c : ℕ) :
    sectorNeighbors (G.deleteIncidenceSet v) (s.erase v) (Function.update e v (some c)) i =
      (sectorNeighbors G s e i).erase v := by
  ext j
  by_cases hj : j = v
  · simp [hj, sectorNeighbors]
  · simp [sectorNeighbors, hj, hi, SimpleGraph.deleteIncidenceSet_adj]

lemma child_spare (hs : v ∈ s) (hv : e v = none) (hi : i ≠ v) (he : e i = none) (c : ℕ) :
    localSpare G L s σ T e i =
      localSpare (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c)
        T (Function.update e v (some c)) i - (if G.Adj v i then 1 else 0) := by
  have he' : Function.update e v (some c) i = none := by simp [hi, he]
  rw [localSpare_live he, localSpare_live he', child_residual hs hi, child_neighbors hi]
  by_cases h : G.Adj v i
  · have hm : v ∈ sectorNeighbors G s e i := mem_filter.mpr ⟨hs,h.symm,hv⟩
    rw [if_pos h, card_erase_of_mem hm, Nat.cast_sub (card_pos.mpr ⟨v,hm⟩), Nat.cast_one]
    ring
  · have hm : v ∉ sectorNeighbors G s e i := fun hm => h (mem_filter.mp hm).2.1.symm
    rw [if_neg h, erase_eq_of_notMem hm, sub_zero]

private lemma leaf_units (hv : e v = none) (hT : T.card = 3)
    (hc : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (hi : i ∈ sectorNeighbors G s e v) :
    localSpare G L s σ T e v = 2 ∧ sectorNeighbors G s e v = {i} := by
  rcases hc with hc | ⟨hl, ht⟩
  · simp [hc] at hi
  have hs : (sectorNeighbors G s e v).card ≤ 1 := by
    simpa only [Leaf.Thin, filter_filter, sectorNeighbors] using ht
  have he : sectorNeighbors G s e v = {i} := by
    exact Subset.antisymm (fun j hj => mem_singleton.mpr (card_le_one.mp hs j hj i hi))
      (singleton_subset_iff.mpr hi)
  refine ⟨?_, he⟩
  rw [localSpare_live hv, inter_eq_right.mpr hl, he, hT]
  norm_num

private lemma attached (hv : e v = none) (hT : T.card = 3)
    (hc : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (hx : extKey s T x.val = e) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (hd : Cube.Active G L s x.val a b d) (hn : (d.erase v).Nonempty) (hvd : v ∈ d) :
    localSpare G L s σ T e v = 2 ∧
    ((d.erase v).filter (G.Adj v)).card = 1 ∧ x.val v ∈ ({a,b} : Finset ℕ) := by
  have ht : (G.induce (↑(insert v (d.erase v)) : Set V)).IsTree := by
    rw [insert_erase hvd]
    exact hd.2.1
  obtain ⟨j, hj, hvj⟩ := Leaf.has_neighbor (G := G) (notMem_erase _ _) hn ht
  have hs : (d.erase v).filter (G.Adj v) ⊆ sectorNeighbors G s e v := by
    intro k hk
    obtain ⟨hk,hvk⟩ := mem_filter.mp hk
    have hkd := (mem_erase.mp hk).2
    exact mem_filter.mpr ⟨hd.1 hkd,hvk,Isolated.free_of_active (x := x) hx hp hd k hkd⟩
  have hj' : j ∈ (d.erase v).filter (G.Adj v) := mem_filter.mpr ⟨hj,hvj⟩
  obtain ⟨hsp, he⟩ := leaf_units hv hT hc (hs hj')
  rw [he] at hs
  rw [Subset.antisymm hs (singleton_subset_iff.mpr hj'), card_singleton]
  exact ⟨hsp, rfl, by simpa using (hd.2.2.1 v hvd).1⟩

/-- The parent spare on an active component differs from the spare of
its surviving tree by the signed contribution of its leaf neighbor. -/
theorem charge_eq (hv : e v = none) (hT : T.card = 3)
    (hc : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (c : ℕ) (hx : extKey s T x.val = e) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (hd : Cube.Active G L s x.val a b d) (hn : (d.erase v).Nonempty) :
    (∑ i ∈ d, localSpare G L s σ T e i) =
      (∑ i ∈ d.erase v, localSpare (G.deleteIncidenceSet v) L (s.erase v)
        (Function.update σ v c) T (Function.update e v (some c)) i) +
      correction G s e v {a,b} (d.erase v) x.val := by
  let r := localSpare (G.deleteIncidenceSet v) L (s.erase v)
    (Function.update σ v c) T (Function.update e v (some c))
  have hs := (live_of_key hv (⟨x,mem_sector.mpr hx⟩ : ↥(sector G L s σ T e))).1
  have hsum :
      (∑ i ∈ d.erase v, localSpare G L s σ T e i) =
        (∑ i ∈ d.erase v, r i) - (((d.erase v).filter (G.Adj v)).card : ℝ) := by
    have hi (i : V) (h : i ∈ d.erase v) : localSpare G L s σ T e i =
        r i - (if G.Adj v i then 1 else 0) := by
      obtain ⟨hi,hd'⟩ := mem_erase.mp h
      exact child_spare hs hv hi (Isolated.free_of_active (x := x) hx hp hd _ hd') c
    rw [sum_congr rfl hi, sum_sub_distrib, ← sum_filter]
    simp
  unfold correction
  rw [sum_const, nsmul_eq_mul]
  by_cases h : v ∈ d
  · obtain ⟨hs, hh, hp'⟩ := attached (x := x) hv hT hc hx hp hd hn h
    rw [← sum_erase_add _ _ h, hsum, hs, hh, if_pos hp', Nat.cast_one]
    change _ = (∑ i ∈ d.erase v, r i) + _
    ring
  · have he : (∑ i ∈ d, localSpare G L s σ T e i) =
        ∑ i ∈ d.erase v, localSpare G L s σ T e i := by rw [erase_eq_of_notMem h]
    rw [he, hsum]
    by_cases hp' : x.val v ∈ ({a,b} : Finset ℕ)
    · have he' : (d.erase v).filter (G.Adj v) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
        obtain ⟨hi,hvi⟩ := mem_filter.mp hi
        exact h (hd.2.2.2 _ (mem_erase.mp hi).2 _ hvi.symm (by simpa using hp'))
      simp [he', r]
    · rw [if_neg hp']
      change _ = (∑ i ∈ d.erase v, r i) + _
      ring

end

end Endpoint.Palette.LeafEnergy
