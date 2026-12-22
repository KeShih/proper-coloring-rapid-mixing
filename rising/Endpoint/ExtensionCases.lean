import Endpoint.Extensions

/-! # Deletion fibers at a positive-spare site in a three-color sector -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

noncomputable section

variable {V : Type*}

/-- Neighbors in the active vertex set of the sector. -/
abbrev sectorNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (e : V → Option ℕ) (v : V) : Finset V :=
  s.filter fun i => G.Adj v i ∧ e i = none

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ} {T : Finset ℕ}
  {e : V → Option ℕ} {v : V}

lemma localSpare_live (hv : e v = none) :
    localSpare G L s σ T e v = ((residual G L s σ v ∩ T).card : ℝ) -
      (sectorNeighbors G s e v).card := by
  rw [localSpare, if_pos hv, filter_filter]

/-- A positive-spare vertex is isolated, a leaf with at least two colors,
or a two-neighbor vertex whose list contains the entire triple. -/
theorem positive_localSpare_cases (hT : T.card = 3) (hv : e v = none)
    (hpos : 0 < localSpare G L s σ T e v) :
    sectorNeighbors G s e v = ∅ ∨
    (∃ i, sectorNeighbors G s e v = {i} ∧
      ((residual G L s σ v ∩ T).card = 2 ∨ residual G L s σ v ∩ T = T)) ∨
    (∃ i j, i ≠ j ∧ sectorNeighbors G s e v = {i, j} ∧ residual G L s σ v ∩ T = T) := by
  have hsub : residual G L s σ v ∩ T ⊆ T := inter_subset_right
  have hcard := card_le_card hsub
  rw [localSpare_live hv, sub_pos] at hpos
  have hlt : (sectorNeighbors G s e v).card < (residual G L s σ v ∩ T).card := by
    exact_mod_cast hpos
  rcases show (sectorNeighbors G s e v).card = 0 ∨
      (sectorNeighbors G s e v).card = 1 ∨ (sectorNeighbors G s e v).card = 2 by omega with
      h | h | h
  · exact Or.inl (card_eq_zero.mp h)
  · obtain ⟨i, hi⟩ := card_eq_one.mp h
    refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
    by_cases htwo : (residual G L s σ v ∩ T).card = 2
    · exact Or.inl htwo
    exact Or.inr (eq_of_subset_of_card_le hsub (by omega))
  · obtain ⟨i, j, hij, hn⟩ := card_eq_two.mp h
    exact Or.inr (Or.inr ⟨i, j, hij, hn, eq_of_subset_of_card_le hsub (by omega)⟩)

/-- Spare at least two forces isolation or a leaf with the full triple. -/
theorem large_localSpare_cases (hT : T.card = 3) (hv : e v = none)
    (htwo : 2 ≤ localSpare G L s σ T e v) :
    sectorNeighbors G s e v = ∅ ∨
      ∃ i, sectorNeighbors G s e v = {i} ∧ residual G L s σ v ∩ T = T := by
  have hsub : residual G L s σ v ∩ T ⊆ T := inter_subset_right
  have hcard := card_le_card hsub
  rw [localSpare_live hv, le_sub_iff_add_le] at htwo
  have hle : 2 + (sectorNeighbors G s e v).card ≤ (residual G L s σ v ∩ T).card := by
    exact_mod_cast htwo
  by_cases h : (sectorNeighbors G s e v).card = 0
  · exact Or.inl (card_eq_zero.mp h)
  obtain ⟨i, hi⟩ := card_eq_one.mp (show (sectorNeighbors G s e v).card = 1 by omega)
  exact Or.inr ⟨i, hi, eq_of_subset_of_card_le hsub (by omega)⟩

/-- Every neighbor retained by the sector has a color in its palette,
even when the center's color has been erased. -/
lemma sectorNeighbor_color (y : ↥(deleted G L s σ T e v)) {i : V}
    (hi : i ∈ sectorNeighbors G s e v) : y.val i ∈ T := by
  obtain ⟨x, hx⟩ := project_surjective y
  have hf : x ∈ fiber (project G L s σ T e v) y := mem_filter.mpr ⟨mem_univ _, hx⟩
  obtain ⟨_, ha, he⟩ := mem_filter.mp hi
  rw [project_fiber_val hf (G.ne_of_adj ha).symm]
  exact (live_of_key he x).2

theorem card_project_fiber_isolated (hv : e v = none) (hn : sectorNeighbors G s e v = ∅)
    (y : ↥(deleted G L s σ T e v)) :
    (fiber (project G L s σ T e v) y).card = (residual G L s σ v ∩ T).card := by
  rw [card_project_fiber hv, extensionColors]
  unfold sectorNeighbors at hn
  simp [hn]

/-- A leaf loses one color precisely when the neighbor uses a color on its list. -/
theorem card_project_fiber_leaf (hv : e v = none) {i : V}
    (hn : sectorNeighbors G s e v = {i}) (y : ↥(deleted G L s σ T e v)) :
    (fiber (project G L s σ T e v) y).card =
      if y.val i ∈ residual G L s σ v ∩ T then (residual G L s σ v ∩ T).card - 1
      else (residual G L s σ v ∩ T).card := by
  unfold sectorNeighbors at hn
  rw [card_project_fiber hv, extensionColors, hn, image_singleton, sdiff_singleton_eq_erase]
  split
  · exact card_erase_of_mem ‹_›
  · rw [erase_eq_of_notMem ‹_›]

/-- At a full-list site with two neighbors the second extension exists exactly
when the two neighbor colors agree. -/
theorem card_project_fiber_two_neighbors (hT : T.card = 3) (hv : e v = none)
    {i j : V} (hn : sectorNeighbors G s e v = {i, j}) (hfull : residual G L s σ v ∩ T = T)
    (y : ↥(deleted G L s σ T e v)) :
    (fiber (project G L s σ T e v) y).card = if y.val i = y.val j then 2 else 1 := by
  have hi : y.val i ∈ T := sectorNeighbor_color y (by simp [hn])
  have hj : y.val j ∈ T := sectorNeighbor_color y (by simp [hn])
  have hsub : ({y.val i, y.val j} : Finset ℕ) ⊆ T := insert_subset hi (singleton_subset_iff.mpr hj)
  unfold sectorNeighbors at hn
  rw [card_project_fiber hv, extensionColors, hfull, hn, image_insert, image_singleton,
    card_sdiff_of_subset hsub, hT]
  split
  · rename_i he
    simp [he]
  · rename_i he
    rw [card_pair he]

/-- The only excess over a positive local spare occurs when the spare is one
and the deletion state admits two extensions. -/
theorem card_project_fiber_cases (hT : T.card = 3) (hv : e v = none)
    (hpos : 0 < localSpare G L s σ T e v) (y : ↥(deleted G L s σ T e v)) :
    ((fiber (project G L s σ T e v) y).card : ℝ) = localSpare G L s σ T e v ∨
    localSpare G L s σ T e v = 1 ∧ (fiber (project G L s σ T e v) y).card = 2 := by
  rcases positive_localSpare_cases hT hv hpos with hn | ⟨i, hn, hsize | hfull⟩ |
      ⟨i, j, hij, hn, hfull⟩
  · left
    simp [card_project_fiber_isolated hv hn y, localSpare_live hv, hn]
  · rw [card_project_fiber_leaf hv hn y, localSpare_live hv, hn, hsize]
    split <;> norm_num
  · have hi : y.val i ∈ T := sectorNeighbor_color y (by simp [hn])
    rw [card_project_fiber_leaf hv hn y, localSpare_live hv, hn, hfull, if_pos hi, hT]
    norm_num
  · rw [card_project_fiber_two_neighbors hT hv hn hfull y, localSpare_live hv,
      hn, card_pair hij, hfull, hT]
    split <;> norm_num

theorem card_project_fiber_eq_or_add_one (hT : T.card = 3) (hv : e v = none)
    (hpos : 0 < localSpare G L s σ T e v) (y : ↥(deleted G L s σ T e v)) :
    ((fiber (project G L s σ T e v) y).card : ℝ) = localSpare G L s σ T e v ∨
    ((fiber (project G L s σ T e v) y).card : ℝ) = localSpare G L s σ T e v + 1 := by
  rcases card_project_fiber_cases hT hv hpos y with h | ⟨hs, hc⟩
  · exact Or.inl h
  · right
    norm_num [hs, hc]

theorem card_project_fiber_add_one_imp (hT : T.card = 3) (hv : e v = none)
    (hpos : 0 < localSpare G L s σ T e v) (y : ↥(deleted G L s σ T e v))
    (hextra : ((fiber (project G L s σ T e v) y).card : ℝ) =
      localSpare G L s σ T e v + 1) :
    localSpare G L s σ T e v = 1 ∧ (fiber (project G L s σ T e v) y).card = 2 := by
  exact (card_project_fiber_cases hT hv hpos y).resolve_left fun h =>
    (lt_add_one _).ne (h.symm.trans hextra)

theorem card_project_fiber_eq_of_large (hT : T.card = 3) (hv : e v = none)
    (htwo : 2 ≤ localSpare G L s σ T e v) (y : ↥(deleted G L s σ T e v)) :
    ((fiber (project G L s σ T e v) y).card : ℝ) = localSpare G L s σ T e v := by
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) htwo
  exact (card_project_fiber_cases hT hv hpos y).resolve_right fun h => by
    rw [h.1] at htwo
    norm_num at htwo

end

end Endpoint.Palette
