import Endpoint.Hamming

/-! # Changes in available colors on disjoint islands

The estimates use only the graph and the two assignments. The assignments
need not be proper, and the disjoint islands need not cover the graph.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.PaletteFloor

noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq C]

/-- Number of sites with different colors in the two assignments. -/
def changedCount (x y : V → C) : ℝ := ((univ.filter fun i => x i ≠ y i).card : ℝ)

theorem changedCount_eq_ham (x y : V → C) : changedCount x y = ham x y := by
  unfold changedCount ham dis
  rw [← sum_boole]
  simp

theorem changedCount_nonneg (x y : V → C) : 0 ≤ changedCount x y :=
  Nat.cast_nonneg _

variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)

/-- Sum of available color counts, normalized by the size of the palette. -/
def islandMean (Y : Finset V) (x : V → C) : ℝ :=
  (∑ v ∈ Y, (availCard G (fun _ => P) x v : ℝ)) / P.card

private theorem availCard_sub (x y : V → C) (v : V) :
    (availCard G (fun _ => P) x v : ℝ) - availCard G (fun _ => P) y v ≤
      badNbr G x y v := by
  refine le_trans ?_ (avail_sdiff_le G (fun _ => P) x y v)
  rw [sub_le_iff_le_add]
  unfold availCard
  exact_mod_cast card_le_card_sdiff_add_card

/-- The local estimate counts only disagreements adjacent to the site. -/
theorem availCard_change_local (x y : V → C) (v : V) :
    |(availCard G (fun _ => P) x v : ℝ) - availCard G (fun _ => P) y v| ≤
      badNbr G x y v := by
  refine abs_sub_le_iff.mpr ⟨availCard_sub G P x y v, ?_⟩
  rw [badNbr_comm]
  exact availCard_sub G P y x v

theorem availCard_change (x y : V → C) (v : V) :
    |(availCard G (fun _ => P) x v : ℝ) - availCard G (fun _ => P) y v| ≤
      changedCount x y := by
  rw [changedCount_eq_ham]
  exact (availCard_change_local G P x y v).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => dis_nonneg _ _ i)

/-- Disjointness prevents double-counting vertices, and each changed color
contributes to at most one palette per neighbor. -/
theorem sum_islandMean_change [DecidableEq V] [Fintype I] (Y : I → Finset V)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hq : 0 < P.card) (hdeg : ∀ v, G.degree v ≤ P.card) (x y : V → C) :
    ∑ i, |islandMean G P (Y i) x - islandMean G P (Y i) y| ≤ changedCount x y := by
  have hq' : (0 : ℝ) < P.card := by exact_mod_cast hq
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint Y := fun _ _ _ _ h => hY h
  simp only [islandMean, ← sub_div, abs_div, abs_of_pos hq', ← sum_div, ← sum_sub_distrib]
  rw [div_le_iff₀ hq', mul_comm, changedCount_eq_ham]
  calc
    _ ≤ ∑ i, ∑ v ∈ Y i, badNbr G x y v :=
      sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun v _ => availCard_change_local G P x y v)
    _ ≤ ∑ v, badNbr G x y v := by
      rw [← sum_biUnion hd]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
        badNbr_nonneg G x y v
    _ ≤ _ := sum_badNbr G x y P.card (fun i => by exact_mod_cast hdeg i)

end

end Endpoint.PaletteFloor
