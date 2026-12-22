import ColoringFiveQuarters.Defs

/-! # Defective neighbors and singleton colors in a dense graph

An off-list color or a color represented twice in a neighborhood uses up
at most two neighbors per available color. Counting the same incidences
from their other endpoint controls the number of rows whose color is
repeated or forbidden on at least half of the board.
-/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.Link

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

noncomputable section

/-- Neighbors that do not represent a unique listed color. -/
def defects (N : Finset V) (L : Finset C) (x : V → C) : Finset V :=
  N.filter fun w => x w ∉ L ∨ ∃ u ∈ N, u ≠ w ∧ x u = x w

/-- A singleton whose color is allowed on more than half of the rows. -/
def usable (L : V → Finset C) (x : V → C) (w : V) : Prop :=
  (∀ u, x u = x w → u = w) ∧
    2 * (univ.filter fun u => x w ∉ L u).card < Fintype.card V

def exceptional (L : V → Finset C) (x : V → C) : Finset V :=
  univ.filter fun w => ¬ usable L x w

private lemma defect_fiber (N : Finset V) (L : Finset C) (x : V → C) (c : C) :
    ((defects N L x).filter fun w => x w = c).card + 2 * (if c ∈ L then 1 else 0) ≤
      2 * (N.filter fun w => x w = c).card +
      2 * (if c ∈ L ∧ ∀ w ∈ N, x w ≠ c then 1 else 0) := by
  have hsub : (defects N L x).filter (fun w => x w = c) ⊆ N.filter (fun w => x w = c) :=
    fun w hw => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1, (mem_filter.mp hw).2⟩
  have hle := card_le_card hsub
  by_cases hL : c ∈ L
  · rw [if_pos hL]
    by_cases hfree : ∀ w ∈ N, x w ≠ c
    · rw [if_pos ⟨hL, hfree⟩]
      omega
    push Not at hfree
    obtain ⟨w, hw, hwc⟩ := hfree
    have hpos := card_pos.mpr (show (N.filter fun u => x u = c).Nonempty from
      ⟨w, mem_filter.mpr ⟨hw, hwc⟩⟩)
    by_cases hsmall : (N.filter fun u => x u = c).card ≤ 1
    · have hempty : (defects N L x).filter (fun w => x w = c) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hz', hzc⟩ := mem_filter.mp hz
        obtain ⟨hzn, hbad⟩ := mem_filter.mp hz'
        rcases hbad with hbad | ⟨u, hu, hne, he⟩
        · exact hbad (hzc.symm ▸ hL)
        · exact hne (card_le_one.mp hsmall _ (mem_filter.mpr ⟨hu, he.trans hzc⟩)
            _ (mem_filter.mpr ⟨hzn, hzc⟩))
      rw [hempty, card_empty]
      omega
    omega
  · rw [if_neg hL]
    omega

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- A neighborhood version of the spare-color count, valid even if the
assignment is not proper. -/
theorem neighbor_defects (x : V → C) (v : V) (hL : G.degree v ≤ (L v).card) :
    (defects (G.neighborFinset v) (L v) x).card ≤ 2 * availCard G L x v := by
  let N := G.neighborFinset v
  let P := L v ∪ N.image x
  have hN : Set.MapsTo x (↑N : Set V) (↑P : Set C) :=
    fun w hw => mem_union_right _ (mem_image_of_mem x hw)
  have hd : Set.MapsTo x (↑(defects N (L v) x) : Set V) (↑P : Set C) :=
    fun w hw => hN (mem_filter.mp hw).1
  have h1 : P.filter (fun c => c ∈ L v) = L v := by
    ext c
    simp [P]
  have h2 : P.filter (fun c => c ∈ L v ∧ ∀ w ∈ N, x w ≠ c) = avail G L x v := by
    ext c
    simp [P, N, avail]
    tauto
  have hsum := sum_le_sum (s := P) (fun c _ => defect_fiber N (L v) x c)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter,
    ← card_eq_sum_card_fiberwise hd, ← card_eq_sum_card_fiberwise hN, h1, h2] at hsum
  have hn : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  change (defects N (L v) x).card ≤ 2 * (avail G L x v).card
  omega

/-- The rows at which a given site is a defective neighbor. -/
def seenAt (x : V → C) (w : V) : Finset V :=
  univ.filter fun v => w ∈ defects (G.neighborFinset v) (L v) x

private lemma inter_lower (s t : Finset V) :
    s.card + t.card ≤ Fintype.card V + (s ∩ t).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_univ _) _

/-- Repeated colors are seen in common neighborhoods. A singleton forbidden
on half the board is seen at all its off-list neighbors. -/
theorem seenAt_lower (x : V → C) (w : V) (hw : w ∈ exceptional L x)
    (hdense : ∀ v, 3 * Fintype.card V ≤ 4 * G.degree v) :
    Fintype.card V ≤ 4 * (seenAt G L x w).card := by
  have h := (mem_filter.mp hw).2
  have hdeg : ∀ v, 3 * Fintype.card V ≤ 4 * (G.neighborFinset v).card :=
    fun v => by simpa using hdense v
  by_cases hu : ∀ u, x u = x w → u = w
  · let B := univ.filter fun v => x w ∉ L v
    have hb : Fintype.card V ≤ 2 * B.card := le_of_not_gt fun hb => h ⟨hu, hb⟩
    have hin : G.neighborFinset w ∩ B ⊆ seenAt G L x w := by
      intro v hv
      obtain ⟨hn, ht⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨(G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp hn).symm,
         Or.inl (mem_filter.mp ht).2⟩⟩
    have := inter_lower (G.neighborFinset w) B
    have := card_le_card hin
    have := hdeg w
    omega
  · push Not at hu
    obtain ⟨u, he, hne⟩ := hu
    have hin : G.neighborFinset w ∩ G.neighborFinset u ⊆ seenAt G L x w := by
      intro v hv
      obtain ⟨hn, ht⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨(G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp hn).symm,
         Or.inr ⟨u, (G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp ht).symm,
           hne, he⟩⟩⟩
    have := inter_lower (G.neighborFinset w) (G.neighborFinset u)
    have := card_le_card hin
    have := hdeg w
    have := hdeg u
    omega

/-- Summed palette size on a board with the exterior fixed. -/
def totalPalette (x : V → C) : ℕ := ∑ v, availCard G L x v

/-- The number of exceptional sites multiplied by the board order is at
most eight times the total number of available colors. -/
theorem exceptional_bound (x : V → C)
    (hdense : ∀ v, 3 * Fintype.card V ≤ 4 * G.degree v)
    (hL : ∀ v, G.degree v ≤ (L v).card) :
    (exceptional L x).card * Fintype.card V ≤ 8 * totalPalette G L x := by
  have hsum : ∑ w, (seenAt G L x w).card =
      ∑ v, (defects (G.neighborFinset v) (L v) x).card := by
    simp only [seenAt, card_filter]
    rw [sum_comm]
    simp
  calc
    _ = ∑ _w ∈ exceptional L x, Fintype.card V := by simp
    _ ≤ ∑ w ∈ exceptional L x, 4 * (seenAt G L x w).card :=
      sum_le_sum fun w hw => seenAt_lower G L x w hw hdense
    _ ≤ ∑ w, 4 * (seenAt G L x w).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = ∑ v, 4 * (defects (G.neighborFinset v) (L v) x).card := by
      rw [← mul_sum, hsum, mul_sum]
    _ ≤ ∑ v, 8 * availCard G L x v := by
      apply sum_le_sum
      intro v _
      have := neighbor_defects G L x v (hL v)
      omega
    _ = _ := by rw [← mul_sum, totalPalette]

end

end Endpoint.Link
