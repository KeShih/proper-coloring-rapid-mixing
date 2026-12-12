import Endpoint.PaletteFloorTotals
import Endpoint.LinkDefects

/-! # Counting the reverse contacts in the singleton redraw -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {S S₁ : Finset V} {κ c : ℝ}

private lemma defect_row (hd : ∀ v, G.degree v ≤ q) (x : V → ℕ)
    (l : V) (w : ℝ) (hw : 0 ≤ w) :
    (∑ s ∈ G.neighborFinset l ∩ S,
      if s ∈ Link.defects (G.neighborFinset l) (range q) x then w / q else 0) ≤
      2 * ((availCard G (unifList q) x l : ℝ) / q * w) := by
  let D := Link.defects (G.neighborFinset l) (range q) x
  have hcard : ((G.neighborFinset l ∩ S).filter (· ∈ D)).card ≤
      2 * availCard G (unifList q) x l :=
    (card_le_card (show (G.neighborFinset l ∩ S).filter (· ∈ D) ⊆ D from
      fun _ h => (mem_filter.mp h).2)).trans
      (Link.neighbor_defects G (unifList q) x l (by simpa [unifList] using hd l))
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (show 0 ≤ w / (q : ℝ) by positivity)).trans_eq ?_
  push_cast
  ring

theorem repeat_weight (ha : IsAggregator (aggregate G Y S₁ (range q).card κ) c)
    (hd : ∀ v, G.degree v ≤ q) (r : ℝ) (x : V → ℕ) :
    (∑ i, ∑ l ∈ Y i, ∑ s ∈ G.neighborFinset l ∩ S,
      if s ∈ Link.defects (G.neighborFinset l) (range q) x then
        commonWeight G (range q) Y S₁ κ r x i / q else 0) ≤
      2 * weightedCount G q Y S₁ κ r x := by
  have he := omega_split G (range q) Y S₁ κ r x
  rw [card_range] at he
  unfold weightedCount unifList
  rw [he, mul_add]
  refine le_add_of_nonneg_of_le ?_ ?_
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
      div_nonneg (mul_nonneg (attenuate_pos _).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [islandMean, card_range, sum_div, sum_mul, mul_sum]
  exact sum_le_sum fun l _ => defect_row hd x l _ (ha.value_nonneg _ _ _)

theorem repeat_energy (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hd : ∀ v, G.degree v ≤ q) (E : V → ℝ) (hE : ∀ v, 0 ≤ E v) :
    (∑ i, ∑ l ∈ Y i, ∑ s ∈ G.neighborFinset l ∩ S, E s) ≤
      (q : ℝ) * ∑ s, E s := by
  have hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint Y :=
    fun _ _ _ _ h => hY h
  rw [← sum_biUnion hdis]
  have h (l : V) : G.neighborFinset l ∩ S = S.filter fun s => l ∈ G.neighborFinset s := by
    ext s
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_filter]
    rw [and_comm, G.adj_comm]
  simp_rw [h, sum_filter]
  rw [sum_comm, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun s _ _ => mul_nonneg (Nat.cast_nonneg _) (hE s))
  refine sum_le_sum fun s _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hE s)
  exact Nat.cast_le.mpr ((card_le_card (show (univ.biUnion Y).filter
    (· ∈ G.neighborFinset s) ⊆ G.neighborFinset s from fun _ hl => (mem_filter.mp hl).2)).trans
    ((G.card_neighborFinset_eq_degree s).le.trans (hd s)))

theorem meanSquare_sum {A : Type*} (f : (V → ℕ) → ℝ) (T : Finset A)
    (w : A → (V → ℕ) → ℝ) :
    (∑ a ∈ T, meanSquare G q f (w a)) = meanSquare G q f (fun x => ∑ a ∈ T, w a x) := by
  simp only [meanSquare, mul_sum, finE_sum]

end
end Endpoint.PaletteFloor
