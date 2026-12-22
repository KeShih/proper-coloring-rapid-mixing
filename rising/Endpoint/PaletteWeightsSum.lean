import Endpoint.PaletteWeightsGraphDefs

/-! # Counting weighted edges by their starting vertex -/

open Finset
namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I → Finset V) (S : Finset V)
    {q : ℝ} {b : V → ℝ} {u : I → ℝ}

/-- Count the island rows receiving an edge from a given exterior parent. -/
private def contacts (v : V) : ℝ :=
  ∑ i, ∑ l ∈ Y i, if v ∈ G.neighborFinset l \ Y i then (1 : ℝ) else 0

private lemma contacts_le (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (v : V) (T : Finset V)
    (h : ∀ i, ∀ l ∈ Y i, v ∈ G.neighborFinset l \ Y i → l ∈ T) :
    contacts G Y v ≤ T.card := by
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint Y := fun _ _ _ _ hne => hY hne
  calc
    contacts G Y v ≤ ∑ i, ∑ l ∈ Y i, if l ∈ T then (1 : ℝ) else 0 := by
      refine sum_le_sum fun i _ => sum_le_sum fun l hl => ?_
      by_cases hv : v ∈ G.neighborFinset l \ Y i
      · simp [hv, h i l hl hv]
      simp [hv]
      split <;> norm_num
    _ ≤ T.card := by
      rw [← sum_biUnion hd, sum_boole, filter_mem_eq_inter]
      exact_mod_cast card_le_card inter_subset_right

private lemma incoming_reindex :
    (∑ i, ∑ l ∈ Y i, incoming G Y S q b u i l) =
      (∑ v, parentWeight Y S b u v * contacts G Y v) / q := by
  simp only [incoming, contacts, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem sum_incoming_le (hq : 0 < q) (hb : ∀ v, 0 ≤ b v) (hu : ∀ i, 0 ≤ u i)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    ∑ i, ∑ l ∈ Y i, incoming G Y S q b u i l ≤
      (∑ s ∈ S, b s * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) / q) +
      ∑ i, width G Y q i * u i := by
  have he :
      (∑ v, parentWeight Y S b u v * contacts G Y v) =
        (∑ s ∈ S, b s * contacts G Y s) + ∑ i, ∑ v ∈ Y i, u i * contacts G Y v := by
    simp only [parentWeight, add_mul, sum_mul, ite_mul, zero_mul, sum_add_distrib]
    rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset I))]
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [incoming_reindex, he, add_div, sum_div, sum_div]
  apply add_le_add
  · refine sum_le_sum fun s _ => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (contacts_le G Y hY s _ ?_) (hb s)) hq.le
    intro i l hl hv
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1).symm, mem_biUnion.mpr ⟨i, mem_univ _, hl⟩⟩
  · refine sum_le_sum fun i _ => ?_
    rw [width, div_mul_eq_mul_div, mul_comm (↑(boundary G (Y i))) (u i)]
    apply div_le_div_of_nonneg_right _ hq.le
    simp only [boundary, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (contacts_le G Y hY v _ ?_) (hu i)
    intro j l hl h
    obtain ⟨he', hn⟩ := mem_sdiff.mp h
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp he').symm, ?_⟩
    exact disjoint_left.mp (hY (show i ≠ j by rintro rfl; contradiction)).symm hl

end
end Endpoint.PaletteFloor
