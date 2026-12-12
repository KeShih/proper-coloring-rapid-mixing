import Endpoint.PaletteWeightsGraphBudget

/-! # The two directions of the boundary count -/

open Finset
namespace Endpoint.PaletteFloor
noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (Y : I → Finset V) (S : Finset V) (κ r : ℝ)

def singletonWeight (x : V → C) : ℝ :=
  ∑ s ∈ S, siteWeight G P r x s * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) / P.card

def islandWeight (x : V → C) : ℝ :=
  ∑ i, width G Y P.card i * commonWeight G P Y S κ r x i

theorem edgeWeight_split (x : V → C) :
    edgeWeight G P Y S κ r x = singletonWeight G P Y S r x + islandWeight G P Y S κ r x :=
  rfl

theorem incomingMass_le_edgeWeight {c : ℝ}
    (ha : IsAggregator (aggregate G Y S P.card κ) c) (hq : 0 < P.card)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (x : V → C) :
    ∑ i, ∑ l ∈ Y i, incomingMass G P Y S κ r x i l ≤ edgeWeight G P Y S κ r x :=
  sum_incoming_le G Y S (by exact_mod_cast hq : (0 : ℝ) < P.card)
    (fun _ => (attenuate_pos _).le) (fun _ => ha.value_nonneg _ _ _) hY

private def rowsAt (v : V) : ℝ :=
  ∑ i, ∑ l ∈ Y i, if v ∈ G.neighborFinset l \ Y i then (1 : ℝ) else 0

private theorem rowsAt_eq (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (v : V)
    (U : Finset V) (h : ∀ i, ∀ l ∈ Y i, v ∈ G.neighborFinset l \ Y i ↔ l ∈ U) :
    rowsAt G Y v = ((U ∩ univ.biUnion Y).card : ℝ) := by
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint Y := fun _ _ _ _ hne => hY hne
  calc
    _ = ∑ i, ∑ l ∈ Y i, if l ∈ U then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun l hl => ?_
      simp only [h i l hl]
    _ = _ := by rw [← sum_biUnion hd, sum_boole, filter_mem_eq_inter, inter_comm]

private theorem singleton_rowsAt (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (v : V) (hv : v ∉ univ.biUnion Y) :
    rowsAt G Y v = ((G.neighborFinset v ∩ univ.biUnion Y).card : ℝ) := by
  refine rowsAt_eq G Y hY v _ fun i l _ => ?_
  have hn : v ∉ Y i := fun h => hv (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
  simp [hn, G.adj_comm]

private theorem island_rowsAt (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (i : I) (v : V) (hv : v ∈ Y i) :
    rowsAt G Y v + ((G.neighborFinset v ∩ (univ.biUnion Y)ᶜ).card : ℝ) =
      ((G.neighborFinset v \ Y i).card : ℝ) := by
  have he : rowsAt G Y v = (((G.neighborFinset v \ Y i) ∩ univ.biUnion Y).card : ℝ) := by
    refine rowsAt_eq G Y hY v _ fun j l hl => ?_
    by_cases hij : i = j
    · subst j
      simp [hv, hl]
    · have hn : v ∉ Y j := disjoint_left.mp (hY hij) hv
      have hnl : l ∉ Y i := disjoint_left.mp (hY hij).symm hl
      simp [hn, hnl, G.adj_comm]
  have hd : G.neighborFinset v ∩ (univ.biUnion Y)ᶜ =
      (G.neighborFinset v \ Y i) \ univ.biUnion Y := by
    ext l
    have hn : l ∉ univ.biUnion Y → l ∉ Y i :=
      fun hh h => hh (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
    simp only [mem_inter, mem_compl, mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1, hn h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he, hd, ← Nat.cast_add, card_inter_add_card_sdiff]

private theorem sum_rowsAt (b : V → ℝ) (u : I → ℝ) (q : ℝ) :
    ∑ i, ∑ l ∈ Y i, incoming G Y S q b u i l =
      (∑ s ∈ S, b s * rowsAt G Y s / q) +
        ∑ i, ∑ v ∈ Y i, u i * rowsAt G Y v / q := by
  have h : (∑ i, ∑ l ∈ Y i, incoming G Y S q b u i l) =
      (∑ v, parentWeight Y S b u v * rowsAt G Y v) / q := by
    simp only [incoming, rowsAt, ← sum_div, mul_sum]
    congr 1
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun l _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h]
  simp only [parentWeight, add_mul, sum_mul, ite_mul, zero_mul, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset I))]
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, add_div, sum_div]

/-- Every weighted contact either ends inside an island or is directed
from an island to a singleton. Internal edges do not contribute. -/
theorem edgeWeight_eq_incoming (T : Finset V) (hT : T = (univ.biUnion Y)ᶜ) (hS : S ⊆ T)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (x : V → C) :
    edgeWeight G P Y S κ r x =
      (∑ i, ∑ l ∈ Y i, incomingMass G P Y S κ r x i l) +
      ∑ i, ∑ l ∈ Y i, ∑ _s ∈ G.neighborFinset l ∩ T, commonWeight G P Y S κ r x i / P.card := by
  subst T
  rw [edgeWeight]
  unfold incomingMass
  rw [sum_rowsAt, add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    rw [singleton_rowsAt G Y hY v (mem_compl.mp (hS hv))]
  · refine sum_congr rfl fun i _ => ?_
    rw [width, boundary, Nat.cast_sum, sum_div, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [← island_rowsAt G Y hY i l hl, sum_const, nsmul_eq_mul]
    ring

end
end Endpoint.PaletteFloor
