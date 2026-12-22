import Endpoint.PaletteFloorTotals

/-! # The contacts retained for the two-site redraw -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (Y : I → Finset V)
  (κ : ℝ) (c : ℕ) (k : ℝ) (x : V → ℕ) (v : V)

def largeJ : ℝ := 1 + 4 * (4 * (c : ℝ) + 38) / (k * κ)

def largeContacts : Finset V :=
  (G.neighborFinset v).filter fun l =>
    ∃ i : I, ∃ j : ↥(Y i), l = j.val ∧
      let L := exteriorList G (range q) (Y i) x
      let y := fun z : Y i => x z.val
      let h := (vacancies (range q) L y).card
      let D := (nonneighbors (G.induce (Y i : Set V)) j).card
      x l ∈ heavy (range q) L ∧ K (range q) L y ≤ 17 * h ∧
      islandMean G (range q) (Y i) x ≤ ((4*c+38 : ℕ) : ℝ) * h ∧
      κ * width G Y q i < islandMean G (range q) (Y i) x ∧
      k * ((h + D : ℕ) : ℝ) < ((heavy (range q) L ∩ L j).card : ℝ) ∧
      (availCard G (unifList q) x l : ℝ) ≤ 4 *
        ((avail G (unifList q) x v ∩ avail G (unifList q) x l).card : ℝ)

theorem largeContacts_subset : largeContacts G q Y κ c k x v ⊆ G.neighborFinset v :=
  filter_subset _ _

variable {G q Y κ c k x v} {l : V}

theorem largeJ_nonneg (hκ : 0 < κ) (c : ℕ) (hk : 100 ≤ k) : 0 ≤ largeJ κ c k := by
  have hk' : 0 < k := by linarith
  unfold largeJ
  positivity

theorem largeContacts_overlap (hl : l ∈ largeContacts G q Y κ c k x v) :
    (availCard G (unifList q) x l : ℝ) ≤ 4 *
      ((avail G (unifList q) x v ∩ avail G (unifList q) x l).card : ℝ) := by
  obtain ⟨i, j, _, _, _, _, _, _, ho⟩ := (mem_filter.mp hl).2
  exact ho

theorem largeContacts_mem (hl : l ∈ G.neighborFinset v) (i : I) (j : ↥(Y i)) (he : l = j.val)
    (hheavy : x l ∈ heavy (range q) (exteriorList G (range q) (Y i) x))
    (hK : K (range q) (exteriorList G (range q) (Y i) x) (fun z : Y i => x z.val) ≤
      17 * (vacancies (range q) (exteriorList G (range q) (Y i) x)
        (fun z : Y i => x z.val)).card)
    (hupper : islandMean G (range q) (Y i) x ≤ ((4*c+38 : ℕ) : ℝ) *
      (vacancies (range q) (exteriorList G (range q) (Y i) x) (fun z : Y i => x z.val)).card)
    (hlower : κ * width G Y q i < islandMean G (range q) (Y i) x)
    (hb : k * (((vacancies (range q) (exteriorList G (range q) (Y i) x)
      (fun z : Y i => x z.val)).card + (nonneighbors (G.induce (Y i : Set V)) j).card : ℕ) : ℝ) <
      ((heavy (range q) (exteriorList G (range q) (Y i) x) ∩
        exteriorList G (range q) (Y i) x j).card : ℝ))
    (hoverlap : (availCard G (unifList q) x l : ℝ) ≤ 4 *
      ((avail G (unifList q) x v ∩ avail G (unifList q) x l).card : ℝ)) :
    l ∈ largeContacts G q Y κ c k x v :=
  mem_filter.mpr ⟨hl,i,j,he,hheavy,hK,hupper,hlower,hb,hoverlap⟩

end
end Endpoint.PaletteFloor
