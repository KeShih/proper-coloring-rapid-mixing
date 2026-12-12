import Endpoint.PaletteFloorIncomingHeavyMaps
import Endpoint.PaletteFloorRare
import Endpoint.LinkDefects

/-! # A heavy contact with few alternative colors -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link Endpoint.PaletteFloor
open scoped Classical

namespace Endpoint.PaletteHeavy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : ℕ) (Y : Finset V) (v : V) (l : ↥Y)

/-- This event depends on the available colors of the parent, the list
of the marked user, and the occupancy counts inside the island. -/
def HeavyEvent (k : ℝ) (x : V → ℕ) : Prop :=
  let L := exteriorList G (range q) Y x
  let z := fun i : ↥Y => x i.val
  let h := (vacancies (range q) L z).card
  let D := (nonneighbors (G.induce (Y : Set V)) l).card
  100 * availCard G (unifList q) x v ≤ q ∧ x l.val ∈ heavy (range q) L ∧
    K (range q) L z ≤ 17 * h ∧
    ((heavy (range q) L ∩ L l).card : ℝ) ≤ k * ((h + D : ℕ) : ℝ)

instance (k : ℝ) (x : V → ℕ) : Decidable (HeavyEvent G q Y v l k x) := by
  unfold HeavyEvent
  infer_instance

def heavyConst : ℝ := 2 + 4 * (3306 * Real.exp 9)

theorem heavyConst_pos : 0 < heavyConst := by unfold heavyConst; positivity

/-- Avoiding these colors forces the marked row to repeat a color of
a vertex outside the island, irrespective of all other changes inside. -/
def excluded (s : V → ℕ) : Finset ℕ :=
  range q \ (G.neighborFinset v \ Y).image s

theorem excluded_card (s : V → ℕ) (x : ↥Y → ℕ) :
    (excluded G q Y v s).card ≤
      availCard G (unifList q) (paste Y s x) v + (G.neighborFinset v ∩ Y).card := by
  let z := paste Y s x
  have h : excluded G q Y v s ⊆
      avail G (unifList q) z v ∪ (G.neighborFinset v ∩ Y).image z := by
    intro c hc
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hc
    by_cases hp : c ∈ (G.neighborFinset v ∩ Y).image z
    · exact mem_union_right _ hp
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨hc, ?_⟩
    intro i hi he
    have hm : i ∈ G.neighborFinset v := (G.mem_neighborFinset ..).mpr hi
    by_cases hy : i ∈ Y
    · exact hp (mem_image.mpr ⟨i, mem_inter.mpr ⟨hm, hy⟩, he⟩)
    · exact hn (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨hm, hy⟩,
        (paste_out Y s x i hy).symm.trans he⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem defect_of_new_color (hvl : G.Adj v l.val) (s : V → ℕ) (x : ↥Y → ℕ)
    (hx : x l ∉ excluded G q Y v s) :
    l.val ∈ defects (G.neighborFinset v) (range q) (paste Y s x) := by
  refine mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvl, ?_⟩
  rw [paste_in]
  by_cases hl : x l ∈ range q
  · have hc : x l ∈ (G.neighborFinset v \ Y).image s := by
      by_contra hn
      exact hx (mem_sdiff.mpr ⟨hl, hn⟩)
    obtain ⟨i, hi, he⟩ := mem_image.mp hc
    obtain ⟨h, hn⟩ := mem_sdiff.mp hi
    exact Or.inr ⟨i, h, fun e => hn (e.symm ▸ l.property), (paste_out Y s x i hn).trans he⟩
  · exact Or.inl hl

end
end Endpoint.PaletteHeavy
