import Endpoint.PaletteFloorIncomingLightDefect

/-! # The light-contact inequality on a single incoming edge -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.PaletteSwap Endpoint.Release
open scoped Classical

namespace Endpoint.PaletteFloor

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q d D : ℕ} {Y : Finset V} {v : V} {l : ↥Y}

local notation "X" => (Ω G (unifList q))
local notation "R" => (Real.exp (3 * ((D : ℝ) + 20)))

def lightCost (D : ℕ) : ℝ := 2 + 16 * Real.exp (3 * ((D : ℝ) + 20))

/-- The old color and the switched coloring determine the entire source.
The squared test is transferred only after conditioning on the exterior. -/
theorem light_pair {good : (V → ℕ) → Prop} [DecidablePred good] {m : (V → ℕ) → ℝ}
    (hd : Near G (range q) Y d) (hs : 20 * (D * (2*d)) ≤ q)
    (hv : G.Adj v l.val) (hU : 100 * (G.neighborFinset v ∩ Y).card ≤ q)
    (hm : ∀ x ∈ X, 0 ≤ m x ∧ m x ≤ 1)
    (htilt : ∀ x ∈ X, ∀ y ∈ X,
      (univ.filter fun i => x i ≠ y i).card ≤ D + 20 → m x ≤ R * m y)
    (hg : ∀ x ∈ X, good x →
      100 * availCard G (unifList q) x v ≤ q ∧
      x l.val ∈ light (range q) (exteriorList G (range q) Y x) ∧
      (users (fun i : ↥Y => x i.val) (x l.val)).card ≤ D)
    (f : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => if good x then m x else 0) ≤
      lightCost D * meanSquare G q f (fun x =>
        if l.val ∈ defects (G.neighborFinset v) (range q) x then m x else 0) +
      lightCost D * blockVar G (range q) Y f := by
  let bad := fun x => l.val ∈ defects (G.neighborFinset v) (range q) x
  have hcond (s : V → ℕ) (h : s ∈ X) :
      let T := Ω (G.induce (Y : Set V)) (exteriorList G (range q) Y s)
      (∑ x ∈ T with good (paste Y s x), m (paste Y s x)) ≤
        (4 * R) * ∑ x ∈ T with bad (paste Y s x), m (paste Y s x) := by
    intro T
    have px (x : ↥Y → ℕ) (hx : x ∈ T) : paste Y s x ∈ X :=
      (mem_filter.mp (paste_pinned G (range q) Y h hx)).1
    have h₁ (x : ↥Y → ℕ) (hx : x ∈ T) (hgood : good (paste Y s x)) :
        100 * availCard G (unifList q) (paste Y s x) v ≤ (range q).card ∧
        x l ∈ light (range q) (exteriorList G (range q) Y s) ∧
        (users x (x l)).card ≤ D := by
      simpa only [card_range,paste_in,exteriorList_paste] using hg _ (px x hx) hgood
    have hu : 100 * (islandContacts G v Y).card ≤ (range q).card := by
      rwa [islandContacts_card,card_range]
    refine light_count T (range q) (fun x => good (paste Y s x))
      (fun x => bad (paste Y s x)) (lightChoices G q v Y l s) (fun x => m (paste Y s x))
      R (fun x => swap x l) (fun x => x l) (by positivity)
      (fun x hx => (hm _ (px x hx)).1) (lt_of_lt_of_le (by norm_num) hd.large) ?_ ?_
    · intro x hx he
      obtain ⟨hf, hl, hu'⟩ := h₁ x hx he
      apply choices_lower (exterior_dense G (range q) Y hd s) hu hf hl
      rw [card_range]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu')).trans hs
    · intro x hx he a ha
      have hy := proper hx ha
      refine ⟨hy, (exteriorList_mem G (range q) Y s l _).mp
        (((mem_Ω_iff ..).mp hx).1 l) |>.1, light_defect hv ha, ?_, swap_at _ _ _, inverse _ _ _⟩
      apply htilt _ (px x hx) _ (px _ hy)
      rw [paste_distance]
      exact (PaletteSwap.distance ha).trans (Nat.add_le_add_right (h₁ x hx he).2.2 _)
  have h := contact_transfer (Y := Y) good bad m f (by positivity : 0 ≤ 4 * R) hm hcond
  have hn : 0 ≤ meanSquare G q f (fun x => if bad x then m x else 0) := by
    refine finE_nonneg _ fun x hx => mul_nonneg (sq_nonneg _) ?_
    change 0 ≤ if bad x then m x else 0
    split
    · exact (hm x hx).1
    · exact le_rfl
  unfold lightCost
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hn) (le_of_eq ?_))
  · linarith
  · ring

end
end Endpoint.PaletteFloor
