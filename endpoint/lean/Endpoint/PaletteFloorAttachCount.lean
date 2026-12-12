import Endpoint.PaletteFloorAttachDefs
import Endpoint.PaletteFloorAttachCountCore

/-! # Number of admissible whole-class transpositions -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Attach

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (Y : Finset V) (s : V) (x : V → ℕ)

theorem unique_injective : Set.InjOn x (unique G q Y s x) := by
  intro u hu v hv he
  by_contra hne
  have hm := (mem_inter.mp (mem_sdiff.mp hu).1).1
  exact (mem_sdiff.mp hv).2 (mem_filter.mpr
    ⟨(mem_inter.mp (mem_sdiff.mp hv).1).1, Or.inr ⟨u, hm, hne, he⟩⟩)

private theorem unique_lower (hdeg : ∀ v, G.degree v + 2 ≤ q) :
    ((G.neighborFinset s ∩ Y).card : ℝ) ≤
      (unique G q Y s x).card + 2 * (availCard G (unifList q) x s : ℝ) := by
  have hs : G.degree s ≤ (unifList q s).card := by
    simp only [unifList, card_range]
    exact (Nat.le_add_right _ _).trans (hdeg s)
  have hc : (G.neighborFinset s ∩ Y).card ≤
      (unique G q Y s x).card + 2 * availCard G (unifList q) x s :=
    card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left (Link.neighbor_defects G (unifList q) x s hs) _)
  exact_mod_cast hc

private theorem target_lower :
    (q : ℝ) ≤ (target G q Y s x).card +
      ((availCard G (unifList q) x s : ℝ) + (G.neighborFinset s ∩ Y).card) := by
  have ht : q ≤ (target G q Y s x).card +
      (availCard G (unifList q) x s + (G.neighborFinset s ∩ Y).card) := by
    apply (card_range q).symm.le.trans
    unfold target
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)
  exact_mod_cast ht

/-- The lower bound counts choices even when the input assignment is not proper. -/
theorem pairs_lower {a : ℝ} (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1 / 2000)
    (hl : (q : ℝ) / 100 ≤ (G.neighborFinset s ∩ Y).card)
    (hu : ((G.neighborFinset s ∩ Y).card : ℝ) ≤ (1 - a / 2) * q)
    (hb : (boundary G Y : ℝ) ≤ 3 / 10000 * a * (q : ℝ)^2)
    (hx : (availCard G (unifList q) x s : ℝ) ≤ a * q / 1000) :
    a * (q : ℝ)^2 / 2000 ≤ (pairs G q Y s x).card := by
  have h₁ : (q : ℝ) / 200 ≤ (unique G q Y s x).card := by
    linarith only [unique_lower G q Y s x hdeg, hl, hx,
      mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg q), Nat.cast_nonneg (α := ℝ) q]
  have h₂ : a * q / 4 ≤ (target G q Y s x).card := by
    linarith only [target_lower G q Y s x, hu, hx, mul_nonneg ha.le (Nat.cast_nonneg q)]
  have he : ((unique G q Y s x).card : ℝ) * (target G q Y s x).card ≤
      (pairs G q Y s x).card + 2 * (boundary G Y : ℝ) := by
    unfold pairs valid
    exact_mod_cast count_after_edges G Y x _ _ (unique_injective G q Y s x)
  linarith only [he, hb, mul_le_mul h₁ h₂
    (by positivity) (by positivity), mul_nonneg ha.le (sq_nonneg (q : ℝ))]

end Endpoint.PaletteFloor.Attach
