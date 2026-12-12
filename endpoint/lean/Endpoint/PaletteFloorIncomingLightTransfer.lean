import Endpoint.PaletteFloorNormalization

/-! # Transfer of a weighted contact comparison to the original coloring law -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Pinning
open scoped Classical

namespace Endpoint.PaletteFloor

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {Y : Finset V}

local notation "X" => (Ω G (unifList q))

theorem contact_transfer (source target : (V → ℕ) → Prop)
    [DecidablePred source] [DecidablePred target]
    (m f : (V → ℕ) → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hm : ∀ x ∈ X, 0 ≤ m x ∧ m x ≤ 1)
    (hcond : ∀ s ∈ X,
      let T := Ω (G.induce (Y : Set V)) (exteriorList G (range q) Y s)
      (∑ x ∈ T with source (paste Y s x), m (paste Y s x)) ≤
        κ * ∑ x ∈ T with target (paste Y s x), m (paste Y s x)) :
    meanSquare G q f (fun x => if source x then m x else 0) ≤
      4 * κ * meanSquare G q f (fun x => if target x then m x else 0) +
        (2 + 4 * κ) * blockVar G (range q) Y f := by
  let g := fun x => if source x then m x else 0
  let g' := fun x => if target x then m x else 0
  have hc (s : V → ℕ) (hs : s ∈ X) :
      finE (pinned G (fun _ => range q) Y s) (fun x => f x ^ 2 * g x) ≤
        4 * κ * finE (pinned G (fun _ => range q) Y s) (fun x => f x ^ 2 * g' x) +
        (2 + 4*κ) * finVar (pinned G (fun _ => range q) Y s) f := by
    have bound (B : (V → ℕ) → Prop) [DecidablePred B]
        (x : V → ℕ) (hx : x ∈ pinned G (fun _ => range q) Y s) :
        0 ≤ (if B x then m x else 0) ∧ (if B x then m x else 0) ≤ 1 := by
      split
      · exact hm _ (mem_filter.mp hx).1
      · exact ⟨le_rfl,zero_le_one⟩
    have h : finE (pinned G (fun _ => range q) Y s) g ≤
        κ * finE (pinned G (fun _ => range q) Y s) g' := by
      rw [pinned_mean G (range q) Y hs, pinned_mean G (range q) Y hs,
        finE, finE, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have h := hcond s hs
      dsimp only at h
      rw [sum_filter, sum_filter] at h
      exact h
    simpa only [mul_one] using square_transfer _ f g g' hκ (bound source) (bound target) h
  have hh := finE_mono (Ω G (fun _ => range q)) hc
  rw [finE_add, finE_smul, finE_smul, average_exterior, average_exterior] at hh
  exact hh

end Endpoint.PaletteFloor
