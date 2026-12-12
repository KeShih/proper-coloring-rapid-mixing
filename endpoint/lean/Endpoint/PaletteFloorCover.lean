import Endpoint.PaletteFloorLow
import Endpoint.PaletteFloorNormalization

/-! # Covering the outgoing edges from all islands -/

open Finset ColoringFiveQuarters
namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (Y : I → Finset V)
  (S S₁ : Finset V) (κ b χ : ℝ)

/-- An island edge at which the singleton endpoint has the larger palette. -/
def redrawReturn (x : V → ℕ) : ℝ :=
  ∑ i, ∑ l ∈ Y i, ∑ s ∈ G.neighborFinset l ∩ S,
    if b * χ * q < (availCard G (unifList q) x s : ℝ) ∧
        (availCard G (unifList q) x l : ℝ) ≤ b * χ * q / 4 then
      commonWeight G (range q) Y S₁ κ (10 * b * χ * q) x i / q else 0

variable {G q Y S S₁ κ b χ} {c : ℝ}

private lemma return_scalar {a d e w : ℝ} (hw : 0 ≤ w) :
    w ≤ (if a ≤ d then w else 0) + (if d < a ∧ e ≤ d / 4 then w else 0) +
      (if d / 4 < e then w else 0) := by
  rcases le_or_gt a d with h|h
  · rw [if_pos h, if_neg (fun p => (not_lt.mpr h) p.1), add_zero]
    split <;> linarith
  · rw [if_neg (not_le.mpr h)]
    rcases le_or_gt e (d / 4) with he|he
    · rw [if_pos ⟨h, he⟩, if_neg (not_lt.mpr he)]
      simp
    · rw [if_neg (fun p => (not_le.mpr he) p.2), if_pos he]
      simp

private theorem high_cover (i : I) {m : (V → ℕ) → ℝ} (x : V → ℕ)
    (hm : 0 ≤ m x) (hS : S = (univ.biUnion Y)ᶜ) :
    (∑ l ∈ Y i, ∑ _s ∈ G.neighborFinset l ∩ S,
      if b * χ * q / 4 < (availCard G (unifList q) x l : ℝ) then m x / q else 0) ≤
    highMass G (range q) (Y i) b χ m x := by
  simp only [highMass, outgoing, high, card_range, Nat.cast_sum, sum_filter, sum_div,
    mul_sum, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero, ite_div, zero_div, mul_ite,
    mul_zero]
  refine sum_le_sum fun l _ => ?_
  change (∑ _s ∈ G.neighborFinset l ∩ S,
    if b * χ * q / 4 < (availCard G (unifList q) x l : ℝ) then m x / q else 0) ≤
    if b * χ * q / 4 < (availCard G (unifList q) x l : ℝ) then
      m x * (((G.neighborFinset l \ Y i).card : ℝ) / q) else 0
  split
  · simp only [sum_const, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_comm _ (m x), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hm
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg q)
    intro s hs
    obtain ⟨hn, he⟩ := mem_inter.mp hs
    rw [hS] at he
    exact mem_sdiff.mpr ⟨hn, fun hy => mem_compl.mp he (mem_biUnion.mpr ⟨i, mem_univ _, hy⟩)⟩
  · simp

variable (ha : IsAggregator (aggregate G Y S₁ (range q).card κ) c)
  (hS : S = (univ.biUnion Y)ᶜ) (hsub : S₁ ⊆ S)
  (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
include ha hS hsub hY

theorem return_cover (x : V → ℕ) :
    edgeWeight G (range q) Y S₁ κ (10 * b * χ * q) x ≤
      (∑ i, ∑ l ∈ Y i, incomingMass G (range q) Y S₁ κ (10 * b * χ * q) x i l) +
      lowReturn G q Y S S₁ κ b χ x + redrawReturn G q Y S S₁ κ b χ x +
      highTotal (10 * b * χ * q) G q Y S₁ κ b χ x := by
  rw [edgeWeight_eq_incoming _ _ _ _ _ _ S hS hsub hY, card_range,
    add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  rw [← add_assoc, lowReturn, redrawReturn, highTotal, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let m := fun z => commonWeight G (range q) Y S₁ κ (10 * b * χ * q) z i
  have hm : 0 ≤ m x := ha.value_nonneg _ _ _
  refine le_trans ?_ (add_le_add (le_refl _) (high_cover (G := G) i x hm hS))
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun s _ => return_scalar (div_nonneg hm (Nat.cast_nonneg q))

theorem return_cover_test (f : (V → ℕ) → ℝ) :
    meanSquare G q f (edgeWeight G (range q) Y S₁ κ (10 * b * χ * q)) ≤
      meanSquare G q f (fun x =>
        ∑ i, ∑ l ∈ Y i, incomingMass G (range q) Y S₁ κ (10 * b * χ * q) x i l) +
      meanSquare G q f (lowReturn G q Y S S₁ κ b χ) +
      meanSquare G q f (redrawReturn G q Y S S₁ κ b χ) +
      meanSquare G q f (highTotal (10 * b * χ * q) G q Y S₁ κ b χ) := by
  rw [← meanSquare_add, ← meanSquare_add, ← meanSquare_add]
  exact meanSquare_mono f (return_cover ha hS hsub hY)

end
end Endpoint.PaletteFloor
