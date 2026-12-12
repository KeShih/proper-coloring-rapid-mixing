import Endpoint.PaletteFloorIncomingCollisionDefinitions

/-! # Counting common-color collisions after removing dependent pairs -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Collision

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) (x : V → ℕ)

local notation "L" => (unifList q : V → Finset ℕ)
local notation "P" => (avail G L x)
local notation "A" => (availCard G L x)
local notation "r" => (pInv G L x)

private def chance (l : V) (c : ℕ) : ℝ :=
  if c ∈ P l then r l else 0

omit [DecidableEq V] in
private lemma pair_eq (l w : V) :
    pairMass G q v x l w = ∑ c ∈ P v, chance G q x l c * chance G q x w c := by
  have h (c : ℕ) : (∑ d ∈ P w,
      if c = d ∧ c ∈ P v then r l * r w else 0) =
      if c ∈ P v then r l * chance G q x w c else 0 := by
    by_cases hc : c ∈ P v
    · simp [hc, chance, mul_ite]
    · simp [hc]
  simp only [pairMass, h]
  rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  simp only [chance, ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter]

omit [DecidableEq V] in
private lemma chance_sum (l : V) :
    (∑ c ∈ P v, chance G q x l c) = ((P v ∩ P l).card : ℝ) / A l := by
  simp only [chance, ← sum_filter, filter_mem_eq_inter, sum_const,
    nsmul_eq_mul, pInv, mul_one_div]

private lemma pair_bound (hx : x ∈ Ω G L) (l w : V) :
    pairMass G q v x l w ≤ r l := by
  have hw : 0 < (A w : ℝ) := by exact_mod_cast availCard_pos hx w
  rw [pair_eq]
  calc
    _ ≤ ∑ c ∈ P v, r l * chance G q x w c := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ ?_
      · unfold chance
        split
        · exact le_rfl
        · exact pInv_nonneg _ _ _ _
      · unfold chance
        split
        · exact pInv_nonneg _ _ _ _
        · exact le_rfl
    _ ≤ r l := by
      rw [← mul_sum, chance_sum]
      refine mul_le_of_le_one_right (pInv_nonneg _ _ _ _) ((div_le_iff₀ hw).mpr ?_)
      rw [one_mul]
      exact Nat.cast_le.mpr (card_le_card inter_subset_right)

variable (T : Finset V)

private lemma color_square (hx : x ∈ Ω G L)
    (ho : ∀ l ∈ T, (A l : ℝ) ≤ 4 * ((P v ∩ P l).card : ℝ)) :
    (T.card : ℝ) ^ 2 ≤ 16 * A v * ∑ l ∈ T, ∑ w ∈ T, pairMass G q v x l w := by
  let g (c : ℕ) := ∑ l ∈ T, chance G q x l c
  have h₀ : (T.card : ℝ) ≤ 4 * ∑ c ∈ P v, g c := by
    unfold g
    rw [sum_comm, mul_sum]
    rw [show (T.card : ℝ) = ∑ _l ∈ T, (1 : ℝ) by simp]
    refine sum_le_sum fun l hl => ?_
    have hp : 0 < (A l : ℝ) := by exact_mod_cast availCard_pos hx l
    rw [chance_sum, ← mul_div_assoc, le_div_iff₀ hp, one_mul]
    exact ho l hl
  have h₁ : (∑ c ∈ P v, g c) ^ 2 ≤ (A v : ℝ) * ∑ c ∈ P v, (g c) ^ 2 := by
    simpa [availCard] using sum_mul_sq_le_sq_mul_sq (P v) (fun _ => (1 : ℝ)) g
  have h₂ : (∑ l ∈ T, ∑ w ∈ T, pairMass G q v x l w) = ∑ c ∈ P v, (g c) ^ 2 := by
    simp only [pair_eq]
    calc
      _ = ∑ l ∈ T, ∑ c ∈ P v, ∑ w ∈ T, chance G q x l c * chance G q x w c :=
          sum_congr rfl fun l _ => sum_comm
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          simp only [← mul_sum, ← sum_mul, sq, g]
  rw [h₂]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ 2, h₁]

private lemma dependent_row (hx : x ∈ Ω G L) (l : V) (hl : l ∈ T) {J : ℝ}
    (ha : 1 + ((G.neighborFinset l ∩ T).card : ℝ) ≤ J * A l) :
    (∑ w ∈ T, pairMass G q v x l w) ≤ J +
      ∑ w ∈ T, if l ≠ w ∧ ¬ G.Adj l w then pairMass G q v x l w else 0 := by
  let B := insert l (G.neighborFinset l ∩ T)
  have hb : (B.card : ℝ) ≤ J * A l := by
    refine le_trans ?_ ha
    rw [add_comm]
    exact_mod_cast card_insert_le l (G.neighborFinset l ∩ T)
  have hs : B ⊆ T := insert_subset hl inter_subset_right
  have hp : 0 < (A l : ℝ) := by exact_mod_cast availCard_pos hx l
  have he : (∑ w ∈ B, pairMass G q v x l w) ≤ J := by
    refine (sum_le_sum fun w _ => pair_bound G q v x hx l w).trans ?_
    rw [sum_const, nsmul_eq_mul, pInv, mul_one_div, div_le_iff₀ hp]
    exact hb
  refine le_trans ?_ (add_le_add he le_rfl)
  rw [← inter_eq_right.mpr hs, ← filter_mem_eq_inter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  by_cases h : l ≠ w ∧ ¬ G.Adj l w
  · have hn : w ∉ B := by simp [B, h.1.symm, h.2]
    rw [if_neg hn, if_pos h, zero_add]
  · have hb' : w ∈ B := by
      by_cases e : l = w
      · exact mem_insert.mpr (.inl e.symm)
      · exact mem_insert.mpr (.inr (mem_inter.mpr
          ⟨(G.mem_neighborFinset ..).mpr (by by_contra hn; exact h ⟨e,hn⟩),hw⟩))
    rw [if_pos hb', if_neg h, add_zero]

/-- Removing diagonal and adjacent pairs costs at most J per contact. -/
theorem count (hx : x ∈ Ω G L) {J : ℝ} (hJ : 0 ≤ J)
    (ho : ∀ l ∈ T, (A l : ℝ) ≤ 4 * ((P v ∩ P l).card : ℝ))
    (ha : ∀ l ∈ T, 1 + ((G.neighborFinset l ∩ T).card : ℝ) ≤ J * A l) :
    (T.card : ℝ) ≤ 32 * (1 + J) * A v +
      ∑ l ∈ T, ∑ w ∈ T, if l ≠ w ∧ ¬ G.Adj l w then pairMass G q v x l w else 0 := by
  let F := ∑ l ∈ T, ∑ w ∈ T, if l ≠ w ∧ ¬ G.Adj l w then pairMass G q v x l w else 0
  have hf : 0 ≤ F := by
    refine sum_nonneg fun l _ => sum_nonneg fun w _ => ?_
    split
    · unfold pairMass
      refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
      split
      · exact mul_nonneg (pInv_nonneg _ _ _ _) (pInv_nonneg _ _ _ _)
      · exact le_rfl
    · exact le_rfl
  have bound := sum_le_sum fun l hl => dependent_row G q v x T hx l hl (ha l hl)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at bound
  have hmain : (T.card : ℝ) ^ 2 ≤ 16 * A v * (T.card * J + F) :=
    (color_square G q v x T hx ho).trans (mul_le_mul_of_nonneg_left bound (by positivity))
  change (T.card : ℝ) ≤ 32 * (1 + J) * A v + F
  by_cases hh : (T.card : ℝ) ≤ 32 * (1 + J) * A v
  · exact hh.trans (le_add_of_nonneg_right hf)
  have hpos : 0 < (T.card : ℝ) := lt_of_le_of_lt (by positivity) (not_le.mp hh)
  by_contra! h
  have hsmall : F ≤ T.card := (le_add_of_nonneg_left (by positivity :
      0 ≤ 32 * (1 + J) * A v)).trans h.le
  have hlarge := mul_lt_mul_of_pos_right (not_le.mp hh) hpos
  linarith only [hmain, hlarge, sq_nonneg (T.card : ℝ),
    mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (A v : ℝ) by positivity)]

end
end Endpoint.PaletteFloor.Collision
