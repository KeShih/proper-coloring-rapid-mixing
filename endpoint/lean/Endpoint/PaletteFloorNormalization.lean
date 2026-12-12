import Endpoint.PaletteFloorAll
import Endpoint.PaletteFloorAbsorbGraph
import Endpoint.PaletteFloorEdge
import Endpoint.PaletteWeights

/-! # The high-parent and palette estimates in a common normalization -/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {S : Finset V} {κ η b χ M C : ℝ}

theorem island_vars_le (P : BlockPartition G q)
    (e : I ↪ Fin P.blocks) (he : ∀ i, Y i = P.part (e i)) (f : (V → ℕ) → ℝ) :
    ∑ i, blockVar G (range q) (Y i) f ≤ blockError P f := by
  simp_rw [he]
  have h := sum_le_sum_of_subset_of_nonneg (s := univ.map e)
    (t := (univ : Finset (Fin P.blocks))) (f := fun j => blockVar G (range q) (P.part j) f)
    (subset_univ _) (fun _ _ _ => finE_nonneg _ fun _ _ => finVar_nonneg _ _)
  rw [sum_map] at h
  exact h

/-- The constant is independent of the threshold and of the link deficit. -/
def highConstant (M : ℝ) : ℝ :=
  8 * (1 + 8 * M + 4 * (40 + 4 * Real.exp 6)) + 4 * (2 + 4 * (40 + 4 * Real.exp 6))

private theorem high_cost {D E q : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hM : 0 ≤ M)
    (hC : highConstant M ≤ C) (hk : 0 < κ) (hE : 0 ≤ E) (hD : 0 ≤ D) (hq : 0 ≤ q) :
    (1 + 8 * M / b + 4 * (40 + 4 * Real.exp 6)) * (8 * κ * E) +
      (2 + 4 * (40 + 4 * Real.exp 6)) * (4 * q) * D ≤
      C * (κ / b) * E + C * q * D := by
  unfold highConstant at hC
  have hp := Real.exp_pos (6 : ℝ)
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ κ / b)) hE)) ?_
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hE
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hb₁ hp.le]
  · apply mul_le_mul_of_nonneg_right _ hD
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

variable (r : ℝ)

def highTotal (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (Y : I → Finset V) (S : Finset V) (κ b χ : ℝ) (x : V → ℕ) : ℝ :=
  ∑ i, highMass G (range q) (Y i) b χ (fun s => commonWeight G (range q) Y S κ r s i) x

def meanSquare (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (f w : (V → ℕ) → ℝ) : ℝ :=
  finE (Ω G (unifList q)) (fun x => f x ^ 2 * w x)

theorem meanSquare_mono (f : (V → ℕ) → ℝ) {w w' : (V → ℕ) → ℝ} (h : ∀ x, w x ≤ w' x) :
    meanSquare G q f w ≤ meanSquare G q f w' :=
  finE_mono _ fun x _ => mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

theorem meanSquare_add (f w w' : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => w x + w' x) = meanSquare G q f w + meanSquare G q f w' := by
  simp only [meanSquare, mul_add, finE, sum_add_distrib, add_div]

theorem meanSquare_smul (f w : (V → ℕ) → ℝ) (a : ℝ) :
    meanSquare G q f (fun x => a * w x) = a * meanSquare G q f w := by
  simp only [meanSquare, mul_left_comm (_ ^ 2) a, finE_smul]

local notation "P₀" => (range q)

theorem high_normalized (P : BlockPartition G q)
    (e : I ↪ Fin P.blocks) (he : ∀ i, Y i = P.part (e i))
    (hq : 0 < q) (hκ : 0 < κ)
    (ha : IsAggregator (aggregate G Y S (range q).card κ) (244 * κ * η))
    {d : ℕ} (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hd : ∀ i, Near G P₀ (Y i) d)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hχ : 0 ≤ χ) (hM : 0 ≤ M)
    (hedge : ∀ i, (boundary G (Y i) : ℝ) ≤ M * χ * q ^ 2)
    (hC : highConstant M ≤ C) (f : (V → ℕ) → ℝ) :
    meanSquare G q f (highTotal r G q Y S κ b χ) ≤
      C * (κ / b) * meanSquare G q f (edgeWeight G P₀ Y S κ r) + C * q * blockError P f := by
  have hq' : 0 < (range q).card := by simpa
  have ht := all_high_test r ha hκ hq' hY hd hb hχ hM (by simpa using hedge) f
  rw [← finE_sum] at ht
  simp_rw [← mul_sum] at ht
  have hi (x : V → ℕ) := incomingMass_le_edgeWeight G P₀ Y S κ r ha hq' hY x
  have hn (x : V → ℕ) : 0 ≤ ∑ i, ∑ l ∈ Y i, incomingMass G P₀ Y S κ r x i l := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro l _
    exact incoming_nonneg G Y S (by exact_mod_cast hq') (fun _ => (attenuate_pos _).le)
      (fun _ => ha.value_nonneg _ _ _) _ _
  have he' : 0 ≤ meanSquare G q f (edgeWeight G P₀ Y S κ r) :=
    finE_nonneg _ fun x _ => mul_nonneg (sq_nonneg _) ((hn x).trans (hi x))
  refine ht.trans (le_trans ?_ (high_cost hb hb₁ hM hC hκ he' (blockError_nonneg P f)
    (Nat.cast_nonneg q)))
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (meanSquare_mono f hi) (by positivity)) (by positivity)) ?_
  rw [card_range]
  exact mul_le_mul_of_nonneg_left (island_vars_le P e he f) (by positivity)

end
end Endpoint.PaletteFloor
