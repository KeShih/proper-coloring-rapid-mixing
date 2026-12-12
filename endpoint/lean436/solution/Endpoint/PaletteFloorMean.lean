import Endpoint.PaletteFloorNormalization

/-! # The weighted palette sum under the original coloring law -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {S : Finset V} {κ η b χ : ℝ}

theorem meanSquare_const {f : (V → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1)
    (a : ℝ) : meanSquare G q f (fun _ => a) = a := by
  unfold meanSquare
  simp only [mul_comm (_ ^ 2) a, finE_smul]
  simpa only [finNormSq, finInner, sq, mul_one] using congrArg (a * ·) hf

theorem paletteMoment_eq (f : (V → ℕ) → ℝ) (r : ℝ) :
    paletteMoment G q S f r =
      meanSquare G q f (fun x => ∑ s ∈ S, siteWeight G (range q) r x s) := by
  unfold paletteMoment meanSquare
  rw [← finE_sum]
  simp_rw [← mul_sum]
  rfl

theorem edge_mean (f : (V → ℕ) → ℝ) (r : ℝ) :
    meanSquare G q f (edgeWeight G (range q) Y S κ r) =
      meanSquare G q f (singletonWeight G (range q) Y S r) +
      meanSquare G q f (islandWeight G (range q) Y S κ r) :=
  meanSquare_add f _ _

def weightedCount (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (Y : I → Finset V) (S : Finset V) (κ r : ℝ) (x : V → ℕ) : ℝ :=
  ∑ v, omega G (range q) Y S κ r x v * availCard G (unifList q) x v / q

theorem weighted_normalized
    (ha : IsAggregator (aggregate G Y S (range q).card κ) (244 * κ * η))
    (hq : 0 < q) (hκ : 0 < κ) (hb : 0 < b) (hχ : 0 < χ)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hcontact : ∀ s ∈ S, χ * q ≤ 100 * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ))
    {f : (V → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) :
    let r := 10 * b * χ * q
    meanSquare G q f (weightedCount G q Y S κ r) ≤
      (200 * (10 * b) + 8 * κ) * meanSquare G q f (edgeWeight G (range q) Y S κ r) +
        Fintype.card V * Real.exp (-(b * χ * q)) := by
  intro r
  have hw (x : V → ℕ) := weighted_palette ha (by simpa using hq) hκ.le
    (show 0 ≤ 10 * b by positivity) hY (χ := χ) (by simpa using hcontact) x
  simp only [card_range] at hw
  refine (meanSquare_mono (G := G) (q := q) f hw).trans ?_
  rw [meanSquare_add, meanSquare_smul, meanSquare_const hf]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [show 0 ≤ b * χ * (q : ℝ) by positivity])) (by positivity))

theorem weightedCount_nonneg
    (ha : IsAggregator (aggregate G Y S (range q).card κ) (244 * κ * η))
    (r : ℝ) (x : V → ℕ) : 0 ≤ weightedCount G q Y S κ r x := by
  apply sum_nonneg
  intro v _
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg _ (Nat.cast_nonneg _)
  unfold omega parentWeight
  apply add_nonneg
  · split
    · exact (attenuate_pos _).le
    · exact le_rfl
  apply sum_nonneg
  intro i _
  split
  · exact ha.value_nonneg _ _ _
  · exact le_rfl

end
end Endpoint.PaletteFloor
