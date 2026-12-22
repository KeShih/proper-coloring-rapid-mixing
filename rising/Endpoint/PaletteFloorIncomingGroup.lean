import Endpoint.PaletteFloorIncomingLargeSumCore

/-! # Directed contact totals in the normalization of the palette sum -/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor.Inbound
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {Y : I → Finset V} {S : Finset V} {κ r : ℝ} {f : (V → ℕ) → ℝ}


local notation "m" => (rate G q Y S κ r)
local notation "L" => (unifList q)
local notation "R" => (meanSquare G q f (weightedCount G q Y S κ r))

theorem bill_total (hq : 0 < q) :
    bill G Y (fun _ _ v => meanSquare G q f (m v)) / q =
      meanSquare G q f (fun x => ∑ i, ∑ l ∈ Y i,
        incomingMass G (range q) Y S κ r x i l) := by
  rw [div_eq_iff (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0), mul_comm]
  have h := bill_rows (G := G) (Y := Y) (S := S) (κ := κ) (r := r) (f := f)
    hq (fun _ _ _ => True)
  simpa only [if_true, Finset.sum_coe_sort] using h

theorem bill_defects (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hq : 0 < q) (hd : ∀ v, G.degree v ≤ q) (hm : ∀ v x, 0 ≤ m v x) :
    bill G Y (fun _ l v => meanSquare G q f (fun x =>
      if l.val ∈ Link.defects (G.neighborFinset v) (range q) x then m v x else 0)) ≤
      2 * ((q : ℝ) * R) := by
  apply le_trans (bill_count hY hm (fun x v => Link.defects (G.neighborFinset v) (range q) x))
  rw [← rate_sum hq, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← meanSquare_smul]
  apply meanSquare_mono
  intro x
  have hc := Link.neighbor_defects G L x v (by simpa [unifList] using hd v)
  rw [mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (hm _ _)

theorem bill_wide (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hq : 0 < q) (hd : ∀ v, G.degree v ≤ q) (hm : ∀ v x, 0 ≤ m v x) :
    bill G Y (fun _ _ v => meanSquare G q f (fun x =>
      if q ≤ 100 * availCard G L x v then m v x else 0)) ≤
      100 * ((q : ℝ) * R) := by
  rw [bill_mean, ← rate_sum hq, meanSquare_sum, ← meanSquare_smul]
  refine meanSquare_mono _ fun x => ?_
  refine (bill_flip hY (fun v _ =>
    if q ≤ 100 * availCard G L x v then m v x else 0)
    (fun v _ => by split; exact hm v x; exact le_rfl)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  split
  · rename_i h
    rw [mul_left_comm (100 : ℝ), mul_comm _ (m v x)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hd v).trans h) (hm _ _)
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (hm _ _) (Nat.cast_nonneg _))


end
end Endpoint.PaletteFloor.Inbound
