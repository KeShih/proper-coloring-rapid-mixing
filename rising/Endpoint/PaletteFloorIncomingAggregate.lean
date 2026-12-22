import Endpoint.PaletteFloorIncomingGroup
import Endpoint.PaletteFloorIncomingRate
import Endpoint.PaletteFloorIncomingBad
import Endpoint.PaletteFloorIncomingPair
import Endpoint.PaletteFloorIncomingLargeSum
import Endpoint.PaletteFloorIncomingAlgebra

/-! # Summing the seven cases of the incoming edge bound -/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor.Inbound
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {Y : I → Finset V} {S : Finset V} {κ r : ℝ} {f : (V → ℕ) → ℝ}


variable {k C a : ℝ} {c c₂ d : ℕ}

local notation "m" => (rate G q Y S κ r)
local notation "L" => (unifList q)
local notation "X" => (Ω G (unifList q))
local notation "P" => (range q)
local notation "R" => (meanSquare G q f (weightedCount G q Y S κ r))
local notation "D" => (finInner (Ω G (unifList q)) f (Lop G (unifList q) f))

variable (ha : IsAggregator (aggregate G Y S (range q).card κ) a)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hS : ∀ i, Disjoint S (Y i))
    (hrow : ∀ i, ∀ l ∈ Y i, 100 * (G.neighborFinset l \ Y i).card ≤ q)
    (hcontact : ∀ v ∈ S, ∀ i, 100 * (G.neighborFinset v ∩ Y i).card ≤ q)
    (hq : 0 < q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (hd : ∀ i, Near G (range q) (Y i) d)
    (hsize : 20 * (c₂ * (2*d)) ≤ q) (hk : 100 ≤ k)

include ha hY hS hrow hcontact hq hdeg hd hsize hk

theorem estimate_pair (i : I) (l : ↥(Y i)) (v : V) (hv : v ∈ G.neighborFinset l.val \ Y i) :
    meanSquare G q f (m v) ≤
      meanSquare G q f (fun x => if discard G P (Y i) c c₂ l x then m v x else 0) +
      meanSquare G q f (fun x => if smallContact G P Y κ x i l then m v x else 0) +
      meanSquare G q f (fun x => if l.val ∈ largeContacts G q Y κ c k x v then m v x else 0) +
      meanSquare G q f (fun x => if q ≤ 100 * availCard G L x v then m v x else 0) +
      pairCost c₂ * (1 + k) * meanSquare G q f (fun x =>
        if l.val ∈ Link.defects (G.neighborFinset v) P x then m v x else 0) +
      16 * finNormSq X (Qv G L l.val f) + pairCost c₂ * q * blockVar G P (Y i) f := by
  obtain ⟨hadj,hv⟩ := mem_sdiff.mp hv
  have hvl := ((G.mem_neighborFinset ..).mp hadj).symm
  have hp : 0 < (range q).card := by simpa
  have hl (v) : G.degree v ≤ (range q).card := by rw [card_range]; exact (Nat.le_add_right _ _).trans (hdeg _)
  by_cases hU : 100 * (G.neighborFinset v ∩ Y i).card ≤ q
  · exact incoming_pair (i := i) (l := l) (m v) (rate_bounds r ha hY hS v)
      (fun x y => omega_change r ha hY hp hl x y v) (hd i) hsize hvl hU hk f
  · rw [rate_zero r ha hY hS hrow hcontact i v hv hU]
    have h₁ := pairCost_nonneg c₂
    have h₂ := finNormSq_nonneg X (Qv G L l.val f)
    have h₃ : 0 ≤ blockVar G P (Y i) f := finE_nonneg _ fun _ _ => finVar_nonneg _ _
    simp only [ite_self, meanSquare, mul_zero, finE, sum_const_zero, zero_div, add_zero, zero_add]
    positivity

set_option maxHeartbeats 800000 in
theorem estimate_all (B : BlockPartition G q) (e : I ↪ Fin B.blocks)
    (he : ∀ i, Y i = B.part (e i)) (hB : B.Covers)
    (hscale : 384000 * Real.exp 9 * d ≤ q)
    (hc : 68000 * Real.exp 9 ≤ c) (hlarge : 2 * c ≤ q)
    (hc₂ : 20000000 * Real.exp 9 ≤ c₂) (hκ : 0 < κ)
    (hC : scalarCost c (pairCost c₂) ≤ C) :
    meanSquare G q f (fun x => ∑ i, ∑ l ∈ Y i, incomingMass G (range q) Y S κ r x i l) ≤
      8 / 1000 * meanSquare G q f (edgeWeight G P Y S κ r) +
      meanSquare G q f (islandWeight G P Y S κ r) / 4 +
      C * (1 + k + 1 / (k * κ)) * R + C * q ^ 2 * blockError B f := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' (v) : G.degree v ≤ q := (Nat.le_add_right _ _).trans (hdeg _)
  have hD : 0 ≤ D := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  have hm := rate_bounds r ha hY hS
  have hn := fun v x => (hm v x).1
  have hR : 0 ≤ R := finE_nonneg _ fun x _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun v _ =>
    div_nonneg (mul_nonneg (hn v x) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hL := pairCost_nonneg c₂
  have h₀ : 0 ≤ k := by linarith
  rw [← bill_total hq]
  apply combine hq' hR (blockError_nonneg B f) hD hL hk hκ hC (energy_le_blockError hB hq f)
  have hub := bill_mono
    (estimate_pair (f := f) (r := r) (c := c) ha hY hS hrow hcontact hq hdeg hd hsize hk)
  simp only [bill_add, bill_smul] at hub
  apply hub.trans
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · rw [bill_rows hq (fun i l x => discard G P (Y i) c c₂ l x)]
    exact mul_le_mul_of_nonneg_left
      (discard_sum r ha hY hS hq hd' hd hscale hc hlarge hc₂ B e he f) (by positivity)
  · rw [bill_rows hq (fun i l x => smallContact G P Y κ x i l)]
    exact mul_le_mul_of_nonneg_left (smallContact_test r ha hd f) (by positivity)
  · refine (bill_count hY hn (largeContacts G q Y κ c k)).trans
      (large_sum hY hdeg hq hκ hk (fun v x _ => hm v x) ?_ f)
    intro v x _ y _ h
    have hs := omega_change r ha hY (by simpa using hq)
      (by simpa using hd') x y v
    exact hs.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by have : changedCount x y ≤ 2 := by unfold changedCount; exact_mod_cast h
          linarith)) (hn v y))
  · exact bill_wide hY hq hd' hn
  · exact mul_le_mul_of_nonneg_left (bill_defects hY hq hd' hn) (by positivity)
  · rw [finInner_Lop_eq_sum_normSq]
    have Z := bill_site hY hd' (fun l => finNormSq X (Qv G L l f))
      (fun l => finNormSq_nonneg _ _)
    exact mul_le_mul_of_nonneg_left Z (by norm_num : (0:ℝ) ≤ 16)
  · refine mul_le_mul_of_nonneg_left (bill_block B e he hd' ?_ f) (by positivity)
    intro i
    have h₁ := (hd i).upper
    have h₂ := (hd i).small
    rw [card_range] at h₁ h₂
    omega


end
end Endpoint.PaletteFloor.Inbound
