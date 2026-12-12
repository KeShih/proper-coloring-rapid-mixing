import Endpoint.PaletteFloorIncomingBadTilt

/-! # Lifting tilted exception bounds to the original coloring law -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Release Endpoint.External

namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q d c c₂ : ℕ}
    {Y : I → Finset V} {S : Finset V} {κ u : ℝ}
    (r : ℝ) (ha : IsAggregator (aggregate G Y S (range q).card κ) u)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hS : ∀ i, Disjoint S (Y i)) (hq : 0 < q) (hdeg : ∀ v, G.degree v ≤ q)
    (hd : ∀ i, Near G (range q) (Y i) d)
    (hscale : 384000 * Real.exp 9 * d ≤ (q : ℝ)) (hc : 68000 * Real.exp 9 ≤ (c : ℝ))
    (hlarge : 2 * c ≤ q)

local notation "P" => (range q)
local notation "m" => (incomingMass G P Y S κ r)

include ha hY hS hq hdeg hd hscale hc hlarge in
theorem discard_transfer (i : I) (l : Y i)
    (hclass : ∀ s ∈ Ω G (unifList q),
      let T := Ω (G.induce (Y i : Set V)) (exteriorList G P (Y i) s)
      1000 * (∑ x ∈ T with c₂ < (users x (x l)).card, m (paste (Y i) s x) i l.val) ≤
        ∑ x ∈ T, m (paste (Y i) s x) i l.val)
    (f : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => if discard G P (Y i) c c₂ l x then m x i l.val else 0) ≤
      8 / 1000 * meanSquare G q f (fun x => m x i l.val) + 3 * blockVar G P (Y i) f := by
  have hq' : 0 < (range q).card := by simpa
  have hdeg' : ∀ v, G.degree v ≤ (range q).card := by simpa
  have hm (x : V → ℕ) := incoming_row_bounds r ha hY hS hq' hdeg' x i l.val
  refine (event_transfer G P (Y i) (discard G P (Y i) c c₂ l)
    (fun x => m x i l.val) f (κ := 2 / 1000) (by norm_num) (fun x _ => hm x) ?_).trans ?_
  · intro s hs
    dsimp only
    simp only [discard_paste G P (Y i) hq']
    exact discard_board (exterior_dense G P (Y i) (hd i) s)
      (incoming_row_tilt r ha hY hq' hdeg' i l.val s)
      (Real.one_le_exp_iff.mpr (by norm_num)) (fun _ _ => (hm _).1)
      (by simpa using hscale) hc (by simpa using hlarge) l (hclass s hs)
  · rw [show (4 : ℝ) * (2/1000) = 8/1000 by norm_num]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num)
      (finE_nonneg _ fun _ _ => finVar_nonneg _ _))

private theorem mean_subtype (f : (V → ℕ) → ℝ) (T : Finset V)
    (g : V → (V → ℕ) → ℝ) :
    (∑ l : T, meanSquare G q f (g l.val)) =
      meanSquare G q f (fun x => ∑ l ∈ T, g l x) := by
  rw [← sum_subtype T (fun _ => Iff.rfl) (fun l => meanSquare G q f (g l))]
  simp only [meanSquare, ← finE_sum, mul_sum]

include ha hY hq hd in
theorem sum_row_estimates (B : BlockPartition G q) (e : I ↪ Fin B.blocks)
    (he : ∀ i, Y i = B.part (e i)) (f : (V → ℕ) → ℝ)
    (h : ∀ i, ∀ l : Y i,
      meanSquare G q f (fun x => if discard G P (Y i) c c₂ l x then m x i l.val else 0) ≤
        8 / 1000 * meanSquare G q f (fun x => m x i l.val) + 3 * blockVar G P (Y i) f) :
    meanSquare G q f (fun x => ∑ i, ∑ l : Y i,
      if discard G P (Y i) c c₂ l x then m x i l.val else 0) ≤
      8 / 1000 * meanSquare G q f (edgeWeight G P Y S κ r) + 6 * q * blockError B f := by
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun l _ => h i l
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, ← mul_sum] at hs
  have ht (i : I) :
      (∑ l : Y i, meanSquare G q f (fun x => m x i l.val)) =
      meanSquare G q f (fun x => ∑ l ∈ Y i, m x i l) :=
    mean_subtype f (Y i) (fun v x => m x i v)
  simp_rw [ht] at hs
  simp only [meanSquare, ← finE_sum, ← mul_sum] at hs
  refine hs.trans (add_le_add (mul_le_mul_of_nonneg_left (meanSquare_mono f ?_) (by norm_num)) ?_)
  · exact incomingMass_le_edgeWeight G P Y S κ r ha (by simpa) hY
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (island_vars_le B e he f) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hh : (Y i).card ≤ 2 * q := by
      have h₀ := (hd i).small
      have h₁ := (hd i).upper
      rw [card_range] at h₀ h₁
      omega
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (finE_nonneg _ fun _ _ => finVar_nonneg _ _)
    exact_mod_cast (show (Y i).card * 3 ≤ 6 * q by omega)

end
end Endpoint.PaletteFloor
