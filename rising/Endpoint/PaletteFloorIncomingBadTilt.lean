import Endpoint.PaletteFloorIncomingBadBoard
import Endpoint.PaletteFloorNormalization

/-! # The weight of one receiving row and its conditional tilt -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Release

namespace Endpoint.PaletteFloor
noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C}
    {Y : I → Finset V} {S : Finset V} {κ u : ℝ}
    (r : ℝ) (ha : IsAggregator (aggregate G Y S P.card κ) u)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hS : ∀ i, Disjoint S (Y i)) (hq : 0 < P.card) (hdeg : ∀ v, G.degree v ≤ P.card)

include ha hY hS hq hdeg in
theorem incoming_row_bounds (x : V → C) (i : I) (l : V) :
    0 ≤ incomingMass G P Y S κ r x i l ∧ incomingMass G P Y S κ r x i l ≤ 1 := by
  have hq' : (0 : ℝ) < P.card := by exact_mod_cast hq
  refine ⟨incoming_nonneg G Y S hq' (fun _ => (attenuate_pos _).le)
    (fun _ => ha.value_nonneg _ _ _) i l, ?_⟩
  unfold incomingMass incoming
  rw [div_le_iff₀ hq', one_mul]
  have hb (v : V) : omega G P Y S κ r x v ≤ 1 := by
    by_cases h : ∃ j, v ∈ Y j
    · obtain ⟨j,hj⟩ := h
      rw [omega, parentWeight_mem Y S hY hS _ _ hj]
      exact ha.value_le_one _ (fun _ => attenuate_le _) j
    · push Not at h
      simp only [omega, parentWeight, if_neg (h _), sum_const_zero, add_zero]
      split
      · exact attenuate_le _
      · exact zero_le_one
  refine le_trans (sum_le_sum (s := G.neighborFinset l \ Y i) (fun v _ => hb v)) ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr ((card_le_card sdiff_subset).trans
    ((G.card_neighborFinset_eq_degree l).le.trans (hdeg l)))

include ha hY hq hdeg in
theorem incoming_row_tilt (i : I) (l : V) (s : V → C) :
    Tilt (G.induce (Y i : Set V)) (exteriorList G P (Y i) s) (Real.exp 9)
      (fun x => incomingMass G P Y S κ r (paste (Y i) s x) i l) := by
  intro x _ y _ hc
  let a := paste (Y i) s x
  let b := paste (Y i) s y
  have he : changedCount a b ≤ 3 := by
    unfold changedCount a b
    rw [paste_distance]
    exact_mod_cast hc
  have hn : 0 ≤ incomingMass G P Y S κ r b i l :=
    incoming_nonneg G Y S (by exact_mod_cast hq : (0 : ℝ) < P.card)
      (fun _ => (attenuate_pos _).le) (fun _ => ha.value_nonneg _ _ _) i l
  exact (incoming_change r ha hY hq hdeg a b i l).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hn)

end
end Endpoint.PaletteFloor
