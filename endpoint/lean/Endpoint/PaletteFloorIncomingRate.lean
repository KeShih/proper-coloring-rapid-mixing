import Endpoint.PaletteFloorIncomingSum
import Endpoint.PaletteFloorGeometry

/-! # Parent rates and the incidence cutoff on incoming edges -/

open Finset ColoringFiveQuarters Endpoint.Geometry
open scoped Classical

namespace Endpoint.PaletteFloor.Inbound
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {S : Finset V} {κ c : ℝ}

theorem rate_bounds (r : ℝ)
    (ha : IsAggregator (aggregate G Y S (range q).card κ) c)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hS : ∀ i, Disjoint S (Y i))
    (v : V) (x : V → ℕ) : 0 ≤ rate G q Y S κ r v x ∧ rate G q Y S κ r v x ≤ 1 := by
  unfold rate omega
  refine ⟨parentWeight_nonneg Y S (fun _ => (attenuate_pos _).le)
    (fun _ => ha.value_nonneg _ _ _) v, ?_⟩
  by_cases hv : ∃ i, v ∈ Y i
  · obtain ⟨i, hi⟩ := hv
    rw [parentWeight_mem Y S hY hS _ _ hi]
    exact ha.value_le_one (islandExcess G (range q) Y κ x)
      (b := siteWeight G (range q) r x) (fun _ => attenuate_le _) _
  push Not at hv
  simp only [parentWeight, if_neg (hv _), sum_const_zero, add_zero]
  split
  · exact attenuate_le _
  · exact zero_le_one

/-- A parent with too many neighbors in an external island lies in neither
the active singleton set nor any island. -/
theorem rate_zero (r : ℝ)
    (_ha : IsAggregator (aggregate G Y S (range q).card κ) c)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (_hS : ∀ i, Disjoint S (Y i))
    (hrow : ∀ i, ∀ l ∈ Y i, 100 * (G.neighborFinset l \ Y i).card ≤ q)
    (hcontact : ∀ v ∈ S, ∀ i, 100 * (G.neighborFinset v ∩ Y i).card ≤ q)
    (i : I) (v : V) (hv : v ∉ Y i)
    (hne : ¬ 100 * (G.neighborFinset v ∩ Y i).card ≤ q) :
    rate G q Y S κ r v = fun _ => 0 := by
  have hs : v ∉ S := fun h => hne (hcontact _ h i)
  have ho (j : I) : v ∉ Y j := by
    intro hj
    have hd : Disjoint (Y i) (Y j) := hY (fun h => hv (h.symm ▸ hj))
    have hsub : G.neighborFinset v ∩ Y i ⊆ G.neighborFinset v \ Y j :=
      fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1, disjoint_left.mp hd (mem_inter.mp h).2⟩
    exact hne ((Nat.mul_le_mul_left _ (card_le_card hsub)).trans (hrow j v hj))
  funext x
  simp only [rate, omega, parentWeight, if_neg hs, if_neg (ho _), sum_const_zero, add_zero]

theorem middle_contact {J : Finset V} {t a : ℝ}
    (v : V) (hv : v ∈ TwoHop.middle G q J t a) (i : ↥J) :
    100 * (G.neighborFinset v ∩ island G q t a i.val).card ≤ q := by
  have hh := (mem_filter.mp (mem_filter.mp hv).1).2 i.val i.property
  unfold degreeIn Geometry.size at hh
  exact_mod_cast (show 100 * ((G.neighborFinset v ∩ island G q t a i.val).card : ℝ) ≤ q by
    linarith)

theorem boundary_row {P : External.BlockPartition G q} {η χ M : ℝ}
    {d : ℕ} {S₀ S₁ S₂ : Finset V}
    (h : BoundaryData P Y S S₀ S₁ S₂ η χ M d) (hη : η ≤ 1 / 100)
    (i : I) (l : V) (hl : l ∈ Y i) :
    100 * (G.neighborFinset l \ Y i).card ≤ q := by
  have hh := (h.row i l hl).trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg q))
  exact_mod_cast (show 100 * ((G.neighborFinset l \ Y i).card : ℝ) ≤ q by linarith)

end
end Endpoint.PaletteFloor.Inbound
