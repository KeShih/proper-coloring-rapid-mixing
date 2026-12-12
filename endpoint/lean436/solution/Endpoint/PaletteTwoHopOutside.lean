import Endpoint.PaletteTwoHopDegree
import Endpoint.PaletteWeightsGraphBudget
import Endpoint.Geometry

/-! # Singleton attachment weights and the island partition -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
open PaletteFloor
noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)

/-- The contribution of the singleton parents in the first attachment class. -/
def boundaryWeight (S S₁ : Finset V) (r : ℝ) (x : V → C) : ℝ :=
  ∑ s ∈ S₁, taper G P r x s * (outside G S s : ℝ) / P.card

theorem boundaryWeight_nonneg (S S₁ : Finset V) (r : ℝ) (x : V → C) :
    0 ≤ boundaryWeight G P S S₁ r x :=
  sum_nonneg fun _ _ => div_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- Sites in the second attachment class contribute at most their taper,
even if all their neighbors are in islands. -/
theorem cost_div_le (S S₀ S₁ S₂ : Finset V) (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (hpart : S \ S₀ ⊆ S₁ ∪ S₂) (hq : 0 < P.card) (r : ℝ) (x : V → C) :
    cost G P S S₀ r x / P.card ≤ boundaryWeight G P S S₁ (10 * r) x +
      Phi G P S₂ (10 * r) x := by
  let F (s : V) := taper G P (10 * r) x s * (outside G S s : ℝ) / P.card
  have hF (s : V) : 0 ≤ F s :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hupper (s : V) : F s ≤ taper G P (10 * r) x s := by
    apply (div_le_iff₀ (show (0 : ℝ) < P.card by exact_mod_cast hq)).mpr
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Nat.cast_le.mpr ((card_le_card (show G.neighborFinset s \ S ⊆ G.neighborFinset s
      from sdiff_subset)).trans ((G.card_neighborFinset_eq_degree s).le.trans
        ((Nat.le_add_right _ _).trans (hd s))))
  rw [cost, sum_div]
  calc
    _ ≤ ∑ s ∈ S₁ ∪ S₂, F s := sum_le_sum_of_subset_of_nonneg hpart (fun s _ _ => hF s)
    _ ≤ ∑ s ∈ S₁, F s + ∑ s ∈ S₂, F s := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun s _ => hF s)
    _ ≤ _ := add_le_add le_rfl (sum_le_sum fun s _ => hupper s)

variable (Y : I → Finset V) {S : Finset V}

theorem outside_eq_card (hS : S = (univ.biUnion Y)ᶜ) (s : V) :
    outside G S s = (G.neighborFinset s ∩ univ.biUnion Y).card := by
  unfold outside
  congr 1
  ext v
  simp [hS]

theorem outside_eq_degreeIn_sum (hS : S = (univ.biUnion Y)ᶜ)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (s : V) :
    (outside G S s : ℝ) = ∑ i, Geometry.degreeIn G (Y i) s := by
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint Y := fun _ _ _ _ hne => hY hne
  have count (T : Finset V) : ((G.neighborFinset s ∩ T).card : ℝ) =
      ∑ l ∈ T, if l ∈ G.neighborFinset s then (1 : ℝ) else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_comm]
  simp only [outside_eq_card G Y hS, Geometry.degreeIn, Geometry.size, count, sum_biUnion hd]

/-- Singleton-to-island edges contribute once to the total width. Each
edge between two islands contributes once from each endpoint. -/
theorem sum_width_eq (hS : S = (univ.biUnion Y)ᶜ)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (q : ℝ) :
    (∑ i, width G Y q i) = ((∑ s ∈ S, (outside G S s : ℝ)) +
        ∑ i, Geometry.edges G (Y i) (univ.biUnion Y \ Y i)) / q := by
  have split (i : I) : (boundary G (Y i) : ℝ) =
      Geometry.edges G S (Y i) + Geometry.edges G (Y i) (univ.biUnion Y \ Y i) := by
    rw [Geometry.edges_comm G S (Y i)]
    simp only [boundary, Geometry.edges, Geometry.degreeIn, Geometry.size, Nat.cast_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have he : G.neighborFinset v \ Y i =
        (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ (univ.biUnion Y \ Y i)) := by
      ext w
      have hi : w ∈ Y i → w ∈ univ.biUnion Y :=
        fun hw => mem_biUnion.mpr ⟨i, mem_univ _, hw⟩
      simp only [hS, mem_sdiff, mem_union, mem_inter, mem_compl]
      tauto
    rw [he, card_union_of_disjoint, Nat.cast_add]
    exact disjoint_left.mpr fun _ hw hw' =>
      (mem_compl.mp (hS ▸ (mem_inter.mp hw).2)) (mem_sdiff.mp (mem_inter.mp hw').2).1
  simp only [width, ← sum_div, split, sum_add_distrib, outside_eq_degreeIn_sum G Y hS hY]
  rw [sum_comm (s := S)]
  rfl

/-- The singleton part of the directed edge mass is the attachment term
in the two-hop inequality, with identical normalization. -/
theorem edgeWeight_eq_outside (hS : S = (univ.biUnion Y)ᶜ)
    (S₁ : Finset V) (κ r : ℝ) (x : V → C) :
    edgeWeight G P Y S₁ κ r x = boundaryWeight G P S S₁ r x +
      ∑ i, width G Y P.card i * commonWeight G P Y S₁ κ r x i := by
  simp only [edgeWeight, boundaryWeight, outside_eq_card G Y hS]
  rfl

end
end Endpoint.TwoHop
