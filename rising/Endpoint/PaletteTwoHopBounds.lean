import Endpoint.PaletteTwoHopCount
import Endpoint.Geometry

/-! # Two lower estimates for the number of unique-blocker paths -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (S : Finset V)
  (hd : ∀ i, G.degree i + 2 ≤ P.card) (x : V → C) (hx : x ∈ Ω G (fun _ => P))
  (s : V)

local notation "q" => (P.card : ℝ)
local notation "Z" => (A G P x s : ℝ)
local notation "B" => (contacts G S s)

include hd hx

private theorem per_neighbor (w : V) (hw : G.Adj s w) :
    ((ends G S s w).card : ℝ) ≤ (paths G P S x s w).card + 4 * Z + 2 * q * F G P x s w ∧
    q ≤ (paths G P S x s w).card + 5 * Z + 2 * q * F G P x s w +
      Geometry.degreeIn G (G.neighborFinset s) w + outside G S w := by
  by_cases hb : b G P x s w ≤ A G P x s
  · obtain ⟨h₁,h₂⟩ := small_b G P S x s w hd hw hb
    have hf := mul_nonneg (show 0 ≤ 2 * q by positivity) (F_nonneg G P x s w)
    constructor
    · exact (show ((ends G S s w).card : ℝ) ≤ (paths G P S x s w).card + 4 * Z by
        exact_mod_cast h₁).trans (le_add_of_nonneg_right hf)
    · have h₂' : q ≤ (paths G P S x s w).card + 5 * Z +
          Geometry.degreeIn G (G.neighborFinset s) w + outside G S w := by
        unfold Geometry.degreeIn Geometry.size
        exact_mod_cast h₂
      linarith only [h₂',hf]
  have hf : q ≤ 2 * q * F G P x s w := by
    simpa only [mul_one, mul_left_comm (P.card : ℝ) 2, mul_assoc] using
      mul_le_mul_of_nonneg_left (large_b G P x s w hx hw (lt_of_not_ge hb)) (Nat.cast_nonneg P.card)
  constructor
  · have he : (ends G S s w).card ≤ P.card :=
      (card_le_card (show ends G S s w ⊆ G.neighborFinset w from
        inter_subset_left.trans sdiff_subset)).trans (by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          have := hd w
          omega)
    exact (show ((ends G S s w).card : ℝ) ≤ q by exact_mod_cast he).trans
      (hf.trans (le_add_of_nonneg_left (by positivity)))
  · exact hf.trans (((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (Geometry.degreeIn_nonneg ..))).trans
      (le_add_of_nonneg_right (by positivity)))

omit hx [DecidableEq C] in
private lemma contacts_le : ((contacts G S s).card : ℝ) ≤ q := by
  have hc : (contacts G S s).card ≤ (G.neighborFinset s).card := card_le_card inter_subset_left
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
  have := hd s
  exact_mod_cast (show (contacts G S s).card ≤ P.card by omega)

/-- Comparing the raw count of paths to the total number of possible paths. -/
theorem paths_cover :
    H G S s ≤ U G P S x s + 4 * q * Z + 2 * q * Ftot G P S x s := by
  have hs := sum_le_sum (s := B) (fun w hw =>
    (per_neighbor G P S hd x hx s w ((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1)).1)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  have he := mul_le_mul_of_nonneg_right (contacts_le G P S hd s) (show 0 ≤ 4 * Z by positivity)
  unfold H U Ftot
  linarith only [he,hs]

/-- The link deficit gives another estimate after accounting for
edges from the singleton set to the islands. -/
theorem paths_deficit (χ : ℝ)
    (hlink : Geometry.edges G (G.neighborFinset s) (G.neighborFinset s) ≤ (1 - χ) * q ^ 2) :
    χ * q ^ 2 ≤ U G P S x s + 6 * q * Z + 2 * q * Ftot G P S x s +
      (q * outside G S s + ∑ w ∈ B, (outside G S w : ℝ)) := by
  have hs := sum_le_sum (s := B) (fun w hw =>
    (per_neighbor G P S hd x hx s w ((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1)).2)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  have he := mul_le_mul_of_nonneg_right (contacts_le G P S hd s) (show 0 ≤ 5 * Z by positivity)
  have hg := (Geometry.edges_mono_left G (show B ⊆ G.neighborFinset s from inter_subset_left)
    (G.neighborFinset s)).trans hlink
  have hq : q ≤ Z + ((B).card : ℝ) + outside G S s := by
    have h : P.card - G.degree s ≤ A G P x s :=
      availCard_ge_sub_degree G (fun _ => P) x s
    have hf : (B).card + outside G S s = G.degree s := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_inter_add_card_sdiff _ _
    exact_mod_cast (show P.card ≤ A G P x s + (B).card + outside G S s by omega)
  unfold Geometry.edges at hg
  unfold U Ftot
  linarith only [hs, he, hg, mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg P.card)]

end
end Endpoint.TwoHop
