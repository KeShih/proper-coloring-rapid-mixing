import Endpoint.PaletteWeightsGraphScalar
import Endpoint.PaletteWeightsGraphTotal
import Endpoint.PaletteWeightsApplication
import Endpoint.PaletteWeightsSum

/-! # The weighted palette estimate -/

open Finset ColoringFiveQuarters

namespace Endpoint.PaletteFloor
noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (Y : I → Finset V) (S : Finset V) (κ r : ℝ)

/-- The total weight P_* + Γ of directed edges. -/
def edgeWeight (x : V → C) : ℝ :=
  (∑ s ∈ S, siteWeight G P r x s * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) / P.card) +
    ∑ i, width G Y P.card i * commonWeight G P Y S κ r x i

/-- Group the palette contribution by the parent of each directed edge. -/
theorem omega_split (x : V → C) :
    (∑ v, omega G P Y S κ r x v * availCard G (fun _ => P) x v / P.card) =
      (∑ s ∈ S, siteWeight G P r x s * availCard G (fun _ => P) x s / P.card) +
      ∑ i, islandMean G P (Y i) x * commonWeight G P Y S κ r x i := by
  simp only [omega, parentWeight, add_mul, sum_mul, ite_mul, zero_mul, add_div, sum_div,
    ite_div, zero_div, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset I))]
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_div, ← mul_sum, islandMean, div_mul_eq_mul_div, mul_comm]

variable {G P Y S κ} {c : ℝ} (h : IsAggregator (aggregate G Y S P.card κ) c)
include h

theorem total_rho_bound (hq : 0 < P.card) (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (x : V → C) :
    ∑ i, width G Y P.card i * rho G P Y S κ r x i ≤ 4 * edgeWeight G P Y S κ r x := by
  have hq' : (0 : ℝ) < P.card := by exact_mod_cast hq
  have hb (s : V) : 0 ≤ siteWeight G P r x s := (attenuate_pos _).le
  have hu (i : I) : 0 ≤ commonWeight G P Y S κ r x i := h.value_nonneg _ _ _
  exact (sum_width_aggregate G Y S (κ := κ) hq' hb hu).trans
    (mul_le_mul_of_nonneg_left (sum_incoming_le G Y S hq' hb hu hY) (by norm_num))

theorem island_contribution (x : V → C) (i : I) :
    islandMean G P (Y i) x * commonWeight G P Y S κ r x i ≤
      2 * κ * (width G Y P.card i * rho G P Y S κ r x i) := by
  rw [common_value r h x i, ← mul_assoc, ← mul_assoc]
  by_cases hi : 1 ≤ κ * width G Y P.card i
  · refine mul_le_mul_of_nonneg_right ?_ (rho_nonneg r h x i)
    rw [mul_assoc]
    exact island_scalar hi
  · have he : rho G P Y S κ r x i = 0 := by
      rw [rho, aggregate, if_neg hi]
    rw [he, mul_zero, mul_zero]

variable {B χ : ℝ}

/-- Bound the island part by 8 κ times the directed-edge weight. -/
theorem island_budget (hq : 0 < P.card) (hκ : 0 ≤ κ)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (x : V → C) :
    ∑ i, islandMean G P (Y i) x * commonWeight G P Y S κ r x i ≤
      8 * κ * edgeWeight G P Y S κ r x := by
  refine (sum_le_sum fun i _ => island_contribution r h x i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (total_rho_bound r h hq hY x)
    (show 0 ≤ 2 * κ by positivity)).trans_eq ?_
  ring

/-- The palette-weighted sum in §7.3, with the same constants for every coloring. -/
theorem weighted_palette (hq : 0 < P.card) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hS : ∀ s ∈ S, χ * P.card ≤ 100 * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ))
    (x : V → C) :
    let R := B * χ * P.card
    ∑ v, omega G P Y S κ R x v * availCard G (fun _ => P) x v / P.card ≤
      (200 * B + 8 * κ) * edgeWeight G P Y S κ R x + Fintype.card V * Real.exp (-R) := by
  intro R
  have hq' : (0 : ℝ) < P.card := by exact_mod_cast hq
  have hs (s : V) (hs : s ∈ S) :
      siteWeight G P R x s * availCard G (fun _ => P) x s / P.card ≤
      200 * B * (siteWeight G P R x s *
        ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) / P.card) + Real.exp (-R) := by
    apply site_scalar hq' hB (Nat.cast_nonneg _) (hS s hs)
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hi (i : I) : 0 ≤ width G Y P.card i * commonWeight G P Y S κ R x i :=
    mul_nonneg (width_nonneg G Y hq' i) (h.value_nonneg _ _ _)
  rw [omega_split]
  refine (add_le_add (sum_le_sum hs) (island_budget R h hq hκ hY x)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, add_mul, add_right_comm]
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg fun i _ => hi i))
      (by positivity)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (Real.exp_pos _).le

end
end Endpoint.PaletteFloor
