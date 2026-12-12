import Endpoint.PaletteWeightsGraph

/-! # Total and restricted incoming weight on islands -/

open Finset

namespace Endpoint.PaletteFloor

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I → Finset V) (S : Finset V)
    {q κ : ℝ} {b : V → ℝ} {u : I → ℝ}

/-- The maximum over a subset of rows cannot exceed the full incoming sum. -/
theorem width_aggregate_le (hq : 0 < q) (hb : ∀ v, 0 ≤ b v) (hu : ∀ i, 0 ≤ u i)
    (i : I) : width G Y q i * aggregate G Y S q κ b u i ≤
      4 * ∑ l ∈ Y i, incoming G Y S q b u i l := by
  have hn := incoming_nonneg G Y S hq hb hu i
  unfold aggregate
  split
  case isFalse =>
    rw [mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun l _ => hn l)
  case isTrue hi =>
    have hw : width G Y q i ≠ 0 := by
      intro he
      norm_num [he] at hi
    rw [← mul_assoc, mul_div_cancel₀ _ hw]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sup'_le _ _ fun F hF => sum_le_sum_of_subset_of_nonneg
      (mem_powerset.mp (mem_filter.mp hF).1) (fun l _ _ => hn l)

theorem sum_width_aggregate (hq : 0 < q) (hb : ∀ v, 0 ≤ b v) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, width G Y q i * aggregate G Y S q κ b u i ≤
      4 * ∑ i, ∑ l ∈ Y i, incoming G Y S q b u i l := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => width_aggregate_le G Y S hq hb hu i

/-- At an active island every allowed choice of rows costs at most one
quarter of the width times the undamped weight. -/
theorem incoming_quarter (b : V → ℝ) (u : I → ℝ) {i : I}
    (hi : 1 ≤ κ * width G Y q i)
    {F : Finset V} (hF : F ∈ rowSets G Y q κ i) :
    ∑ l ∈ F, incoming G Y S q b u i l ≤ width G Y q i * aggregate G Y S q κ b u i / 4 := by
  have hw : width G Y q i ≠ 0 := by
    intro he
    norm_num [he] at hi
  rw [aggregate, if_pos hi, ← mul_assoc, mul_div_cancel₀ _ hw, mul_div_cancel_left₀ _ (by norm_num)]
  exact le_sup' (fun A => ∑ l ∈ A, incoming G Y S q b u i l) hF

/-- A convenient form for the bound of 51 κ W heavy users. -/
theorem incoming_heavy_quarter (b : V → ℝ) (u : I → ℝ) {i : I}
    (hi : 1 ≤ κ * width G Y q i)
    {F : Finset V} (hF : F ⊆ Y i) (hc : (F.card : ℝ) ≤ 51 * κ * width G Y q i) :
    ∑ l ∈ F, incoming G Y S q b u i l ≤ width G Y q i * aggregate G Y S q κ b u i / 4 := by
  apply incoming_quarter G Y S b u hi
  refine mem_filter.mpr ⟨mem_powerset.mpr hF, ?_⟩
  have ht : (F.card : ℝ) ≤ 60 * κ * width G Y q i := by linarith
  exact_mod_cast ht.trans (Nat.le_ceil _)

end Endpoint.PaletteFloor
