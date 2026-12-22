import Endpoint.External.CompressionDefs
import Endpoint.ExploreWeights

/-! # Counting hidden users, `route:hidden`

On an island the deleted users of a class are nonneighbours of the retained
minimum `w` with nondegree at least that of `w`, so their factors
`C / (D_v + 1)` sum to at most `C` and all subsets cost at most `e^C`
(`two_class_records`). A hit on a deleted user in a set `V'` of positions
costs at most `C e^C` times the shadow of `V'` (`deleted_hits_subsets`). After
a replacement, a deleted hit needs its minimum to carry a donor colour, which
costs `O(1/q)` (`replaced_hit`). Together with `O(1/q)` per position for
singleton moves and retained hits this is `route:hidden` (`route_hidden`).
-/

open Finset Endpoint.Release

namespace Endpoint.External.Reconstruction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The deleted users of both classes, given the retained minima. -/
theorem two_class_records {C : ℝ} (hC : 0 ≤ C) (wa wb : V) :
    (∑ Sa ∈ (candidates G wa).powerset, ∏ v ∈ Sa, factor G C v) *
      (∑ Sb ∈ (candidates G wb).powerset, ∏ v ∈ Sb, factor G C v) ≤ Real.exp (2 * C) := by
  have ha := extras_sum G hC (w := wa) (Subset.refl _)
  have hb := extras_sum G hC (w := wb) (Subset.refl _)
  have hb0 : 0 ≤ ∑ Sb ∈ (candidates G wb).powerset, ∏ v ∈ Sb, factor G C v :=
    sum_nonneg fun S _ => prod_nonneg fun v _ => factor_nonneg G hC v
  calc _ ≤ Real.exp C * Real.exp C :=
        mul_le_mul ha hb hb0 (Real.exp_pos _).le
    _ = Real.exp (2 * C) := by rw [← Real.exp_add]; ring_nf

private theorem single_hits {C : ℝ} (w : V) (V' : Finset V) :
    ∑ v ∈ V'.filter (fun v => v ∈ candidates G w), factor G C v =
      C * Explore.shadow (nonneighbors G) V' w := by
  unfold Explore.shadow
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold candidates factor
  by_cases h : v ∈ nonneighbors G w ∧ (nonneighbors G w).card ≤ (nonneighbors G v).card
  · rw [if_pos (mem_filter.mpr h), if_pos h]
    ring
  · rw [if_neg (fun h' => h (mem_filter.mp h')), if_neg h, mul_zero]

private theorem union_bound {α : Type*} [DecidableEq α] (P : Finset (Finset α)) (V' : Finset α)
    (f : Finset α → ℝ) (hf : ∀ S ∈ P, 0 ≤ f S) :
    ∑ S ∈ P.filter (fun S => ∃ v ∈ V', v ∈ S), f S ≤
      ∑ v ∈ V', ∑ S ∈ P.filter (fun S => v ∈ S), f S := by
  calc _ ≤ ∑ S ∈ P.filter (fun S => ∃ v ∈ V', v ∈ S), f S * (V'.filter (fun v => v ∈ S)).card := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hSP, v, hv, hvS⟩ := mem_filter.mp hS
        have h1 : (1 : ℝ) ≤ (V'.filter (fun v => v ∈ S)).card := by
          exact_mod_cast card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvS⟩⟩
        nlinarith [hf S hSP]
    _ ≤ ∑ S ∈ P, f S * (V'.filter (fun v => v ∈ S)).card := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ => ?_
        exact mul_nonneg (hf S hS) (Nat.cast_nonneg _)
    _ = ∑ v ∈ V', ∑ S ∈ P.filter (fun S => v ∈ S), f S := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Single hits on deleted users, summed over the visible minima, are the shadow. -/
theorem deleted_hits {C : ℝ} (Wmin V' : Finset V) :
    ∑ w ∈ Wmin, ∑ v ∈ V'.filter (fun v => v ∈ candidates G w), factor G C v =
      C * ∑ w ∈ Wmin, Explore.shadow (nonneighbors G) V' w := by
  rw [mul_sum]
  exact sum_congr rfl fun w _ => single_hits G w V'

/-- Deleted sets of a class meeting `V'`. -/
theorem deleted_hits_subsets {C : ℝ} (hC : 0 ≤ C) (w : V) (V' : Finset V) :
    ∑ S ∈ (candidates G w).powerset.filter (fun S => ∃ v ∈ V', v ∈ S), ∏ v ∈ S, factor G C v ≤
      C * Real.exp C * Explore.shadow (nonneighbors G) V' w := by
  calc _ ≤ ∑ v ∈ V', ∑ S ∈ (candidates G w).powerset.filter (fun S => v ∈ S),
          ∏ v ∈ S, factor G C v :=
        union_bound _ _ _ fun S _ => prod_nonneg fun v _ => factor_nonneg G hC v
    _ ≤ ∑ v ∈ V', if v ∈ candidates G w then factor G C v * Real.exp C else 0 := by
        refine sum_le_sum fun v _ => ?_
        by_cases hv : v ∈ candidates G w
        · rw [if_pos hv]
          exact extras_hit G hC w v
        · rw [if_neg hv]
          have he : ((candidates G w).powerset.filter fun T => v ∈ T) = ∅ := by
            apply eq_empty_of_forall_notMem
            intro T hT
            exact hv ((mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2)
          rw [he, sum_empty]
    _ = Real.exp C * ∑ v ∈ V'.filter (fun v => v ∈ candidates G w), factor G C v := by
        rw [← sum_filter, mul_sum]
        exact sum_congr rfl fun v _ => mul_comm _ _
    _ = C * Real.exp C * Explore.shadow (nonneighbors G) V' w := by
        rw [single_hits]; ring

/-- After a replacement, a deleted hit costs `O(1/q)`. -/
theorem replaced_hit {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 3 ≤ q) (v : V) :
    factor G C v * ∑ _w ∈ (nonneighbors G v).filter
        (fun w => (nonneighbors G w).card ≤ (nonneighbors G v).card), (2 / ((q : ℝ) - 2)) ≤
      2 * C / ((q : ℝ) - 2) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  rw [sum_const, nsmul_eq_mul]
  have hcard : (((nonneighbors G v).filter
      (fun w => (nonneighbors G w).card ≤ (nonneighbors G v).card)).card : ℝ) ≤
      (nonneighbors G v).card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hm := nondegree_mul_factor G hC v
  have hf := factor_nonneg G hC v
  have h2 : (0 : ℝ) ≤ 2 / ((q : ℝ) - 2) := by positivity
  calc _ ≤ factor G C v * ((nonneighbors G v).card * (2 / ((q : ℝ) - 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard h2) hf
    _ = ((nonneighbors G v).card * factor G C v) * (2 / ((q : ℝ) - 2)) := by ring
    _ ≤ C * (2 / ((q : ℝ) - 2)) := mul_le_mul_of_nonneg_right hm h2
    _ = 2 * C / ((q : ℝ) - 2) := by ring

omit [Fintype V] [DecidableEq V] in
/-- Subset sums with a uniform factor. -/
theorem subset_sum_le (S : Finset V) {x : ℝ} (hx : 0 ≤ x) :
    ∑ T ∈ S.powerset, x ^ T.card ≤ Real.exp (x * S.card) := by
  have h : ∑ T ∈ S.powerset, x ^ T.card = ∏ _v ∈ S, (1 + x) := by
    rw [prod_one_add]
    exact sum_congr rfl fun T _ => (prod_const x).symm
  rw [h, prod_const]
  calc (1 + x) ^ S.card ≤ (Real.exp x) ^ S.card :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
    _ = Real.exp (x * S.card) := by rw [← Real.exp_nat_mul, mul_comm]

/-- Equation `route:hidden` for the island part of a block: deleted hits
without replacement, and retained or deleted hits after a replacement. -/
theorem route_hidden {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 4 ≤ q) (Wmin V' : Finset V) :
    (∑ w ∈ Wmin, ∑ S ∈ (candidates G w).powerset.filter (fun S => ∃ v ∈ V', v ∈ S),
        ∏ v ∈ S, factor G C v) +
      ∑ _v ∈ V', (2 / ((q : ℝ) - 2) + 2 * C / ((q : ℝ) - 2)) ≤
      (C * Real.exp C + 4 * (1 + C)) *
        ((V'.card : ℝ) / q + ∑ w ∈ Wmin, Explore.shadow (nonneighbors G) V' w) := by
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hA : (∑ w ∈ Wmin, ∑ S ∈ (candidates G w).powerset.filter (fun S => ∃ v ∈ V', v ∈ S),
        ∏ v ∈ S, factor G C v) ≤
      C * Real.exp C * ∑ w ∈ Wmin, Explore.shadow (nonneighbors G) V' w := by
    rw [mul_sum]
    exact sum_le_sum fun w _ => deleted_hits_subsets G hC w V'
  have hstep : 2 / ((q : ℝ) - 2) + 2 * C / ((q : ℝ) - 2) ≤ 4 * (1 + C) / q := by
    rw [← add_div, div_le_div_iff₀ hpos hqpos]
    nlinarith
  have hB : ∑ _v ∈ V', (2 / ((q : ℝ) - 2) + 2 * C / ((q : ℝ) - 2)) ≤
      4 * (1 + C) * ((V'.card : ℝ) / q) := by
    rw [sum_const, nsmul_eq_mul]
    calc (V'.card : ℝ) * (2 / ((q : ℝ) - 2) + 2 * C / ((q : ℝ) - 2))
        ≤ (V'.card : ℝ) * (4 * (1 + C) / q) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = 4 * (1 + C) * ((V'.card : ℝ) / q) := by ring
  have hsh : 0 ≤ ∑ w ∈ Wmin, Explore.shadow (nonneighbors G) V' w :=
    sum_nonneg fun w _ => Explore.shadow_nonneg _ _ _
  have hV : (0 : ℝ) ≤ (V'.card : ℝ) / q := by positivity
  have hE : 0 ≤ C * Real.exp C := mul_nonneg hC (Real.exp_pos _).le
  have h4 : (0 : ℝ) ≤ 4 * (1 + C) := by linarith
  nlinarith [mul_nonneg hE hV, mul_nonneg h4 hsh]

end Endpoint.External.Reconstruction
