import Endpoint.SpareTailDrop

/-! # Averaging the pool loss over the next scheduled site -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t q : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C) (v : V) {a c : ℝ}

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
private theorem free_indicator (h : Record S V C t) (P : S → Prop) [DecidablePred P]
    (T : Finset S) (hT : ∀ i, P i → i ∈ T) :
    (∑ i : Free h, if P i.val then (1 : ℝ) else 0) ≤ T.card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val
    (fun i hi => hT i.val (mem_filter.mp hi).2) Subtype.val_injective.injOn)

private theorem free_neighbor (h : Record S V C t) (u : S)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a) (hq' : 0 < q) :
    (∑ i : Free h, if A.graph.Adj (j u) (j i.val) then (7:ℝ) / (a * q) else 0) ≤
      7 / a := by
  have hb : (univ.filter (fun i : Free h => A.graph.Adj (j u) (j i.val))).card ≤ q := by
    refine le_trans ?_ (hq (j u))
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn (fun i => j i.val)
      (fun i hi => (A.graph.mem_neighborFinset ..).mpr (mem_filter.mp hi).2)
      (j.injective.comp Subtype.val_injective).injOn
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hb) (by positivity))
  exact le_of_eq (by field_simp)

theorem drop_average (ht : t < Fintype.card S) (hh : 2 * t ≤ Fintype.card S)
    (h : Record S V C t) (hc : 0 ≤ c) (hc' : Real.exp c ≤ 3/2)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a) (hq' : 0 < q)
    (hcap : Order.Small A.graph j (a * q) (Order.selected h.1))
    (hgood : ∀ u, 2 * (a * q) ≤ (availCard A.graph A.palette σ (j u) : ℝ))
    (hσ : σ ∈ A.space) (hp : A.joint d j h σ ≠ 0) :
    A.nextE d j σ h (fun i e => A.dropCost d j v h i e c) ≤
      Real.exp (2 * (1 + 14 / a) * (A.near j v).card / Fintype.card S) := by
  have hm : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 0 < (Fintype.card S : ℝ) - t := sub_pos.mpr (by exact_mod_cast ht)
  have hh' : 2 * (t : ℝ) ≤ Fintype.card S := by exact_mod_cast hh
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    A.drop_site d j σ v h i hc hc' (by positivity) hcap hgood hσ hp) hs.le) ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    free_card_real h, mul_one, ← mul_sum, sum_comm (s := univ) (t := A.near j v)]
  have hx := free_indicator h (fun u => u ∈ A.near j v) (A.near j v) (fun _ h => h)
  have hy := sum_le_sum (s := A.near j v) (fun u _ => A.free_neighbor j h u hq ha hq')
  rw [sum_const, nsmul_eq_mul] at hy
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (add_le_add le_rfl hx) (mul_le_mul_of_nonneg_left hy (by norm_num))) hs.le) ?_
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_le_iff₀ hs]
  have hv : 0 ≤ (a + 14) * (A.near j v).card := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh' hv]

end Endpoint.History.Frame
