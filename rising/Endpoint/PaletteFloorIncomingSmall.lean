import Endpoint.PaletteFloorIncomingSmallVacancies

/-! # Incoming weight at heavy users of a low-palette island -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link
open scoped Classical
namespace Endpoint.PaletteFloor
noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]

def smallContact (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (Y : I → Finset V) (κ : ℝ) (x : V → C) (i : I) (l : ↥(Y i)) : Prop :=
  x l.val ∈ heavy P (exteriorList G P (Y i) x) ∧ ¬ lowVacancies G P (Y i) x ∧
    islandMean G P (Y i) x ≤ κ * width G Y P.card i

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C}
    {Y : I → Finset V} {S : Finset V} {κ c : ℝ} {d : ℕ} (r : ℝ)
    (ha : IsAggregator (aggregate G Y S P.card κ) c)
    {i : I} (hd : Near G P (Y i) d)

include ha hd in
theorem small_heavy_quarter (x : V → C)
    (hK : K P (exteriorList G P (Y i) x) (fun l : Y i => x l.val) ≤
      17 * (vacancies P (exteriorList G P (Y i) x) (fun l : Y i => x l.val)).card)
    (hlo : islandMean G P (Y i) x ≤ κ * width G Y P.card i) :
    ∑ l ∈ (Y i).filter (fun v => x v ∈ heavy P (exteriorList G P (Y i) x)),
      incomingMass G P Y S κ r x i l ≤ width G Y P.card i * commonWeight G P Y S κ r x i / 4 := by
  have hi := (one_le_islandMean hd x).trans hlo
  have hφ : attenuate (islandExcess G P Y κ x i) = 1 := by
    simp only [attenuate, islandExcess, max_eq_right (sub_nonpos.mpr hlo), neg_zero, Real.exp_zero]
  rw [common_value r ha x i, hφ, one_mul]
  apply incoming_heavy_quarter G Y S (siteWeight G P r x) (commonWeight G P Y S κ r x)
    hi (filter_subset _ _)
  have h := Nat.cast_le (α := ℝ) |>.mpr (heavy_rows_card G P (Y i) x hK)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  exact h.trans ((mul_le_mul_of_nonneg_left ((vacancy_mean_le hd x).trans
    (mul_le_mul_of_nonneg_left hlo (by norm_num))) (by norm_num)).trans_eq (by ring))

include ha hd in
theorem smallContact_quarter (x : V → C) :
    ∑ l : ↥(Y i), (if smallContact G P Y κ x i l then incomingMass G P Y S κ r x i l.val else 0)
      ≤ width G Y P.card i * commonWeight G P Y S κ r x i / 4 := by
  have hn : 0 ≤ width G Y P.card i * commonWeight G P Y S κ r x i / 4 := by
    have hp : 0 < (P.card : ℝ) := by exact_mod_cast (by have := hd.large; omega : 0 < P.card)
    exact div_nonneg (mul_nonneg (width_nonneg G Y hp i) (ha.value_nonneg _ _ _)) (by norm_num)
  by_cases hv : lowVacancies G P (Y i) x
  · simpa only [smallContact, hv, not_true_eq_false, false_and, and_false, if_false, sum_const_zero]
      using hn
  by_cases hlo : islandMean G P (Y i) x ≤ κ * width G Y P.card i
  · have h := small_heavy_quarter r ha hd x (not_lt.mp hv) hlo
    rw [sum_filter, sum_subtype (Y i) (fun _ => Iff.rfl)] at h
    simpa only [smallContact, hv, hlo, not_false_eq_true, and_true] using h
  simp only [smallContact, hlo, and_false, if_false, sum_const_zero]
  exact hn

theorem smallContact_test {q : ℕ}
    (h : IsAggregator (aggregate G Y S (range q).card κ) c)
    (hY : ∀ i, Near G (range q) (Y i) d) (f : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => ∑ i, ∑ l : ↥(Y i), if smallContact G (range q) Y κ x i l then
      incomingMass G (range q) Y S κ r x i l.val else 0) ≤
      meanSquare G q f (islandWeight G (range q) Y S κ r) / 4 := by
  have hs (x) := sum_le_sum (s := univ) (fun i _ => smallContact_quarter r h (hY i) x)
  refine (meanSquare_mono (G := G) (q := q) f hs).trans_eq ?_
  simp only [meanSquare, islandWeight, ← sum_div, ← mul_div_assoc, finE]
  ring

end
end Endpoint.PaletteFloor
