import Optimal

/-! # Polynomial mixing with two spare colors

Both single-site chains admit a common bound independent of the palette size.
For q ≤ 6n we use the spectral gaps. For larger palettes we use Hamming
contraction.
-/

open ColoringFiveQuarters Potts.Jerrum
namespace Optimal

private lemma log_accuracy {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1 / 2) :
    1 / 2 ≤ Real.log (1 / δ) := by
  rw [one_div δ, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hd]

private lemma spectral_cost {n q δ : ℝ} (hn : 1 ≤ n) (hq : 0 < q) (hs : q ≤ 6 * n)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2) :
    1 / 2 * (n * Real.log q) + Real.log (1 / (2 * δ)) ≤
      60 * n ^ 2 * Real.log (1 / δ) := by
  have hL := log_accuracy hd hd1
  have hq' : Real.log q ≤ 6 * n := by linarith [Real.log_le_sub_one_of_pos hq]
  have hd' : Real.log (1 / (2 * δ)) ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by positivity)
    exact one_div_le_one_div_of_le hd (by linarith)
  have h1 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log (1 / δ) by linarith)
  linarith [mul_le_mul_of_nonneg_left hq' (zero_le_one.trans hn),
    mul_le_mul_of_nonneg_left hL (sq_nonneg n)]

private lemma contraction_cost {n δ : ℝ} (hn : 1 ≤ n)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2) :
    10 * (1 / (1 / 2)) * n * (1 + Real.log (n / δ)) ≤
      60 * n ^ 2 * Real.log (1 / δ) := by
  have hn0 := zero_lt_one.trans_le hn
  have hL := log_accuracy hd hd1
  have h : 1 + Real.log (n / δ) ≤ 3 * n * Real.log (1 / δ) := by
    rw [Real.log_div hn0.ne' hd.ne', one_div, Real.log_inv]
    rw [one_div δ, Real.log_inv] at hL
    linarith [Real.log_le_sub_one_of_pos hn0, mul_le_mul_of_nonneg_left hL hn0.le,
      mul_le_mul_of_nonneg_right hn (show 0 ≤ -Real.log δ by linarith)]
  linarith [mul_le_mul_of_nonneg_left h hn0.le]

private lemma common_threshold {n δ : ℝ} (hn : 1 ≤ n) (C : ℕ)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2) :
    (n + 1) ^ (C + 1) * (60 * n ^ 2 * Real.log (1 / δ)) ≤
      (60 * 2 ^ (C + 1)) * n ^ (C + 3) * Real.log (1 / δ) := by
  have hL : 0 ≤ Real.log (1 / δ) := by linarith [log_accuracy hd hd1]
  calc
    _ ≤ (2 * n) ^ (C + 1) * (60 * n ^ 2 * Real.log (1 / δ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
    _ = _ := by rw [mul_pow, show C + 3 = C + 1 + 2 by omega, pow_add n (C + 1)]; ring

/-- A uniform polynomial bound for both worst-start distances at all later times. -/
theorem polynomial_mixing :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 2 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : G.maxDegree + 2 ≤ q),
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ t : ℕ,
      A * (Fintype.card V : ℝ) ^ C * Real.log (1 / δ) ≤ t →
      Endpoint.worstDistance G q hq t ≤ δ ∧ jerrumWorstDistance G q hq t ≤ δ := by
  obtain ⟨C, _, hC⟩ := jerrum_polynomial_mixing.{0}
  refine ⟨60 * 2 ^ (C + 1), by positivity, C + 3, by omega, ?_⟩
  intro V _ _ _ G _ q hq δ hd hd1 t ht
  let n : ℝ := Fintype.card V
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hn0 := zero_lt_one.trans_le hn
  have hT := (common_threshold hn C hd hd1).trans ht
  apply worst_of_pointwise hq
  intro x hx
  rcases le_or_gt q (6 * Fintype.card V) with hs | hl
  · obtain ⟨hH, hPSD, hJ, hγ, _⟩ := hC V G q hq
    have hΔ : (G.maxDegree : ℝ) ≤ n := Nat.cast_le.mpr G.maxDegree_lt_card_verts.le
    have hpos : 0 < 1 / (n + 1) ^ (C + 1) := by positivity
    have hH' := hasChainGap_mono hH (show 1 / (n + 1) ^ (C + 1) ≤ 1 / (n + 1) ^ C from
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)))
    have hJ' := hasChainGap_mono hJ (le_trans
      (show 1 / (n + 1) ^ (C + 1) ≤ 1 / ((1 + (G.maxDegree : ℝ) / 2) * (n + 1) ^ C) from
        one_div_le_one_div_of_le (by positivity) (by
          rw [pow_succ', add_comm n 1]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hγ)
    have hcost := spectral_cost hn (Nat.cast_pos.mpr (show 0 < q by omega))
      (by unfold n; exact_mod_cast hs) hd hd1
    have htime : 1 / (1 / (n + 1) ^ (C + 1)) *
        (1 / 2 * (∑ v : V, Real.log ((unifList (V := V) q v).card : ℝ)) +
          Real.log (1 / (2 * δ))) ≤ (t : ℝ) := by
      rw [one_div_one_div]
      have hsum : ∑ v : V, Real.log ((unifList (V := V) q v).card : ℝ) = n * Real.log q := by
        simp [unifList, n]
      rw [hsum]
      exact (mul_le_mul_of_nonneg_left hcost (by positivity)).trans hT
    exact ⟨mixing_of_chain_gap_list hpos hd heatBath_isRevPSD hH' hx htime,
      mixing_of_chain_gap_list hpos hd hPSD hJ' hx htime⟩
  · obtain ⟨hH, hJ⟩ := large_tv G q hq hl x hx t
    have hL : 0 ≤ Real.log (1 / δ) := by linarith [log_accuracy hd hd1]
    have hB : 1 ≤ (n + 1) ^ (C + 1) := one_le_pow₀ (by linarith)
    have htime := (contraction_cost hn hd hd1).trans
      ((le_mul_of_one_le_left (by positivity) hB).trans hT)
    exact ⟨time_large hn le_rfl (by norm_num) (by norm_num) hd hd1 hH htime,
      time_large hn le_rfl (by norm_num) (by norm_num) hd hd1 hJ htime⟩

/-- Both least mixing times satisfy the polynomial bound with the cost of
rounding absorbed in the absolute constant. -/
theorem polynomial_mixing_time :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 2 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : G.maxDegree + 2 ≤ q),
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ hH : ∃ t, Endpoint.worstDistance G q hq t ≤ δ,
      ∃ hJ : ∃ t, jerrumWorstDistance G q hq t ≤ δ,
        (Endpoint.mixingTime G q hq δ hH : ℝ) ≤
          A * (Fintype.card V : ℝ) ^ C * Real.log (1 / δ) ∧
        (jerrumMixingTime G q hq δ hJ : ℝ) ≤
          A * (Fintype.card V : ℝ) ^ C * Real.log (1 / δ) := by
  obtain ⟨A, hA, C, hC, h⟩ := polynomial_mixing
  refine ⟨A + 2, by positivity, C, hC, ?_⟩
  intro V _ _ _ G _ q hq δ hd hd1
  let T := A * (Fintype.card V : ℝ) ^ C * Real.log (1 / δ)
  obtain ⟨hH, hJ⟩ := h V G q hq δ hd hd1 _ (Nat.le_ceil T)
  have hn : 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hL := log_accuracy hd hd1
  have hL' : 0 ≤ Real.log (1 / δ) := by linarith
  have hT : (⌈T⌉₊ : ℝ) ≤ (A + 2) * (Fintype.card V : ℝ) ^ C * Real.log (1 / δ) := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ T by unfold T; positivity)).le.trans ?_
    unfold T
    have h1 : 1 ≤ (Fintype.card V : ℝ) ^ C := one_le_pow₀ hn
    linarith [mul_le_mul_of_nonneg_right h1 hL']
  exact ⟨⟨_, hH⟩, ⟨_, hJ⟩, (Nat.cast_le.mpr (Nat.find_min' _ hH)).trans hT,
    (Nat.cast_le.mpr (Nat.find_min' _ hJ)).trans hT⟩

end Optimal

#print axioms Optimal.polynomial_mixing
#print axioms Optimal.polynomial_mixing_time
