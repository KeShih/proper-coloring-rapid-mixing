import Optimal.Tensor
import Optimal.Mixing

/-! # Uniform O(n log(n/δ)) mixing for proper graph colorings

The constants depend only on the fixed relative surplus ε. Both chains
count one update of one uniformly sampled vertex as one step.
-/

open ColoringFiveQuarters Potts.Jerrum
namespace Optimal

private theorem relative_surplus {ε d q : ℝ} (hε : 0 < ε) (h : (1 + ε) * d ≤ q) :
    ε / (1 + ε) * q ≤ q - d := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + ε)]
  linarith

/-- Approximate tensorization of entropy, uniform over the whole graph family. -/
theorem uniform_tensorization (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
      G.maxDegree + 2 ≤ q → (1 + ε) * G.maxDegree ≤ q → AT G q B := by
  have hk : 0 < ε / (1 + ε) := by positivity
  have hk1 : ε / (1 + ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨B, hB, h⟩ := tensorization_of_surplus hk hk1
  exact ⟨B, hB, fun V _ _ G _ q hq hgap => h V G q hq (relative_surplus hε hgap)⟩

private theorem absorb_one {n δ a : ℝ} (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1 / 2)
    (ha : 0 ≤ a) :
    a * n * (1 + Real.log (n / δ)) ≤
      (a * (1 + 1 / Real.log 2)) * n * Real.log (n / δ) := by
  have h2 : (2 : ℝ) ≤ n / δ := (le_div_iff₀ hd).mpr (by linarith)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 ≤ (1 / Real.log 2) * Real.log (n / δ) := by
    rw [div_mul_eq_mul_div, one_mul, one_le_div hp]
    exact hlog
  calc
    _ ≤ a * n * ((1 + 1 / Real.log 2) * Real.log (n / δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha (zero_le_one.trans hn))
    _ = _ := by ring

/-- Worst-start TV bound at every integer time past the threshold, simultaneously
for random-site heat bath and the uniform proposal-and-reject chain. -/
theorem optimal_mixing (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : G.maxDegree + 2 ≤ q),
      (1 + ε) * G.maxDegree ≤ q → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ t : ℕ,
      C * Fintype.card V * Real.log (Fintype.card V / δ) ≤ t →
      Endpoint.worstDistance G q hq t ≤ δ ∧ jerrumWorstDistance G q hq t ≤ δ := by
  obtain ⟨B, hB, h⟩ := uniform_tensorization ε hε
  let κ := ε / (1 + ε)
  have hk : 0 < κ := by unfold κ; positivity
  have hk1 : κ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha : 0 < 10 * (B / κ) := mul_pos (by norm_num) (div_pos (zero_lt_one.trans_le hB) hk)
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨10 * (B / κ) * (1 + 1 / Real.log 2), by positivity, ?_⟩
  intro V _ _ _ G _ q hq hgap δ hd hd1 t ht
  have hn : 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  exact worst_mixing_of_at (h V G q hq hgap) hB hq hk hk1 (relative_surplus hε hgap)
    hd hd1 t ((absorb_one hn hd hd1 ha.le).trans ht)

/-- Both least mixing times satisfy the same real upper bound. -/
theorem optimal_mixing_time (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : G.maxDegree + 2 ≤ q),
      (1 + ε) * G.maxDegree ≤ q → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ hH : ∃ t, Endpoint.worstDistance G q hq t ≤ δ,
      ∃ hJ : ∃ t, jerrumWorstDistance G q hq t ≤ δ,
        (Endpoint.mixingTime G q hq δ hH : ℝ) ≤
          C * Fintype.card V * Real.log (Fintype.card V / δ) ∧
        (jerrumMixingTime G q hq δ hJ : ℝ) ≤
          C * Fintype.card V * Real.log (Fintype.card V / δ) := by
  obtain ⟨C, hC, h⟩ := optimal_mixing ε hε
  refine ⟨C + 2, by positivity, ?_⟩
  intro V _ _ _ G _ q hq hgap δ hd hd1
  let n : ℝ := Fintype.card V
  let T := C * n * Real.log (n / δ)
  obtain ⟨hH, hJ⟩ := h V G q hq hgap δ hd hd1 _ (Nat.le_ceil T)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hL : 1 / 2 ≤ Real.log (n / δ) := by
    refine le_trans ?_ (Real.log_le_log (by positivity : 0 < 1 / δ)
      (div_le_div_of_nonneg_right hn hd.le))
    rw [one_div δ, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hd]
  -- The extra two units in the constant pay for at most one discrete step.
  have hT : (⌈T⌉₊ : ℝ) ≤ (C + 2) * n * Real.log (n / δ) := by
    have hn0 := zero_le_one.trans hn
    have hL0 : 0 ≤ Real.log (n / δ) := by linarith
    refine (Nat.ceil_lt_add_one (show 0 ≤ T by unfold T; positivity)).le.trans ?_
    unfold T
    linarith [mul_le_mul_of_nonneg_right hn hL0]
  exact ⟨⟨_, hH⟩, ⟨_, hJ⟩, (Nat.cast_le.mpr (Nat.find_min' _ hH)).trans hT,
    (Nat.cast_le.mpr (Nat.find_min' _ hJ)).trans hT⟩

end Optimal
