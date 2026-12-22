import Potts.Counting.Basic

/-! # Error arithmetic of the tiny-edge decomposition (COUNT.md §3)

The threshold `η = ε / (256 (m + n + 1))` satisfies `0 < η` and `η (Δ + 2) ≤ 1`
for every graph with `n` sites and `m` edges, and the decomposition loss obeys
`2 m η ≤ ε / 128`, `0 < 1 - 2 m η` and `-log (1 - 2 m η) ≤ ε / 64`. For the
blank activity, `Z_0 ≤ Z_λ ≤ Z_0 / (1 - t)` with `t = K_R λ ≤ 1/2` gives a log
error at most `2 t`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

/-- The tiny threshold `η = ε / (256 (m + n + 1))`. -/
def etaOf (ε : ℝ) (m n : ℕ) : ℝ := ε / (256 * (m + n + 1))

theorem etaOf_pos {ε : ℝ} (hε : 0 < ε) (m n : ℕ) : 0 < etaOf ε m n := by
  unfold etaOf; positivity

/-- `η (Δ + 2) ≤ 1` whenever `Δ ≤ n` and `ε ≤ 1`. -/
theorem etaOf_mul_le {ε : ℝ} (hε1 : ε ≤ 1) {m n Δ : ℕ} (hΔ : Δ ≤ n) :
    etaOf ε m n * (Δ + 2) ≤ 1 := by
  unfold etaOf
  have hD : (Δ : ℝ) ≤ n := by exact_mod_cast hΔ
  have hpos : (0 : ℝ) < 256 * (m + n + 1) := by positivity
  rw [div_mul_eq_mul_div, div_le_one hpos]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  nlinarith

/-- The hypothesis `η (Δ + 2) ≤ 1` of the decomposition for `η = etaOf ε m n`. -/
theorem etaOf_maxDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε1 : ε ≤ 1) :
    etaOf ε G.edgeFinset.card (Fintype.card V) * (G.maxDegree + 2) ≤ 1 :=
  etaOf_mul_le hε1
    (G.maxDegree_le_of_forall_degree_le _ fun v => (G.degree_lt_card_verts v).le)

theorem two_mul_etaOf_le {ε : ℝ} (hε0 : 0 ≤ ε) (m n : ℕ) : 2 * m * etaOf ε m n ≤ ε / 128 := by
  unfold etaOf
  have hpos : (0 : ℝ) < 256 * (m + n + 1) := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hε0 hn]

theorem one_sub_two_mul_etaOf_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m n : ℕ) :
    0 < 1 - 2 * m * etaOf ε m n := by
  have := two_mul_etaOf_le hε0 m n
  linarith

/-- `-log (1 - t) ≤ 2 t` for `0 ≤ t ≤ 1/2`. -/
theorem neg_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos h1
  have hinv : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith
  linarith

/-- The log distortion of the decomposition is at most `ε / 64`. -/
theorem neg_log_decomposition_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m n : ℕ) :
    -Real.log (1 - 2 * m * etaOf ε m n) ≤ ε / 64 := by
  have h := two_mul_etaOf_le hε0 m n
  have h0 : 0 ≤ 2 * m * etaOf ε m n := by
    unfold etaOf; positivity
  have := neg_log_one_sub_le h0 (by linarith)
  linarith

/-- Log error from two-sided multiplicative bounds `a ≤ b ≤ a / (1 - t)`. -/
theorem log_le_of_le_div_one_sub {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ a / (1 - t))
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : 0 ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  refine ⟨by linarith [Real.log_le_log ha hab], ?_⟩
  have hb' := Real.log_le_log (by linarith) hb
  rw [Real.log_div ha.ne' h1.ne'] at hb'
  linarith [neg_log_one_sub_le ht0 ht]

/-- Log error from two-sided multiplicative bounds `(1 - t) b ≤ a ≤ b`. -/
theorem log_le_of_one_sub_mul_le {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : (1 - t) * b ≤ a)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : 0 ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  refine log_le_of_le_div_one_sub ha hab ?_ ht0 ht
  rw [le_div_iff₀ h1]
  linarith

end

end Potts.Counting
