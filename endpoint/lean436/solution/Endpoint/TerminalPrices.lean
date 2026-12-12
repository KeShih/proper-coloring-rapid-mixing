import Endpoint.External.Block

/-! # Polynomial bounds for the terminal path comparison

The exponent is chosen before the graph, the number of marks and the tail
accuracy. The error term uses six extra powers of the graph size.
-/

open Endpoint.External

namespace Endpoint.TerminalPrices

universe u
noncomputable section

/-- Two color indices, the incidence, the mark and the likelihood. -/
def loadPower (R : ℕ) (r a : ℝ) : ℕ := 8 + 2 * R + ⌈4 * r / a⌉₊

def F (n R : ℕ) (r a : ℝ) : ℝ := ((n : ℝ) + 1) ^ loadPower R r a

/-- The absolute block constant costs at most this many powers of `n+1`. -/
def blockPower : ℕ := ⌈Real.log blockC.{u} / Real.log 2⌉₊

/-- A common exponent for energy and projection loss. -/
def A (R : ℕ) (r a : ℝ) : ℕ :=
  max (164 + 2 * R + blockPower.{u}) (4 + loadPower R r a)

private theorem block_le {N : ℝ} (hN : 2 ≤ N) :
    blockC.{u} ≤ N ^ blockPower.{u} := by
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hN _)
  apply (Real.log_le_log_iff blockC_pos (by positivity)).mp
  rw [Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (Nat.le_ceil _)

theorem exp_le {N l r a : ℝ} (hN : 2 ≤ N) (ha : 0 < a)
    (hl : l ≤ r * Real.log N) :
    Real.exp (4 * l / a) ≤ N ^ ⌈4 * r / a⌉₊ := by
  have hpos : 0 < N := by linarith
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp, Real.log_pow]
  calc
    4 * l / a ≤ 4 * (r * Real.log N) / a := by gcongr
    _ = (4 * r / a) * Real.log N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg (by linarith))

theorem error_le {N J err : ℝ} {d : ℕ} (hN : 2 ≤ N)
    (hJ : 0 ≤ J) (hj : J ≤ N ^ 3) (htail : err ≤ 1 / N ^ (d+6)) :
    8 * (J * err) ≤ 1 / N ^ d := by
  have hpos : 0 < N := by linarith
  have he : (8 : ℝ) ≤ N ^ 3 :=
    (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hN 3)
  have hb : 8 * J ≤ N ^ 6 := by
    exact (mul_le_mul he hj hJ (by positivity)).trans_eq (pow_add N 3 3).symm
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 8 * J))
  apply le_trans (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1 / N ^ (d+6)))
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem bounds {n q length m l d R : ℕ} {M K a r err : ℝ}
    (hn : 1 ≤ n) (hq : q ≤ 2 * n) (ha : 0 < a)
    (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (hM : M ≤ ((n : ℝ) + 1) ^ R) (hK : K ≤ ((n : ℝ) + 1) ^ R)
    (hLen : (length : ℝ) ≤ ((n : ℝ) + 1) ^ R) (hm : (m : ℝ) ≤ ((n : ℝ) + 1) ^ R)
    (hl : (l : ℝ) ≤ r * Real.log ((n : ℝ) + 1))
    (htail : err ≤ 1 / ((n : ℝ) + 1) ^ (d+6)) :
    2 * ((n : ℝ) * q) ≤ F n R r a ∧
    Fintype.card (Fin q × Fin q × Fin m) * (2 * (((n : ℝ) * q) * K)) *
        Real.exp (4 * l / a) ≤ F n R r a ∧
    12 * (length : ℝ) * M * (blockC.{u} * (q : ℝ) ^ 80) ≤
        ((n : ℝ) + 1) ^ A.{u} R r a ∧
    6 * F n R r a + 8 * ((n : ℝ) * q) ≤ ((n : ℝ) + 1) ^ A.{u} R r a ∧
    8 * (((n : ℝ) * q) * err) ≤ 1 / ((n : ℝ) + 1) ^ d := by
  let N := (n : ℝ) + 1
  have hN : 2 ≤ N := by
    have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    unfold N
    linarith
  have h1 : 1 ≤ N := by linarith
  have hpos : 0 < N := by linarith
  have hnN : (n : ℝ) ≤ N := by unfold N; linarith
  have hqN : (q : ℝ) ≤ N ^ 2 := by
    rw [sq]
    exact (show (q : ℝ) ≤ 2 * n by exact_mod_cast hq).trans
      (mul_le_mul hN hnN (by positivity) hpos.le)
  have hJ : (n : ℝ) * q ≤ N ^ 3 :=
    (mul_le_mul hnN hqN (by positivity) hpos.le).trans_eq (by ring)
  have hfirst : 2 * ((n : ℝ) * q) ≤ F n R r a := by
    calc
      _ ≤ N * N ^ 3 := mul_le_mul hN hJ (by positivity) hpos.le
      _ = N ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (show 4 ≤ loadPower R r a by unfold loadPower; omega)
  refine ⟨hfirst, ?_, ?_, ?_, error_le hN (by positivity) hJ htail⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have he := exp_le hN ha hl
    calc
      _ ≤ (N ^ 2 * (N ^ 2 * N ^ R)) * (N * (N ^ 3 * N ^ R)) *
          N ^ ⌈4 * r / a⌉₊ := by gcongr
      _ = N ^ loadPower R r a := by
        unfold loadPower
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ', ← pow_add, ← pow_add]
        congr 1
        omega
  · have hC := block_le.{u} hN
    have hC0 := blockC_pos.{u}
    have h12 : (12 : ℝ) ≤ N ^ 4 :=
      (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hN 4)
    calc
      _ ≤ N ^ 4 * N ^ R * N ^ R * (N ^ blockPower.{u} * (N ^ 2) ^ 80) := by gcongr
      _ = N ^ (164 + 2 * R + blockPower.{u}) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ _ := pow_le_pow_right₀ h1 (le_max_left _ _)
  · have h10 : (10 : ℝ) ≤ N ^ 4 :=
      (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hN 4)
    calc
      _ ≤ 10 * F n R r a := by linarith only [hfirst]
      _ ≤ N ^ 4 * N ^ loadPower R r a :=
        mul_le_mul_of_nonneg_right h10 (by unfold F; positivity)
      _ = N ^ (4 + loadPower R r a) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (le_max_right _ _)

end
end Endpoint.TerminalPrices
