import Potts.Sampling.EstimateChain
/-! An integer schedule for the residual blank model. None of its loop
bounds requires evaluating a real logarithm. -/
namespace Bit
open Potts Real

def invUp (x : ℚ) : ℕ := ⌈1 / x⌉₊

def rounds (d : ℚ) : ℕ := 4 * Nat.clog 2 (invUp d)

def accuracyInv (n p : ℕ) (l e : ℚ) : ℕ :=
  4 * n * (1 + p * invUp l) * invUp e

def trials (n p : ℕ) (l e : ℚ) : ℕ :=
  4 * n * (accuracyInv n p l e)^2

def draws (n p : ℕ) (l e : ℚ) : ℕ :=
  8 * (p + n)^2 * invUp l *
    (n * ((p + 1) * invUp l) + 4 * accuracyInv n p l e)

def places (n m p : ℕ) (l e : ℚ) : ℕ :=
  Nat.clog 2 (2 * draws n p l e * (m + 2*n + 1) * accuracyInv n p l e)

lemma inv_le (x : ℚ) : 1 / (x : ℝ) ≤ invUp x := by
  have h := Nat.le_ceil (1/x)
  exact_mod_cast h

lemma inv_lt {x : ℚ} (hx : 0 < x) : (invUp x : ℝ) < 1 / (x:ℝ) + 1 := by
  have h := Nat.ceil_lt_add_one (show (0:ℚ) ≤ 1/x by positivity)
  exact_mod_cast h

lemma rounds_spec {d : ℚ} (hd : 0 < d) : 4 * log (1 / (d : ℝ)) ≤ rounds d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc := Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) (invUp d)
  have h : 1 / (d : ℝ) ≤ (2 : ℝ)^Nat.clog 2 (invUp d) :=
    (inv_le d).trans (by exact_mod_cast hc)
  unfold rounds
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

variable {n m p : ℕ} {l e : ℚ} {ψ : ℝ}

lemma accuracy_spec (hn : 0 < n) (hl : 0 < l) (he : 0 < e) :
    0 < samplerAcc n p l e ∧ 1 / samplerAcc n p l e ≤ accuracyInv n p l e := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  unfold samplerAcc pinFloor accuracyInv
  push_cast
  refine ⟨by positivity,?_⟩
  calc
    _ = 4 * (n:ℝ) * (1 + p * (1 / (l:ℝ))) * (1 / (e:ℝ)) := by field_simp
    _ ≤ _ := by gcongr <;> exact inv_le _

lemma trials_spec (hp : 0 < ψ) (hi : 1 / ψ ≤ accuracyInv n p l e) :
    4 * (n : ℝ) ≤ trials n p l e * ψ ^ 2 := by
  have h := (div_le_iff₀ hp).mp hi
  unfold trials
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)

lemma places_spec (m : ℕ) (hp : 0 < ψ) (hi : 1 / ψ ≤ accuracyInv n p l e) :
    (draws n p l e : ℝ) * (m + 2 * (n : ℝ) + 1) ≤ ψ / 2 * 2 ^ places n m p l e := by
  have hc : ((2 * draws n p l e * (m + 2*n + 1) * accuracyInv n p l e : ℕ) : ℝ)
      ≤ 2 ^ places n m p l e := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ))
      (2 * draws n p l e * (m + 2*n + 1) * accuracyInv n p l e)
  push_cast at hc
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity))
  calc
    _ = ψ / 2 * (2 * (draws n p l e : ℝ) * (m + 2 * (n : ℝ) + 1) * (1 / ψ)) := by
      field_simp
    _ ≤ _ := by gcongr

lemma draws_spec (hn : 0 < n) (hl : 0 < l) (hl1 : l ≤ 1)
    (hp : 0 < ψ) (hi : 1 / ψ ≤ accuracyInv n p l e) (hp1 : ψ ≤ 1) :
    2 * 4 ^ Sampling.labelBits p n / (l:ℝ) *
      (n * log ((p + 1) / (l:ℝ)) + 2 * log (2 / ψ)) ≤ draws n p l e := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hl1' : (l:ℝ) ≤ 1 := by exact_mod_cast hl1
  have hr : (4:ℝ) ^ Sampling.labelBits p n ≤ 4 * ((p:ℝ)+n)^2 := by
    exact_mod_cast Sampling.four_pow_labelBits_le (p := p) (n := n) (by omega)
  have ha : log ((p + 1) / (l:ℝ)) ≤ (p + 1) * (invUp l:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (p + 1) / (l:ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_left (inv_le l) (show (0:ℝ) ≤ p + 1 by positivity),
      show ((p:ℝ)+1) * (1/(l:ℝ)) = (p+1)/(l:ℝ) by ring]
  have hb : log (2/ψ) ≤ 2 * accuracyInv n p l e := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2/ψ by positivity),
      show 2/ψ = 2*(1/ψ) by ring]
  have ha0 := log_nonneg ((one_le_div hl').mpr (show (l:ℝ) ≤ p + 1 by
    linarith [Nat.cast_nonneg (α := ℝ) p]))
  have hb0 := log_nonneg ((one_le_div hp).mpr (by linarith : ψ ≤ 2))
  unfold draws
  push_cast
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · calc
      _ = 2 * 4 ^ Sampling.labelBits p n * (1 / (l:ℝ)) := by ring
      _ ≤ 2 * (4 * ((p:ℝ)+n)^2) * invUp l :=
        mul_le_mul (by gcongr) (inv_le l) (by positivity) (by positivity)
      _ = _ := by ring
  · linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Bit
