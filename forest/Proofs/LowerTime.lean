import Proofs.LowerNoise

/-! Choice of constants for the lower bound. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Low

theorem log_fourth {n : ℝ} (hn : 4096 ≤ n) :
    ∃ r : ℝ, 8 ≤ r ∧ r^4 = n ∧ Real.log n < 4*r ∧ Real.exp (Real.log n / 2) = r^2 := by
  have h0 : (0:ℝ) ≤ n := by linarith
  refine ⟨√(√n), ?_, ?_, ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    norm_num; linarith
  · rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  · have hs : 0 < √(√n) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have e : Real.log n = 4 * Real.log (√(√n)) := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt h0]; ring
    have := Real.log_le_sub_one_of_pos hs
    linarith
  · rw [Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.log_sqrt h0,
      Real.exp_log (Real.sqrt_pos.mpr (by linarith))]

theorem lower_model (L : ℝ) (hL : 0 ≤ L) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n q : ℕ, n₀ ≤ n → 2 ≤ q →
      ∀ (W : Weight n q) (K : Transition n q), Model W K L →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → needsTime W K δ (c * nlog n δ) := by
  set a : ℝ := 1/(64+8*L) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have haL : (32+4*L)*a = 1/2 := by rw [ha]; field_simp; ring
  refine ⟨a/3, max 4096 (⌈1/a⌉₊), by positivity, ?_⟩
  intro n q hn hq W K h δ hδ hδ1 t ht
  have hn1 : 4096 ≤ n := (le_max_left _ _).trans hn
  have hn' : (4096:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  have hna : 1 ≤ a * n := by
    have : 1/a ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rwa [div_le_iff₀' ha0] at this
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨r, hr, hr4, hrl, hre⟩ := log_fourth hn'
  let s := ⌊a * n * Real.log n⌋₊
  have hs1 : (s:ℝ) ≤ a * n * Real.log n := Nat.floor_le (by positivity)
  have hs2 : a * n * Real.log n < s + 1 := Nat.lt_floor_add_one _
  -- The chain has not mixed at time 2s.
  have hno : ¬ near W K δ (2*s) := by
    intro hs
    have key := h.noise_beats_signal hL hq (by omega) hδ1 hs
    have h1 : (32+4*L)*s/n ≤ Real.log n / 2 := by
      rw [div_le_iff₀ hn0]
      calc (32+4*L)*s ≤ (32+4*L)*(a*n*Real.log n) :=
            mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = ((32+4*L)*a)*(n*Real.log n) := by ring
        _ = _ := by rw [haL]; ring
    have h2 : (s:ℝ) ≤ 1/64 * n * Real.log n := hs1.trans (by gcongr)
    have h3 : (n:ℝ)^2 ≤ 128 * (1/64 * n * Real.log n) * r^2 := by
      refine key.trans ?_
      rw [← hre]
      gcongr
    have h4 : (n:ℝ)^2 < 128 * (1/64 * n * (4*r)) * r^2 := by
      refine h3.trans_lt ?_
      gcongr
    rw [← hr4] at h4
    have h5 : r^7 * r < r^7 * 8 := by nlinarith
    have : r < 8 := lt_of_mul_lt_mul_left h5 (by positivity)
    linarith
  have ht1 : 2*s + 1 ≤ t := by
    by_contra hc
    exact hno (h.near_mono (by omega) ht)
  have ht1' : 2*(s:ℝ) + 1 ≤ t := by exact_mod_cast ht1
  have hfirst : a * n * Real.log n ≤ t := by nlinarith
  -- The dependence on the target error.
  have hs3 := h.near_mono (show t ≤ 2*((t+1)/2) by omega) ht
  set s' := (t+1)/2 with hs'
  obtain ⟨x, hx, hx'⟩ := h.exists_start hq (by omega) s'
  have hd := h.near_dist hs3 x hx
  have h1 : Real.exp (-(16*s'/n)) ≤ 2*δ := by
    have : n/2 * Real.exp (-(16*s'/n)) ≤ n*δ := by linarith
    have h2 : n * Real.exp (-(16*s'/n)) ≤ n * (2*δ) := by linarith
    exact le_of_mul_le_mul_left h2 hn0
  have h2 : Real.exp (-(32*s'/n)) ≤ δ := by
    calc Real.exp (-(32*s'/n)) = (Real.exp (-(16*s'/n)))^2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (2*δ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
      _ ≤ δ := by nlinarith
  have h3 : -(32*s'/n) ≤ Real.log δ := by
    rw [← Real.log_exp (-(32*s'/n))]
    exact Real.log_le_log (Real.exp_pos _) h2
  have h4 : -(n * Real.log δ) ≤ 32*s' := by
    have : n * -(32*s'/n) ≤ n * Real.log δ := mul_le_mul_of_nonneg_left h3 hn0.le
    have e : (n:ℝ) * -(32*s'/n) = -(32*s') := by field_simp
    linarith
  have h5 : 2*(s':ℝ) ≤ t+1 := by exact_mod_cast (show 2*s' ≤ t+1 by omega)
  have hneg : 0 ≤ -(n * Real.log δ) := by
    have := Real.log_nonpos hδ.le (by linarith)
    nlinarith
  have hsecond : a * (-(n * Real.log δ)) ≤ t+1 := by nlinarith
  have e : nlog n δ = n * Real.log n - n * Real.log δ := by
    unfold nlog; rw [Real.log_div hn0.ne' hδ.ne']; ring
  have ht2 : (1:ℝ) ≤ t := by
    have : (0:ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  rw [e]
  nlinarith

end Forest.Low
