import Mathlib

/-!
# The rational threshold decoder: arithmetic

CUT.md, "Amplification and a rational threshold". Write `θ = k γ δ` with `δ = b - a`.
If `log Z_P` is within `[-E N, N]` of `N log Z_* + k (L m + γ MaxCut)`, the estimate is
within `η N g` of `Z_P`, `N ≤ C₀ m`, `C₀ E < θ/8`, `C₀ η g ≤ θ/16`, and the hard-coded
`U, V` satisfy `|log U - log Z_*| < θ/(16 C₀)` and `|log V - k(L + γ(a+b)/2)| < θ/16`,
then comparing the estimate with `U^N V^m` separates `MaxCut ≥ b m` from
`MaxCut ≤ a m` (margin `θ m/2` against combined errors below `3 θ m/8`).
-/

namespace Potts.Hardness

theorem threshold_separates {N m : ℕ} {Zs ZP Zhat U V S kL kγ a b E η g C₀ MC : ℝ}
    (hZs : 0 < Zs) (hZP : 0 < ZP) (hU : 0 < U) (hV : 0 < V) (hm : 0 < m)
    (hkγ : 0 < kγ) (hab : a < b) (hC₀ : 0 < C₀) (hg : 0 ≤ g) (hη : 0 ≤ η)
    (hS : S = kL * m + kγ * MC)
    (hlow : Real.exp (-(E * N)) * Real.exp S * Zs ^ N ≤ ZP)
    (hupp : ZP ≤ Real.exp N * Real.exp S * Zs ^ N) (hE : 1 ≤ E)
    (hlowhat : Real.exp (-(η * (N * g))) * ZP ≤ Zhat)
    (huphat : Zhat ≤ Real.exp (η * (N * g)) * ZP)
    (hN : (N : ℝ) ≤ C₀ * m) (hCE : C₀ * E < kγ * (b - a) / 8)
    (hCη : C₀ * η * g ≤ kγ * (b - a) / 16)
    (hlogU : |Real.log U - Real.log Zs| < kγ * (b - a) / (16 * C₀))
    (hlogV : |Real.log V - (kL + kγ * (a + b) / 2)| < kγ * (b - a) / 16) :
    (b * m ≤ MC → U ^ N * V ^ m < Zhat) ∧ (MC ≤ a * m → Zhat < U ^ N * V ^ m) := by
  set θ := kγ * (b - a) with hθ
  have hθ0 : 0 < θ := mul_pos hkγ (by linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hZhat : 0 < Zhat := lt_of_lt_of_le (by positivity) hlowhat
  -- logarithmic form of the two-sided estimate
  have hlogZhat_low : -(η * (N * g)) - E * N + S + N * Real.log Zs ≤ Real.log Zhat := by
    have h1 : Real.exp (-(η * (N * g)) - E * N + S) * Zs ^ N ≤ Zhat := by
      calc Real.exp (-(η * (N * g)) - E * N + S) * Zs ^ N
          = Real.exp (-(η * (N * g))) * (Real.exp (-(E * N)) * Real.exp S * Zs ^ N) := by
            rw [show -(η * (N * g)) - E * N + S = -(η * (N * g)) + (-(E * N)) + S by ring,
              Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (-(η * (N * g))) * ZP := by gcongr
        _ ≤ Zhat := hlowhat
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at h2
  have hlogZhat_upp : Real.log Zhat ≤ η * (N * g) + N + S + N * Real.log Zs := by
    have h1 : Zhat ≤ Real.exp (η * (N * g) + N + S) * Zs ^ N := by
      calc Zhat ≤ Real.exp (η * (N * g)) * ZP := huphat
        _ ≤ Real.exp (η * (N * g)) * (Real.exp N * Real.exp S * Zs ^ N) := by gcongr
        _ = Real.exp (η * (N * g) + N + S) * Zs ^ N := by
            rw [Real.exp_add, Real.exp_add]; ring
    have h2 := Real.log_le_log hZhat h1
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at h2
  have hlogT : Real.log (U ^ N * V ^ m) = N * Real.log U + m * Real.log V := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  -- error terms, each in units of `θ m`
  have hfU : (N : ℝ) * |Real.log U - Real.log Zs| ≤ m * θ / 16 := by
    calc (N : ℝ) * |Real.log U - Real.log Zs| ≤ N * (θ / (16 * C₀)) :=
          mul_le_mul_of_nonneg_left hlogU.le hN0
      _ ≤ (C₀ * m) * (θ / (16 * C₀)) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = m * θ / 16 := by field_simp
  have hU1 : (N : ℝ) * (Real.log U - Real.log Zs) ≤ m * θ / 16 :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hN0) hfU
  have hU2 : -(m * θ / 16) ≤ (N : ℝ) * (Real.log U - Real.log Zs) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log U - Real.log Zs)) hN0
    linarith
  have hV := abs_sub_lt_iff.mp hlogV
  have hV1 : m * Real.log V < m * (kL + kγ * (a + b) / 2) + m * θ / 16 := by
    have := mul_lt_mul_of_pos_left hV.1 hm'; linarith
  have hV2 : m * (kL + kγ * (a + b) / 2) - m * θ / 16 < m * Real.log V := by
    have := mul_lt_mul_of_pos_left hV.2 hm'; linarith
  have hEN : E * N < m * θ / 8 := by
    calc E * N ≤ E * (C₀ * m) := mul_le_mul_of_nonneg_left hN (by linarith)
      _ = (C₀ * E) * m := by ring
      _ < (θ / 8) * m := mul_lt_mul_of_pos_right hCE hm'
      _ = m * θ / 8 := by ring
  have hNN : (N : ℝ) < m * θ / 8 := by
    have : (N : ℝ) ≤ E * N := le_mul_of_one_le_left hN0 hE
    linarith
  have hηN : η * (N * g) ≤ m * θ / 16 := by
    calc η * (N * g) ≤ η * ((C₀ * m) * g) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN hg) hη
      _ = (C₀ * η * g) * m := by ring
      _ ≤ (θ / 16) * m := mul_le_mul_of_nonneg_right hCη hm'.le
      _ = m * θ / 16 := by ring
  have hθm : m * θ = m * kγ * b - m * kγ * a := by rw [hθ]; ring
  constructor
  · intro hyes
    have hS : kL * m + kγ * (b * m) ≤ S := by
      rw [hS]; have := mul_le_mul_of_nonneg_left hyes hkγ.le; linarith
    rw [← Real.log_lt_log_iff (by positivity) hZhat, hlogT]
    have e1 : kγ * (b * m) = m * kγ * b := by ring
    have e2 : m * (kL + kγ * (a + b) / 2) = kL * m + (m * kγ * a + m * kγ * b) / 2 := by ring
    linarith
  · intro hno
    have hS : S ≤ kL * m + kγ * (a * m) := by
      rw [hS]; have := mul_le_mul_of_nonneg_left hno hkγ.le; linarith
    rw [← Real.log_lt_log_iff hZhat (by positivity), hlogT]
    have e1 : kγ * (a * m) = m * kγ * a := by ring
    have e2 : m * (kL + kγ * (a + b) / 2) = kL * m + (m * kγ * a + m * kγ * b) / 2 := by ring
    linarith

end Potts.Hardness
