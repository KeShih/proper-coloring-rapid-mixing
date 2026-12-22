import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A common power for visits and the opposite history

The inputs are the parameters of the exploration and its logarithmic cutoff.
The exponent is independent of the graph, the palette and the set of tags.
-/

noncomputable section

namespace Endpoint.VisitPrices

/-- The exponent per unit of exploration in the record sum. The inputs are
the release constant, the satellite density bound, the floor and the
potential coefficient. -/
def tagRate (C lam af C3 : ℝ) : ℝ :=
  let C5 := 2 * (1 + Real.exp (2 * C)) * (1 + 16 * Real.exp (1 / 4)) * Real.exp (8 * lam / af)
  let C7 := 8 / af + 256 * (1 + C) * Real.exp (2 * C + 1) + 0 * lam
  Real.log (C5 * 6) + 8 * (1 + 2 * lam / af) / af +
    16 / af + 3 + C7 * (6 + C3) + 1 + Real.log 64

/-- One exponent covers the route visits, the history ratio, the path length
and the mark. -/
def R (k : ℕ) (c r C4 a : ℝ) : ℕ :=
  max (k + 18 + ⌈|c| * r⌉₊) ⌈|(1 + C4) / a| * r⌉₊

theorem two_le_R (k : ℕ) (c r C4 a : ℝ) : 2 ≤ R k c r C4 a := by
  unfold R
  omega

theorem exp_bound {N r : ℝ} {L : ℕ} (hN : 1 ≤ N)
    (hL : (L : ℝ) ≤ r * Real.log N) (c : ℝ) :
    Real.exp (c * L) ≤ N ^ ⌈|c| * r⌉₊ := by
  have hpos : 0 < N := zero_lt_one.trans_le hN
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp, Real.log_pow]
  calc
    c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    _ ≤ |c| * (r * Real.log N) := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
    _ = |c| * r * Real.log N := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg hN)

theorem tags_bound {n q k tags : ℕ} (hq : q ≤ 2 * n)
    (htags : (tags : ℝ) ≤ (q : ℝ) ^ 2 * n * ((n : ℝ) + 1) ^ k) :
    (tags : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 6) := by
  let N := (n : ℝ) + 1
  have h1 : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpos : 0 < N := zero_lt_one.trans_le h1
  have hnN : (n : ℝ) ≤ N := le_add_of_nonneg_right zero_le_one
  have hqN : (q : ℝ) ≤ N ^ 2 := by
    refine (show (q : ℝ) ≤ 2 * n by exact_mod_cast hq).trans ?_
    unfold N
    nlinarith [sq_nonneg (n : ℝ)]
  calc
    _ ≤ _ := htags
    _ ≤ (N ^ 2) ^ 2 * N * N ^ k := by gcongr
    _ = N ^ (k + 5) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

theorem bounds_of_tags {n q k tags L : ℕ} {Mtag c r C4 a : ℝ}
    (hn : 0 < n) (hq : q ≤ 2 * n)
    (htags : (tags : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 6))
    (hMtag : Mtag ≤ Real.exp (c * L))
    (hL : (L : ℝ) ≤ r * Real.log ((n : ℝ) + 1)) :
    2 * ((n : ℝ) * q) * (((4 * n : ℕ) : ℝ) + 1) * (6 * n + 2) *
        ((tags : ℝ) * (2 * Mtag)) ≤ ((n : ℝ) + 1) ^ R k c r C4 a ∧
    Real.exp ((1+C4)*L / a) ≤ ((n : ℝ) + 1) ^ R k c r C4 a := by
  let N := (n : ℝ) + 1
  have hN : 2 ≤ N := by
    have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    unfold N
    linarith
  have h1 : 1 ≤ N := by linarith
  have hpos : 0 < N := zero_lt_one.trans_le h1
  constructor
  · have hnN : (n : ℝ) ≤ N := le_add_of_nonneg_right zero_le_one
    have hqN : (q : ℝ) ≤ N ^ 2 := by
      rw [sq]
      exact (show (q : ℝ) ≤ 2 * n by exact_mod_cast hq).trans
        (mul_le_mul hN hnN (by positivity) hpos.le)
    have hlen : (((4 * n : ℕ) : ℝ) + 1) ≤ N ^ 3 := by
      have h4 : (4 : ℝ) ≤ N ^ 2 :=
        (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hN 2)
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 hpos.le)
      push_cast
      unfold N
      linarith
    have hlen' : 6 * (n : ℝ) + 2 ≤ N ^ 4 := by
      have h6 : (6 : ℝ) ≤ N ^ 3 :=
        (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hN 3)
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h6 hpos.le)
      unfold N
      linarith
    have he := hMtag.trans (exp_bound h1 hL c)
    calc
      _ ≤ 2 * ((n : ℝ) * q) * (((4 * n : ℕ) : ℝ) + 1) * (6 * n + 2) *
          ((tags : ℝ) * (2 * N ^ ⌈|c| * r⌉₊)) := by gcongr
      _ ≤ N * (N * N ^ 2) * N ^ 3 * N ^ 4 * (N ^ (k+6) * (N * N ^ ⌈|c| * r⌉₊)) := by
        gcongr
      _ = N ^ (k + 18 + ⌈|c| * r⌉₊) := by rw [pow_add, pow_add, pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ h1 (le_max_left _ _)
  · rw [show (1+C4) * L / a = (1+C4) / a * L by ring]
    exact (exp_bound h1 hL _).trans (pow_le_pow_right₀ h1 (le_max_right _ _))

/-- The coefficient of the visit estimate, with incidence `n*q` and path
length `4*n`, and the history factor have a common polynomial bound. -/
theorem bounds {n q k tags L : ℕ} {Mtag c r C4 a : ℝ}
    (hn : 0 < n) (hq : q ≤ 2 * n)
    (htags : (tags : ℝ) ≤ (q : ℝ) ^ 2 * n * ((n : ℝ) + 1) ^ k)
    (hMtag : Mtag ≤ Real.exp (c * L))
    (hL : (L : ℝ) ≤ r * Real.log ((n : ℝ) + 1)) :
    2 * ((n : ℝ) * q) * (((4 * n : ℕ) : ℝ) + 1) * (6 * n + 2) *
        ((tags : ℝ) * (2 * Mtag)) ≤ ((n : ℝ) + 1) ^ R k c r C4 a ∧
    Real.exp ((1+C4)*L / a) ≤ ((n : ℝ) + 1) ^ R k c r C4 a :=
  bounds_of_tags hn hq (tags_bound hq htags) hMtag hL

end Endpoint.VisitPrices
