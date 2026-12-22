import ColoringFiveQuarters.Defs

/-! # Precision for the killed sweeps and biased island updates -/

namespace Endpoint.Sweep.Close

private lemma sqrt_bound {x a D : ℝ} {k j : ℕ} (hx : 0 < x)
    (ha : a ≤ x ^ j) (hD : 0 ≤ D) (h : D ≤ 1 / x ^ (j + k * 2)) :
    Real.sqrt (a * D) ≤ 1 / x ^ k := by
  have bound : a * D ≤ (1 / x ^ k) ^ 2 := by
    refine (mul_le_mul ha h hD (by positivity)).trans_eq ?_
    rw [pow_add, pow_mul]
    field_simp
  exact (Real.sqrt_le_sqrt bound).trans_eq (Real.sqrt_sq (by positivity))

private lemma accumulated {x n T A s b c e : ℝ} (hx : 1 ≤ x) (hn : 0 ≤ n)
    (hnx : n ≤ x) (hT : 0 ≤ T) (ht : T ≤ A * x ^ 5)
    (he : 0 ≤ e) (hs : s ≤ e) (hb : b ≤ e) (hc : c ≤ e) :
    T * (n * (2 * s + b) + 4 * c) + n * (2 * s + 2 * b) ≤
      (7 * A + 4) * x ^ 6 * e := by
  have hx0 : 0 ≤ x := by linarith
  have he' : e ≤ x * e := le_mul_of_one_le_left he hx
  have hnx' : n ≤ x ^ 6 := hnx.trans (le_self_pow₀ hx (by decide))
  have h₁ : n * (2 * s + b) + 4 * c ≤ 7 * (x * e) := by
    have h := (mul_le_mul_of_nonneg_left (show 2 * s + b ≤ 3 * e by linarith) hn).trans
      (mul_le_mul_of_nonneg_right hnx (by positivity))
    linarith
  have h₂ : n * (2 * s + 2 * b) ≤ x ^ 6 * (4 * e) := by
    refine (mul_le_mul_of_nonneg_left (show 2 * s + 2 * b ≤ 4 * e by linarith) hn).trans ?_
    exact mul_le_mul_of_nonneg_right hnx' (by positivity)
  refine (add_le_add ((mul_le_mul_of_nonneg_left h₁ hT).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) h₂).trans_eq ?_
  ring

/-- A polynomial number of sweeps preserves arbitrary polynomial precision.
The exponent is uniform over graph sizes and all palettes of size at most twice
the number of vertices. No lower bound on the palette is used here. -/
theorem numerics (r : ℕ) (A C : ℝ) :
    ∃ J : ℕ, ∀ (n q T : ℕ) (D B : ℝ),
      1 ≤ n → q ≤ 2 * n → (T : ℝ) ≤ A * ((n : ℝ) + 1) ^ 5 →
      0 ≤ D → 0 ≤ B → D ≤ 1 / ((n : ℝ) + 1) ^ J → B ≤ 1 / ((n : ℝ) + 1) ^ J →
      T * (n * (2 * Real.sqrt (2 * D) + B) +
        4 * Real.sqrt (C * (q : ℝ) ^ 80 * D)) +
        n * (2 * Real.sqrt (2 * D) + 2 * B) ≤ 1 / ((n : ℝ) + 1) ^ r := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (7 * |A| + 4) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt |C| (by norm_num : (1 : ℝ) < 2)
  let k := t + 6 + r
  refine ⟨j + 160 + k * 2, ?_⟩
  intro n q T D B hn hq hT hD _ hd hb
  let x := (n : ℝ) + 1
  have hx : 2 ≤ x := by unfold x; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hnx : (n : ℝ) ≤ x := by unfold x; linarith
  have hq' : (q : ℝ) ≤ x ^ 2 := by
    unfold x
    nlinarith [show (q : ℝ) ≤ 2 * n by exact_mod_cast hq]
  have ha : 7 * |A| + 4 ≤ x ^ t := ht.le.trans (pow_le_pow_left₀ (by norm_num) hx t)
  have hc : C * (q : ℝ) ^ 80 ≤ x ^ (j + 160) := by
    rw [pow_add]
    refine mul_le_mul ((le_abs_self C).trans (hj.le.trans
      (pow_le_pow_left₀ (by norm_num) hx j))) ?_ (by positivity) (by positivity)
    simpa only [← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 80
  have h₂ : 2 ≤ x ^ (j + 160) := hx.trans (le_self_pow₀ hx1 (by omega))
  have ht' : (T : ℝ) ≤ |A| * x ^ 5 :=
    hT.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hb' : B ≤ 1 / x ^ k := hb.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx1 (by omega)))
  refine (accumulated hx1 (Nat.cast_nonneg n) hnx (Nat.cast_nonneg T) ht'
    (by positivity) (sqrt_bound hx0 h₂ hD hd) hb' (sqrt_bound hx0 hc hD hd)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity))
    (by positivity)).trans_eq ?_
  change x ^ t * x ^ 6 * (1 / x ^ (t + 6 + r)) = 1 / x ^ r
  rw [pow_add, pow_add]
  field_simp

/-- The numerical estimate in the logarithmic-palette regime. -/
theorem regime_numerics (r : ℕ) (A C : ℝ) :
    ∃ K J : ℕ, ∀ (n q T : ℕ) (D B : ℝ),
      1 ≤ n → q ≤ 2 * n → (K : ℝ) * Real.log ((n : ℝ) + 1) ≤ q →
      (T : ℝ) ≤ A * ((n : ℝ) + 1) ^ 5 →
      0 ≤ D → 0 ≤ B → D ≤ 1 / ((n : ℝ) + 1) ^ J → B ≤ 1 / ((n : ℝ) + 1) ^ J →
      T * (n * (2 * Real.sqrt (2 * D) + B) +
        4 * Real.sqrt (C * (q : ℝ) ^ 80 * D)) +
        n * (2 * Real.sqrt (2 * D) + 2 * B) ≤ 1 / ((n : ℝ) + 1) ^ r := by
  obtain ⟨J, h⟩ := numerics r A C
  exact ⟨1, J, fun n q T D B hn hq _ => h n q T D B hn hq⟩

end Endpoint.Sweep.Close
