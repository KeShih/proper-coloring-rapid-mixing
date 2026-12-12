import Endpoint.PaletteFloorParameters

/-! # Uniform polynomial precision for the palette estimate -/

namespace Endpoint.PaletteFloor

private lemma exponential_error {c x q : ℝ} {k : ℕ}
    (hx : 0 < x) (h : ((k + 1 : ℕ) : ℝ) * Real.log x ≤ c * q) :
    x * Real.exp (-(c * q)) ≤ 1 / x ^ k := by
  have hp := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul, Real.exp_log hx, pow_succ] at hp
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
    (by rw [mul_comm, one_mul]; exact hp)

private lemma energy_error {x q D : ℝ} {k : ℕ}
    (hx : 0 < x) (hq : 0 ≤ q) (hu : q ≤ x ^ 2)
    (hD : 0 ≤ D) (h : D ≤ 1 / x ^ (164 + k)) :
    q ^ 82 * D ≤ 1 / x ^ k := by
  have hp : q ^ 82 ≤ x ^ 164 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hq hu 82
  refine (mul_le_mul hp h hD (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

/-- Both exponents are fixed before choosing the graph order and the palette.
The lower threshold also implies any prescribed absolute cutoff. -/
theorem floor_budget {A c L : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (r : ℕ) :
    ∃ K J : ℕ, ∀ n q : ℕ, 0 < n → (K : ℝ) * Real.log ((n : ℝ) + 1) ≤ q →
      q ≤ 2 * n → L ≤ q ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 1 / ((n : ℝ) + 1)^J →
        A * (n * Real.exp (-(c * q)) + (q : ℝ)^82 * D) ≤ 1 / ((n : ℝ) + 1)^r := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (2 * A) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, hK⟩ := exists_nat_ge (max (L / Real.log 2) (((r+t+1 : ℕ) : ℝ) / c))
  obtain ⟨hl, hk⟩ := max_le_iff.mp hK
  refine ⟨K, 164 + (r + t), ?_⟩
  intro n q hn hq hu
  let x := (n : ℝ) + 1
  have hx : 2 ≤ x := by unfold x; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hxp : 0 < x := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  refine ⟨((div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hl).trans
    ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hq), ?_⟩
  intro D hD h
  have hscale : (((r + t + 1 : ℕ) : ℝ) * Real.log x) ≤ c * q := by
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hk)
      (Real.log_nonneg (by linarith : 1 ≤ x))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq hc.le
  have he := (mul_le_mul_of_nonneg_right (by unfold x; linarith : (n : ℝ) ≤ x)
    (Real.exp_pos (-(c * q))).le).trans (exponential_error hxp hscale)
  have hu' : (q : ℝ) ≤ x ^ 2 := by
    unfold x
    nlinarith [show (q : ℝ) ≤ 2 * n by exact_mod_cast hu]
  have hd := energy_error hxp (Nat.cast_nonneg _) hu' hD h
  have ha : 2 * A ≤ x ^ t := ht.le.trans (pow_le_pow_left₀ (by norm_num) hx _)
  refine (mul_le_mul_of_nonneg_left (add_le_add he hd) hA).trans ?_
  change A * (1 / x ^ (r+t) + 1 / x ^ (r+t)) ≤ 1 / x ^ r
  rw [← two_mul, ← mul_assoc, mul_comm A, pow_add]
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1 / (x ^ r * x ^ t))).trans_eq ?_
  field_simp

end Endpoint.PaletteFloor
