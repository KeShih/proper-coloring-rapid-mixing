import Mathlib

/-! # The round schedule: from the finite product to the exponential constant

For `N` rounds of length `h = T / N` the losses `b_j` satisfy
`Π_j (1 - b_j) ≥ exp(-Σ_j (b_j + b_j²))` once `b_j ≤ 1/2`, and the left
Riemann sum of the nonincreasing rate obeys
`Σ_j h C_j ≤ h m + K (1 + log₊ (m T / K))` (a telescoping comparison with a
piecewise antiderivative of `min(m, K/t)`). The error terms are `O(1/N)`;
letting `N → ∞` gives the constant `exp((K / b) (1 + log₊ (m T / K)))`.
-/

open Finset Filter Topology

namespace Potts.Loc

noncomputable section

/-- `log₊`. -/
def logPos (x : ℝ) : ℝ := max 0 (Real.log x)

/-- Rate of variance loss per unit time in round `j` (rounds of length `h`). -/
def rate (m : ℕ) (K h : ℝ) (j : ℕ) : ℝ := if j = 0 then m else min m (K / (j * h))

/-- Fraction of variance lost in round `j`. -/
def loss (m : ℕ) (K b h : ℝ) (j : ℕ) : ℝ := h / b * rate m K h j + (m.choose 2 : ℝ) * (h / b) ^ 2

theorem logPos_nonneg (x : ℝ) : 0 ≤ logPos x := le_max_left _ _

theorem rate_nonneg (m : ℕ) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (j : ℕ) : 0 ≤ rate m K h j := by
  unfold rate
  split_ifs
  · positivity
  · exact le_min (by positivity) (by positivity)

theorem rate_le (m : ℕ) (K h : ℝ) (j : ℕ) : rate m K h j ≤ m := by
  unfold rate
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- A piecewise antiderivative of `min(c, c a / y)`. -/
def antider (c a x : ℝ) : ℝ := if x ≤ a then c * x else c * a + c * a * Real.log (x / a)

theorem antider_step {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {y : ℝ} (hy : 1 ≤ y) :
    min c (c * a / y) ≤ antider c a y - antider c a (y - 1) := by
  have hy0 : 0 < y := by linarith
  unfold antider
  by_cases h1 : y ≤ a
  · rw [if_pos h1, if_pos (by linarith)]
    have := min_le_left c (c * a / y)
    linarith
  · push Not at h1
    by_cases h2 : y - 1 ≤ a
    · rw [if_neg (not_le.2 h1), if_pos h2]
      have hya : 0 < y / a := div_pos hy0 ha
      have hlog := Real.one_sub_inv_le_log_of_pos hya
      rw [inv_div] at hlog
      have h3 : c * a * (1 - a / y) ≤ c * a * Real.log (y / a) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h4 : c * a * (1 - a / y) = c * a - c * a * (a / y) := by ring
      have h5 : c * a + (c * a - c * a * (a / y)) - c * (y - 1) - c * a / y =
          c * (y - a) * (1 - (y - a)) / y := by
        field_simp; ring
      have h6 : 0 ≤ c * (y - a) * (1 - (y - a)) / y := by
        apply div_nonneg _ hy0.le
        apply mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)
      have := min_le_right c (c * a / y)
      linarith
    · push Not at h2
      rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
      have hy1 : 0 < y - 1 := by linarith
      have hlog := Real.log_le_sub_one_of_pos (div_pos hy1 hy0)
      rw [Real.log_div hy1.ne' hy0.ne'] at hlog
      rw [Real.log_div hy0.ne' ha.ne', Real.log_div hy1.ne' ha.ne']
      have h3 : (y - 1) / y - 1 = -(1 / y) := by field_simp; ring
      rw [h3] at hlog
      have h4 : c * a * (1 / y) ≤ c * a * (Real.log y - Real.log (y - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : c * a * (1 / y) = c * a / y := by ring
      have := min_le_right c (c * a / y)
      nlinarith

theorem antider_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (x : ℝ) :
    antider c a x ≤ c * a * (1 + logPos (c * x / (c * a))) := by
  unfold antider
  have hl := logPos_nonneg (c * x / (c * a))
  split_ifs with h
  · have : c * x ≤ c * a := mul_le_mul_of_nonneg_left h hc.le
    nlinarith [mul_pos hc ha]
  · rw [mul_div_mul_left _ _ hc.ne']
    have : Real.log (x / a) ≤ logPos (x / a) := le_max_right _ _
    nlinarith [mul_pos hc ha]

/-- Elementary product bound. -/
theorem one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
  -- Proof supplied by the coordinator (`Potts.DotAssist.schedule_one_sub_ge_exp`).
  have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  have hx3 : x ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := by gcongr
  have ht : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by
    norm_num at hx2 hx3
    linarith
  have hp : 0 ≤ x ^ 2 * (1 - x - x ^ 2 - x ^ 3) / 2 := by positivity
  have hnonneg : 0 ≤ 1 - x := by linarith
  have hh : 0 ≤ x + x ^ 2 := add_nonneg h0 (sq_nonneg x)
  have hbound := Real.quadratic_le_exp_of_nonneg hh
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  calc
    1 ≤ 1 + x ^ 2 * (1 - x - x ^ 2 - x ^ 3) / 2 := by linarith
    _ = (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by ring
    _ ≤ (1 - x) * Real.exp (x + x ^ 2) := mul_le_mul_of_nonneg_left hbound hnonneg

/-- Left Riemann sum of the rate. -/
theorem sum_rate_le (m : ℕ) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (N : ℕ) :
    ∑ j ∈ range N, h * rate m K h j ≤ h * m + K * (1 + logPos (m * (N * h) / K)) := by
  have hR : 0 ≤ K * (1 + logPos (m * (N * h) / K)) :=
    mul_nonneg hK (by linarith [logPos_nonneg (m * (N * h) / K)])
  rcases N with _ | N
  · simp only [range_zero, sum_empty]; positivity
  rw [sum_range_succ']
  have h0 : h * rate m K h 0 = h * m := by simp [rate]
  rw [h0]
  have hterm : ∀ j : ℕ, h * rate m K h (j + 1) = min (m * h) (K / ((j : ℝ) + 1)) := by
    intro j
    simp only [rate, Nat.add_one_ne_zero, if_false, Nat.cast_add, Nat.cast_one]
    rw [mul_min_of_nonneg _ _ hh.le]
    congr 1
    · ring
    · field_simp
  simp only [hterm]
  suffices hs : ∑ j ∈ range N, min (m * h) (K / ((j : ℝ) + 1)) ≤
      K * (1 + logPos (m * ((N + 1 : ℕ) * h) / K)) by linarith
  rcases (Nat.cast_nonneg m : (0 : ℝ) ≤ m).eq_or_lt with hm | hm
  · calc ∑ j ∈ range N, min (m * h) (K / ((j : ℝ) + 1)) ≤ ∑ _j ∈ range N, (0 : ℝ) :=
          sum_le_sum fun j _ => by rw [← hm, zero_mul]; exact min_le_left _ _
      _ ≤ _ := by rw [sum_const_zero]; exact hR
  rcases hK.eq_or_lt with hK0 | hKp
  · rw [← hK0]
    calc ∑ j ∈ range N, min (m * h) (0 / ((j : ℝ) + 1)) ≤ ∑ _j ∈ range N, (0 : ℝ) :=
          sum_le_sum fun j _ => by rw [zero_div]; exact min_le_right _ _
      _ = 0 := sum_const_zero
      _ ≤ _ := by simp
  set c := (m : ℝ) * h with hc
  have hcp : 0 < c := mul_pos hm hh
  set a := K / c with ha
  have hap : 0 < a := div_pos hKp hcp
  have hKa : K = c * a := by rw [ha]; field_simp
  have hstep : ∀ j ∈ range N, min c (K / ((j : ℝ) + 1)) ≤
      antider c a ((j + 1 : ℕ) : ℝ) - antider c a (j : ℕ) := by
    intro j _
    have := antider_step hcp hap (y := (j : ℝ) + 1) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    rw [hKa]; push_cast; simpa using this
  refine (sum_le_sum hstep).trans ?_
  rw [sum_range_sub (fun j : ℕ => antider c a j)]
  have hA0 : antider c a ((0 : ℕ) : ℝ) = 0 := by simp [antider, hap.le]
  rw [hA0, sub_zero]
  have hmono : logPos (c * N / K) ≤ logPos (m * ((N + 1 : ℕ) * h) / K) := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).eq_or_lt with hN | hN
    · rw [← hN, mul_zero, zero_div]
      unfold logPos
      rw [Real.log_zero, max_self]
      exact logPos_nonneg _
    · unfold logPos
      refine max_le_max le_rfl (Real.log_le_log (by positivity) ?_)
      apply div_le_div_of_nonneg_right _ hKp.le
      rw [hc]; push_cast
      nlinarith
  refine (antider_le hcp hap N).trans ?_
  rw [← hKa]
  exact mul_le_mul_of_nonneg_left (by linarith) hK

/-- Passing to the limit in the number of rounds. -/
theorem schedule_limit (m : ℕ) {K b T : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hT : 0 < T)
    {P Q : ℝ} (hQ : 0 ≤ Q)
    (hPQ : ∀ N : ℕ, 0 < N → (∀ j < N, loss m K b (T / N) j ≤ 1 / 2) →
      (∏ j ∈ range N, (1 - loss m K b (T / N) j)) * P ≤ Q) :
    P ≤ Real.exp (K / b * (1 + logPos (m * T / K))) * Q := by
  set I := K / b * (1 + logPos (m * T / K)) with hI
  rcases le_or_gt P 0 with hP | hP
  · exact hP.trans (mul_nonneg (Real.exp_pos _).le hQ)
  set M2 : ℝ := (m.choose 2 : ℝ) with hM2def
  have hM2 : 0 ≤ M2 := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hI0 : 0 ≤ I := mul_nonneg (div_nonneg hK hb.le) (by linarith [logPos_nonneg (m * T / K)])
  set c₀ : ℝ := m / b + M2 * T / b ^ 2 + (m + M2) / b * (I + m + M2 * T / b) with hc₀
  set h₀ : ℝ := min b (b / (2 * (m + M2 + 1))) with hh₀def
  have hh₀ : 0 < h₀ := lt_min hb (div_pos hb (by positivity))
  have key : ∀ N : ℕ, 0 < N → T / N ≤ h₀ → P ≤ Real.exp (I + c₀ * (T / N)) * Q := by
    intro N hN hhN
    set h := T / N with hhdef
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hh : 0 < h := div_pos hT hNpos
    have hNh : (N : ℝ) * h = T := by rw [hhdef]; field_simp
    have hhb0 : h ≤ b := hhN.trans (min_le_left _ _)
    have hhb : h / b ≤ 1 := (div_le_one hb).2 hhb0
    have hx0 : 0 ≤ h / b := div_nonneg hh.le hb.le
    have hhb' : h / b * (m + M2) ≤ 1 / 2 := by
      have h1 : h ≤ b / (2 * (m + M2 + 1)) := hhN.trans (min_le_right _ _)
      have h2 : h / b ≤ 1 / (2 * (m + M2 + 1)) := by
        rw [div_le_iff₀ hb]; rw [le_div_iff₀ (by positivity)] at h1
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
      have h3 : 1 / (2 * (m + M2 + 1)) * (m + M2) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc h / b * (m + M2) ≤ 1 / (2 * (m + M2 + 1)) * (m + M2) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ 1 / 2 := h3
    have hloss_le : ∀ j, loss m K b h j ≤ h / b * (m + M2) := by
      intro j
      unfold loss
      have h1 := rate_le m K h j
      have h2 : (h / b) ^ 2 ≤ h / b := by nlinarith
      have h3 : h / b * rate m K h j ≤ h / b * m := mul_le_mul_of_nonneg_left h1 hx0
      have h4 : M2 * (h / b) ^ 2 ≤ M2 * (h / b) := mul_le_mul_of_nonneg_left h2 hM2
      nlinarith
    have hloss_nn : ∀ j, 0 ≤ loss m K b h j := fun j => by
      unfold loss
      have := rate_nonneg m hK hh.le j
      positivity
    have hsmall : ∀ j < N, loss m K b h j ≤ 1 / 2 := fun j _ => (hloss_le j).trans hhb'
    have hprod := hPQ N hN hsmall
    have hsum : ∑ j ∈ range N, loss m K b h j ≤ I + h * (m / b + M2 * T / b ^ 2) := by
      have hr := sum_rate_le m hK hh N
      rw [hNh] at hr
      unfold loss
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have e0 : ∑ j ∈ range N, h / b * rate m K h j =
          1 / b * ∑ j ∈ range N, h * rate m K h j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [e0]
      have e1 : (N : ℝ) * (M2 * (h / b) ^ 2) = h * (M2 * T / b ^ 2) := by
        rw [← hNh]; field_simp
      have e2 : 1 / b * (h * m + K * (1 + logPos (m * T / K))) = I + h * (m / b) := by
        rw [hI]; field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / b)
      rw [e1]
      have e3 : h * (m / b + M2 * T / b ^ 2) = h * (m / b) + h * (M2 * T / b ^ 2) := by ring
      linarith
    have hsq : ∑ j ∈ range N, loss m K b h j ^ 2 ≤
        h / b * (m + M2) * (I + h * (m / b + M2 * T / b ^ 2)) := by
      calc ∑ j ∈ range N, loss m K b h j ^ 2
          ≤ ∑ j ∈ range N, h / b * (m + M2) * loss m K b h j :=
            sum_le_sum fun j _ => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hloss_le j) (hloss_nn j)
        _ = h / b * (m + M2) * ∑ j ∈ range N, loss m K b h j := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hA : h * (m / b + M2 * T / b ^ 2) ≤ m + M2 * T / b := by
      have h1 : h * (m / b + M2 * T / b ^ 2) ≤ b * (m / b + M2 * T / b ^ 2) :=
        mul_le_mul_of_nonneg_right hhb0 (by positivity)
      have h2 : b * (m / b + M2 * T / b ^ 2) = m + M2 * T / b := by field_simp
      linarith
    have hB : h / b * (m + M2) * (I + h * (m / b + M2 * T / b ^ 2)) ≤
        h * ((m + M2) / b * (I + m + M2 * T / b)) := by
      have h1 : h / b * (m + M2) * (I + h * (m / b + M2 * T / b ^ 2)) ≤
          h / b * (m + M2) * (I + (m + M2 * T / b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : h / b * (m + M2) * (I + (m + M2 * T / b)) =
          h * ((m + M2) / b * (I + m + M2 * T / b)) := by ring
      linarith
    have htot : ∑ j ∈ range N, (loss m K b h j + loss m K b h j ^ 2) ≤ I + c₀ * h := by
      rw [sum_add_distrib]
      have e : c₀ * h = h * (m / b + M2 * T / b ^ 2) +
          h * ((m + M2) / b * (I + m + M2 * T / b)) := by rw [hc₀]; ring
      linarith
    have hexp : Real.exp (-(I + c₀ * h)) ≤ ∏ j ∈ range N, (1 - loss m K b h j) := by
      calc Real.exp (-(I + c₀ * h))
          ≤ Real.exp (-(∑ j ∈ range N, (loss m K b h j + loss m K b h j ^ 2))) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ∏ j ∈ range N, Real.exp (-(loss m K b h j + loss m K b h j ^ 2)) := by
            rw [← sum_neg_distrib, Real.exp_sum]
        _ ≤ ∏ j ∈ range N, (1 - loss m K b h j) :=
            prod_le_prod (fun j _ => (Real.exp_pos _).le)
              (fun j hj => one_sub_ge_exp (hloss_nn j) (hsmall j (mem_range.1 hj)))
    have h5 : Real.exp (-(I + c₀ * h)) * P ≤ Q :=
      (mul_le_mul_of_nonneg_right hexp hP.le).trans hprod
    have he : Real.exp (I + c₀ * h) * Real.exp (-(I + c₀ * h)) = 1 := by
      rw [← Real.exp_add]; simp
    calc P = Real.exp (I + c₀ * h) * (Real.exp (-(I + c₀ * h)) * P) := by
          rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (I + c₀ * h) * Q := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
  have ht : Tendsto (fun N : ℕ => Real.exp (I + c₀ * (T / N)) * Q) atTop
      (𝓝 (Real.exp I * Q)) := by
    have h1 : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat T
    have h2 : Tendsto (fun N : ℕ => I + c₀ * (T / N)) atTop (𝓝 (I + c₀ * 0)) :=
      (h1.const_mul c₀).const_add I
    rw [mul_zero, add_zero] at h2
    exact ((Real.continuous_exp.tendsto I).comp h2).mul_const Q
  have hev : ∀ᶠ N : ℕ in atTop, P ≤ Real.exp (I + c₀ * (T / N)) * Q := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / h₀)
    refine Filter.eventually_atTop.2 ⟨N₀ + 1, fun N hN => key N (by omega) ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_iff₀ hNpos]
    have h1 : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    rw [div_lt_iff₀ hh₀] at hN₀
    nlinarith
  exact ge_of_tendsto ht hev

end

end Potts.Loc
