import Potts.Hardness.Defs

/-!
# Analytic helpers for the unique optimal histogram

Auxiliary facts about the quadratic form `qf A a = Σ_s Σ_t a s a t A s t` used in
`Potts/Hardness/Histogram.lean` (CUT.md, "Histogram and Boolean labels"):

* algebra of `qf` (scaling, expansion of `qf A (x + d)` for symmetric `A`, expansion
  around a centre `c ρ`);
* the sup-norm bounds `qf A d ≥ -β ‖d‖²` and, when `qf A` is negative on nonzero
  zero-sum vectors, `qf A d ≤ -α ‖d‖²` on zero-sum vectors (compactness of the sphere);
* a maximiser of `qf A` on the standard simplex with its first-order conditions.
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

variable {n : ℕ} (A : Fin n → Fin n → ℝ)

/-- `qf A x = Σ_s x_s (A x)_s`. -/
theorem qf_eq_sum_mul (x : Fin n → ℝ) : qf A x = ∑ s, x s * ∑ t, A s t * x t := by
  unfold qf
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  ring

/-- `qf` is quadratic: `qf A (c x) = c² qf A x`. -/
theorem qf_smul (c : ℝ) (x : Fin n → ℝ) : qf A (fun s => c * x s) = c ^ 2 * qf A x := by
  simp only [qf, mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

/-- Expansion of `qf A (x + d)` for a symmetric matrix. -/
theorem qf_add (hsymm : ∀ s t, A s t = A t s) (x d : Fin n → ℝ) :
    qf A (fun s => x s + d s) = qf A x + 2 * ∑ s, d s * ∑ t, A s t * x t + qf A d := by
  have h1 : ∑ s, ∑ t, x s * d t * A s t = ∑ s, d s * ∑ t, A s t * x t := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [hsymm t s]
    ring
  have h2 : ∑ s, ∑ t, d s * x t * A s t = ∑ s, d s * ∑ t, A s t * x t := by
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    ring
  have h3 : qf A (fun s => x s + d s) = qf A x + (∑ s, ∑ t, x s * d t * A s t) +
      (∑ s, ∑ t, d s * x t * A s t) + qf A d := by
    simp only [qf, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    ring
  rw [h3, h1, h2]
  ring

/-- Expansion of `qf A x` around the centre `c p`. -/
theorem qf_decomp (hsymm : ∀ s t, A s t = A t s) (p : Fin n → ℝ) (c : ℝ)
    (x : Fin n → ℝ) :
    qf A x = c ^ 2 * qf A p + 2 * c * ∑ s, (x s - c * p s) * ∑ t, A s t * p t +
      qf A (fun s => x s - c * p s) := by
  have hx : x = fun s => c * p s + (x s - c * p s) := by
    funext s
    ring
  have hcross : ∑ s, (x s - c * p s) * ∑ t, A s t * (c * p t) =
      c * ∑ s, (x s - c * p s) * ∑ t, A s t * p t := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have : ∑ t, A s t * (c * p t) = c * ∑ t, A s t * p t := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [this]
    ring
  conv_lhs => rw [hx]
  rw [qf_add A hsymm (fun s => c * p s) (fun s => x s - c * p s), qf_smul]
  rw [hcross]
  ring

/-- The first-order term is nonpositive for a nonnegative vector of total `c`. -/
theorem cross_nonpos (p : Fin n → ℝ) (hle : ∀ s, ∑ t, A s t * p t ≤ qf A p) (c : ℝ)
    (x : Fin n → ℝ) (hx : ∀ s, 0 ≤ x s) (hxs : ∑ s, x s = c) :
    ∑ s, (x s - c * p s) * ∑ t, A s t * p t ≤ 0 := by
  have h1 : ∑ s, (x s - c * p s) * ∑ t, A s t * p t =
      ∑ s, x s * ∑ t, A s t * p t - c * qf A p := by
    rw [qf_eq_sum_mul A p, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  have h2 : ∑ s, x s * ∑ t, A s t * p t ≤ ∑ s, x s * qf A p :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle s) (hx s)
  rw [← sum_mul, hxs] at h2
  linarith

/-- The first-order term vanishes when `x` lives where `(A p)_s = qf A p`. -/
theorem cross_eq_zero (p : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ)
    (hsupp : ∀ s, x s ≠ 0 → ∑ t, A s t * p t = qf A p) (hxs : ∑ s, x s = c) :
    ∑ s, (x s - c * p s) * ∑ t, A s t * p t = 0 := by
  have h1 : ∑ s, (x s - c * p s) * ∑ t, A s t * p t =
      ∑ s, x s * ∑ t, A s t * p t - c * qf A p := by
    rw [qf_eq_sum_mul A p, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  have h2 : ∑ s, x s * ∑ t, A s t * p t = ∑ s, x s * qf A p := by
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : x s = 0
    · rw [hs, zero_mul, zero_mul]
    · rw [hsupp s hs]
  rw [← sum_mul, hxs] at h2
  linarith

/-- Lower bound `qf A d ≥ -β ‖d‖²` in the sup norm, `β = Σ |A s t|`. -/
theorem neg_norm_sq_le_qf (d : Fin n → ℝ) :
    -((∑ s, ∑ t, |A s t|) * ‖d‖ ^ 2) ≤ qf A d := by
  unfold qf
  rw [sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun t _ => ?_
  have hs : |d s| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d s
  have ht : |d t| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d t
  have h1 : |d s * d t * A s t| ≤ |A s t| * ‖d‖ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |d s| * |d t| * |A s t| ≤ ‖d‖ * ‖d‖ * |A s t| := by gcongr
      _ = |A s t| * ‖d‖ ^ 2 := by ring
  exact (abs_le.1 h1).1

theorem continuous_qf : Continuous fun a : Fin n → ℝ => qf A a := by
  simp only [qf]
  fun_prop

/-- Uniform negativity on zero-sum vectors: `qf A d ≤ -α ‖d‖²` (sup norm). -/
theorem exists_qf_le_neg_norm_sq
    (hneg : ∀ a : Fin n → ℝ, ∑ s, a s = 0 → a ≠ 0 → qf A a < 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ d : Fin n → ℝ, ∑ s, d s = 0 → qf A d ≤ -(α * ‖d‖ ^ 2) := by
  set S : Set (Fin n → ℝ) := Metric.sphere 0 1 ∩ {d | ∑ s, d s = 0} with hSdef
  have hS : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hscale : ∀ d : Fin n → ℝ, ∑ s, d s = 0 → d ≠ 0 → (fun s => ‖d‖⁻¹ * d s) ∈ S := by
    intro d hd hd0
    have hpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have : (fun s => ‖d‖⁻¹ * d s) = ‖d‖⁻¹ • d := rfl
      rw [this, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · show ∑ s, ‖d‖⁻¹ * d s = 0
      rw [← mul_sum, hd, mul_zero]
  have hqf_scale : ∀ d : Fin n → ℝ, d ≠ 0 →
      qf A d = ‖d‖ ^ 2 * qf A (fun s => ‖d‖⁻¹ * d s) := by
    intro d hd0
    have hpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    rw [qf_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
  have hzero : qf A (0 : Fin n → ℝ) = 0 := by simp [qf]
  by_cases hne : S.Nonempty
  · obtain ⟨d₀, hd₀S, hmax⟩ := hS.exists_isMaxOn hne (continuous_qf A).continuousOn
    obtain ⟨hd₀sph, hd₀sum⟩ := hd₀S
    have hd₀ : d₀ ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hd₀sph
      exact zero_ne_one hd₀sph
    have hq₀ : qf A d₀ < 0 := hneg d₀ hd₀sum hd₀
    refine ⟨-qf A d₀, by linarith, fun d hd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      rw [hzero, norm_zero]
      simp
    · rw [hqf_scale d hd0]
      have h1 : qf A (fun s => ‖d‖⁻¹ * d s) ≤ qf A d₀ :=
        isMaxOn_iff.1 hmax _ (hscale d hd hd0)
      have h2 : 0 ≤ ‖d‖ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left h1 h2
      linarith
  · refine ⟨1, one_pos, fun d hd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      rw [hzero, norm_zero]
      simp
    · exact absurd ⟨_, hscale d hd hd0⟩ hne

/-- If `2 t a + t² b ≤ 0` for all small `t > 0`, then `a ≤ 0`. -/
theorem nonpos_of_forall_quad_nonpos {a b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, 0 < t → t ≤ δ → 2 * t * a + t ^ 2 * b ≤ 0) : a ≤ 0 := by
  by_contra ha
  replace ha : 0 < a := lt_of_not_ge ha
  have hb1 : 0 < |b| + 1 := by positivity
  set t := min δ (a / (|b| + 1)) with ht
  have htpos : 0 < t := lt_min hδ (div_pos ha hb1)
  have htδ : t ≤ δ := min_le_left _ _
  have hta : t * (|b| + 1) ≤ a := by
    have := min_le_right δ (a / (|b| + 1))
    rwa [← ht, le_div_iff₀ hb1] at this
  have h1 := h t htpos htδ
  have h2 : -|b| ≤ b := neg_abs_le b
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t), mul_le_mul_of_nonneg_left hta htpos.le,
    mul_pos htpos ha]

/-- A maximiser `p` of `qf A` on the standard simplex with its first-order conditions:
`(A p)_s ≤ qf A p` for all `s`, with equality on the support of `p`. -/
theorem exists_simplex_max (hsymm : ∀ s t, A s t = A t s) (hn : 0 < n) :
    ∃ p : Fin n → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s, ∑ t, A s t * p t ≤ qf A p) ∧
      (∀ s, 0 < p s → ∑ t, A s t * p t = qf A p) := by
  have hne : (stdSimplex ℝ (Fin n)).Nonempty := by
    refine ⟨fun s => if s = ⟨0, hn⟩ then 1 else 0, fun s => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · simp
  obtain ⟨p, hp, hmax⟩ :=
    (isCompact_stdSimplex ℝ (Fin n)).exists_isMaxOn hne (continuous_qf A).continuousOn
  obtain ⟨hp0, hp1⟩ := hp
  have hmax' : ∀ x ∈ stdSimplex ℝ (Fin n), qf A x ≤ qf A p := isMaxOn_iff.1 hmax
  -- Expansion of `qf A` along the segment `p + t v`.
  have hdir : ∀ (v : Fin n → ℝ) (t : ℝ), qf A (fun s => p s + t * v s) =
      qf A p + 2 * t * (∑ s, v s * ∑ r, A s r * p r) + t ^ 2 * qf A v := by
    intro v t
    rw [qf_add A hsymm p (fun s => t * v s), qf_smul]
    have hc : ∑ s, t * v s * ∑ r, A s r * p r = t * ∑ s, v s * ∑ r, A s r * p r := by
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by ring
    rw [hc]
    ring
  -- First-order condition along a feasible zero-sum direction.
  have hfo : ∀ (v : Fin n → ℝ) (δ : ℝ), 0 < δ → ∑ r, v r = 0 →
      (∀ t, 0 < t → t ≤ δ → ∀ r, 0 ≤ p r + t * v r) →
      ∑ r, v r * ∑ u, A r u * p u ≤ 0 := by
    intro v δ hδ hv hfeas
    refine nonpos_of_forall_quad_nonpos (b := qf A v) hδ fun t ht htδ => ?_
    have hmem : (fun r => p r + t * v r) ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨hfeas t ht htδ, ?_⟩
      show ∑ r, (p r + t * v r) = 1
      rw [sum_add_distrib, ← mul_sum, hv, hp1]
      ring
    have := hmax' _ hmem
    rw [hdir] at this
    linarith
  have hcross : ∀ s, ∑ r, ((if r = s then (1 : ℝ) else 0) - p r) * ∑ u, A r u * p u =
      ∑ u, A s u * p u - qf A p := by
    intro s
    rw [qf_eq_sum_mul A p]
    simp [sub_mul, sum_sub_distrib]
  have hup : ∀ s, ∑ u, A s u * p u ≤ qf A p := by
    intro s
    have := hfo (fun r => (if r = s then (1 : ℝ) else 0) - p r) 1 one_pos
      (by simp [sum_sub_distrib, hp1]) (fun t ht ht1 r => by
        have := hp0 r
        split_ifs <;> nlinarith)
    rw [hcross] at this
    linarith
  refine ⟨p, hp0, hp1, hup, fun s hs => le_antisymm (hup s) ?_⟩
  have := hfo (fun r => p r - (if r = s then (1 : ℝ) else 0)) (p s) hs
    (by simp [sum_sub_distrib, hp1]) (fun t ht hts r => by
      have := hp0 r
      split_ifs with hr
      · subst hr
        nlinarith
      · nlinarith)
  have hneg' : ∑ r, (p r - (if r = s then (1 : ℝ) else 0)) * ∑ u, A r u * p u =
      -(∑ r, ((if r = s then (1 : ℝ) else 0) - p r) * ∑ u, A r u * p u) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [hneg', hcross] at this
  linarith

/-- Choice of the tolerance: `n ε < 1`, `ε ≤ 1/4` and `β ε² < α (1 - ε)²`. -/
theorem exists_eps (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∃ ε : ℝ, 0 < ε ∧ (n : ℝ) * ε < 1 ∧ ε ≤ 1 / 4 ∧ β * ε ^ 2 < α * (1 - ε) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd1 : 0 < 4 * (n : ℝ) + 4 := by positivity
  have hd2 : 0 < 4 * (α + β) := by positivity
  set ε := min (1 / (4 * (n : ℝ) + 4)) (α / (4 * (α + β))) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε * (4 * (n : ℝ) + 4) ≤ 1 := by
    have := min_le_left (1 / (4 * (n : ℝ) + 4)) (α / (4 * (α + β)))
    rwa [← hεdef, le_div_iff₀ hd1] at this
  have hε2 : ε * (4 * (α + β)) ≤ α := by
    have := min_le_right (1 / (4 * (n : ℝ) + 4)) (α / (4 * (α + β)))
    rwa [← hεdef, le_div_iff₀ hd2] at this
  have hnε : 0 ≤ (n : ℝ) * ε := mul_nonneg hn0 hε.le
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  refine ⟨ε, hε, by nlinarith, hε4, ?_⟩
  have h1 : β * ε ≤ α / 4 := by nlinarith [mul_pos hα hε]
  have h2 : β * ε ^ 2 ≤ α / 4 * ε := by
    have := mul_le_mul_of_nonneg_right h1 hε.le
    nlinarith
  have h3 : (3 / 4 : ℝ) ^ 2 ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_left h3 hα.le]

end

end Potts.Hardness
