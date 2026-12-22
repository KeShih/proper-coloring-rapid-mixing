import BundleTransfer

/-!
# Choosing the multiplicity of parallel paths

A path induces a log interaction K. With a smaller exponential error,
the number of parallel paths can be rounded to an integer while meeting
the radius constraint and making the accumulated error vanish.
-/

open Filter Topology
noncomputable section
namespace Rising.Bundle

def copies (b k : ℝ) := ⌊b/k⌋₊

theorem rounding {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    b-k < (copies b k : ℝ)*k ∧ (copies b k : ℝ)*k ≤ b := by
  have lo := (le_div_iff₀ hk).mp (Nat.floor_le (div_nonneg hb.le hk.le))
  have hi := (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one (b/k))
  unfold copies
  exact ⟨by linarith only [hi],lo⟩

theorem count_bound {b k c r : ℝ} {n : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hk : c*r^n ≤ k) :
    (copies b k : ℝ) * r^n ≤ b/c := by
  have hp : 0 < k := lt_of_lt_of_le (by positivity) hk
  rw [le_div_iff₀ hc]
  have h := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) (copies b k))
  linarith only [h,(rounding hb hp).2]

theorem interaction_limit {b : ℝ} (hb : 0 < b) {K : ℕ → ℝ}
    (pos : ∀ n, 0 < K n) (zero : Tendsto K atTop (𝓝 0)) :
    Tendsto (fun n => (copies b (K n):ℝ)*K n) atTop (𝓝 b) := by
  have h : Tendsto (fun n => b-K n) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x:=b)).sub zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (rounding hb (pos n)).1.le) (fun n => (rounding hb (pos n)).2)

theorem negligible {b c r s : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hs : 0 ≤ s) (hsr : s < r) {K : ℕ → ℝ}
    (hk : ∀ n, c*r^n ≤ K n) :
    Tendsto (fun n => (copies b (K n):ℝ)*s^n) atTop (𝓝 0) := by
  have hr : 0 < r := hs.trans_lt hsr
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hr.le)
    ((div_lt_one hr).mpr hsr)
  have g : Tendsto (fun n : ℕ => b/c*(s/r)^n) atTop (𝓝 0) := by
    simpa using h.const_mul (b/c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs n)
  · intro n
    calc
      _ = (copies b (K n) : ℝ)*r^n*(s/r)^n := by rw [div_pow];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (count_bound hb hc hr (hk _)) (by positivity)

theorem radius {b c r D : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hd : 1 < D*r) {K : ℕ → ℝ} (hk : ∀ n, c*r^n ≤ K n) :
    ∀ᶠ n : ℕ in atTop, 3*(copies b (K n):ℝ) < D^n := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hd).eventually
    (eventually_gt_atTop (3*(b/c)))] with n hn
  rw [mul_pow] at hn
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hr.le n)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (count_bound hb hc hr (hk n))
    (by norm_num : (0:ℝ) ≤ 3)).trans_lt hn

theorem odd_choice {b c r s D : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hs : 0 ≤ s) (hsr : s < r) (hd : 1 < D*r)
    {K : ℕ → ℝ} (hk : ∀ n, c*r^n ≤ K n) (zero : Tendsto K atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ n t : ℕ, Odd n ∧ 3 ≤ n ∧ 3*(t:ℝ) < D^n ∧ |(t:ℝ)*K n-b| < ε ∧ (t:ℝ)*s^n < ε := by
  have hr := hs.trans_lt hsr
  have hk' : ∀ i, 0 < K i := fun i => lt_of_lt_of_le (by positivity) (hk i)
  have close := (Metric.tendsto_nhds.mp (interaction_limit hb hk' zero)) ε he
  have small := (negligible hb hc hs hsr hk).eventually (gt_mem_nhds he)
  have both := (radius hb hc hr hd hk).and (close.and small)
  obtain ⟨N,hN⟩ := eventually_atTop.1 both
  obtain ⟨ha,hb',hc'⟩ := hN (2*(N+1)+1) (by omega)
  exact ⟨_,_,⟨N+1,rfl⟩,by omega,ha,by simpa only [Real.dist_eq] using hb',hc'⟩

end Rising.Bundle
end
