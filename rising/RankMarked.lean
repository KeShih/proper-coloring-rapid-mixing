import BalancedCompare

/-!
# The two deletion ratios and the marked sum with exceptional operators

The estimates apply to a specified expansion with its local bound. No
pointwise bound on a selected error operator is assumed by the argument.
-/
open Finset
noncomputable section
namespace Rising.Marked
open Rising.Polymer
open Rising.PositiveProbe

theorem price {m k v h : ℕ} (hv : v ≤ m+k) (hh : 31*h ≤ m + 62*k) :
    (675:ℝ)^k * (9*disk/16)^m * ((102/100:ℝ)^(2*v) * 4^h) ≤
    (12000:ℝ)^k * (2/3:ℝ)^m := by
  have hd : 0 < disk := by norm_num [disk]
  have hb : (102/100:ℝ)^(2*v) ≤ (102/100:ℝ)^(2*(m+k)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hb
    (short_penalty hh) (by positivity) (by positivity)) (by positivity)) ?_
  calc
    _ = (675*(102/100:ℝ)^2*16)^k * ((9*disk/16)*(102/100)^2*(21/20))^m := by
      rw [pow_mul,pow_add]
      simp only [mul_pow,div_pow]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (pow_le_pow_left₀ (by positivity) (by norm_num [disk]) _) (by positivity) (by positivity)


/-- The coefficient and the two quotients are kept separate so that the
comparison can be applied directly to an individual open edge set. -/
theorem dominated {c q : ℂ} {P : ℝ} {m k v h : ℕ} (hp : 0 < P)
    (hv : v ≤ m+k) (hh : 31*h ≤ m + 62*k)
    (hc : ‖c‖ ≤ (675:ℝ)^k * (9*disk/16)^m)
    (hr : ‖q‖ / P ≤ (102/100:ℝ)^(2*v) * 4^h) :
    ‖c*q‖ ≤ (12000:ℝ)^k * ((2/3:ℝ)^m * P) := by
  rw [norm_mul,← mul_assoc,← div_le_iff₀ hp,mul_div_assoc]
  exact (mul_le_mul hc hr
    (div_nonneg (norm_nonneg _) hp.le) (by unfold disk; positivity)).trans
      (price hv hh)

/-- Each F indexes one union of components that meet the marked set.
P is the ratio for deleting its sites in the positive comparison model. -/
theorem marked {I : Type*} (S : Finset I) (c q : I → ℂ) (P : I → ℝ)
    (m v h : I → ℕ) (k : ℕ) (hp : ∀ i ∈ S, 0 < P i)
    (hv : ∀ i ∈ S, v i ≤ m i+k) (hh : ∀ i ∈ S, 31*h i ≤ m i+62*k)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ (675:ℝ)^k * (9*disk/16)^(m i))
    (hr : ∀ i ∈ S, ‖q i‖ / P i ≤ (102/100:ℝ)^(2*v i) * 4^(h i))
    (hy : (∑ i ∈ S, (2/3:ℝ)^(m i) * P i) ≤ 5^k) :
    ‖∑ i ∈ S, c i*q i‖ ≤ (60000:ℝ)^k := by
  refine (norm_sum_le _ _).trans ?_
  rw [show (60000:ℝ) = 12000*5 by norm_num,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun i hi => dominated (hp i hi) (hv i hi) (hh i hi) (hc i hi) (hr i hi)

end Rising.Marked
end


