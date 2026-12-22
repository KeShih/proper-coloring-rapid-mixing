import BalancedMoments

/-!
# From individual marked terms to a uniform complex moment bound

The hypotheses are the opened-component expansion, the path estimate,
the two deletion bounds and the comparison sum in the positive model.
All numerical constants are proved over the reals without rounding.
-/

open Finset
noncomputable section
namespace Rising.PositiveProbe

open Rising.Polymer

theorem short_count {h k m z : ℕ} (he : z ≤ m + 30*h)
    (hr : 61*h ≤ z + 61*k) : 31*h ≤ m + 62*k := by omega

theorem positive_edge {m v : ℕ} (hv : 61*(m-v) ≤ m) :
    growth^m * ((2/3:ℝ)^m * 2^(2*(m-v))) ≤ (3/4:ℝ)^m := by
  have ht : (2:ℝ)^(2*(m-v)) ≤ (103/100:ℝ)^m := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 61 ≠ 0)).mp
    rw [← pow_mul,pow_right_comm _ m 61]
    apply le_trans (b := ((2:ℝ)^2)^m)
    · rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hg := growth_pos
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity)) (by positivity)) ?_
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [growth]) _

theorem positive_series (n : ℕ) :
    ∑ j ∈ range n, (3/4 : ℝ)^(j+31) ≤ 1/100 := by
  have h : (∑ j ∈ range n, (3/4 : ℝ)^(j+31)) = 4*((3/4)^31-(3/4)^(n+31)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.succ_add,pow_succ _ (n+31)]
      ring
  rw [h]
  have hh : (0:ℝ) ≤ (3/4 : ℝ)^(n+31) := by positivity
  linarith only [hh]

theorem short_penalty {h k m : ℕ} (hh : 31*h ≤ m + 62*k) :
    (4:ℝ)^h ≤ (21/20:ℝ)^m * 16^k := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 31 ≠ 0)).mp
  rw [← pow_mul,mul_pow,pow_right_comm _ m 31]
  refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (show h*31 ≤ m+62*k by omega)) ?_
  rw [pow_add,pow_mul,pow_right_comm _ k 31,show (16:ℝ)^31 = 4^62 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ) ≤ (21/20)^31) m) (by positivity)

theorem coefficient {mass : ℝ} {m k : ℕ} (h0 : 0 ≤ mass)
    (hm : mass^20 * (2^19:ℝ)^m ≤ ((4:ℝ)^k * disk^m)^20) :
    mass ≤ 4^k * (disk*(21/40))^m := by
  apply (pow_le_pow_iff_left₀ h0 (by unfold disk; positivity) (by decide : 20 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((2:ℝ)^19)^m)
  refine hm.trans ?_
  rw [mul_pow disk,← mul_assoc,mul_pow (_ * disk^m),mul_assoc]
  refine le_mul_of_one_le_right (by unfold disk; positivity) ?_
  rw [pow_right_comm _ m 20,← mul_pow]
  exact one_le_pow₀ (by norm_num)

theorem price {m k v h : ℕ} (hv : v ≤ m+k) (hh : 31*h ≤ m + 62*k) :
    (4:ℝ)^k * (disk*(21/40))^m * ((102/100:ℝ)^(2*v) * 4^h) ≤
    (80:ℝ)^k * (2/3:ℝ)^m := by
  have hd : 0 < disk := by norm_num [disk]
  have hb : (102/100:ℝ)^(2*v) ≤ (102/100:ℝ)^(2*(m+k)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hb
    (short_penalty hh) (by positivity) (by positivity)) (by positivity)) ?_
  calc
    _ = (4*(102/100:ℝ)^2*16)^k * ((disk*(21/40))*(102/100)^2*(21/20))^m := by
      rw [pow_mul,pow_add]
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (pow_le_pow_left₀ (by positivity) (by norm_num [disk]) _) (by positivity) (by positivity)


/-- The coefficient and the two quotients are kept separate so that the
comparison can be applied directly to an individual open edge set. -/
theorem dominated {c q : ℂ} {P : ℝ} {m k v h : ℕ} (hp : 0 < P)
    (hv : v ≤ m+k) (hh : 31*h ≤ m + 62*k)
    (hc : ‖c‖^20 * (2^19:ℝ)^m ≤ ((4:ℝ)^k * disk^m)^20)
    (hr : ‖q‖ / P ≤ (102/100:ℝ)^(2*v) * 4^h) :
    ‖c*q‖ ≤ (80:ℝ)^k * ((2/3:ℝ)^m * P) := by
  rw [norm_mul,← mul_assoc,← div_le_iff₀ hp,mul_div_assoc]
  exact (mul_le_mul (coefficient (norm_nonneg _) hc) hr
    (div_nonneg (norm_nonneg _) hp.le) (by unfold disk; positivity)).trans
      (price hv hh)

/-- Each F indexes one union of components that meet the marked set.
P is the ratio for deleting its sites in the positive comparison model. -/
theorem marked {I : Type*} (S : Finset I) (c q : I → ℂ) (P : I → ℝ)
    (m v h : I → ℕ) (k : ℕ) (hp : ∀ i ∈ S, 0 < P i)
    (hv : ∀ i ∈ S, v i ≤ m i+k) (hh : ∀ i ∈ S, 31*h i ≤ m i+62*k)
    (hc : ∀ i ∈ S, ‖c i‖^20 * (2^19:ℝ)^(m i) ≤ ((4:ℝ)^k * disk^(m i))^20)
    (hr : ∀ i ∈ S, ‖q i‖ / P i ≤ (102/100:ℝ)^(2*v i) * 4^(h i))
    (hy : (∑ i ∈ S, (2/3:ℝ)^(m i) * P i) ≤ 5^k) :
    ‖∑ i ∈ S, c i*q i‖ ≤ (400:ℝ)^k := by
  refine (norm_sum_le _ _).trans ?_
  rw [show (400:ℝ) = 80*5 by norm_num,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun i hi => dominated (hp i hi) (hv i hi) (hh i hi) (hc i hi) (hr i hi)

end Rising.PositiveProbe
end

