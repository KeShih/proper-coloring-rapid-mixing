import Potts.Mixing.HeatBath

/-!
# Visiting all sites before applying the spectral estimate

A bad color at a site can survive because the site has not been refreshed,
or because the most recent refresh selected another bad color. A pointwise
drift bound on the number of bad colors handles both possibilities without
conditioning on a random update order.
-/

open Finset ColoringFiveQuarters Potts Potts.Loc
noncomputable section
namespace Rising.Fields.Warm
variable {V : Type*} [Fintype V] [DecidableEq V] {L : V → Finset ℕ}
  {π : (V → ℕ) → ℝ}

def distance (L : V → Finset ℕ) (π : (V → ℕ) → ℝ) (t : ℕ) (x : V → ℕ) : ℝ :=
  tvDist (Fintype.piFinset L) (heatPow L π t x) (normLaw (Fintype.piFinset L) π)

lemma step_positive (hp : ∀ x ∈ Fintype.piFinset L, 0 < π x)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (y : V → ℕ) : 0 ≤ heatBath L π x y := by
  unfold heatBath
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun c hc => ?_)
  split_ifs
  · exact div_nonneg (hp _ (update_mem_piFinset hx hc)).le
      (sum_nonneg fun d hd => (hp _ (update_mem_piFinset hx hd)).le)
  · exact le_rfl

lemma pow_positive (hp : ∀ x ∈ Fintype.piFinset L, 0 < π x)
    (t : ℕ) : ∀ x ∈ Fintype.piFinset L, ∀ y, 0 ≤ heatPow L π t x y := by
  induction t with
  | zero => intro x _ y; simp [heatPow]; split <;> norm_num
  | succ t ih =>
    intro x hx y
    rw [heatPow]
    exact sum_nonneg fun z hz => mul_nonneg (step_positive hp hx z) (ih z hz y)

variable [Nonempty V]

lemma total_step (hp : ∀ x ∈ Fintype.piFinset L, 0 < π x)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    ∑ y ∈ Fintype.piFinset L, heatBath L π x y = 1 := by
  simpa only [mul_one] using (heatBath_apply (π := π) hx (fun _ => (1 : ℝ))).trans
    (Kop_const hp hx 1)

lemma distance_le_one (hp : ∀ x ∈ Fintype.piFinset L, 0 < π x)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (t : ℕ) : distance L π t x ≤ 1 := by
  let Ω := Fintype.piFinset L
  have hZ : 0 < ∑ y ∈ Ω, π y :=
    (hp x hx).trans_le (single_le_sum (fun y hy => (hp y hy).le) hx)
  have ht : ∑ y ∈ Ω, heatPow L π t x y = 1 := by
    simpa only [mul_one] using (heatPow_apply (π := π) (fun _ => (1 : ℝ)) t x hx).trans
      (Kop_iterate_const hp 1 t x hx)
  have hμ : ∑ y ∈ Ω, normLaw Ω π y = 1 := by
    unfold normLaw
    rw [← sum_div, div_self hZ.ne']
  have hs : ∑ y ∈ Ω, |heatPow L π t x y - normLaw Ω π y| ≤ 2 := by
    calc _ ≤ ∑ y ∈ Ω, (heatPow L π t x y + normLaw Ω π y) := by
           refine sum_le_sum fun y hy => ?_
           have hk := pow_positive hp t x hx y
           have hu : 0 ≤ normLaw Ω π y := div_nonneg (hp y hy).le hZ.le
           exact abs_le.mpr ⟨by linarith, by linarith⟩
         _ = 2 := by rw [sum_add_distrib, ht, hμ]; norm_num
  change 1 / 2 * (∑ y ∈ Ω, |heatPow L π t x y - normLaw Ω π y|) ≤ 1
  linarith

lemma next_tv (hp : ∀ x ∈ Fintype.piFinset L, 0 < π x)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (t : ℕ) :
    distance L π (t+1) x ≤ ∑ z ∈ Fintype.piFinset L, heatBath L π x z * distance L π t z := by
  let Ω := Fintype.piFinset L
  let μ := normLaw Ω π
  have key (y : V → ℕ) :
      |heatPow L π (t+1) x y - μ y| ≤
        ∑ z ∈ Ω, heatBath L π x z * |heatPow L π t z y - μ y| := by
    have e : heatPow L π (t+1) x y - μ y =
        ∑ z ∈ Ω, heatBath L π x z * (heatPow L π t z y - μ y) := by
      simp only [heatPow, mul_sub, sum_sub_distrib, ← sum_mul, Ω, total_step hp hx, one_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (step_positive hp hx z)]
  unfold distance Potts.Loc.tvDist
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => key y) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sum, mul_left_comm]

/-- A refresh with a uniform bad-event bound at each coordinate removes the
dependence on the worst point mass. -/
theorem after_refresh (hp : ∀ x ∈ Fintype.piFinset L, 0 < π x)
    (R : V → (V → ℕ) → ℝ)
    {r ρ c : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hle : ∀ i x, R i x ≤ 1)
    (hdrift : ∀ i, ∀ x ∈ Fintype.piFinset L,
      Kop (Fintype.piFinset L) π (R i) x - r ≤ ρ * (R i x - r))
    {t : ℕ} (hstart : ∀ x ∈ Fintype.piFinset L, distance L π t x ≤ c + ∑ i, R i x)
    (u : ℕ) {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    distance L π (t+u) x ≤ c + (Fintype.card V : ℝ) * (r + ρ ^ u) := by
  let Ω := Fintype.piFinset L
  let S := fun y => ∑ i, (R i y - r)
  let C := c + (Fintype.card V : ℝ) * r
  have step : ∀ y ∈ Ω, ∑ z ∈ Ω, heatBath L π y z * S z ≤ ρ * S y := by
    intro y hy
    simp only [S, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    simp only [mul_sub, sum_sub_distrib, Ω, heatBath_apply hy, Kop_const hp hy]
    simpa only [mul_sub] using hdrift i y hy
  have iter : ∀ k : ℕ, ∀ y ∈ Ω, distance L π (t+k) y ≤ C + ρ ^ k * S y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [Nat.add_zero, pow_zero, one_mul, C, S, sum_sub_distrib, sum_const,
        card_univ, nsmul_eq_mul]
      linarith [hstart y hy]
    | succ k ih =>
      intro y hy
      rw [← Nat.add_assoc]
      refine (next_tv hp hy (t+k)).trans ?_
      calc _ ≤ ∑ z ∈ Ω, heatBath L π y z * (C + ρ ^ k * S z) :=
              sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (ih z hz) (step_positive hp hy z)
           _ = C + ρ ^ k * ∑ z ∈ Ω, heatBath L π y z * S z := by
              simp only [mul_add, sum_add_distrib, ← sum_mul, Ω, total_step hp hy, one_mul]
              rw [mul_sum]
              exact congrArg (C + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
           _ ≤ C + ρ ^ (k+1) * S y := by
              rw [pow_succ, mul_assoc]
              exact add_le_add_right (mul_le_mul_of_nonneg_left (step y hy) (pow_nonneg hρ k)) _
  have hs : S x ≤ (Fintype.card V : ℝ) := by
    calc _ ≤ ∑ _i : V, (1 : ℝ) := sum_le_sum fun i _ => (sub_le_self _ hr).trans (hle i x)
         _ = _ := by simp
  refine (iter u x hx).trans ?_
  unfold C
  linarith [mul_le_mul_of_nonneg_left hs (pow_nonneg hρ u)]

end Rising.Fields.Warm
end

